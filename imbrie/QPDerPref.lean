import imbrie.QPDerPrefLoc
import imbrie.QPDerJetStmt
import imbrie.QPDerNum
import imbrie.QUT1Zero
import imbrie.QUPreAe
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QUPreLine
import imbrie.QPDerFam
import imbrie.QPDerInvW

/-! # QPDerPref · `PrefDer` at a hard pivot from the jet inventory (package DER-PREF)

Log: `QP_DER_log.md` §4. The prefix part of the reference energy at a configuration `w` is the sum of
the diagonal entries of the diagonal list of `Prefix.run`; along the pivot line this list is the
evaluation of the explicit families `(fRun …).diagonal` (`QPDerFam.fRun_eval`). The derivative of each
diagonal entry is at most `dsup f u = sup_s |∂_u row|`; families that do not visit the pivot do not move
(`QPDerPrefLoc`); the others are controlled by the jet inventory `QPDerJet.JetStmt`, degree by degree,
with `wt ≤ ε^κ √p` and `wt ≥ τ₀ ε^κ`. -/

set_option autoImplicit false
noncomputable section
open MBL
open scoped Classical
namespace QPDerPref
open QPT1Price QPRLT1 QUT1Zero
open ImbrieModel ImbrieModel.Prefix QUPreLine QPDerFam QPDerInvW
open ImbrieModel.Prefix.Inventory (base amp)
open Birth.Stage (Cutoff Numerics)
open Birth.Geometry (Ival)
variable {L : ℕ} {ω : ℝ → Disorder} {o : ℤ} {μ : ℤ → Bool} {y₀ : ℤ}

/-- `sup_s |∂_u row_s|` of a family at the point `u`. -/
def dsup {b : Bool} (f : ℝ → Term L b) (u : ℝ) : ℝ := ⨆ s, |deriv (fun v => (f v).row s) u|

theorem dsup_nonneg {b : Bool} (f : ℝ → Term L b) (u : ℝ) : 0 ≤ dsup f u :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem abs_deriv_row_le {b : Bool} (f : ℝ → Term L b) (u : ℝ) (s : Config L) :
    |deriv (fun v => (f v).row s) u| ≤ dsup f u :=
  le_ciSup (f := fun s => |deriv (fun v => (f v).row s) u|) (Finite.bddAbove_range _) s

theorem dsup_loc {b : Bool} {f : ℝ → Term L b} (h : Loc o y₀ f) (hv : ¬ (f 0).visit.Mem (y₀ - o))
    (u : ℝ) : dsup f u = 0 := by
  unfold dsup
  have : ∀ s, deriv (fun v => (f v).row s) u = 0 := fun s => by
    have e : (fun v => (f v).row s) = fun _ => (f 0).row s := funext fun v => h hv v s
    rw [e]; exact deriv_const _ _
  simp only [this, abs_zero, Real.iSup_const_zero]

theorem abs_deriv_value_le {b : Bool} {f : ℝ → Term L b} (hf : Good ω o μ f) (w : Config L) (u : ℝ) :
    |deriv (fun v => ((f v).value w w).re) u| ≤ dsup f u := by
  by_cases h : w = w + (f 0).flip
  · have e : (fun v => ((f v).value w w).re) = fun v => (f v).row w := by
      funext v
      rw [re_value_diag, hf.flip v]
      exact ite_eq_left h
    rw [e]
    exact abs_deriv_row_le f u w
  · have e : (fun v => ((f v).value w w).re) = fun _ => 0 := by
      funext v
      rw [re_value_diag, hf.flip v]
      exact ite_eq_right h
    rw [e, deriv_const, abs_zero]
    exact dsup_nonneg f u

/-- **The derivative of the prefix part of the reference energy** along a line: at most the sum, over
the diagonal families of the run, of `dsup`. -/
theorem abs_deriv_prefE_le (hω : Line ω) (P : PX.Params) (nm : Numerics) (μ : ℤ → Bool) (o : ℤ)
    (L : ℕ) (w : Config L) (u : ℝ) :
    |deriv (fun v => QUT1Zero.prefE P nm μ (ω v) o L w) u| ≤
      ((fRun P.χ nm (PX.SB.K P) μ P.γ ω o L (PX.SB.K P)).diagonal.map (fun f => dsup f u)).sum := by
  set Fd := (fRun P.χ nm (PX.SB.K P) μ P.γ ω o L (PX.SB.K P)).diagonal with hFd
  have hgood : ∀ f ∈ Fd, Good ω o μ f := (fRun_good hω P.χ nm (PX.SB.K P) μ P.γ o L (PX.SB.K P)).2
  have hev : ∀ v, ev Fd v = (Prefix.run P.χ nm (PX.SB.K P) μ P.γ (ω v) o L (PX.SB.K P)).diagonal :=
    fun v => (fRun_eval hω P.χ nm (PX.SB.K P) μ P.γ o L (PX.SB.K P) v).2
  have hlen : ∀ v, Fd.length = (PX.FC.outYm P nm μ (ω v) o L).diagonal.length := fun v => by
    rw [← List.length_map (fun f => f v)]
    exact congrArg List.length (hev v)
  let idx : I1YDefs.PosIdxY (PX.FC.sOutYm P μ o L) → Fin Fd.length := fun p =>
    ⟨p.1.1.val, by
      rw [hlen 0]
      exact (Fin.cast (PX.FC.outRelYm P nm μ (ω 0) o L).diag.length.symm p.1.1).isLt⟩
  have hpos : ∀ (p : I1YDefs.PosIdxY (PX.FC.sOutYm P μ o L)) (v : ℝ),
      PX.FC.posTermYm P nm μ (ω v) o L p.1 = Fd[idx p] v := by
    intro p v
    have hl1 : (idx p).val < (ev Fd v).length := by rw [ev, List.length_map]; exact (idx p).isLt
    have h1 := List.getElem_of_eq (hev v) hl1
    have h2 : (ev Fd v)[(idx p).val] = Fd[idx p] v := List.getElem_map ..
    unfold PX.FC.posTermYm
    exact (List.get_eq_getElem ..).trans (h1.symm.trans h2)
  have hdiff : ∀ p : I1YDefs.PosIdxY (PX.FC.sOutYm P μ o L),
      DifferentiableAt ℝ (fun v => ((PX.FC.posTermYm P nm μ (ω v) o L p.1).value w w).re) u := by
    intro p
    have e : (fun v => ((PX.FC.posTermYm P nm μ (ω v) o L p.1).value w w).re) =
        fun v => ((Fd[idx p] v).value w w).re := funext fun v => by rw [hpos p v]
    rw [e]
    exact ((contDiff_value (hgood _ (List.getElem_mem _)) w).differentiable one_ne_zero) u
  unfold QUT1Zero.prefE
  rw [deriv_fun_sum fun p _ => hdiff p]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ p : I1YDefs.PosIdxY (PX.FC.sOutYm P μ o L),
      |deriv (fun v => ((PX.FC.posTermYm P nm μ (ω v) o L p.1).value w w).re) u| ≤
        dsup (Fd[idx p]) u := by
    intro p
    have e : (fun v => ((PX.FC.posTermYm P nm μ (ω v) o L p.1).value w w).re) =
        fun v => ((Fd[idx p] v).value w w).re := funext fun v => by rw [hpos p v]
    rw [e]
    exact abs_deriv_value_le (hgood _ (List.getElem_mem _)) w u
  refine (Finset.sum_le_sum fun p _ => hterm p).trans ?_
  have hinj : Function.Injective idx := fun p q h =>
    Subtype.ext (Subtype.ext (Fin.ext (congrArg (fun x : Fin Fd.length => x.val) h)))
  have e1 : ∑ p : I1YDefs.PosIdxY (PX.FC.sOutYm P μ o L), dsup (Fd[idx p]) u =
      ∑ k ∈ Finset.univ.image idx, dsup (Fd[k]) u := by
    rw [Finset.sum_image fun p _ q _ h => hinj h]
  rw [e1]
  have e2 : (Fd.map (fun f => dsup f u)).sum = ∑ k : Fin Fd.length, dsup (Fd[k]) u := by
    rw [← List.ofFn_getElem_eq_map Fd (fun f => dsup f u), List.sum_ofFn]
    rfl
  rw [e2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun k _ _ => dsup_nonneg _ _

/-! ## Grouping and weights -/

/-- The pivot line `u ↦ ofBox e (update z (kOf e d hd) u)`. -/
def pline {L : ℕ} (e : CD.Key) (z : coords e → ℝ) (d : Fin L)
    (hd : ((d : ℕ) : ℤ) ∈ CD.box e) : ℝ → Disorder :=
  fun u => ofBox e (Function.update z (kOf e d hd) u)

theorem sum_group {X : Type} (g : X → ℕ) (T : X → Prop) (h : X → ℝ) (P : ℕ) :
    ∀ l : List X, (∀ x ∈ l, g x < P) → (∀ x ∈ l, ¬ T x → h x = 0) →
      (l.map h).sum =
        ∑ p ∈ Finset.range P, ((l.filter (fun x => decide (g x = p ∧ T x))).map h).sum := by
  intro l
  induction l with
  | nil => intro _ _; simp only [List.filter_nil, List.map_nil, List.sum_nil, Finset.sum_const_zero]
  | cons x l ih =>
    intro hg hT
    have ih' := ih (fun y hy => hg y (List.mem_cons_of_mem _ hy))
      (fun y hy => hT y (List.mem_cons_of_mem _ hy))
    have hx := hg x List.mem_cons_self
    have key : ∀ p, (((x :: l).filter (fun y => decide (g y = p ∧ T y))).map h).sum =
        ((l.filter (fun y => decide (g y = p ∧ T y))).map h).sum +
          (if g x = p ∧ T x then h x else 0) := by
      intro p
      by_cases hc : g x = p ∧ T x
      · simp only [List.filter_cons, decide_eq_true hc, ↓reduceIte, List.map_cons, List.sum_cons,
          ite_eq_left hc]
        exact add_comm _ _
      · simp only [List.filter_cons, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte,
          ite_eq_right hc, add_zero]
    rw [Finset.sum_congr rfl (fun p _ => key p), Finset.sum_add_distrib, ← ih']
    simp only [List.map_cons, List.sum_cons]
    by_cases hTx : T x
    · have : ∑ p ∈ Finset.range P, (if g x = p ∧ T x then h x else 0) = h x := by
        simp only [hTx, and_true]
        rw [Finset.sum_ite_eq]
        exact ite_eq_left (Finset.mem_range.mpr hx)
      rw [this, add_comm]
    · have : ∑ p ∈ Finset.range P, (if g x = p ∧ T x then h x else 0) = 0 := by
        simp only [hTx, and_false, ↓reduceIte, Finset.sum_const_zero]
      rw [this, hT x List.mem_cons_self hTx, zero_add, add_zero]

/-- The weight of a short visit is at most `ε^κ √p` when all transverse fields are at most `1`. -/
theorem wt_le_sqrt (n : Numerics) (ω : Disorder) (hΓ : ∀ y, |transverse ω y| ≤ 1) (I : Ival)
    (p : ℕ) (hp : I.len ≤ p) (hε : 0 ≤ n.ε ^ n.κpre) :
    wt n ω 0 I ≤ n.ε ^ n.κpre * Real.sqrt p := by
  unfold wt
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hε
  have h1 : ∑ z ∈ (⟨0 + I.lo, I.span⟩ : Ival).sites, transverse ω z ^ 2 ≤
      ∑ z ∈ (⟨0 + I.lo, I.span⟩ : Ival).sites, (1 : ℝ) :=
    Finset.sum_le_sum fun z _ => by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hΓ z)
  refine h1.trans ?_
  have hc : ((⟨0 + I.lo, I.span⟩ : Ival).sites).card = I.len := by
    simp only [Ival.sites, Ival.hi, Int.card_Icc, Ival.len]
    rw [add_assoc, add_sub_cancel_left]
    exact_mod_cast Int.toNat_natCast (I.span + 1)
  rw [Finset.sum_const, hc, nsmul_eq_mul, mul_one]
  exact_mod_cast hp

theorem lsum_le {X : Type} (l : List X) (f g : X → ℝ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem lsum_nonneg {X : Type} (l : List X) (f : X → ℝ) (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **The jet inventory bounds the derivative of the diagonal families**: along the pivot line,
`Σ_{f diagonal} sup_s |∂_u row_s(f)| ≤ (K'/(τ₀ C₀)) Σ_{p<P} p B^p`, `K' = 2C₀ + 3C₁`,
`B = base (2C₀) k γ ε^κ`. -/
theorem sum_dsup_le {N : ℕ} {χ : Cutoff} {n : Numerics} {C₀ C₁ τ₀ : ℝ} {e : CD.Key}
    {z : coords e → ℝ} {d : Fin L} {hd : ((d : ℕ) : ℤ) ∈ CD.box e} {mask : ℤ → Bool} {γ : ℝ}
    (hJ : QPDerJet.JetStmt L N χ n C₀ C₁ τ₀ e z d hd mask γ) (hτ : 0 < τ₀)
    (hΓd : τ₀ ≤ |transverse (pline e z d hd 0) ((d : ℕ) : ℤ)|)
    (hΓ1 : ∀ y, |transverse (pline e z d hd 0) y| ≤ 1)
    (hC : CondW χ n C₀) (hC0 : 0 < C₀) (hC1 : ∀ s, |deriv χ.χ s| ≤ C₁) (hC1n : 0 ≤ C₁)
    (h0 : 0 < n.ε ^ n.κpre) (h1 : n.ε ^ n.κpre ≤ 1) (k : ℕ) (u : ℝ) (P : ℕ)
    (hP : ∀ f ∈ (fRun χ n N mask γ (pline e z d hd) 0 L k).diagonal, (f 0).degree < P) :
    ((fRun χ n N mask γ (pline e z d hd) 0 L k).diagonal.map (fun f => dsup f u)).sum ≤
      (2 * C₀ + 3 * C₁) / (τ₀ * C₀) *
        ∑ p ∈ Finset.range P, (p : ℝ) * (base (2 * C₀) k γ (n.ε ^ n.κpre)) ^ p := by
  have hω : Line (pline e z d hd) := line_pivot e z d hd
  have hof : OnlyField (pline e z d hd) ((d : ℕ) : ℤ) := onlyField_pivot e z d hd
  set Fd := (fRun χ n N mask γ (pline e z d hd) 0 L k).diagonal with hFd
  set Rg := (fRun χ n N mask γ (pline e z d hd) 0 L k).regular with hRg
  set E := n.ε ^ n.κpre with hE
  set K' := 2 * C₀ + 3 * C₁ with hK'
  have hK'pos : 0 < K' := add_pos_of_pos_of_nonneg (mul_pos two_pos hC0)
    (mul_nonneg (Nat.cast_nonneg 3) hC1n)
  set t := τ₀ * E * C₀ / K' with ht
  have htpos : 0 < t := div_pos (mul_pos (mul_pos hτ h0) hC0) hK'pos
  have hgl : ∀ f ∈ Fd, GoodL (pline e z d hd) 0 mask ((d : ℕ) : ℤ) f :=
    (gl_fRun hω hof χ n N mask γ 0 L k).2
  set B := base (2 * C₀) k γ E with hB
  have hsum := sum_group (fun f : ℝ → Regular L => (f 0).degree)
    (fun f : ℝ → Regular L => (f 0).visit.Mem ((d : ℕ) : ℤ)) (fun f => dsup f u) P Fd hP
    (fun f hf hT => dsup_loc (hgl f hf).2 (by rw [sub_zero]; exact hT) u)
  have hev : ev Fd 0 = (Prefix.run χ n N mask γ (pline e z d hd 0) 0 L k).diagonal :=
    (fRun_eval hω χ n N mask γ 0 L k 0).2
  have hgeom := (Inventory.run_geometry χ n N mask γ (pline e z d hd 0) 0 L k).1
  have hper : ∀ p ∈ Finset.range P,
      ((Fd.filter (fun f => decide ((f 0).degree = p ∧ (f 0).visit.Mem ((d : ℕ) : ℤ)))).map
        (fun f => dsup f u)).sum ≤ K' / (τ₀ * C₀) * ((p : ℝ) * B ^ p) := by
    intro p _
    set l := Fd.filter (fun f => decide ((f 0).degree = p ∧ (f 0).visit.Mem ((d : ℕ) : ℤ)))
      with hl
    have hjet := hJ hτ hΓd hC hC1 h0 h1 k p ((d : ℕ) : ℤ) u
    set j : (ℝ → Regular L) → ℝ := fun f => (amp (f u) + t * dsup f u) /
      wt n (pline e z d hd 0) 0 (f 0).visit with hj
    have hε0 : 0 < n.ε := hC.positiveEpsilon
    have hjnn : ∀ f : ℝ → Regular L, 0 ≤ j f := fun f =>
      div_nonneg (add_nonneg (Real.iSup_nonneg fun _ => abs_nonneg _)
        (mul_nonneg htpos.le (dsup_nonneg f u))) (wt_nonneg n hε0.le _ _ _)
    -- pointwise bound
    have hpt : ∀ f ∈ l, dsup f u ≤ K' / (τ₀ * C₀) * ((p : ℝ) * j f) := by
      intro f hf
      obtain ⟨hfF, hfq⟩ := List.mem_filter.mp hf
      have hfq' : (f 0).degree = p ∧ (f 0).visit.Mem ((d : ℕ) : ℤ) := of_decide_eq_true hfq
      have hmemrun : f 0 ∈ (Prefix.run χ n N mask γ (pline e z d hd 0) 0 L k).diagonal := by
        rw [← hev]; exact List.mem_map_of_mem hfF
      have hshort : (f 0).visit.len ≤ p := by
        have := (hgeom (f 0) hmemrun).1
        unfold Inventory.Short at this
        rw [hfq'.1] at this
        exact this
      have hwu := wt_le_sqrt n (pline e z d hd 0) hΓ1 (f 0).visit p hshort h0.le
      have hwl : τ₀ * E ≤ wt n (pline e z d hd 0) 0 (f 0).visit := by
        have := wt_anchor n hε0.le (pline e z d hd 0) 0 hfq'.2
        rw [zero_add] at this
        exact le_trans (mul_le_mul_of_nonneg_right hΓd h0.le) this
      have hwpos : 0 < wt n (pline e z d hd 0) 0 (f 0).visit :=
        lt_of_lt_of_le (mul_pos hτ h0) hwl
      have hsq : Real.sqrt p ≤ p := by
        rw [Real.sqrt_le_iff]
        refine ⟨Nat.cast_nonneg _, ?_⟩
        exact_mod_cast Nat.le_self_pow two_ne_zero p
      have hwp : wt n (pline e z d hd 0) 0 (f 0).visit ≤ E * p :=
        hwu.trans (mul_le_mul_of_nonneg_left hsq h0.le)
      have hjw : j f * wt n (pline e z d hd 0) 0 (f 0).visit = amp (f u) + t * dsup f u := by
        rw [hj]; exact div_mul_cancel₀ _ hwpos.ne'
      have hamp : 0 ≤ amp (f u) := Real.iSup_nonneg fun _ => abs_nonneg _
      have h2 : dsup f u * t ≤ j f * (E * p) := by
        have : t * dsup f u ≤ j f * wt n (pline e z d hd 0) 0 (f 0).visit :=
          hjw ▸ le_add_of_nonneg_left hamp
        calc dsup f u * t = t * dsup f u := mul_comm _ _
          _ ≤ j f * wt n (pline e z d hd 0) 0 (f 0).visit := this
          _ ≤ j f * (E * p) := mul_le_mul_of_nonneg_left hwp (hjnn f)
      have h3 : dsup f u ≤ j f * (E * p) / t := (le_div_iff₀ htpos).2 h2
      refine h3.trans (le_of_eq ?_)
      rw [ht, div_div_eq_mul_div,
        show j f * (E * (p : ℝ)) * K' = E * (K' * ((p : ℝ) * j f)) by
          rw [mul_left_comm (j f) E (p : ℝ), mul_assoc E, mul_comm (j f * (p : ℝ)) K',
            mul_comm (j f) (p : ℝ)],
        show τ₀ * E * C₀ = E * (τ₀ * C₀) by rw [mul_comm τ₀ E, mul_assoc],
        mul_div_mul_left _ _ h0.ne', mul_div_right_comm]
    have hl1 : (l.map (fun f => dsup f u)).sum ≤ (l.map (fun f => K' / (τ₀ * C₀) * ((p : ℝ) * j f))).sum :=
      lsum_le l _ _ hpt
    rw [List.sum_map_mul_left, List.sum_map_mul_left] at hl1
    -- the jet inventory
    have hsub : (l.map j).sum ≤ B ^ p := by
      have hjet' : ((((Fd ++ Rg).filter
          (fun f => decide ((f 0).degree = p ∧ (f 0).visit.Mem ((d : ℕ) : ℤ)))).map j)).sum ≤ B ^ p :=
        hjet
      rw [List.filter_append, List.map_append, List.sum_append] at hjet'
      have : 0 ≤ (((Rg.filter
          (fun f => decide ((f 0).degree = p ∧ (f 0).visit.Mem ((d : ℕ) : ℤ)))).map j)).sum :=
        lsum_nonneg _ _ fun f _ => hjnn f
      exact le_trans (le_add_of_nonneg_right this) hjet'
    have hc : 0 ≤ K' / (τ₀ * C₀) := div_nonneg hK'pos.le (mul_pos hτ hC0).le
    exact hl1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg p)) hc)
  rw [hsum, Finset.mul_sum]
  exact Finset.sum_le_sum hper

/-! ## The derivative of `prefD` along a hard pivot line -/

theorem exists_degree_bound {X : Type} (l : List X) (g : X → ℕ) : ∃ P, ∀ x ∈ l, g x < P := by
  induction l with
  | nil => exact ⟨0, fun _ h => absurd h List.not_mem_nil⟩
  | cons x l ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨max P (g x + 1), fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | h
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    · exact lt_of_lt_of_le (hP y h) (le_max_left _ _)

theorem eps_le_one {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hε : ε ≤ (τ / (8 * Inventory.growth 1 ^ 40)) ^ 2) : ε ≤ 1 := by
  have hG8 := QPDerNum.growth_one_ge_eight
  have h18 : (1 : ℝ) ≤ 8 := by exact_mod_cast (by decide : 1 ≤ 8)
  have hpow : 1 ≤ Inventory.growth 1 ^ 40 := one_le_pow₀ (h18.trans hG8)
  have hden : 1 ≤ 8 * Inventory.growth 1 ^ 40 := one_le_mul_of_one_le_of_one_le h18 hpow
  refine hε.trans ?_
  rw [div_pow, div_le_one (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hden))]
  exact (pow_le_one₀ hτ0.le hτ1).trans (one_le_pow₀ hden)

theorem Ar_abs_le {τ : ℝ} {e : CD.Key} {r : RowKey} {k : coords e} {s : ℝ}
    (hs : s ∈ QPDRA.Ar τ e r k) : |s| ≤ 1 := by
  unfold QPDRA.Ar at hs
  split_ifs at hs <;> first | exact hs.2 | exact hs

/-- The transverse fields on the pivot line of a point of the product domain are at most `1`. -/
theorem transverse_pline_le {τ : ℝ} {e : CD.Key} {r : RowKey} {z : coords e → ℝ}
    (hz : z ∈ QPDR.Prod (QPDRA.Ar τ e r)) {d : Fin L} (hd : ((d : ℕ) : ℤ) ∈ CD.box e) (y : ℤ) :
    |transverse (pline e z d hd 0) y| ≤ 1 := by
  by_cases hy : y ∈ CD.box e
  · show |transverse (ofBox e (Function.update z (kOf e d hd) 0)) y| ≤ 1
    rw [transverse_ofBox_mem e _ hy]
    have hne : (⟨(y, 1), Finset.mem_product.2 ⟨hy, Finset.mem_univ _⟩⟩ : coords e) ≠
        kOf e d hd := fun heq =>
      (by decide : (1 : Fin 3) ≠ 0) (congrArg (fun k : coords e => k.1.2) heq)
    rw [Function.update_of_ne hne]
    exact Ar_abs_le (hz _)
  · show |transverse (ofBox e (Function.update z (kOf e d hd) 0)) y| ≤ 1
    rw [transverse_ofBox_not_mem e _ hy, abs_one]

/-- At a hard pivot of the row, `|Γ_d| ≥ τ₀` on the pivot line. -/
theorem transverse_pline_ge {τ : ℝ} {e : CD.Key} {r : RowKey} {z : coords e → ℝ}
    (hz : z ∈ QPDR.Prod (QPDRA.Ar τ e r)) {d : Fin L} (hd : ((d : ℕ) : ℤ) ∈ CD.box e)
    (hdQ : ((d : ℕ) : ℤ) ∈ QPT1Def.resBox e) (hdh : ((d : ℕ) : ℤ) ∈ r.2.1) :
    τ ≤ |transverse (pline e z d hd 0) ((d : ℕ) : ℤ)| := by
  show τ ≤ |transverse (ofBox e (Function.update z (kOf e d hd) 0)) ((d : ℕ) : ℤ)|
  rw [transverse_ofBox_mem e _ hd]
  have hne : (⟨(((d : ℕ) : ℤ), 1), Finset.mem_product.2 ⟨hd, Finset.mem_univ _⟩⟩ : coords e) ≠
      kOf e d hd := fun heq =>
    (by decide : (1 : Fin 3) ≠ 0) (congrArg (fun k : coords e => k.1.2) heq)
  rw [Function.update_of_ne hne]
  have h := hz ⟨(((d : ℕ) : ℤ), 1), Finset.mem_product.2 ⟨hd, Finset.mem_univ _⟩⟩
  unfold QPDRA.Ar at h
  rw [ite_eq_left ⟨rfl, hdQ⟩, ite_eq_left hdh] at h
  exact h.1

/-- **`PrefDer` at a hard pivot from the jet inventory** (general rule family, abstract numerics):
`hJ` is the jet inventory `QPDerJet.JetStmt` along the pivot line of every point of the product
domain; the rest are inequalities between the numbers (`F3` instance in `QPDerPref3`). -/
theorem prefDer_of_jet_gen (F : QPRun.RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (d : Fin L)
    (hd : ((d : ℕ) : ℤ) ∈ CD.box e) (hdQ : ((d : ℕ) : ℤ) ∈ QPT1Def.resBox e)
    (hdh : ((d : ℕ) : ℤ) ∈ r.2.1)
    (hJ : ∀ z ∈ QPDR.Prod (QPDRA.Ar (F.n γ).τ0 e r),
      QPDerJet.JetStmt L (PX.SB.K (F.P γ)) (F.P γ).χ (F.n γ) 1 64 (F.n γ).τ0 e z d hd
        (maskL e r) (F.P γ).γ)
    (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1) (hε0 : 0 < (F.n γ).ε)
    (hε : (F.n γ).ε ≤ ((F.n γ).τ0 / (8 * Inventory.growth 1 ^ 40)) ^ 2)
    (hκ0 : 0 ≤ (F.n γ).κpre) (hκ1 : (F.n γ).κpre ≤ 1)
    (hγ : |(F.P γ).γ| = (F.n γ).ε ^ (162 : ℝ)) (hK : PX.SB.K (F.P γ) = 39)
    (hχ0 : ∀ t, |(F.P γ).χ.χ t| ≤ 1) (hχ1 : ∀ t, |deriv (F.P γ).χ.χ t| ≤ 64) :
    QUPreAe.PrefDer F γ L e r d hd := by
  intro z hz
  refine Filter.Eventually.of_forall fun s _ => ?_
  have hω : Line (pline e z d hd) := line_pivot e z d hd
  have hε1 := eps_le_one hτ0 hτ1 hε
  have h0 : 0 < (F.n γ).ε ^ (F.n γ).κpre := Real.rpow_pos_of_pos hε0 _
  have h1 : (F.n γ).ε ^ (F.n γ).κpre ≤ 1 := Real.rpow_le_one hε0.le hε1 hκ0
  have hC : CondW (F.P γ).χ (F.n γ) 1 := ⟨hε0, zero_le_one, hχ0⟩
  have hdef : (fun u => prefD F γ L e r (Function.update z (kOf e d hd) u)) =
      fun u => QUT1Zero.prefE (F.P γ) (F.n γ) (maskL e r) (pline e z d hd u) 0 L
          (labL r.2.2.1) -
        QUT1Zero.prefE (F.P γ) (F.n γ) (maskL e r) (pline e z d hd u) 0 L (labL r.2.2.2) := rfl
  have hdiff : ∀ w : Config L, DifferentiableAt ℝ
      (fun u => QUT1Zero.prefE (F.P γ) (F.n γ) (maskL e r) (pline e z d hd u) 0 L w) s :=
    fun w => ((contDiff_prefE hω (F.P γ) (F.n γ) (maskL e r) 0 L w).differentiable one_ne_zero) s
  obtain ⟨Pd, hPd⟩ := exists_degree_bound
    (fRun (F.P γ).χ (F.n γ) (PX.SB.K (F.P γ)) (maskL e r) (F.P γ).γ (pline e z d hd) 0 L
      (PX.SB.K (F.P γ))).diagonal (fun f => (f 0).degree)
  have hS := sum_dsup_le (hJ z hz) hτ0 (transverse_pline_ge hz hd hdQ hdh)
    (transverse_pline_le hz hd) hC one_pos hχ1 (Nat.cast_nonneg 64) h0 h1 (PX.SB.K (F.P γ)) s Pd hPd
  have hbase : base (2 * 1) (PX.SB.K (F.P γ)) (F.P γ).γ ((F.n γ).ε ^ (F.n γ).κpre) =
      Inventory.growth 2 ^ 39 * (|(F.P γ).γ| / (F.n γ).ε ^ (F.n γ).κpre) := by
    unfold base; rw [hK, mul_one]
  rw [hbase] at hS
  have hA := QPDerNum.der_closure hτ0 hτ1 hε0 hε hκ1 hγ (A := 388)
    (Nat.cast_nonneg 388) (by exact_mod_cast (by decide : 388 ≤ 800)) Pd
  have hb1 := abs_deriv_prefE_le hω (F.P γ) (F.n γ) (maskL e r) 0 L (labL r.2.2.1) s
  have hb2 := abs_deriv_prefE_le hω (F.P γ) (F.n γ) (maskL e r) 0 L (labL r.2.2.2) s
  rw [hdef, deriv_fun_sub (hdiff _) (hdiff _)]
  refine (abs_sub _ _).trans ?_
  have e2 : (2 * 1 + 3 * 64 : ℝ) / ((F.n γ).τ0 * 1) * (2 : ℝ) = 388 / (F.n γ).τ0 := by
    rw [mul_one ((F.n γ).τ0), div_mul_eq_mul_div]
    congr 1
    exact_mod_cast (by decide : (2 * 1 + 3 * 64) * 2 = 388)
  calc _ ≤ (((fRun (F.P γ).χ (F.n γ) (PX.SB.K (F.P γ)) (maskL e r) (F.P γ).γ (pline e z d hd) 0 L
        (PX.SB.K (F.P γ))).diagonal.map (fun f => dsup f s)).sum) * 2 := by
        rw [mul_two]; exact add_le_add hb1 hb2
    _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_right hS zero_le_two).trans ?_
        rw [mul_right_comm, e2]
        exact hA

end QPDerPref
