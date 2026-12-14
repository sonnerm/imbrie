import imbrie.QPDerJetStep
import imbrie.QPDerJetStmt
import imbrie.QPDerFam
import imbrie.QPDerJetInv

/-! # QPDerJet · the jet inventory of the prefix run along a pivot line

`theorem jet : JetStmt …` (statement in `QPDerJetStmt`). Route: `QPDerJetOne` (scale, bracket,
leaf), `QPDerJetInv` (invert), `QPDerJetCalc`, `QPDerJetStep` (layers, series, input bound);
here the one-step bank, the initial bank, and the run. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace QPDerJet
open ImbrieModel ImbrieModel.Prefix ImbrieModel.Prefix.Inventory QPDerFam
open Birth.Stage (Cutoff Numerics)
open Birth.Geometry (Ival)
variable {L N : ℕ}

/-- the hypotheses of the jet inventory -/
structure JetCond (χ : Cutoff) (n : Numerics) (ω : ℝ → Disorder) (D : ℤ) (C₀ C₁ τ₀ t : ℝ) : Prop where
  piv : Piv ω D
  hε : 0 < n.ε
  h0 : ∀ s, |χ.χ s| ≤ C₀
  h1 : ∀ s, |deriv χ.χ s| ≤ C₁
  he1 : n.ε ^ n.κpre ≤ 1
  hτ : τ₀ ≤ |transverse (ω 0) D|
  ht : 0 ≤ t
  htK : t * (2 * C₀ + 3 * C₁) ≤ τ₀ * n.ε ^ n.κpre * C₀

def bankJ (n : Numerics) (ω : ℝ → Disorder) (o : ℤ) (t u : ℝ) (s : FState L) (B : ℝ) : Prop :=
  ∀ d i, invJ n ω o t u (s.diagonal ++ s.regular) d i ≤ B ^ d

section step2
variable {χ : Cutoff} {n : Numerics} {ω : ℝ → Disorder} {D : ℤ} {C₀ C₁ τ₀ t : ℝ} {o : ℤ} {μ : ℤ → Bool}
  {u : ℝ}

theorem input_boundJ (h : JetCond χ n ω D C₀ C₁ τ₀ t) (s : FState L) (j : ℕ) {B : ℝ}
    (bd : bankJ n ω o t u s B)
    (hr : ∀ f ∈ s.regular, QUPreLine.Good ω o μ f) (hd : ∀ f ∈ s.diagonal, QUPreLine.Good ω o μ f)
    (short : ∀ x ∈ s.diagonal ++ s.regular, Short (x 0)) :
    InputBoundJ n ω o μ t u
      (((s.regular.filter (fSelect j)).map fOff).map (fInvert χ n ω o))
      ((s.regular.filter (fSelect j)).map fOff)
      ((s.diagonal ++ (s.regular.filter (fSelect j)).map fDiag) ++ s.regular.filter fun x => !fSelect j x)
      j (2 * C₀) 1 B := by
  have hε := h.hε
  have hC : 0 ≤ C₀ := (abs_nonneg _).trans (h.h0 0)
  have regS : ∀ x ∈ s.regular, Short (x 0) := fun x hx => short x (List.mem_append_right _ hx)
  have diaS : ∀ x ∈ s.diagonal, Short (x 0) := fun x hx => short x (List.mem_append_left _ hx)
  have chG : ∀ x ∈ s.regular.filter (fSelect j), QUPreLine.Good ω o μ x :=
    fun x hx => hr x (List.mem_filter.mp hx).1
  have chS : ∀ x ∈ s.regular.filter (fSelect j), Short (x 0) := fun x hx => regS x (List.mem_filter.mp hx).1
  have caG : ∀ x ∈ s.regular.filter (fun x => !fSelect j x), QUPreLine.Good ω o μ x :=
    fun x hx => hr x (List.mem_filter.mp hx).1
  have caS : ∀ x ∈ s.regular.filter (fun x => !fSelect j x), Short (x 0) :=
    fun x hx => regS x (List.mem_filter.mp hx).1
  have offG : ∀ x ∈ (s.regular.filter (fSelect j)).map fOff, QUPreLine.Good ω o μ x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact QUPreLine.good_off (chG y hy)
  have dgG : ∀ x ∈ (s.regular.filter (fSelect j)).map fDiag, QUPreLine.Good ω o μ x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact QUPreLine.good_diag (chG y hy)
  have V d i : invJ n ω o t u s.regular d i ≤ 1 * B ^ d := by
    have hb := bd d i
    rw [invJ_append] at hb
    linarith [invJ_nonneg (n := n) (ω := ω) (o := o) (u := u) hε.le h.ht s.diagonal d i]
  have sel d i := (invJ_filter (n := n) (ω := ω) (o := o) (u := u) hε.le h.ht s.regular (fSelect j) d i).trans (V d i)
  have jOff (x : ℝ → Regular L) (hx : QUPreLine.Good ω o μ x) :
      jW n ω o t u (fOff x) ≤ 1 * jW n ω o t u x := by
    unfold jW
    rw [one_mul]
    exact div_le_div_of_nonneg_right (Jt_off h.ht hx u) (QPDerInvW.wt_nonneg n hε.le _ _ _)
  have jDiag (x : ℝ → Regular L) (hx : QUPreLine.Good ω o μ x) :
      jW n ω o t u (fDiag x) ≤ 1 * jW n ω o t u x := by
    unfold jW
    rw [one_mul]
    exact div_le_div_of_nonneg_right (Jt_diag h.ht hx u) (QPDerInvW.wt_nonneg n hε.le _ _ _)
  have O d i : invJ n ω o t u ((s.regular.filter (fSelect j)).map fOff) d i ≤ 1 * B ^ d :=
    (invJ_map _ fOff 1 (fun _ => rfl) (fun _ => rfl) (fun x hx => jOff x (chG x hx)) d i).trans (by linarith [sel d i])
  refine ⟨?_, ?_, fun x hx => ?_, ?_, ?_, offG, ?_, ?_, O, ?_⟩
  · intro g hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    have := (List.mem_filter.mp hx).2
    change (x 0).degree = j
    simpa [fSelect, select] using this
  · intro g hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact chS x hx
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact chS y hy
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact diaS x hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact chS y hy
    · exact caS x hx
  · intro g hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    exact good_fInvert h.piv.line χ n (offG p hp)
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact hd x hx
      · exact dgG x hx
    · exact caG x hx
  · intro i
    apply (invG_map _ (fInvert χ n ω o) (2 * C₀) (fun _ => rfl) (fun _ => rfl)
      (fun x hx => Jt_invert h.piv χ n hε o h.h0 h.h1 h.he1 h.hτ h.ht h.htK (offG x hx) u) j i).trans
    have := mul_le_mul_of_nonneg_left (O j i) (by positivity : 0 ≤ 2 * C₀)
    linarith
  · intro d i
    have hd' := bd d i
    rw [invJ_append] at hd'
    have a : invJ n ω o t u ((s.regular.filter (fSelect j)).map fDiag) d i ≤
        1 * invJ n ω o t u (s.regular.filter (fSelect j)) d i :=
      invJ_map _ fDiag 1 (fun _ => rfl) (fun _ => rfl) (fun x hx => jDiag x (chG x hx)) d i
    have b := invJ_filter (n := n) (ω := ω) (o := o) (u := u) hε.le h.ht s.regular (fun x => !fSelect j x) d i
    have e := sel d i
    simp only [invJ_append]
    linarith [V d i, invJ_nonneg (n := n) (ω := ω) (o := o) (u := u) hε.le h.ht s.regular d i,
      invJ_nonneg (n := n) (ω := ω) (o := o) (u := u) hε.le h.ht s.diagonal d i]

theorem advance_inventoryJ (h : JetCond χ n ω D C₀ C₁ τ₀ t) (N : ℕ) (s : FState L) (j : ℕ) {B : ℝ}
    (b0 : 0 ≤ B) (bd : bankJ n ω o t u s B)
    (hr : ∀ f ∈ s.regular, QUPreLine.Good ω o μ f) (hd : ∀ f ∈ s.diagonal, QUPreLine.Good ω o μ f)
    (short : ∀ x ∈ s.diagonal ++ s.regular, Short (x 0)) :
    bankJ n ω o t u (fAdvance χ n N ω o j s) (growth (2 * C₀) * B) := by
  have hε := h.hε
  have hC : 0 ≤ 2 * C₀ := by linarith [(abs_nonneg _).trans (h.h0 0)]
  have inp := input_boundJ (μ := μ) h s j bd hr hd short
  intro d i
  by_cases hd0 : d = 0
  · subst d
    rw [invJ_vanish _ _ _ (fun x _ => (x 0).positive.ne')]
    simp
  · have D : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd0
    have E : Real.exp (rate (2 * C₀) d) ≤ (Real.exp (12 * (2 * C₀))) ^ d := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      unfold rate
      have h4 := mul_nonneg (sub_nonneg.mpr D) hC
      linarith [show (d : ℝ) * (12 * (2 * C₀)) - 4 * (2 * (d : ℝ) + 1) * (2 * C₀) =
        4 * (((d : ℝ) - 1) * (2 * C₀)) by ring]
    have a := inp.ordinaryInv d i
    have f := fresh_inventoryJ hε h.ht inp hC zero_le_one b0 N d i
    have e : (fAdvance χ n N ω o j s).diagonal ++ (fAdvance χ n N ω o j s).regular =
        ((s.diagonal ++ (s.regular.filter (fSelect j)).map fDiag) ++ s.regular.filter fun x => !fSelect j x) ++
        fFiniteWords N (fCorrection (((s.regular.filter (fSelect j)).map fOff).map (fInvert χ n ω o))
          ((s.regular.filter (fSelect j)).map fOff)
          ((s.diagonal ++ (s.regular.filter (fSelect j)).map fDiag) ++ s.regular.filter fun x => !fSelect j x)) := by
      unfold fAdvance
      simp only [List.append_assoc]
    rw [e, invJ_append]
    have one : 1 ≤ (Real.exp (12 * (2 * C₀))) ^ d := one_le_pow₀ (Real.one_le_exp (by linarith))
    have eight : (8 : ℝ) ≤ 8 ^ d := by
      simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 8 by norm_num) (Nat.one_le_iff_ne_zero.mpr hd0)
    have v0 : 0 ≤ B ^ d := pow_nonneg b0 d
    calc _ ≤ (3 * 1) * B ^ d + Real.exp (rate (2 * C₀) d) * (4 * 1 * B ^ d) := add_le_add a f
         _ ≤ 8 * (Real.exp (12 * (2 * C₀))) ^ d * B ^ d := by
           have h1 := mul_le_mul_of_nonneg_right E v0
           have h2 := mul_le_mul_of_nonneg_right one v0
           linarith [show Real.exp (rate (2 * C₀) d) * (4 * 1 * B ^ d) =
             4 * (Real.exp (rate (2 * C₀) d) * B ^ d) by ring,
             show 8 * (Real.exp (12 * (2 * C₀))) ^ d * B ^ d =
             8 * ((Real.exp (12 * (2 * C₀))) ^ d * B ^ d) by ring]
         _ ≤ 8 ^ d * (Real.exp (12 * (2 * C₀))) ^ d * B ^ d := by gcongr
         _ = (growth (2 * C₀) * B) ^ d := by simp only [growth, mul_pow]

theorem initial_inventoryJ (h : JetCond χ n ω D C₀ C₁ τ₀ t) (mask : ℤ → Bool) (γ : ℝ) (L : ℕ) :
    bankJ n ω o t u (fInitial mask γ ω o L) (|γ| / n.ε ^ n.κpre) := by
  have hε := h.hε
  have e : 0 < n.ε ^ n.κpre := Real.rpow_pos_of_pos hε _
  have B0 : 0 ≤ |γ| / n.ε ^ n.κpre := div_nonneg (abs_nonneg _) e.le
  intro d z
  change invJ n ω o t u ([] ++ (List.ofFn (fun i : Fin L => fun v => leaf γ (ω v) o i)).filter
    (fun f => mask (o + (f 0).visit.lo))) d z ≤ _
  rw [List.nil_append]
  apply (invJ_filter hε.le h.ht ..).trans
  by_cases hd : d = 1
  · subst d
    have a (i : Fin L) : jW n ω o t u (fun v => leaf γ (ω v) o i) ≤ |γ| / n.ε ^ n.κpre :=
      jW_leaf hε h.piv.line γ i u
    rw [pow_one]
    unfold invJ tally
    simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply]
    by_cases hz : ∃ i : Fin L, (i.val : ℤ) = z
    · obtain ⟨i, rfl⟩ := hz
      rw [Finset.sum_eq_single i]
      · simpa [atJ, leaf, Ival.point, Ival.Mem, Ival.hi] using a i
      · intro j _ hj
        have out : ¬ (Ival.point j.val).Mem i.val := by
          intro ⟨a, b⟩
          apply hj
          apply Fin.ext
          simp only [Ival.point, Ival.hi, Nat.cast_zero, add_zero] at a b
          omega
        change (if 1 = 1 ∧ (Ival.point j.val).Mem i.val then _ else 0) = 0
        simp [out]
      · simp
    · have zero (i : Fin L) : atJ n ω o t u 1 z (fun v => leaf γ (ω v) o i) = 0 := by
        have ne : (i.val : ℤ) ≠ z := fun e => hz ⟨i, e⟩
        have out : ¬ (Ival.point i.val).Mem z := by simp [Ival.point, Ival.Mem, Ival.hi]; omega
        change (if 1 = 1 ∧ (Ival.point i.val).Mem z then _ else 0) = 0
        simp [out]
      simp [zero, B0]
  · rw [invJ_vanish]
    · exact pow_nonneg B0 d
    · intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact Ne.symm hd

theorem run_bankJ (h : JetCond χ n ω D C₀ C₁ τ₀ t) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ) (o : ℤ) (L k : ℕ)
    (u : ℝ) : bankJ n ω o t u (fRun χ n N mask γ ω o L k) (base (2 * C₀) k γ (n.ε ^ n.κpre)) := by
  have hε := h.hε
  have e : 0 < n.ε ^ n.κpre := Real.rpow_pos_of_pos hε _
  have hC : 0 ≤ 2 * C₀ := by linarith [(abs_nonneg _).trans (h.h0 0)]
  have b0 (k : ℕ) : 0 ≤ base (2 * C₀) k γ (n.ε ^ n.κpre) := by
    unfold base growth
    exact mul_nonneg (pow_nonneg (by positivity) _) (div_nonneg (abs_nonneg _) e.le)
  induction k with
  | zero => simpa [base, fRun] using initial_inventoryJ (o := o) (u := u) h mask γ L
  | succ k ih =>
    obtain ⟨hr, hd⟩ := fRun_good h.piv.line χ n N mask γ o L k
    obtain ⟨Dg, Vg⟩ := run_geometry χ n N mask γ (ω 0) o L k
    have ev0 := fRun_eval h.piv.line χ n N mask γ o L k 0
    have short : ∀ x ∈ (fRun χ n N mask γ ω o L k).diagonal ++ (fRun χ n N mask γ ω o L k).regular,
        Short (x 0) := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · have := mem_ev hx 0
        rw [ev0.2] at this
        exact (Dg _ this).1
      · have := mem_ev hx 0
        rw [ev0.1] at this
        exact (Vg _ this).1
    simpa only [fRun, base, pow_succ', mul_assoc] using
      advance_inventoryJ (μ := mask) h N _ (k + 1) (b0 k) ih hr hd short

end step2


theorem sum_filter_eq_tally {α : Type} (F : List α) (P : α → Prop) [DecidablePred P] (w : α → ℝ) :
    ((F.filter fun f => decide (P f)).map w).sum = tally F (fun f => if P f then w f else 0) := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    by_cases h : P a <;> simp [tally, h] at ih ⊢ <;> exact ih

/-- **The jet inventory** (statement `JetStmt`, frozen in `QPDerJetStmt`). -/
theorem jet (L N : ℕ) (χ : Cutoff) (n : Numerics) (C₀ C₁ τ₀ : ℝ) (e : CD.Key)
    (z : QPT1Price.coords e → ℝ) (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e) (mask : ℤ → Bool) (γ : ℝ) :
    JetStmt L N χ n C₀ C₁ τ₀ e z d hd mask γ := by
  intro hτ0 hτ hC h1 he0 he1 k p i u
  set ω : ℝ → Disorder := fun u => QPRLT1.ofBox e (Function.update z (QUT1Zero.kOf e d hd) u) with hω
  have hP : Piv ω ((d : ℕ) : ℤ) :=
    ⟨QUPreLine.line_pivot e z d hd, fun v y => QUT1Zero.field_line e z d hd v y,
      fun v y => QUT1Zero.bond_line e z d hd v y⟩
  have hC0 : 0 ≤ C₀ := hC.nonneg
  have hC1 : 0 ≤ C₁ := (abs_nonneg _).trans (h1 0)
  set K := 2 * C₀ + 3 * C₁ with hK
  set t := τ₀ * n.ε ^ n.κpre * C₀ / K with ht
  have hK0 : 0 ≤ K := by positivity
  have ht0 : 0 ≤ t := by positivity
  have htK : t * K ≤ τ₀ * n.ε ^ n.κpre * C₀ := by
    rcases hK0.lt_or_eq with hK1 | hK1
    · rw [ht, div_mul_cancel₀ _ hK1.ne']
    · rw [← hK1, mul_zero]; positivity
  have hJ : JetCond χ n ω ((d : ℕ) : ℤ) C₀ C₁ τ₀ t :=
    ⟨hP, hC.positiveEpsilon, hC.profile, h1, he1, hτ, ht0, htK⟩
  have := run_bankJ hJ N mask γ 0 L k u p i
  unfold invJ at this
  exact le_of_eq_of_le (sum_filter_eq_tally _ (fun f => (f 0).degree = p ∧ (f 0).visit.Mem i)
    (fun f => jW n ω 0 t u f)) this

end QPDerJet
