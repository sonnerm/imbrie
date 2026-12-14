import imbrie.PXRunT4
import imbrie.PXLocal
import imbrie.PXGen

/-! # PX · T5 along a run: interval weak locality of the frame `U`

* `clockInter X`: the interaction of one clock, one term per accepted shell `(g, t)`:
  `S* Â_t S` on the region `I(Σ_t)` (`gen_term_supported`, `WeakB.Ahat_supp`); its total is the
  physical generator `Weak.gen` (`clockInter_total`).
* `clockU X = exp (Weak.gen P X)`; `Run.U_eq`: the frame of clock `k` is
  `frameProduct clockU k` (`newU` in the weak pass, `U` kept by the strong step).
* `Run.bounded`: `Bounded λ ℓ_k` with `ℓ_k = Σ'_{p ≥ a_k} 2 C_ph p e^{λ C_ph p} P_sh(p) q_*^p`, from
  `Run.shellInv` (6.14), the screen W6 (`|I(Σ_t)| ≤ C_ph p_t`), W7 (`‖Â_t‖ ≤ α_t Γ^{p_t}`) and the
  location of anchors (`x_t ∈ I(Σ_t)`, an interval, so `dist(x_t, i) + 1 ≤ C_ph p_t`). -/

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset NormedSpace

namespace PX

open MBL Matrix ImbrieModel

variable {P : Params} {ω : Disorder} {o : ℤ} {L : ℕ}

/-- The interaction of one clock: one term `S* Â_t S` per accepted shell, on `I(Σ_t)`. -/
def clockInter (X : State L) (hP : P.Valid) (hX : WellFormed P ω o X) :
    BoundedMBL.Interaction L (Weak.AccIx P X) where
  region x := X.part.phys (Weak.tBook X x.1.1 x.1.2)
  term x := star (X.S : Op L) * Weak.Ahat P X x.1.1 x.1.2 * (X.S : Op L)
  supported x := gen_term_supported hX.j1 (WeakB.Ahat_supp hP hX x)

/-- Sum over accepted shells as a double sum. -/
theorem sum_accIx {M : Type*} [AddCommMonoid M] (X : State L)
    (f : X.ord.idx × ShellIx X.aIdx → M) :
    ∑ x : Weak.AccIx P X, f x.1 = ∑ i ∈ Weak.short P X, ∑ t ∈ Weak.acc P X i, f (i, t) := by
  rw [sum_coe_sort (Weak.accSet P X) f]
  unfold Weak.accSet
  rw [sum_biUnion]
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_image]
    intro a _ b _ h
    exact (Prod.ext_iff.1 h).2
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro x hx hy
    obtain ⟨t, -, rfl⟩ := mem_image.1 hx
    obtain ⟨t', -, h⟩ := mem_image.1 hy
    exact hij (Prod.ext_iff.1 h).1.symm

theorem clockInter_total (X : State L) (hP : P.Valid) (hX : WellFormed P ω o X) :
    (clockInter X hP hX).total = Weak.gen P X := by
  unfold BoundedMBL.Interaction.total clockInter Weak.gen
  simp only
  rw [← sum_mul, ← mul_sum]
  congr 2
  rw [sum_accIx X (fun x => Weak.Ahat P X x.1 x.2)]
  rfl

theorem accIx_interval {X : State L} (hX : WellFormed P ω o X) (x : Weak.AccIx P X) :
    PKOutputs.IsInterval (X.part.phys (Weak.tBook X x.1.1 x.1.2)) :=
  X.part.phys_interval (T2c' P hX.j2 hX.j3 (mem_filter.1 (accIx_mem P x).2).1).1

/-- The unitary of one clock, `exp G_k`. -/
def clockU (P : Params) (X : State L) : unitaryGroup (Config L) ℂ :=
  ⟨exp (Weak.gen P X), by
    let : NormedAlgebra ℚ (Op L) := NormedAlgebra.restrictScalars ℚ ℂ (Op L)
    exact exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr (Weak.gen_skew P X))⟩

/-- The frame of a run is the product of the clock unitaries. -/
theorem NRun.U_eq (R : NRun P ω o L) (k : ℕ) :
    (R.st k).U = BoundedMBL.frameProduct (fun j => clockU P (R.st j)) k := by
  induction k with
  | zero => rw [R.init]; rfl
  | succ k ih =>
    rw [R.next k]
    show Weak.newU P (R.st k) = clockU P (R.st k) * BoundedMBL.frameProduct _ k
    rw [← ih]
    rfl

/-- `#{y : dist(y, i) + 1 ≤ c} ≤ 2c`. -/
theorem connSitesN_card_le (c q : ℕ) (i : Fin L) : (connSitesN c i q).card ≤ 2 * c * q := by
  by_cases h : c * q = 0
  · have : connSitesN c i q = ∅ := by
      ext z; simp only [connSitesN, mem_filter, mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    rw [this]; simp
  · have := card_le_of_bounds (connSitesN c i q) (i.val - (c * q - 1)) (i.val + (c * q - 1))
      (fun z hz => by
        have h := (mem_filter.1 hz).2
        unfold Nat.dist at h
        constructor <;> omega)
    have e : 2 * c * q = 2 * (c * q) := by ring
    rw [e]; omega

/-- The series term of `T5` (amendment 3.3, 3.4): `[a'_k ≤ p] 2 C_ph p e^{λ C_ph p} P_shᶜ(p) q_*^p`,
`P_shᶜ = P_sh (K.crowd cfac)`; at `k_c = ⊤` the spec's term (`ashell = a`, `cfac = 1`). -/
def weakTerm (P : Params) (K : Count.Consts) (lam : ℝ) (k p : ℕ) : ℝ :=
  if P.ashell k ≤ p then
    2 * P.Cph * p * Real.exp (lam * P.Cph * p) * Count.Psh (K.crowd P.cfac) p * P.qstar ^ p
  else 0

theorem Psh_cfac_nonneg (hP : P.Valid) (K : Count.Consts) (hK : P.Compat K) (p : ℕ) :
    0 ≤ Count.Psh (K.crowd P.cfac) p := by
  rw [Count.Psh_crowd]
  exact mul_nonneg (by linarith [Params.one_le_cfac P])
    (Count.Psh_nonneg K (Params.Compat.ok hP hK) p)

theorem weakTerm_nonneg (hP : P.Valid) (K : Count.Consts) (hK : P.Compat K) (lam : ℝ) (k p : ℕ) :
    0 ≤ weakTerm P K lam k p := by
  unfold weakTerm
  split_ifs
  · have := hP.Cph
    have hq : 0 ≤ P.qstar := mul_nonneg (Real.exp_pos _).le (Params.Γ_nonneg hP)
    have := Psh_cfac_nonneg hP K hK p
    positivity
  · exact le_rfl

section RunLevel
variable (R : Run P ω o L) (θ0 : ℝ) (K : Count.Consts) (hP : P.Valid) (ha0 : P.a 0 = 1)
  (hS : P.Small θ0) (hK : P.Compat K) (hω : AJGood.UnitBox ω) (hflag : ∀ k, FlagOk (R.step k))
include hP ha0 hS hK hω hflag

/-- **`Bounded λ ℓ_k`** for the interaction of clock `k`, `ℓ_k = Σ'_p weakTerm k p`. -/
theorem Run.bounded {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ)
    (hs1 : Summable fun p => weakTerm P K lam k p) :
    (clockInter (R.st k) hP (R.wf θ0 K hP ha0 hS hK hω hflag k)).Bounded lam
      (∑' p, weakTerm P K lam k p) := by
  intro i
  have hX := R.wf θ0 K hP ha0 hS hK hω hflag k
  have hclk : (R.st k).k = k := R.clock k
  have hΓ := Params.Γ_nonneg hP
  have hCph : (K.Cph : ℝ) = P.Cph := hK.2.1
  -- one term
  set h : (R.st k).ord.idx × ShellIx (R.st k).aIdx → ℝ := fun x =>
    Real.exp (lam * P.Cph * Weak.tGrade P (R.st k) x.1 x.2) * P.Γ ^ Weak.tGrade P (R.st k) x.1 x.2 *
      Weak.tWeight P (R.st k) x.1 x.2 with hh
  have hh0 : ∀ x, 0 ≤ h x := fun x => by
    have := (WeakA.tWeight_pos P ω o hP hX.j0 x.1 x.2).le
    simp only [hh]; positivity
  set F := (Weak.accSet P (R.st k)).filter
    (fun x => i ∈ (R.st k).part.phys (Weak.tBook (R.st k) x.1 x.2)) with hF
  -- facts about an accepted shell
  have hfacts : ∀ x ∈ Weak.accSet P (R.st k),
      PKOutputs.IsInterval ((R.st k).part.phys (Weak.tBook (R.st k) x.1 x.2)) ∧
      (((R.st k).part.phys (Weak.tBook (R.st k) x.1 x.2)).card : ℝ) ≤
        P.Cph * Weak.tGrade P (R.st k) x.1 x.2 ∧
      ((R.st k).ord.entry x.1).anchor ∈ (R.st k).part.phys (Weak.tBook (R.st k) x.1 x.2) ∧
      P.ashell k ≤ Weak.tGrade P (R.st k) x.1 x.2 := by
    intro x hx
    obtain ⟨hsh, hacc⟩ := accIx_mem P (⟨x, hx⟩ : Weak.AccIx P (R.st k))
    obtain ⟨hshells, hA⟩ := mem_filter.1 hacc
    refine ⟨(R.st k).part.phys_interval (T2c' P hX.j2 hX.j3 hshells).1, hA,
      (R.st k).part.phys_mono subset_union_left (hX.j2.ord x.1).2.1, ?_⟩
    have hsel : P.a (R.st k).k ≤ ((R.st k).ord.entry x.1).grade :=
      (WeakA.mem_selSet_of_mem_sel P (WeakA.mem_short_sel P hsh)).1
    have := (Weak.ashell_le_reset' P (R.st k) hP hsel).trans (Weak.reset_le_tGrade P _ x.1 x.2)
    rwa [hclk] at this
  -- step 1: the weighted sum is at most `Σ_{x ∈ F} h x`
  have step1 : (∑ x, if i ∈ (clockInter (R.st k) hP hX).region x then
      (clockInter (R.st k) hP hX).weight lam x else 0) ≤ ∑ x ∈ F, h x := by
    rw [hF, sum_filter, ← sum_coe_sort (Weak.accSet P (R.st k))]
    refine sum_le_sum fun x _ => ?_
    show (if i ∈ (R.st k).part.phys (Weak.tBook (R.st k) x.1.1 x.1.2) then _ else 0) ≤
      (if i ∈ (R.st k).part.phys (Weak.tBook (R.st k) x.1.1 x.1.2) then h x.1 else 0)
    split_ifs
    · obtain ⟨-, hcard, -, -⟩ := hfacts x.1 x.2
      unfold BoundedMBL.Interaction.weight clockInter
      simp only [hh]
      have hn : ‖star ((R.st k).S : Op L) * Weak.Ahat P (R.st k) x.1.1 x.1.2 * ((R.st k).S : Op L)‖
          ≤ ‖Weak.Ahat P (R.st k) x.1.1 x.1.2‖ := by
        have := norm_unitary_conj (star (R.st k).S) (Weak.Ahat P (R.st k) x.1.1 x.1.2)
        simpa only [Unitary.coe_star, star_star] using this
      have hA := Weak.norm_Ahat_le P (R.st k) hP (WeakB.acc_facts P x).1 (WeakB.acc_facts P x).2
        (NormR.tM_nonneg P ω o hP hX.j0 x.1.1 x.1.2)
      unfold Weak.tM Params.M at hA
      have he : Real.exp (lam * ((R.st k).part.phys (Weak.tBook (R.st k) x.1.1 x.1.2)).card) ≤
          Real.exp (lam * P.Cph * Weak.tGrade P (R.st k) x.1.1 x.1.2) := by
        rw [Real.exp_le_exp, mul_assoc]
        exact mul_le_mul_of_nonneg_left hcard hlam
      calc Real.exp (lam * ((R.st k).part.phys (Weak.tBook (R.st k) x.1.1 x.1.2)).card) *
            ‖star ((R.st k).S : Op L) * Weak.Ahat P (R.st k) x.1.1 x.1.2 * ((R.st k).S : Op L)‖
          ≤ Real.exp (lam * P.Cph * Weak.tGrade P (R.st k) x.1.1 x.1.2) *
            (Weak.tWeight P (R.st k) x.1.1 x.1.2 * P.Γ ^ Weak.tGrade P (R.st k) x.1.1 x.1.2) :=
            mul_le_mul he (hn.trans hA) (norm_nonneg _) (Real.exp_pos _).le
        _ = _ := by ring
    · exact le_rfl
  refine step1.trans ?_
  -- step 2: by grade, then by anchor
  set g : (R.st k).ord.idx × ShellIx (R.st k).aIdx → ℕ :=
    fun x => Weak.tGrade P (R.st k) x.1 x.2 with hg
  set G := F.image g with hG
  have hfib : ∑ y ∈ G, ∑ x ∈ F with g x = y, h x = ∑ x ∈ F, h x :=
    sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem g hx) h
  rw [← hfib]
  have hper : ∀ p ∈ G, (∑ x ∈ F with Weak.tGrade P (R.st k) x.1 x.2 = p, h x) ≤
      weakTerm P K lam k p := by
    intro p hp
    obtain ⟨x0, hx0, hx0p⟩ := mem_image.1 hp
    have hap : P.ashell k ≤ p := hx0p ▸ (hfacts x0 (mem_filter.1 hx0).1).2.2.2
    set Fp := F.filter fun x => Weak.tGrade P (R.st k) x.1 x.2 = p with hFp
    set W := connSitesN K.Cph i p with hW
    have hmaps : ∀ x ∈ Fp, ((R.st k).ord.entry x.1).anchor ∈ W := by
      intro x hx
      rw [hFp, hF, mem_filter, mem_filter] at hx
      obtain ⟨⟨hxa, hi⟩, hxp⟩ := hx
      obtain ⟨hI, hcard, hy, -⟩ := hfacts x hxa
      have hd := interval_dist_nat hI hi hy
      have hc : ((R.st k).part.phys (Weak.tBook (R.st k) x.1 x.2)).card ≤ K.Cph * p := by
        rw [← hxp]
        have : (((R.st k).part.phys (Weak.tBook (R.st k) x.1 x.2)).card : ℝ) ≤
            ((K.Cph * Weak.tGrade P (R.st k) x.1 x.2 : ℕ) : ℝ) := by
          push_cast; rw [hCph]; exact hcard
        exact_mod_cast this
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [Nat.dist_comm]
      exact hd.trans hc
    have e1 : ∑ x ∈ Fp, h x = Real.exp (lam * P.Cph * p) * P.Γ ^ p *
        ∑ x ∈ Fp, Weak.tWeight P (R.st k) x.1 x.2 := by
      rw [mul_sum]
      refine sum_congr rfl fun x hx => ?_
      simp only [hh]
      rw [(mem_filter.1 hx).2]
    have e2 : ∑ x ∈ Fp, Weak.tWeight P (R.st k) x.1 x.2 ≤ (W.card : ℝ) * (Count.Psh (K.crowd P.cfac) p *
        P.Dprev k ^ p) := by
      rw [← sum_fiberwise_of_maps_to hmaps]
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun y _ => ?_
      refine le_trans ?_ (R.shellInv θ0 K hP ha0 hS hK hω hflag k y p)
      refine sum_le_sum_of_subset_of_nonneg ?_
        (fun x _ _ => (WeakA.tWeight_pos P ω o hP hX.j0 x.1 x.2).le)
      intro x hx
      rw [mem_filter] at hx ⊢
      rw [hFp, hF, mem_filter, mem_filter] at hx
      exact ⟨hx.1.1.1, hx.2, hx.1.2⟩
    have hW2 : (W.card : ℝ) ≤ 2 * P.Cph * p := by
      have := connSitesN_card_le K.Cph p i
      rw [← hCph]
      exact_mod_cast this
    have hPsh := Psh_cfac_nonneg hP K hK p
    have hDq := Params.Γ_Dprev_le θ0 K hP hS hK k p
    have hD0 : 0 ≤ P.Dprev k ^ p := pow_nonneg (Dprev_nonneg P k) p
    rw [e1]
    unfold weakTerm
    simp only [hap, ↓reduceIte]
    have hE := (Real.exp_pos (lam * P.Cph * p)).le
    have hS0 : 0 ≤ ∑ x ∈ Fp, Weak.tWeight P (R.st k) x.1 x.2 :=
      sum_nonneg fun x _ => (WeakA.tWeight_pos P ω o hP hX.j0 x.1 x.2).le
    calc Real.exp (lam * P.Cph * p) * P.Γ ^ p * ∑ x ∈ Fp, Weak.tWeight P (R.st k) x.1 x.2
        ≤ Real.exp (lam * P.Cph * p) * P.Γ ^ p * ((2 * P.Cph * p) * (Count.Psh (K.crowd P.cfac) p *
            P.Dprev k ^ p)) := by
          refine mul_le_mul_of_nonneg_left (e2.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right hW2 (mul_nonneg hPsh hD0)
      _ = 2 * P.Cph * p * Real.exp (lam * P.Cph * p) * Count.Psh (K.crowd P.cfac) p *
            (P.Γ ^ p * P.Dprev k ^ p) := by ring
      _ ≤ 2 * P.Cph * p * Real.exp (lam * P.Cph * p) * Count.Psh (K.crowd P.cfac) p *
            P.qstar ^ p := by
          have := hP.Cph
          exact mul_le_mul_of_nonneg_left hDq (by positivity)
  refine (sum_le_sum hper).trans ?_
  exact hs1.sum_le_tsum G fun p _ => weakTerm_nonneg hP K hK lam k p

end RunLevel

end PX
