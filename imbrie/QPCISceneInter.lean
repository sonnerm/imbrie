import imbrie.FCGenLHyp
import imbrie.QPCITest
import imbrie.QPFacts

/-! # QPCISceneInter (package CI2a): CP2 (7), `QPCI.Inter`

Round QA (2026-12-07), package **CI2a** (follow-up of CI2). Log: `QP_CI2A_log.md`.

`Inter F γ c` asks, at every test, for the weak frame `U` of `passZ` as an ordered product
`∏_{i<m} e^{A_i}` of termwise skew interval interactions with `Bounded c.μ (a i)` and
`Σ a_i ≤ c.S` (repository weights `e^{μ|X|}‖A_X‖`). The run already is such a product:

* the start frame (the prefix of `startY`) is `frameProduct (RF.stageRot …) (SB.K P)` (`RF.run_U`),
  stage `k` bounded at every rate `lam ≥ 0` by `RF.ell C lam (|γ|/δ_*) k` (`RF.genInt_bounded` with
  `Prefix.Inventory.run_inputs`), termwise skew (`Prefix.generator_skew`);
* the regular clocks: `U(passZ j) = Weak.newU (runAt j) = ∏_{i ≤ j} clockU (runAt i) · U₀`
  (`RU.U_eq`), clock `i` is `exp (clockInter (runAt i))` bounded at rate `lam` by
  `Σ'_p weakTerm P K lam (1+i) p` (`PW.RunAux.bounded_state`, shell inventory `RU.shellInv_state`),
  termwise skew (`S* Â S`, `Weak.Ahat_skew`).

`catA` / `catU` / `cata` concatenate two such families (`gens_cat`, `frameProduct_cat`,
`sum_cata`). The rate hypothesis `RateHyp` is the T5′ budget of `FC.LegalRunHypL` at
`lam = c.μ`, `βb = c.S` (`RateHyp.ofL`); it is a condition on the constants only. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Matrix MBL Finset
open scoped Matrix.Norms.L2Operator
open ImbrieModel PX PX.PW PX.RP
open BoundedMBL (Interaction frameProduct)

namespace QPCI

/-! ## Concatenation of two generator families -/

section Cat
variable {L : ℕ} {κ₁ κ₂ : ℕ → Type} [∀ j, Fintype (κ₁ j)] [∀ j, Fintype (κ₂ j)]

theorem supp_zero (S : Finset (Fin L)) : MFI.SupportedOn S (0 : Op L) :=
  fun _ _ _ => Commute.zero_right _

/-- The concatenated family: stage `j < m₁` is `A₁ j`, stage `m₁ ≤ j < m₁ + m₂` is `A₂ (j − m₁)`,
later stages are zero. -/
def catA (A₁ : (j : ℕ) → Interaction L (κ₁ j)) (A₂ : (j : ℕ) → Interaction L (κ₂ j)) (m₁ m₂ : ℕ)
    (j : ℕ) : Interaction L (κ₁ j ⊕ κ₂ (j - m₁)) where
  region := Sum.elim (A₁ j).region (A₂ (j - m₁)).region
  term := Sum.elim (fun x => if j < m₁ then (A₁ j).term x else 0)
    (fun y => if m₁ ≤ j ∧ j < m₁ + m₂ then (A₂ (j - m₁)).term y else 0)
  supported := by
    rintro (x | y)
    · show MFI.SupportedOn ((A₁ j).region x) (if j < m₁ then (A₁ j).term x else 0)
      split_ifs
      · exact (A₁ j).supported x
      · exact supp_zero _
    · show MFI.SupportedOn ((A₂ (j - m₁)).region y)
        (if m₁ ≤ j ∧ j < m₁ + m₂ then (A₂ (j - m₁)).term y else 0)
      split_ifs
      · exact (A₂ (j - m₁)).supported y
      · exact supp_zero _

/-- The concatenated unitaries. -/
def catU (U₁ U₂ : ℕ → unitaryGroup (Config L) ℂ) (m₁ : ℕ) (j : ℕ) : unitaryGroup (Config L) ℂ :=
  if j < m₁ then U₁ j else U₂ (j - m₁)

/-- The concatenated strengths. -/
def cata (a₁ a₂ : ℕ → ℝ) (m₁ m₂ : ℕ) (j : ℕ) : ℝ :=
  if j < m₁ then a₁ j else if j < m₁ + m₂ then a₂ (j - m₁) else 0

variable (A₁ : (j : ℕ) → Interaction L (κ₁ j)) (A₂ : (j : ℕ) → Interaction L (κ₂ j)) (m₁ m₂ : ℕ)

theorem catA_total_left {j : ℕ} (h : j < m₁) : (catA A₁ A₂ m₁ m₂ j).total = (A₁ j).total := by
  unfold Interaction.total
  rw [Fintype.sum_sum_type]
  have h' : ¬ (m₁ ≤ j ∧ j < m₁ + m₂) := by omega
  simp only [catA, Sum.elim_inl, Sum.elim_inr, h, h', ↓reduceIte, Finset.sum_const_zero, add_zero]

theorem catA_total_right {j : ℕ} (h1 : m₁ ≤ j) (h2 : j < m₁ + m₂) :
    (catA A₁ A₂ m₁ m₂ j).total = (A₂ (j - m₁)).total := by
  unfold Interaction.total
  rw [Fintype.sum_sum_type]
  have h' : ¬ j < m₁ := by omega
  have h'' : m₁ ≤ j ∧ j < m₁ + m₂ := ⟨h1, h2⟩
  simp only [catA, Sum.elim_inl, Sum.elim_inr, h', h'', ↓reduceIte, Finset.sum_const_zero,
    zero_add, and_self]

theorem frameProduct_left (U₁ U₂ : ℕ → unitaryGroup (Config L) ℂ) {k : ℕ} (hk : k ≤ m₁) :
    frameProduct (catU U₁ U₂ m₁) k = frameProduct U₁ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show catU U₁ U₂ m₁ k * frameProduct (catU U₁ U₂ m₁) k = U₁ k * frameProduct U₁ k
    rw [ih (by omega)]
    have h : k < m₁ := by omega
    simp only [catU, h, ↓reduceIte]

/-- **The product of the concatenation** (later stages on the left). -/
theorem frameProduct_cat (U₁ U₂ : ℕ → unitaryGroup (Config L) ℂ) (n : ℕ) :
    frameProduct (catU U₁ U₂ m₁) (m₁ + n) = frameProduct U₂ n * frameProduct U₁ m₁ := by
  induction n with
  | zero => rw [Nat.add_zero, frameProduct_left m₁ U₁ U₂ le_rfl]; show _ = 1 * _; rw [one_mul]
  | succ n ih =>
    show catU U₁ U₂ m₁ (m₁ + n) * frameProduct (catU U₁ U₂ m₁) (m₁ + n) =
      U₂ n * frameProduct U₂ n * frameProduct U₁ m₁
    rw [ih, mul_assoc]
    have h : ¬ m₁ + n < m₁ := by omega
    simp only [catU, h, ↓reduceIte, Nat.add_sub_cancel_left]

theorem sum_cata (a₁ a₂ : ℕ → ℝ) :
    ∑ j ∈ range (m₁ + m₂), cata a₁ a₂ m₁ m₂ j = ∑ j ∈ range m₁, a₁ j + ∑ j ∈ range m₂, a₂ j := by
  rw [Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have h : j < m₁ := Finset.mem_range.mp hj
    simp only [cata, h, ↓reduceIte]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < m₂ := Finset.mem_range.mp hj
    have h : ¬ m₁ + j < m₁ := by omega
    have h' : m₁ + j < m₁ + m₂ := by omega
    simp only [cata, h, h', ↓reduceIte, Nat.add_sub_cancel_left]

variable {A₁ A₂ m₁ m₂}

/-- **`Gens` of the concatenation**, with termwise skewness at every stage. -/
theorem gens_cat {a₁ a₂ : ℕ → ℝ} {μ : ℝ} (h₁ : QPRestrict.Gens A₁ a₁ m₁ μ)
    (h₂ : QPRestrict.Gens A₂ a₂ m₂ μ) :
    QPRestrict.Gens (catA A₁ A₂ m₁ m₂) (cata a₁ a₂ m₁ m₂) (m₁ + m₂) μ ∧
      ∀ j x, star ((catA A₁ A₂ m₁ m₂ j).term x) = -(catA A₁ A₂ m₁ m₂ j).term x := by
  have skew : ∀ j x, star ((catA A₁ A₂ m₁ m₂ j).term x) = -(catA A₁ A₂ m₁ m₂ j).term x := by
    rintro j (x | y)
    · show star (if j < m₁ then (A₁ j).term x else 0) = -(if j < m₁ then (A₁ j).term x else 0)
      split_ifs with h
      · exact h₁.skew j h x
      · rw [star_zero, neg_zero]
    · show star (if m₁ ≤ j ∧ j < m₁ + m₂ then (A₂ (j - m₁)).term y else 0) =
        -(if m₁ ≤ j ∧ j < m₁ + m₂ then (A₂ (j - m₁)).term y else 0)
      split_ifs with h
      · exact h₂.skew (j - m₁) (by omega) y
      · rw [star_zero, neg_zero]
  refine ⟨⟨?_, ?_, ?_, fun j _ => skew j⟩, skew⟩
  · intro j _
    rintro (x | y) hx
    · change (if j < m₁ then (A₁ j).term x else 0) ≠ 0 at hx
      split_ifs at hx with h
      · exact h₁.intervals j h x hx
      · exact absurd rfl hx
    · change (if m₁ ≤ j ∧ j < m₁ + m₂ then (A₂ (j - m₁)).term y else 0) ≠ 0 at hx
      split_ifs at hx with h
      · exact h₂.intervals (j - m₁) (by omega) y hx
      · exact absurd rfl hx
  · intro j hj
    unfold cata
    split_ifs with h
    · exact h₁.nonneg j h
    · exact h₂.nonneg (j - m₁) (by omega)
  · intro j hj i
    rw [Fintype.sum_sum_type]
    by_cases h : j < m₁
    · have h' : ¬ (m₁ ≤ j ∧ j < m₁ + m₂) := by omega
      have e1 : ∀ x, (if i ∈ (catA A₁ A₂ m₁ m₂ j).region (Sum.inl x) then
          (catA A₁ A₂ m₁ m₂ j).weight μ (Sum.inl x) else 0) =
          if i ∈ (A₁ j).region x then (A₁ j).weight μ x else 0 := by
        intro x
        simp only [catA, Interaction.weight, Sum.elim_inl, h, ↓reduceIte]
      have e2 : ∀ y, (if i ∈ (catA A₁ A₂ m₁ m₂ j).region (Sum.inr y) then
          (catA A₁ A₂ m₁ m₂ j).weight μ (Sum.inr y) else 0) = 0 := by
        intro y
        simp only [catA, Interaction.weight, Sum.elim_inr, h', ↓reduceIte, norm_zero, mul_zero,
          ite_self]
      simp only [e1, e2, Finset.sum_const_zero, add_zero]
      have hb := h₁.bounded j h i
      simpa only [cata, h, ↓reduceIte] using hb
    · have h' : m₁ ≤ j ∧ j < m₁ + m₂ := ⟨by omega, hj⟩
      have e1 : ∀ x, (if i ∈ (catA A₁ A₂ m₁ m₂ j).region (Sum.inl x) then
          (catA A₁ A₂ m₁ m₂ j).weight μ (Sum.inl x) else 0) = 0 := by
        intro x
        simp only [catA, Interaction.weight, Sum.elim_inl, h, ↓reduceIte, norm_zero, mul_zero,
          ite_self]
      have e2 : ∀ y, (if i ∈ (catA A₁ A₂ m₁ m₂ j).region (Sum.inr y) then
          (catA A₁ A₂ m₁ m₂ j).weight μ (Sum.inr y) else 0) =
          if i ∈ (A₂ (j - m₁)).region y then (A₂ (j - m₁)).weight μ y else 0 := by
        intro y
        simp only [catA, Interaction.weight, Sum.elim_inr, h', ↓reduceIte, and_self]
      simp only [e1, e2, Finset.sum_const_zero, zero_add]
      have hb := h₂.bounded (j - m₁) (by omega) i
      simpa only [cata, h, hj, ↓reduceIte] using hb

/-- The frame clause of the concatenation. -/
theorem frame_cat {U₁ U₂ : ℕ → unitaryGroup (Config L) ℂ}
    (f₁ : ∀ j < m₁, (U₁ j : Op L) = NormedSpace.exp (A₁ j).total)
    (f₂ : ∀ j < m₂, (U₂ j : Op L) = NormedSpace.exp (A₂ j).total) :
    ∀ j < m₁ + m₂, (catU U₁ U₂ m₁ j : Op L) = NormedSpace.exp (catA A₁ A₂ m₁ m₂ j).total := by
  intro j hj
  by_cases h : j < m₁
  · rw [catA_total_left A₁ A₂ m₁ m₂ h]
    simp only [catU, h, ↓reduceIte]
    exact f₁ j h
  · rw [catA_total_right A₁ A₂ m₁ m₂ (by omega) hj]
    simp only [catU, h, ↓reduceIte]
    exact f₂ (j - m₁) (by omega)

end Cat

/-! ## The two families of the run -/

/-- **The rate hypothesis of CP2 (7)** in the repository convention: the T5′ series of the
regular clocks and the start frame's cost at the comparison rate `μ`, with total `≤ S`. These are
the fields `series`, `series_sum`, `budget` of `FC.LegalRunHypL (F.P γ) … K μ S` (`RateHyp.ofL`),
conditions on the constants only (CP2-I §§1–2: `S_μ ≤ S`). -/
structure RateHyp (F : QPRun.RuleFam) (γ C : ℝ) (K : Count.Consts) (μ S : ℝ) : Prop where
  mu_nonneg : 0 ≤ μ
  series : ∀ j, Summable fun p => weakTerm (F.P γ) K μ (1 + j) p
  series_sum : Summable fun j => ∑' p, weakTerm (F.P γ) K μ (1 + j) p
  budget : FC.ℓpreL (F.P γ) (F.n γ) C μ + ∑' j, ∑' p, weakTerm (F.P γ) K μ (1 + j) p ≤ S

/-- `RateHyp` from the bundle `FC.LegalRunHypL` at `lam = μ`, `βb = S`. -/
theorem RateHyp.ofL {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts} {μ S : ℝ}
    (h : FC.LegalRunHypL (F.P γ) F.par (F.n γ) C θ0 β' K μ S) : RateHyp F γ C K μ S :=
  ⟨h.lam_nonneg, h.series, h.series_sum, h.budget⟩

variable {F : QPRun.RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {K : Count.Consts}

/-- Non-vacuity: `LegalRunHyp` itself gives the rate hypothesis at `μ = 1`, `S = 1/4`. -/
theorem RateHyp.ofLegal (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) :
    RateHyp F γ C K 1 (1 / 4) :=
  RateHyp.ofL h.toL

/-- `star (S* A S) = −S* A S` for a skew `A`. -/
theorem conj_skew_term {L : ℕ} (S : unitaryGroup (Config L) ℂ) {A : Op L} (h : star A = -A) :
    star (star (S : Op L) * A * (S : Op L)) = -(star (S : Op L) * A * (S : Op L)) := by
  rw [star_mul, star_mul, star_star, h, mul_assoc]
  simp only [mul_neg, neg_mul]

/-- **The prefix family** (start frame): `Gens` at every rate `lam ≥ 0`, the frame clause, the
start frame as its product. -/
theorem prefix_family (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    let A := RF.stageInt (F.P γ).χ (F.n γ) (SB.K (F.P γ)) (SB.mask (F.n γ) ω) (F.P γ).γ ω 0 L
    let U := RF.stageRot (F.P γ).χ (F.n γ) (SB.K (F.P γ)) (SB.mask (F.n γ) ω) (F.P γ).γ ω 0 L
    let a := RF.ell C lam (|(F.P γ).γ| / Prefix.Inventory.δstar (F.n γ))
    QPRestrict.Gens A a (SB.K (F.P γ)) lam ∧
      (∀ k < SB.K (F.P γ), (U k : Op L) = NormedSpace.exp (A k).total) ∧
      (F.runAt γ ω L 0).1.st.U = frameProduct U (SB.K (F.P γ)) ∧
      ∑ k ∈ range (SB.K (F.P γ)), a k = FC.ℓpreL (F.P γ) (F.n γ) C lam := by
  intro A U a
  have hy := (h.hypY hω).hyp
  have hc := FC.conditions_of_hyp hy
  have hB : 0 ≤ |(F.P γ).γ| / Prefix.Inventory.δstar (F.n γ) :=
    div_nonneg (abs_nonneg _) hc.positive.le
  refine ⟨⟨fun k _ => RF.genInt_intervals _, fun k _ => RF.ell_nonneg hy.C_nonneg hB k,
    fun k _ => ?_, fun k _ x => Prefix.generator_skew _⟩, fun k _ => ?_, ?_, rfl⟩
  · have hI := Prefix.Inventory.run_inputs hc (SB.K (F.P γ)) (F.P γ).γ 0 L k
    have hb := RF.genInt_bounded _ (k + 1) hlam hI.grade hI.genShort hI.genInv
    have e : 3 * Real.exp (lam * (((k + 1 : ℕ) : ℝ) + 2)) *
        (C * Prefix.Inventory.base C k (F.P γ).γ (Prefix.Inventory.δstar (F.n γ)) ^ (k + 1)) =
        a k := by
      show _ = RF.ell C lam (|(F.P γ).γ| / Prefix.Inventory.δstar (F.n γ)) k
      unfold RF.ell Prefix.Inventory.base
      push_cast
      ring_nf
    rw [← e]
    exact hb
  · show (Prefix.rotation (RF.stageGens (F.P γ).χ (F.n γ) (SB.K (F.P γ)) (SB.mask (F.n γ) ω)
        (F.P γ).γ ω 0 L k) : Op L) =
      NormedSpace.exp (RF.genInt (RF.stageGens (F.P γ).χ (F.n γ) (SB.K (F.P γ))
        (SB.mask (F.n γ) ω) (F.P γ).γ ω 0 L k)).total
    rw [RF.genInt_total]
    rfl
  · exact RF.run_U _ _ _ _ _ _ _ _ _

/-- **The clock family** of the run (regular clocks `0, …, j`): `Gens` at rate `μ`, the frame
clause, and `U(passZ j) = ∏_{i ≤ j} clockU (runAt i) · U(runAt 0)`. -/
theorem clock_family (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {μ S : ℝ}
    (hr : RateHyp F γ C K μ S) {ω : Disorder} (hω : AJGood.UnitBox ω) (L j : ℕ) :
    let hV : (F.Pr γ ω).Valid := PX.SH.withRq_valid F.bp h.valid
    let A := fun i => clockInter (F.runAt γ ω L i).1.st hV (QPFacts.run_inv h hω L i).1.wf
    let U := fun i => clockU (F.Pr γ ω) (F.runAt γ ω L i).1.st
    let a := fun i => ∑' p, weakTerm (F.Pr γ ω) K μ (1 + i) p
    QPRestrict.Gens A a (j + 1) μ ∧
      (∀ i < j + 1, (U i : Op L) = NormedSpace.exp (A i).total) ∧
      (QPRaise.passZ F γ ω L j).st.U = frameProduct U (j + 1) * (F.runAt γ ω L 0).1.st.U := by
  intro hV A U a
  have hS' := PX.SJ.withRq_small F.bp (F.P γ) ω 0 h.small_θ
  have hK' := PX.SJ.withRq_compat F.bp (F.P γ) ω 0 h.compat
  have hG : ∀ i, GInv (F.Pr γ ω) ω 0 (F.runAt γ ω L i).1 := fun i => (QPFacts.run_inv h hω L i).1
  refine ⟨⟨fun i _ x _ a' ha b hb z hz =>
      accIx_interval (hG i).wf x a' b z ha hb (Finset.mem_Icc.1 hz).1 (Finset.mem_Icc.1 hz).2,
    fun i _ => tsum_nonneg fun p => weakTerm_nonneg hV K hK' μ (1 + i) p,
    fun i _ => ?_, fun i _ x => conj_skew_term _ (Weak.Ahat_skew _ _ _ _)⟩,
    fun i _ => by rw [clockInter_total]; rfl, ?_⟩
  · have hclk : (F.runAt γ ω L i).1.st.k = 1 + i := by rw [QPKeys.clock]; omega
    exact RunAux.bounded_state θ0 K hV hS' hK' _ (hG i).wf (1 + i) hclk
      (fun y p => by rw [← hclk]; exact RU.shellInv_state θ0 K hV hS' hK' (hG i) y p)
      hr.mu_nonneg (hr.series i)
  · have hlaws := gpassZ_laws (L := L) (F.Pr γ ω) ω 0 θ0 K hV hS' hK' hω
    let R := ruleRunW (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
      (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
      (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par) hV.a_mono
    have hU := RU.U_eq R hlaws j
    have e : (QPRaise.passZ F γ ω L j).st.U = clockU (F.Pr γ ω) (F.runAt γ ω L j).1.st *
        (F.runAt γ ω L j).1.st.U := by
      rw [gpassZ_U]; rfl
    rw [e]
    change (F.runAt γ ω L j).1.st.U = frameProduct U j * (F.runAt γ ω L 0).1.st.U at hU
    rw [hU, ← mul_assoc]
    rfl

/-- **CP2-Interaction (7)** (`QPCI.Inter`) for the actual run: the weak frame of every test state
is the start frame's stages followed by the regular clocks `0, …, j`, at rate `c.μ` with total
strength `≤ c.S`. Hypotheses: `LegalRunHyp` and the rate hypothesis at `(c.μ, c.S)`. -/
theorem inter (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {c : CIPar}
    (hr : RateHyp F γ C K c.μ c.S) : Inter F γ c := by
  refine ⟨fun L ω hω _ j => ?_⟩
  obtain ⟨g₁, f₁, e₁, s₁⟩ := prefix_family h hω L hr.mu_nonneg
  obtain ⟨g₂, f₂, e₂⟩ := clock_family h hr hω L j
  obtain ⟨g, sk⟩ := gens_cat g₁ g₂
  refine ⟨SB.K (F.P γ) + (j + 1), _, inferInstance, _, _, _, g, sk, frame_cat f₁ f₂, ?_, ?_⟩
  · rw [frameProduct_cat, e₂, e₁]
  · rw [sum_cata, s₁]
    have hn : ∀ i, 0 ≤ ∑' p, weakTerm (F.P γ) K c.μ (1 + i) p := fun i =>
      tsum_nonneg fun p => weakTerm_nonneg h.valid K h.compat c.μ (1 + i) p
    have hp := hr.series_sum.sum_le_tsum (range (j + 1)) fun i _ => hn i
    have hb := hr.budget
    change FC.ℓpreL (F.P γ) (F.n γ) C c.μ + ∑ i ∈ range (j + 1),
      ∑' p, weakTerm (F.P γ) K c.μ (1 + i) p ≤ c.S
    linarith

end QPCI
