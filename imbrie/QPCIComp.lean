import imbrie.LLAStepEmbed
import imbrie.ext.common.SiteOps
import imbrie.LLABridge
import imbrie.ext.heavy_tail.LLA
import imbrie.BHFibers

/-! # QPCIComp (package CI2, half CI2b): the comparison of CP2-I Theorem CP2-CI (§7)

Round QA (2026-12-07), package **CI2** of `QP_workorder.md` (row R9b of `QP_design.md`). Log:
`QP_CI2_log.md`. Paper: `CP2_Interaction_Comparison.md` §7 ("The corrected comparison proof"),
MR §4 (Lemma G).

Pure finite-dimensional analysis; nothing of the run is read here. The run supplies the inputs in
`QPCITest.lean` / `QPCI.lean`.

* `Lift K M` (CP2 (26)): an isometric linear map `ι` from the block of the failed context into the
  window with `M ι u = ι (K u) + c ι u` (on `V_η = H_B ⊗ |η⟩ ⊗ φ`, `M_0 = K_B^η ⊗ 1 + 1 ⊗ H_rest`,
  `φ` an eigenvector of `H_rest`: `c` its eigenvalue).
* `lift_pair`: two distinct eigenvalue labels of a Hermitian `K` and a lift give two orthogonal
  nonzero eigenvectors of `M` with eigenvalues `λ_x + c`, `λ_y + c`.
* `not_hasGap_core` (Lemma G: Weyl, `LLABridge.spacing_le_of_eigenpairs`, and the frame,
  `HeavyTail.HasGap.of_unitary_frame`): `‖V H V* − M_0‖ ≤ r`, two orthogonal eigenvectors of `M_0`
  with eigenvalues `a₁, a₂`, `|a₁ − a₂| + 2r < δ` ⇒ `¬ HasGap H δ`.
* `comparison` (CP2 §7 assembled): the boundary identity (16) of CI1 in the run's orientation, the
  window frame (`frame_fwd`), the scene decomposition `E_J[X] = M_1 ⊗ 1 + c' + R_loc` with the lift
  property of `M_1 − b_∂` for every Hermitian strip operator `b_∂`, and `|λ_x − λ_y| + 2(‖R_loc‖ +
  ‖E_∂‖) < δ` give `¬ HasGap H_J δ`.
* `slice_isHermitian`, `exists_bad_pair`: a failed gap test of a Hermitian birth matrix has a context
  and two labels with spacing `< thr`. -/

set_option autoImplicit false

noncomputable section
open Matrix MBL MFI
open scoped Matrix.Norms.L2Operator

namespace QPCI

open ImbrieModel ImbrieModel.LLAStep
open ImbrieModel.FrozenSector (Interval)

/-! ## The context lift (CP2 (26)) -/

section Lift
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ι' : Type*} [Fintype ι']

/-- **The context lift** (CP2-I (26)): an isometric linear map from the labels of the block into
the window, along which `M` acts as `K` plus a real shift. In CP2: `ι u = u ⊗ η ⊗ φ` on
`V_η = H_{B∩Λ} ⊗ |η⟩ ⊗ H_{J∖S}`, `φ` an eigenvector of `H_rest`, `shift` its eigenvalue. -/
structure Lift (K : Matrix κ κ ℂ) (M : Matrix ι' ι' ℂ) where
  map : (κ → ℂ) →ₗ[ℂ] (ι' → ℂ)
  iso : ∀ u v, star (map u) ⬝ᵥ map v = star u ⬝ᵥ v
  shift : ℝ
  block : ∀ u, M *ᵥ map u = map (K *ᵥ u) + (shift : ℂ) • map u

/-- The eigenvector basis of a Hermitian matrix is orthonormal for `star u ⬝ᵥ v`. -/
theorem eig_dot {K : Matrix κ κ ℂ} (hK : K.IsHermitian) (x y : κ) :
    star (⇑(hK.eigenvectorBasis x)) ⬝ᵥ ⇑(hK.eigenvectorBasis y) = if x = y then 1 else 0 := by
  have h := (hK.eigenvectorBasis).orthonormal
  rw [orthonormal_iff_ite] at h
  have e := h x y
  rw [EuclideanSpace.inner_eq_star_dotProduct] at e
  rw [dotProduct_comm]
  exact e

/-- **Two eigenpairs from a lift** (CP2-I §7, after (26)). -/
theorem lift_pair {K : Matrix κ κ ℂ} {M : Matrix ι' ι' ℂ} (hK : K.IsHermitian) (l : Lift K M)
    {x y : κ} (hxy : x ≠ y) :
    ∃ u₁ u₂ : ι' → ℂ, M *ᵥ u₁ = ((hK.eigenvalues x + l.shift : ℝ) : ℂ) • u₁ ∧
      M *ᵥ u₂ = ((hK.eigenvalues y + l.shift : ℝ) : ℂ) • u₂ ∧ u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
      star u₁ ⬝ᵥ u₂ = 0 := by
  set v : κ → (κ → ℂ) := fun z => ⇑(hK.eigenvectorBasis z) with hv
  have eig : ∀ z, M *ᵥ l.map (v z) = ((hK.eigenvalues z + l.shift : ℝ) : ℂ) • l.map (v z) := by
    intro z
    rw [l.block, hv]
    simp only
    rw [hK.mulVec_eigenvectorBasis z, LinearMap.map_smul_of_tower, ← Complex.coe_smul,
      Complex.ofReal_add, add_smul]
  have nz : ∀ z, l.map (v z) ≠ 0 := by
    intro z h0
    have := l.iso (v z) (v z)
    rw [h0, hv] at this
    simp only [star_zero, zero_dotProduct] at this
    rw [eig_dot hK z z] at this
    simp at this
  refine ⟨l.map (v x), l.map (v y), eig x, eig y, nz x, nz y, ?_⟩
  rw [l.iso, hv]
  simp only
  rw [eig_dot hK x y]
  simp [hxy]

end Lift

/-! ## Lemma G: Weyl and the frame -/

/-- **Lemma G** (MR §4; CP2-I §7 last paragraph): if `V H V*` is within `r` of a Hermitian `M₀`
with two orthogonal nonzero eigenvectors of eigenvalues `a₁, a₂` and `|a₁ − a₂| + 2r < δ`, then `H`
has no gap `δ`. -/
theorem not_hasGap_core {n : ℕ} {H M₀ : Op n} (V : unitaryGroup (Config n) ℂ)
    (hM : M₀.IsHermitian) {r : ℝ} (close : ‖(V : Op n) * H * star (V : Op n) - M₀‖ ≤ r)
    {u₁ u₂ : Config n → ℂ} {a₁ a₂ : ℝ} (h₁ : M₀ *ᵥ u₁ = (a₁ : ℂ) • u₁)
    (h₂ : M₀ *ᵥ u₂ = (a₂ : ℂ) • u₂) (n₁ : u₁ ≠ 0) (n₂ : u₂ ≠ 0) (orth : star u₁ ⬝ᵥ u₂ = 0)
    {δ : ℝ} (hδ : 0 < δ) (small : |a₁ - a₂| + 2 * r < δ) :
    ¬ HeavyTail.HasGap H δ := by
  intro hg
  obtain ⟨hH, sep⟩ := HeavyTail.HasGap.of_unitary_frame hδ hg V rfl
  have := LLABridge.spacing_le_of_eigenpairs hM hH close h₁ h₂ n₁ n₂ orth sep
  linarith

/-! ## The comparison (CP2-I §7) -/

section Comparison
variable {L n : ℕ}

/-- An operator supported on the window is the embedding of a Hermitian window operator when it
is Hermitian. -/
theorem embed_preimage_herm (I : Interval L n) {B : Op L} (hs : SupportedOn (sites I) B)
    (hB : B.IsHermitian) : ∃ b : Op n, embed I b = B ∧ b.IsHermitian := by
  obtain ⟨b, hb⟩ := embedSurjective_statement L n I B hs
  refine ⟨b, hb, ?_⟩
  apply embed_injective I
  change embed I (star b) = embed I b
  rw [embed_star, hb]
  exact hB

theorem strip_sub (I : Interval L n) (b : ℕ) : strip I b ⊆ sites I := by
  intro j hj
  unfold strip at hj
  exact (Finset.mem_filter.mp hj).1

/-- **The comparison of CP2-I Theorem CP2-CI** (§7, abstract form). Data: the window `I` (`J`),
the conjugated full Hamiltonian `X = F H_Λ F*`, the window Hamiltonian `H_J`, the restricted frame
`F_J` with its window form `V` (`frame_fwd`), the boundary identity (16)
`E_J[X] − F_J H_J F_J* = c + B_∂ + E_∂` with `B_∂` Hermitian on the strips (CI1), the scene
`E_J[X] = M₁ ⊗ 1 + c' + R_loc` (CP2 (10), the classification of §7, §6.3) such that `M₁ − b_∂` has
a lift of the failed block `K` for every Hermitian strip operator `b_∂` (CP2 (26)). Then two labels
`x ≠ y` of `K` with `|λ_x − λ_y| + 2(‖R_loc‖ + ‖E_∂‖) < δ` give `¬ HasGap H_J δ`. -/
theorem comparison (I : Interval L n) {X FJ : Op L} {HJ : Op n} (V : unitaryGroup (Config n) ℂ)
    (hframe : FJ * embed I HJ * star FJ = embed I ((V : Op n) * HJ * star (V : Op n)))
    {β : ℕ} {c : ℝ} {Bd Ed : Op L} (hBs : SupportedOn (strip I β) Bd) (hBh : Bd.IsHermitian)
    (hbd : localize (sites I) X - FJ * embed I HJ * star FJ = (c : ℂ) • (1 : Op L) + Bd + Ed)
    {M₁ : Op n} {c' : ℝ} {Rl : Op L} (hM₁ : M₁.IsHermitian)
    (hscene : localize (sites I) X = embed I M₁ + (c' : ℂ) • (1 : Op L) + Rl)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {K : Matrix κ κ ℂ} (hK : K.IsHermitian)
    (hlift : ∀ b : Op n, b.IsHermitian → SupportedOn (strip I β) (embed I b) →
      Nonempty (Lift K (M₁ - b)))
    {x y : κ} (hxy : x ≠ y) {δ : ℝ} (hδ : 0 < δ)
    (small : |hK.eigenvalues x - hK.eigenvalues y| + 2 * (‖Rl‖ + ‖Ed‖) < δ) :
    ¬ HeavyTail.HasGap HJ δ := by
  obtain ⟨b, hb, hbH⟩ := embed_preimage_herm I (SupportedOn.mono hBs (strip_sub I β)) hBh
  obtain ⟨l⟩ := hlift b hbH (hb ▸ hBs)
  set M₀ : Op n := M₁ - b + ((c' - c : ℝ) : ℂ) • (1 : Op n) with hM₀
  have hM₀H : M₀.IsHermitian := by
    refine (hM₁.sub hbH).add ?_
    exact BoundedMBL.isHermitian_real_smul _ isHermitian_one
  -- the lift of `M₁ − b` shifted by the scalar is a lift of `M₀`
  let l' : Lift K M₀ :=
    { map := l.map
      iso := l.iso
      shift := l.shift + (c' - c)
      block := fun u => by
        rw [hM₀, add_mulVec, l.block, smul_mulVec, one_mulVec, Complex.ofReal_add, add_smul,
          add_assoc] }
  obtain ⟨u₁, u₂, h₁, h₂, n₁, n₂, orth⟩ := lift_pair hK l' hxy
  -- the perturbation
  have key : embed I ((V : Op n) * HJ * star (V : Op n) - M₀) = Rl - Ed := by
    have e1 : embed I ((V : Op n) * HJ * star (V : Op n) - M₀) =
        embed I ((V : Op n) * HJ * star (V : Op n)) - embed I M₁ + embed I b -
          ((c' - c : ℝ) : ℂ) • (1 : Op L) := by
      rw [hM₀, sub_eq_add_neg, embed_add, show -(M₁ - b + ((c' - c : ℝ) : ℂ) • (1 : Op n)) =
        (-1 : ℂ) • M₁ + b + (-((c' - c : ℝ) : ℂ)) • (1 : Op n) by
          rw [neg_add, neg_sub, neg_one_smul, neg_smul]; abel,
        embed_add, embed_add, embed_smul, embed_smul, embed_one]
      rw [neg_one_smul, neg_smul]; abel
    rw [e1, ← hframe, hb]
    have e2 : FJ * embed I HJ * star FJ = localize (sites I) X - ((c : ℂ) • (1 : Op L) + Bd + Ed) := by
      rw [← hbd]; abel
    rw [e2, hscene]
    push_cast
    rw [sub_smul]
    abel
  have close : ‖(V : Op n) * HJ * star (V : Op n) - M₀‖ ≤ ‖Rl‖ + ‖Ed‖ := by
    rw [← embedNorm_statement L n I, key]
    exact norm_sub_le _ _
  refine not_hasGap_core V hM₀H close h₁ h₂ n₁ n₂ orth hδ ?_
  have : (hK.eigenvalues x + l'.shift) - (hK.eigenvalues y + l'.shift) =
      hK.eigenvalues x - hK.eigenvalues y := by ring
  rw [this]
  exact small

end Comparison

/-! ## A failed gap test -/

section Slice
variable {L : ℕ}

/-- The slices of a Hermitian operator are Hermitian. -/
theorem slice_isHermitian (Q : Finset (Fin L)) {H : Op L} (hH : H.IsHermitian)
    (e : BHFibers.Outside Q) : (BHFibers.slice Q H e).IsHermitian :=
  hH.submatrix _

/-- **A failed gap test of a Hermitian matrix** has a context `e` and two distinct labels with
spacing `< thr`. -/
theorem exists_bad_pair (Q : Finset (Fin L)) {H : Op L} (hH : H.IsHermitian) {thr : ℝ}
    (hf : ¬ ∀ e : BHFibers.Outside Q, ∃ h : (BHFibers.slice Q H e).IsHermitian,
      ∀ x y, x ≠ y → thr ≤ |h.eigenvalues x - h.eigenvalues y|) :
    ∃ e x y, x ≠ y ∧
      |(slice_isHermitian Q hH e).eigenvalues x - (slice_isHermitian Q hH e).eigenvalues y| < thr := by
  by_contra hcon
  apply hf
  intro e
  refine ⟨slice_isHermitian Q hH e, fun x y hxy => ?_⟩
  by_contra hlt
  exact hcon ⟨e, x, y, hxy, lt_of_not_ge hlt⟩

end Slice

end QPCI
