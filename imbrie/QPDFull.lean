import imbrie.QUGaugeBorel
import imbrie.I1OpStep
import imbrie.QPGaugeAlg

/-!
# QPDFull · a canonical diagonaliser that is Borel on ALL Hermitian blocks (`D_full`)

Package DFULL (2026-12-08). Maintainer's decision: the rule family's diagonaliser becomes a
canonical (`QPGauge.Canon`) rule that is Borel on every Hermitian block, degenerate ones included,
so that `meas` reduces to the measurability of the run alone (no gauge hypothesis, no
`DegWin`/`SimpleOnWin`).

**Construction** (for a Hermitian `A`, eigenvalues `λ = eig A`, Mathlib's labelling):
* the **cluster projector** `projF A a = ∏_{b} f_b`, with `f_b = 1` if `λ_b = λ_a` and
  `f_b = (A − λ_b)/(λ_a − λ_b)` otherwise (a list product over all labels; repeated factors are
  harmless). It sends the eigenvector `v_c` to `v_c` if `λ_c = λ_a` and to `0` otherwise
  (`projF_mulVec`), so `A · projF A a = λ_a · projF A a` (`mul_projF`). No stratification by
  coincidence patterns is needed for the projector: the `if` on `λ_b = λ_a` does it label by label;
* Mathlib's **Gram–Schmidt** of the columns `P_a e_k` (`k` in the fixed order `lab`): the nonzero
  outputs are an orthogonal basis of the eigenspace (at least `|cluster|` of them,
  `card_clus_le`);
* the label `a` gets the normalised Gram–Schmidt vector number `rk a` among the nonzero ones, where
  `rk a` is the number of labels of the cluster of `a` before `a` (`Pick`);
* `Wm A` is the matrix of these columns, `UF A = (Wm A)*` on Hermitian blocks, `1` otherwise.

Results: `star_Wm_mul`/`Wm_mul_star` (unitary), `canon_Wm` (`W* A W = diag(eigenvalues)`),
**`Dfull L : PX.RS.Diag L`**, **`Dfull_canon : QPGauge.Canon (Dfull L)`**; measurability
(entrywise along every entrywise measurable family, on ALL matrices, no simple-spectrum
condition): **`emeas_UFm`**, **`emeas_Dfull`**,
**`emeas_rotF`** (the birth rotation `I1OpStep.sRot` with `D = Dfull`, `sRot_Dfull`). The measurability of the discrete choices (`Pick`) goes through
`measurableSet_pattern`: a predicate of finitely many measurable predicates is measurable.

No measurable selection theorem is used.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Matrix Finset InnerProductSpace

namespace QPDFull

open ImbrieModel
open QUGaugeBorel (eig eig_of fac fac_mulVec list_map_prod_mulVec lab EMeas emeas_const
  measurable_eig measurableSet_herm emeas_list_prod emeas_fac emeas_slice)

/-! ## §1 The cluster projector -/

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The factor of the cluster projector: `1` on the cluster of `a`, `(A − λ_b)/(λ_a − λ_b)` off it. -/
def facF (A : Matrix ι ι ℂ) (a b : ι) : Matrix ι ι ℂ :=
  if eig A b = eig A a then 1 else fac A a b

/-- **The cluster projector** `P_a`: the product of all factors `facF A a b` (fixed order). -/
def projF (A : Matrix ι ι ℂ) (a : ι) : Matrix ι ι ℂ :=
  ((Finset.univ.toList).map (facF A a)).prod

theorem projF_congr {A : Matrix ι ι ℂ} {a a' : ι} (h : eig A a = eig A a') :
    projF A a = projF A a' := by
  have e : facF A a = facF A a' := by
    funext b
    simp only [facF, fac, h]
  unfold projF
  rw [e]

theorem projF_mulVec {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (a c : ι) :
    projF A a *ᵥ (hA.eigenvectorBasis c).ofLp =
      if eig A c = eig A a then (hA.eigenvectorBasis c).ofLp else 0 := by
  unfold projF
  rw [list_map_prod_mulVec _ _ (fun b => if eig A b = eig A a then (1 : ℂ) else
      ((((eig A c - eig A b) / (eig A a - eig A b) : ℝ)) : ℂ)) _ ?_, Finset.prod_map_toList]
  · split_ifs with hca
    · rw [Finset.prod_eq_one, one_smul]
      intro b _
      split_ifs with hb
      · rfl
      · rw [hca, div_self (sub_ne_zero.2 (Ne.symm hb)), Complex.ofReal_one]
    · rw [Finset.prod_eq_zero (Finset.mem_univ c), zero_smul]
      rw [ite_eq_right hca, sub_self, zero_div, Complex.ofReal_zero]
  · intro b _
    unfold facF
    split_ifs with hb
    · rw [one_mulVec, one_smul]
    · exact fac_mulVec hA a b c

/-- **`A · P_a = λ_a · P_a`.** -/
theorem mul_projF {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (a : ι) :
    A * projF A a = ((eig A a : ℝ) : ℂ) • projF A a := by
  set V : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ) with hVdef
  have hV : V * star V = 1 := by
    rw [hVdef, ← Unitary.coe_star]
    exact Unitary.coe_mul_star_self _
  have key : ∀ (M : Matrix ι ι ℂ) (i c : ι), (M * V) i c =
      (M *ᵥ (hA.eigenvectorBasis c).ofLp) i := by
    intro M i c
    simp [Matrix.mul_apply, mulVec, dotProduct, hVdef]
  have h1 : (A * projF A a) * V = (((eig A a : ℝ) : ℂ) • projF A a) * V := by
    ext i c
    rw [key, key, ← mulVec_mulVec, projF_mulVec hA, Matrix.smul_mulVec, projF_mulVec hA]
    split_ifs with h
    · rw [hA.mulVec_eigenvectorBasis c, ← eig_of hA, h]
      simp [Complex.real_smul]
    · simp
  calc A * projF A a = (A * projF A a) * (V * star V) := by rw [hV, mul_one]
    _ = ((A * projF A a) * V) * star V := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, Matrix.mul_assoc, hV, mul_one]

/-! ## §2 Eigenspaces, Gram–Schmidt of the projector's columns -/

/-- The eigenspace of `A` at `μ`, as a submodule of the Euclidean space. -/
def Eig (A : Matrix ι ι ℂ) (μ : ℝ) : Submodule ℂ (EuclideanSpace ℂ ι) where
  carrier := {x | A *ᵥ x.ofLp = (μ : ℂ) • x.ofLp}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, WithLp.ofLp_add, mulVec_add, smul_add] at *
    rw [hx, hy]
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq, WithLp.ofLp_smul, mulVec_smul] at *
    rw [hx, smul_comm]

omit [DecidableEq ι] in
theorem mem_Eig {A : Matrix ι ι ℂ} {μ : ℝ} {x : EuclideanSpace ℂ ι} :
    x ∈ Eig A μ ↔ A *ᵥ x.ofLp = (μ : ℂ) • x.ofLp := Iff.rfl

omit [DecidableEq ι] in
/-- **Eigenvectors of a Hermitian matrix for distinct eigenvalues are orthogonal.** -/
theorem inner_eq_zero_of_Eig {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {μ ν : ℝ} (hμν : μ ≠ ν)
    {x y : EuclideanSpace ℂ ι} (hx : x ∈ Eig A μ) (hy : y ∈ Eig A ν) :
    inner ℂ x y = 0 := by
  rw [mem_Eig] at hx hy
  set s := star x.ofLp ⬝ᵥ y.ofLp
  have e1 : star x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) = (ν : ℂ) * s := by
    rw [hy, dotProduct_smul, smul_eq_mul]
  have e2 : star x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) = (μ : ℂ) * s := by
    rw [dotProduct_mulVec]
    have : star x.ofLp ᵥ* A = (μ : ℂ) • star x.ofLp := by
      have h := star_mulVec A x.ofLp
      rw [hA.eq, hx, star_smul, Complex.star_def, Complex.conj_ofReal] at h
      exact h.symm
    rw [this, smul_dotProduct, smul_eq_mul]
  have hs : ((ν : ℂ) - μ) * s = 0 := by rw [sub_mul, ← e1, e2, sub_self]
  have hne : ((ν : ℂ) - μ) ≠ 0 := by
    rw [sub_ne_zero]
    exact fun h => hμν (Complex.ofReal_injective h).symm
  have hs0 : s = 0 := (mul_eq_zero.1 hs).resolve_left hne
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact hs0

/-- `N = |ι|`, the index range of the Gram–Schmidt process. -/
abbrev Nn (ι : Type*) [Fintype ι] : ℕ := Fintype.card ι

/-- The columns `P_a e_k` of the cluster projector, enumerated by the fixed order `lab`. -/
def fcol (A : Matrix ι ι ℂ) (a : ι) : Fin (Nn ι) → EuclideanSpace ℂ ι :=
  fun k => WithLp.toLp 2 (fun i => projF A a i (lab.symm k))

theorem fcol_mem {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (a : ι) (k : Fin (Nn ι)) :
    fcol A a k ∈ Eig A (eig A a) := by
  rw [mem_Eig]
  funext i
  have h := congrFun (congrFun (mul_projF hA a) i) (lab.symm k)
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [fcol, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  exact h

/-- The Gram–Schmidt vectors of the columns of `P_a`. -/
def gsv (A : Matrix ι ι ℂ) (a : ι) : Fin (Nn ι) → EuclideanSpace ℂ ι := gramSchmidt ℂ (fcol A a)

/-- The normalised Gram–Schmidt vectors. -/
def gsn (A : Matrix ι ι ℂ) (a : ι) : Fin (Nn ι) → EuclideanSpace ℂ ι :=
  gramSchmidtNormed ℂ (fcol A a)

theorem gsv_mem {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (a : ι) (k : Fin (Nn ι)) :
    gsv A a k ∈ Eig A (eig A a) := by
  have h := gramSchmidt_mem_span ℂ (fcol A a) (le_refl k)
  refine (Submodule.span_le.2 ?_) h
  rintro _ ⟨j, _, rfl⟩
  exact fcol_mem hA a j

theorem gsn_eq (A : Matrix ι ι ℂ) (a : ι) (k : Fin (Nn ι)) :
    gsn A a k = ((‖gsv A a k‖ : ℂ))⁻¹ • gsv A a k := rfl

theorem gsn_mem {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (a : ι) (k : Fin (Nn ι)) :
    gsn A a k ∈ Eig A (eig A a) := by
  rw [gsn_eq]
  exact Submodule.smul_mem _ _ (gsv_mem hA a k)

theorem gsv_congr {A : Matrix ι ι ℂ} {a a' : ι} (h : eig A a = eig A a') : gsv A a = gsv A a' := by
  unfold gsv fcol
  rw [projF_congr h]

theorem gsn_congr {A : Matrix ι ι ℂ} {a a' : ι} (h : eig A a = eig A a') : gsn A a = gsn A a' := by
  unfold gsn fcol
  rw [projF_congr h]

theorem norm_gsn {A : Matrix ι ι ℂ} {a : ι} {k : Fin (Nn ι)} (h : gsv A a k ≠ 0) :
    ‖gsn A a k‖ = 1 := by
  rw [gsn_eq]
  exact norm_smul_inv_norm h

theorem inner_gsn {A : Matrix ι ι ℂ} {a : ι} {k k' : Fin (Nn ι)} (h : k ≠ k') :
    inner ℂ (gsn A a k) (gsn A a k') = 0 := by
  rw [gsn_eq, gsn_eq, inner_smul_left, inner_smul_right]
  unfold gsv
  rw [gramSchmidt_orthogonal ℂ (fcol A a) h, mul_zero, mul_zero]

/-! ## §3 The pick: which Gram–Schmidt vector goes to which label -/

/-- The nonzero Gram–Schmidt slots, read off a zero pattern `z`. -/
def NZ (z : Fin (Nn ι) → Prop) : Finset (Fin (Nn ι)) := univ.filter fun k => ¬ z k

/-- The rank of `a` in its cluster, read off a cluster pattern `c` (`c b` : `b` is in the cluster
of `a`): the number of labels of the cluster before `a`. -/
def rkP (c : ι → Prop) (a : ι) : ℕ := (univ.filter fun b => c b ∧ lab b < lab a).card

/-- **The pick, read off the patterns**: slot `k` is the `rkP c a`-th nonzero slot. -/
def PickZ (z : Fin (Nn ι) → Prop) (c : ι → Prop) (a : ι) (k : Fin (Nn ι)) : Prop :=
  ∃ h : rkP c a < (NZ z).card, (NZ z).orderEmbOfFin rfl ⟨rkP c a, h⟩ = k

/-- The zero pattern of the Gram–Schmidt vectors of `a`. -/
def zpat (A : Matrix ι ι ℂ) (a : ι) : Fin (Nn ι) → Prop := fun k => gsv A a k = 0

/-- The cluster pattern of `a`. -/
def cpat (A : Matrix ι ι ℂ) (a : ι) : ι → Prop := fun b => eig A b = eig A a

/-- **The pick of `A`**: label `a` gets the Gram–Schmidt slot `k`. -/
def Pick (A : Matrix ι ι ℂ) (a : ι) (k : Fin (Nn ι)) : Prop := PickZ (zpat A a) (cpat A a) a k

omit [DecidableEq ι] in
theorem pickZ_unique {z : Fin (Nn ι) → Prop} {c c' : ι → Prop} {a a' : ι} {k : Fin (Nn ι)}
    (h : PickZ z c a k) (h' : PickZ z c' a' k) : rkP c a = rkP c' a' := by
  obtain ⟨h1, e1⟩ := h
  obtain ⟨h2, e2⟩ := h'
  have := ((NZ z).orderEmbOfFin rfl).injective (e1.trans e2.symm)
  exact congrArg Fin.val this

omit [DecidableEq ι] in
theorem pickZ_mem {z : Fin (Nn ι) → Prop} {c : ι → Prop} {a : ι} {k : Fin (Nn ι)}
    (h : PickZ z c a k) : ¬ z k := by
  obtain ⟨h1, e1⟩ := h
  have hm := Finset.orderEmbOfFin_mem (NZ z) rfl ⟨rkP c a, h1⟩
  rw [e1] at hm
  exact (Finset.mem_filter.1 hm).2

omit [DecidableEq ι] in
theorem pickZ_fun {z : Fin (Nn ι) → Prop} {c : ι → Prop} {a : ι} {k k' : Fin (Nn ι)}
    (h : PickZ z c a k) (h' : PickZ z c a k') : k = k' := by
  obtain ⟨h1, e1⟩ := h
  obtain ⟨h2, e2⟩ := h'
  rw [← e1, ← e2]

omit [DecidableEq ι] in
theorem exists_pickZ {z : Fin (Nn ι) → Prop} {c : ι → Prop} {a : ι}
    (h : rkP c a < (NZ z).card) : ∃ k, PickZ z c a k := ⟨_, h, rfl⟩

/-- The cluster of `a`. -/
def clus (A : Matrix ι ι ℂ) (a : ι) : Finset ι := univ.filter fun b => eig A b = eig A a

theorem rk_lt_clus (A : Matrix ι ι ℂ) (a : ι) : rkP (cpat A a) a < (clus A a).card := by
  unfold rkP clus
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset (fun b hb => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact hb.1)]
  refine ⟨a, by simp, ?_⟩
  simp

theorem rk_ne {A : Matrix ι ι ℂ} {a b : ι} (hab : a ≠ b) (he : eig A a = eig A b) :
    rkP (cpat A a) a ≠ rkP (cpat A b) b := by
  have key : ∀ a b : ι, eig A a = eig A b → lab a < lab b →
      rkP (cpat A a) a < rkP (cpat A b) b := by
    intro a b he hlt
    unfold rkP cpat
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset (fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.1.trans he, hx.2.trans hlt⟩)]
    refine ⟨a, by simp [he, hlt], ?_⟩
    simp
  rcases lt_trichotomy (lab a) (lab b) with h | h | h
  · exact (key a b he h).ne
  · exact absurd (lab.injective h) hab
  · exact (key b a he.symm h).ne'

/-- **The dimension count**: the cluster of `a` has at most as many labels as there are nonzero
Gram–Schmidt vectors of `P_a`. -/
theorem card_clus_le {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (a : ι) :
    (clus A a).card ≤ (NZ (zpat A a)).card := by
  set S := Submodule.span ℂ (Set.range (fcol A a))
  let v : clus A a → EuclideanSpace ℂ ι := fun c => hA.eigenvectorBasis c.1
  have hli : LinearIndependent ℂ v :=
    hA.eigenvectorBasis.orthonormal.linearIndependent.comp _ Subtype.val_injective
  have hvS : Submodule.span ℂ (Set.range v) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    have hc : eig A c.1 = eig A a := (Finset.mem_filter.1 c.2).2
    have e : v c = ∑ k : ι, ((hA.eigenvectorBasis c.1).ofLp k) • fcol A a (lab k) := by
      apply WithLp.ofLp_injective
      have h := projF_mulVec hA a c.1
      rw [ite_eq_left hc] at h
      funext i
      rw [WithLp.ofLp_sum]
      simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, fcol,
        Equiv.symm_apply_apply]
      conv_lhs => rw [show v c = hA.eigenvectorBasis c.1 from rfl, ← h]
      simp only [mulVec, dotProduct]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [SetLike.mem_coe, e]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨lab k, rfl⟩)
  have hSle : S ≤ Submodule.span ℂ (((NZ (zpat A a)).image (gsv A a) : Finset _) : Set _) := by
    have : S = Submodule.span ℂ (Set.range (gsv A a)) := (span_gramSchmidt ℂ (fcol A a)).symm
    rw [this, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    by_cases hk : gsv A a k = 0
    · rw [hk]
      exact Submodule.zero_mem _
    · refine Submodule.subset_span ?_
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩, rfl⟩
  have h1 : (clus A a).card = Module.finrank ℂ (Submodule.span ℂ (Set.range v)) := by
    rw [finrank_span_eq_card hli, Fintype.card_coe]
  rw [h1]
  calc Module.finrank ℂ (Submodule.span ℂ (Set.range v))
      ≤ Module.finrank ℂ (Submodule.span ℂ
          (((NZ (zpat A a)).image (gsv A a) : Finset _) : Set (EuclideanSpace ℂ ι))) :=
        Submodule.finrank_mono (hvS.trans hSle)
    _ ≤ ((NZ (zpat A a)).image (gsv A a)).card := finrank_span_finset_le_card _
    _ ≤ (NZ (zpat A a)).card := Finset.card_image_le

theorem exists_pick {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (a : ι) : ∃ k, Pick A a k :=
  exists_pickZ ((rk_lt_clus A a).trans_le (card_clus_le hA a))

/-! ## §4 The frame -/

/-- **Column `a` of the frame**: the normalised Gram–Schmidt vector at the picked slot. -/
def colv (A : Matrix ι ι ℂ) (a : ι) : ι → ℂ :=
  fun i => ∑ k, if Pick A a k then (gsn A a k).ofLp i else 0

theorem colv_eq {A : Matrix ι ι ℂ} {a : ι} {k : Fin (Nn ι)} (hk : Pick A a k) :
    colv A a = (gsn A a k).ofLp := by
  funext i
  unfold colv
  rw [Finset.sum_eq_single k]
  · rw [ite_eq_left hk]
  · intro k' _ hk'
    simp only [ite_eq_right_iff]
    intro h
    exact absurd (pickZ_fun h hk) hk'
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- **The frame** `W`: columns `colv A a`. -/
def Wm (A : Matrix ι ι ℂ) : Matrix ι ι ℂ := Matrix.of fun i a => colv A a i

theorem inner_colv {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (a b : ι) :
    star (colv A a) ⬝ᵥ colv A b = if a = b then 1 else 0 := by
  obtain ⟨k, hk⟩ := exists_pick hA a
  obtain ⟨k', hk'⟩ := exists_pick hA b
  rw [colv_eq hk, colv_eq hk']
  have hinner : ∀ x y : EuclideanSpace ℂ ι, star x.ofLp ⬝ᵥ y.ofLp = inner ℂ x y := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [hinner]
  split_ifs with hab
  · subst hab
    have hkk : k = k' := pickZ_fun hk hk'
    subst hkk
    rw [inner_self_eq_norm_sq_to_K, norm_gsn (pickZ_mem hk)]
    simp
  · by_cases he : eig A a = eig A b
    · have hz : zpat A b = zpat A a := by
        unfold zpat
        rw [gsv_congr he]
      rw [gsn_congr he.symm] at *
      have hk'' : PickZ (zpat A a) (cpat A b) b k' := by
        have := hk'
        unfold Pick at this
        rw [hz] at this
        exact this
      have hkk : k ≠ k' := by
        intro hkk
        subst hkk
        exact rk_ne hab he (pickZ_unique hk hk'')
      rw [← gsn_congr he.symm]
      exact inner_gsn hkk
    · exact inner_eq_zero_of_Eig hA he (gsn_mem hA a k) (gsn_mem hA b k')

theorem star_Wm_mul {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : star (Wm A) * Wm A = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [← inner_colv hA a b]
  simp only [Wm, star_apply, Matrix.of_apply, dotProduct, Pi.star_apply]

theorem Wm_mul_star {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : Wm A * star (Wm A) = 1 :=
  mul_eq_one_comm.1 (star_Wm_mul hA)

theorem mulVec_colv {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (a : ι) :
    A *ᵥ colv A a = ((eig A a : ℝ) : ℂ) • colv A a := by
  obtain ⟨k, hk⟩ := exists_pick hA a
  rw [colv_eq hk]
  exact gsn_mem hA a k

theorem mul_Wm {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A * Wm A = Wm A * diagonal (fun a => ((eig A a : ℝ) : ℂ)) := by
  ext i a
  rw [mul_diagonal]
  have h := congrFun (mulVec_colv hA a) i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  simp only [Matrix.mul_apply, Wm, Matrix.of_apply]
  rw [h, mul_comm]

/-- **The frame diagonalises**: `W* A W = diag(eigenvalues)`. -/
theorem canon_Wm {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    star (Wm A) * A * Wm A = diagonal (fun a => (hA.eigenvalues a : ℂ)) := by
  rw [mul_assoc, mul_Wm hA, ← mul_assoc, star_Wm_mul hA, one_mul, eig_of hA]

/-- **The rotation of a matrix**: `(Wm A)*` on Hermitian matrices, `1` otherwise. -/
def UFm (A : Matrix ι ι ℂ) : Matrix ι ι ℂ := if A.IsHermitian then star (Wm A) else 1

theorem UFm_mem (A : Matrix ι ι ℂ) : UFm A ∈ unitaryGroup ι ℂ := by
  unfold UFm
  split_ifs with hA
  · rw [mem_unitaryGroup_iff, star_star]
    exact star_Wm_mul hA
  · exact one_mem _

theorem UFm_canon {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    UFm A * A * star (UFm A) = diagonal (fun a => (hA.eigenvalues a : ℂ)) := by
  rw [UFm, ite_eq_left hA, star_star]
  exact canon_Wm hA

end General

/-! ## §5 The rule `Dfull` -/

section Rule

variable {L : ℕ}

/-- The rule's unitary on a block. -/
def UF {Q : Finset (Fin L)} (A : BHFibers.Block Q) : unitaryGroup (BHFibers.Inside Q) ℂ :=
  ⟨UFm A, UFm_mem A⟩

/-- **`D_full`**: the canonical diagonalisation rule that is Borel on all blocks. -/
def Dfull (L : ℕ) : PX.RS.Diag L where
  U := fun _ A => UF A
  spec := fun _ A hA => by
    dsimp only [UF]
    rw [UFm_canon hA]
    exact isDiag_diagonal _

theorem Dfull_U {Q : Finset (Fin L)} (A : BHFibers.Block Q) : ((Dfull L).U Q A).val = UFm A := by
  dsimp only [Dfull, UF]

/-- **`D_full` is canonical** (`QPGauge.Canon`). -/
theorem Dfull_canon (L : ℕ) : QPGauge.Canon (Dfull L) := fun _ _ hA => by
  rw [Dfull_U]
  exact UFm_canon hA

end Rule

/-! ## §6 Measurability -/

section Meas

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **A predicate of finitely many measurable predicates is measurable** (the discrete choices of
the frame are such predicates). -/
theorem measurableSet_pattern {κ : Type*} [Finite κ] (p : κ → Ω → Prop)
    (hp : ∀ i, MeasurableSet {ω | p i ω}) (Φ : (κ → Prop) → Prop) :
    MeasurableSet {ω | Φ (fun i => p i ω)} := by
  let g : Ω → κ → Bool := fun ω i => decide (p i ω)
  have hg : Measurable g := by
    refine measurable_pi_iff.2 fun i => measurable_to_bool ?_
    have e : (fun ω => g ω i) ⁻¹' {true} = {ω | p i ω} := by
      ext ω
      simp [g]
    rw [e]
    exact hp i
  have e : {ω | Φ (fun i => p i ω)} = g ⁻¹' {b | Φ (fun i => b i = true)} := by
    ext ω
    simp [g]
  rw [e]
  exact hg (Set.toFinite _).measurableSet

theorem EMeas.ite' {ι κ : Type*} {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω})
    {K K' : Ω → Matrix ι κ ℂ} (h : EMeas K) (h' : EMeas K') :
    EMeas (fun ω => if p ω then K ω else K' ω) := by
  intro i j
  have e : (fun ω => (if p ω then K ω else K' ω) i j) =
      fun ω => if p ω then K ω i j else K' ω i j := by
    funext ω
    split_ifs <;> rfl
  rw [e]
  exact Measurable.ite hp (h i j) (h' i j)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem measurableSet_eig_eq {K : Ω → Matrix ι ι ℂ} (hK : EMeas K) (a b : ι) :
    MeasurableSet {ω | eig (K ω) a = eig (K ω) b} :=
  measurableSet_eq_fun (measurable_eig hK a) (measurable_eig hK b)

theorem emeas_facF {K : Ω → Matrix ι ι ℂ} (hK : EMeas K) (a b : ι) :
    EMeas (fun ω => facF (K ω) a b) :=
  EMeas.ite' (measurableSet_eig_eq hK b a) (emeas_const 1) (emeas_fac hK a b)

theorem emeas_projF {K : Ω → Matrix ι ι ℂ} (hK : EMeas K) (a : ι) :
    EMeas (fun ω => projF (K ω) a) :=
  emeas_list_prod _ (fun b ω => facF (K ω) a b) fun b _ => emeas_facF hK a b

omit [DecidableEq ι] in
/-- An entrywise measurable family of vectors. -/
def VMeas (x : Ω → EuclideanSpace ℂ ι) : Prop := ∀ i, Measurable fun ω => (x ω).ofLp i

omit [DecidableEq ι] in
theorem VMeas.inner {x y : Ω → EuclideanSpace ℂ ι} (hx : VMeas x) (hy : VMeas y) :
    Measurable fun ω => inner ℂ (x ω) (y ω) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
  exact Finset.measurable_sum _ fun i _ => (hy i).mul (continuous_star.measurable.comp (hx i))

omit [DecidableEq ι] in
theorem VMeas.norm {x : Ω → EuclideanSpace ℂ ι} (hx : VMeas x) : Measurable fun ω => ‖x ω‖ := by
  simp only [EuclideanSpace.norm_eq]
  exact (Finset.measurable_sum _ fun i _ => ((hx i).norm).pow_const 2).sqrt

theorem vmeas_fcol {K : Ω → Matrix ι ι ℂ} (hK : EMeas K) (a : ι) (k : Fin (Nn ι)) :
    VMeas (fun ω => fcol (K ω) a k) := fun i => emeas_projF hK a i (lab.symm k)

/-- **The Gram–Schmidt vectors are measurable** (strong induction, Mathlib's formula
`gramSchmidt_def''`). -/
theorem vmeas_gsv {K : Ω → Matrix ι ι ℂ} (hK : EMeas K) (a : ι) (k : Fin (Nn ι)) :
    VMeas (fun ω => gsv (K ω) a k) := by
  induction k using WellFoundedLT.induction with
  | _ k ih =>
  intro i
  have e : ∀ ω, (gsv (K ω) a k).ofLp i = (fcol (K ω) a k).ofLp i - ∑ m ∈ Finset.Iio k,
      (inner ℂ (gsv (K ω) a m) (fcol (K ω) a k) / ((‖gsv (K ω) a m‖ : ℂ)) ^ 2) *
        (gsv (K ω) a m).ofLp i := by
    intro ω
    have h := gramSchmidt_def'' ℂ (fcol (K ω) a) k
    have h' := congrArg (fun v : EuclideanSpace ℂ ι => v.ofLp i) h
    simp only [WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at h'
    unfold gsv
    rw [eq_sub_iff_add_eq]
    exact h'.symm
  rw [show (fun ω => (gsv (K ω) a k).ofLp i) = _ from funext e]
  refine (vmeas_fcol hK a k i).sub (Finset.measurable_sum _ fun m hm => ?_)
  have hm' : m < k := Finset.mem_Iio.1 hm
  exact (((ih m hm').inner (vmeas_fcol hK a k)).div
    ((Complex.measurable_ofReal.comp (ih m hm').norm).pow_const 2)).mul (ih m hm' i)

theorem vmeas_gsn {K : Ω → Matrix ι ι ℂ} (hK : EMeas K) (a : ι) (k : Fin (Nn ι)) :
    VMeas (fun ω => gsn (K ω) a k) := by
  intro i
  simp only [gsn_eq, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  exact (Complex.measurable_ofReal.comp (vmeas_gsv hK a k).norm).inv.mul (vmeas_gsv hK a k i)

theorem measurableSet_gsv_zero {K : Ω → Matrix ι ι ℂ} (hK : EMeas K) (a : ι) (k : Fin (Nn ι)) :
    MeasurableSet {ω | gsv (K ω) a k = 0} := by
  have e : {ω | gsv (K ω) a k = 0} = ⋂ i, {ω | (gsv (K ω) a k).ofLp i = 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h i
      simp [h]
    · intro h
      apply WithLp.ofLp_injective
      funext i
      simpa using h i
  rw [e]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun (vmeas_gsv hK a k i) measurable_const

/-- **The pick is measurable**: it is a predicate of the measurable predicates `λ_b = λ_a` and
`gsv_k = 0`. -/
theorem measurableSet_pick {K : Ω → Matrix ι ι ℂ} (hK : EMeas K) (a : ι) (k : Fin (Nn ι)) :
    MeasurableSet {ω | Pick (K ω) a k} := by
  let p : (ι ⊕ Fin (Nn ι)) → Ω → Prop := fun s ω => match s with
    | Sum.inl b => eig (K ω) b = eig (K ω) a
    | Sum.inr k' => gsv (K ω) a k' = 0
  have hp : ∀ s, MeasurableSet {ω | p s ω} := by
    rintro (b | k')
    · exact measurableSet_eig_eq hK b a
    · exact measurableSet_gsv_zero hK a k'
  exact measurableSet_pattern p hp
    (fun q => PickZ (fun k' => q (Sum.inr k')) (fun b => q (Sum.inl b)) a k)

/-- **The frame is entrywise measurable along every entrywise measurable family.** -/
theorem emeas_Wm {K : Ω → Matrix ι ι ℂ} (hK : EMeas K) : EMeas (fun ω => Wm (K ω)) := by
  intro i a
  simp only [Wm, Matrix.of_apply, colv]
  exact Finset.measurable_sum _ fun k _ =>
    Measurable.ite (measurableSet_pick hK a k) (vmeas_gsn hK a k i) measurable_const

/-- **The rotation is entrywise measurable along every entrywise measurable family** (on all
matrices). -/
theorem emeas_UFm {K : Ω → Matrix ι ι ℂ} (hK : EMeas K) : EMeas (fun ω => UFm (K ω)) := by
  unfold UFm
  exact EMeas.ite' (measurableSet_herm hK) (emeas_Wm hK).star (emeas_const 1)

end Meas

/-! ## §7 The rule's measurability and the birth rotation -/

section RuleMeas

variable {L : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- **`D_full` is Borel on all blocks**, entrywise along every entrywise measurable family. -/
theorem emeas_Dfull {Q : Finset (Fin L)} {K : Ω → BHFibers.Block Q} (hK : EMeas K) :
    EMeas (fun ω => ((Dfull L).U Q (K ω)).val) := by
  simp only [Dfull_U]
  exact emeas_UFm hK

/-- **The birth rotation with `D_full`** (`RS.rot` / `I1OpStep.sRot`). -/
def rotF (Q : Finset (Fin L)) (K : MBL.Op L) : unitaryGroup (MBL.Config L) ℂ :=
  BHFibers.controlled Q fun e => (Dfull L).U Q (BHFibers.slice Q K e)

/-- **The birth rotation is entrywise measurable** along every entrywise measurable family of
birth matrices, with no condition on the slices. -/
theorem emeas_rotF (Q : Finset (Fin L)) {K : Ω → MBL.Op L} (hK : EMeas K) :
    EMeas (fun ω => (rotF Q (K ω)).val) := by
  intro x y
  have hentry : (fun ω => (rotF Q (K ω)).val x y) = fun ω =>
      if (BHFibers.labels Q x).2 = (BHFibers.labels Q y).2 then
        ((Dfull L).U Q (BHFibers.slice Q (K ω) (BHFibers.labels Q x).2)).val
          (BHFibers.labels Q x).1 (BHFibers.labels Q y).1 else 0 :=
    funext fun ω => BHFibers.entry Q _ x y
  rw [hentry]
  by_cases hxy : (BHFibers.labels Q x).2 = (BHFibers.labels Q y).2
  · simp only [hxy, ite_true]
    exact emeas_Dfull (emeas_slice Q hK _) _ _
  · simp only [hxy, ite_false]
    exact measurable_const

theorem sRot_Dfull (P : PX.Params) (Z : PX.PW.GState L) (C B : PP.Iv) :
    I1OpStep.sRot P (Dfull L) Z C B = rotF (PX.RS.clip L B) (PX.RS.birthOp P Z C B) := rfl

end RuleMeas

end QPDFull
