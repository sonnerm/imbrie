import imbrie.LLAStepCut
import imbrie.LLAStepConditional

/-! The fixed-plus Hamiltonian atoms, boundary defect, and cut neighbourhoods. -/
noncomputable section
open Matrix MBL MFI NormedSpace
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.LLAStep
open BoundedMBL (Interaction)
open ImbrieModel.FrozenSector (Interval)
open ImbrieModel.IntervalAverage
namespace Boundary
variable {L n : ℕ} {κ : ℕ → Type} [∀ j, Fintype (κ j)]
variable (A : (j : ℕ) → Interaction L (κ j))

def spinFactor (i : Option (Fin L)) : Op L :=
  i.elim 1 (fun j => siteOp j (pauli 2))

def signFactor (s : Config L) (i : Option (Fin L)) : ℝ :=
  i.elim 1 (fun j => spinSign (s j))

theorem factor_diagonal (i : Option (Fin L)) :
    spinFactor i = diagonal (fun s => ((signFactor s i : ℝ) : ℂ)) := by
  cases i with
  | none => simp [spinFactor, signFactor]
  | some j => simpa [spinFactor, signFactor] using Cut.real_smul_siteOp_two (1 : ℝ) j

theorem factor_norm (i : Option (Fin L)) : ‖spinFactor i‖ ≤ 1 := by
  cases i with
  | none => exact norm_one_le
  | some j => exact norm_siteOp_pauli_two_le j

theorem factor_support (i : Option (Fin L)) (R : Finset (Fin L)) (h : ∀ j ∈ i, j ∈ R) :
    SupportedOn R (spinFactor i) := by
  cases i with
  | none => exact supportedOn_one R
  | some j => exact supportedOn_siteOp (h j rfl) _

def leftEnd (k : Fin (L+1)) : Option (Fin L) :=
  if h : 0 < k.val then some ⟨k.val-1, by have := k.isLt; omega⟩ else none

def rightEnd (k : Fin (L+1)) : Option (Fin L) :=
  if h : k.val < L then some ⟨k.val, h⟩ else none

def bondTerm (ω : Disorder) (o : ℤ) (k : Fin (L+1)) : Op L :=
  (bond ω (o + (k.val : ℤ) - 1) : ℂ) • (spinFactor (leftEnd k) * spinFactor (rightEnd k))

theorem bond_diagonal (ω : Disorder) (o : ℤ) (k : Fin (L+1)) :
    bondTerm ω o k = diagonal (fun s => ((Cut.Tb ω o s k : ℝ) : ℂ)) := by
  rw [bondTerm, factor_diagonal, factor_diagonal, diagonal_mul_diagonal, ← diagonal_smul]
  congr 1
  funext s
  simp only [Pi.smul_apply, smul_eq_mul, Cut.Tb, Cut.leftSpin_index,
    Cut.rightSpin_index, leftEnd, rightEnd]
  split <;> split <;> simp [signFactor, mul_assoc]

theorem product_le_one {x y : ℝ} (hx : x ≤ 1) (hy : 0 ≤ y) (h : y ≤ 1) : x*y ≤ 1 :=
  (mul_le_of_le_one_left hy hx).trans h

theorem bond_norm (ω : Disorder) (o : ℤ) (k : Fin (L+1)) (h : |bond ω (o + k.val - 1)| ≤ 1) :
    ‖bondTerm ω o k‖ ≤ 1 := by
  rw [bondTerm, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact product_le_one h (norm_nonneg _) ((norm_mul_le _ _).trans
    (product_le_one (factor_norm _) (norm_nonneg _) (factor_norm _)))

theorem bond_support (ω : Disorder) (o : ℤ) (k : Fin (L+1)) (R : Finset (Fin L))
    (hl : ∀ j ∈ leftEnd k, j ∈ R) (hr : ∀ j ∈ rightEnd k, j ∈ R) :
    SupportedOn R (bondTerm ω o k) := fun j hj P =>
  ((IntervalAverage.SupportedOn.mul' (factor_support _ R hl) (factor_support _ R hr)) j hj P).smul_right _

theorem atomSum (γ : ℝ) (ω : Disorder) (o : ℤ) (L : ℕ) :
    boxHam γ ω o L =
      ((∑ i : Fin L, (field ω (o+i.val) : ℂ) • siteOp i (pauli 2)) +
       ∑ k : Fin (L+1), bondTerm ω o k) + ∑ i : Fin L, flipTerm γ ω o i := by
  unfold boxHam
  congr 1
  simp only [Cut.real_smul_siteOp_two, bond_diagonal]
  ext s t
  simp only [bareDiagonal, diagonal_apply, Matrix.add_apply, Matrix.sum_apply]
  by_cases h : s = t
  · subst t
    simp [bareEnergy, Cut.Tb]
  · simp [h]

theorem field_norm (ω : Disorder) (o : ℤ) (i : Fin L) (h : |field ω (o+i.val)| ≤ 1) :
    ‖(field ω (o+i.val) : ℂ) • siteOp i (pauli 2)‖ ≤ 1 := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact product_le_one h (norm_nonneg _) (norm_siteOp_pauli_two_le i)

theorem flip_norm (γ : ℝ) (ω : Disorder) (o : ℤ) (i : Fin L) (h : |transverse ω (o+i.val)| ≤ 1) :
    ‖flipTerm γ ω o i‖ ≤ |γ| := by
  rw [flipTerm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_assoc]
  exact mul_le_of_le_one_right (abs_nonneg _) (product_le_one h (norm_nonneg _) (norm_siteOp_pauli_zero_le i))

theorem localize_distance (Q : Finset (Fin L)) (X Y : Op L) :
    ‖localize Q X - localize Q Y‖ ≤ ‖X - Y‖ := by
  rw [← Anderson.localize_sub]
  exact WeakLink.norm_localize_le _ _

theorem hermitian_heis (m : ℕ) (hs : ∀ j < m, star (A j).total = -(A j).total)
    {X : Op L} (hx : X.IsHermitian) : (heis A m X).IsHermitian := by
  induction m generalizing X with
  | zero => exact hx
  | succ m ih =>
    apply ih (fun j hj => hs j (by omega))
    change star (exp (-(A m).total) * X * exp (A m).total) = _
    rw [star_mul, star_mul, star_exp, star_exp, star_neg, hs m (by omega), neg_neg, hx.star_eq,
      mul_assoc]

def defect (I : Interval L n) (γ : ℝ) (ω : Disorder) (o : ℤ) (m : ℕ) : Op L :=
  localize (sites I) (heis A m (boxHam γ ω o L)) -
    heis (restrictFamily A (sites I)) m (embed I (boxHam γ ω (o + (I.start : ℤ)) n))

theorem hermitian_defect (I : Interval L n) (γ : ℝ) (ω : Disorder) (o : ℤ) (m : ℕ)
    (hs : ∀ j < m, ∀ x, star ((A j).term x) = -(A j).term x) :
    (defect A I γ ω o m).IsHermitian := by
  apply Matrix.IsHermitian.sub
  · change star (localize _ _) = _
    rw [← localize_star, (hermitian_heis A m _ (boxHam_isHermitian ..)).star_eq]
    intro j hj
    simpa only [total_restrictTo_univ] using restrictSkew L _ (A j) Finset.univ (hs j hj)
  · apply hermitian_heis _ m (fun j hj => restrictSkew L _ (A j) _ (hs j hj))
    change star (embed _ _) = _
    rw [← embed_star, (boxHam_isHermitian ..).star_eq]

theorem full_defect (I : Interval L L) (h0 : I.start = 0) (γ : ℝ) (ω : Disorder)
    (o : ℤ) (m : ℕ) : defect A I γ ω o m = 0 := by
  have hQ : sites I = Finset.univ := by ext i; simp [sites, h0]
  have emb (X : Op L) : embed I X = X := by
    have e : I.site = id := by funext i; apply Fin.ext; simp [Interval.site, h0]
    ext u v
    simp [embed, hQ, e]
  have hh (k : ℕ) (X : Op L) : heis (restrictFamily A Finset.univ) k X = heis A k X := by
    induction k generalizing X with
    | zero => rfl
    | succ k ih => simp only [heis, restrictFamily, total_restrictTo_univ, ih]
  have hs (X : Op L) : SupportedOn Finset.univ X := fun i h => False.elim (h (Finset.mem_univ i))
  simp [defect, hQ, h0, emb, hh, localize_eq_of_supported (hs _)]

/-- Group an on-site field, flip and adjacent bond by their right endpoint k. Both
physical endpoints that occur lie in [k-1,k]. At a frozen end a factor is absent. -/
def rootSites (L k : ℕ) : Finset (Fin L) := Finset.univ.filter fun x => x.val ≤ k ∧ k ≤ x.val+1

def neighbourhood (L k t : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun x => k ≤ x.val+t ∧ x.val < k+t

theorem root_neighbourhood (k t : ℕ) (ht : 1 ≤ t) :
    rootSites L k ⊆ neighbourhood L k t ∧ Far (rootSites L k) (neighbourhood L k t) t := by
  constructor
  · intro x hx
    simp only [rootSites, neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and] at *
    omega
  · intro x hx y hy
    simp only [rootSites, neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and] at *
    unfold Nat.dist
    omega

theorem near_strip (I : Interval L n) (b k : ℕ)
    (h : (0 < I.start ∧ Nat.dist k I.start ≤ b/2) ∨
      (I.start+n < L ∧ Nat.dist k (I.start+n) ≤ b/2)) :
    sites I ∩ neighbourhood L k (b/2) ⊆ strip I b := by
  intro j hj
  obtain ⟨hq, hy⟩ := Finset.mem_inter.mp hj
  apply Finset.mem_filter.mpr
  refine ⟨hq, ?_⟩
  simp only [neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  unfold Nat.dist at h
  rcases h with ⟨hl, hd⟩ | ⟨hr, hd⟩
  · left; exact ⟨hl, by omega⟩
  · right; exact ⟨hr, by omega⟩

/-- Counts for up to two cut coordinates. Overlapping neighbourhoods and ties are allowed. -/
theorem near_count (D l r t : ℕ) :
    ((Finset.range D).filter (fun k => Nat.dist k l ≤ t ∨ Nat.dist k r ≤ t)).card ≤ 4*t+2 := by
  have h : (Finset.range D).filter (fun k => Nat.dist k l ≤ t ∨ Nat.dist k r ≤ t) ⊆
      Finset.Icc (l-t) (l+t) ∪ Finset.Icc (r-t) (r+t) := by
    intro k hk
    obtain hl | hr := (Finset.mem_filter.mp hk).2
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr (by unfold Nat.dist at hl; omega))
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr (by unfold Nat.dist at hr; omega))
  have h' := (Finset.card_le_card h).trans (Finset.card_union_le _ _)
  simp only [Nat.card_Icc] at h'
  omega

theorem far_count (D l r d : ℕ) :
    ((Finset.range D).filter (fun k => Nat.dist k l = d ∨ Nat.dist k r = d)).card ≤ 4 := by
  have h : (Finset.range D).filter (fun k => Nat.dist k l = d ∨ Nat.dist k r = d) ⊆
      {l-d, l+d, r-d, r+d} := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases (Finset.mem_filter.mp hk).2 with hh | hh
    · unfold Nat.dist at hh
      rcases le_or_gt k l with hkl | hkl
      · left; omega
      · right; left; omega
    · unfold Nat.dist at hh
      rcases le_or_gt k r with hkr | hkr
      · right; right; left; omega
      · right; right; right; omega
  apply (Finset.card_le_card h).trans
  exact (Finset.card_insert_le ..).trans (by
    have h₁ := Finset.card_insert_le (l+d) ({r-d,r+d} : Finset ℕ)
    have h₂ := Finset.card_insert_le (r-d) ({r+d} : Finset ℕ)
    simp only [Finset.card_singleton] at h₂
    omega)

def unitPrice (γ μ ν : ℝ) (t : ℕ) := max 1 |γ| * Real.exp (2 * μ - ν * t)

theorem shells_sum {N : ℕ} {X : Op L} {Y : ℕ → Op L} {p u : ℝ} (hp : 0 ≤ p)
    {ν : ℝ} (hv : 0 < ν) (hx : ‖X‖ ≤ u) (hy : ∀ k < N, ‖Y k‖ ≤ p * Real.exp (-ν)^k) :
    ‖X + ∑ k ∈ Finset.range N, Y k‖ ≤ u + p / (1 - Real.exp (-ν)) := by
  have hq := (Real.exp_pos (-ν)).le
  have hlt : Real.exp (-ν) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hg := (summable_geometric_of_lt_one hq hlt).sum_le_tsum (Finset.range N)
    (fun k _ => pow_nonneg hq k)
  rw [tsum_geometric_of_lt_one hq hlt] at hg
  apply (norm_add_le _ _).trans
  apply add_le_add hx
  calc ‖∑ k ∈ Finset.range N, Y k‖ ≤ ∑ k ∈ Finset.range N, ‖Y k‖ := norm_sum_le _ _
       _ ≤ ∑ k ∈ Finset.range N, p * Real.exp (-ν)^k := Finset.sum_le_sum fun k hk =>
         hy k (Finset.mem_range.mp hk)
       _ ≤ _ := by rw [← Finset.mul_sum, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hg hp

theorem defect_support (I : Interval L n) (γ : ℝ) (ω : Disorder) (o : ℤ) (m : ℕ) :
    SupportedOn (sites I) (defect A I γ ω o m) := fun j hj P =>
  ((supportedOn_localize _ _) j hj P).sub_right
    ((supportedOnHeisRestrict L κ A m _ _ (embedSupported_statement L n I _)) j hj P)

theorem empty_strip (I : Interval L 0) (b : ℕ) : strip I b = sites I := by
  have h : sites I = ∅ := by ext i; simp [sites]
  simp [strip, h]

theorem zeroStep_support (I : Interval L n) (hn : 0 < n) (γ : ℝ) (ω : Disorder) (o : ℤ)
    (b : ℕ) (hb : 1 ≤ b) : SupportedOn (strip I b) (defect A I γ ω o 0) := by
  have cut := cutIdentity L n I hn γ ω o
  unfold defect
  simp only [heis, ← cut]
  generalize hc : (if 0 < I.start then _ else (0 : Op L)) = C
  generalize hd : (if I.start + n < L then _ else (0 : Op L)) = D
  have hC : SupportedOn (strip I b) C := by
    subst C
    split
    · rename_i h
      have hm : I.site ⟨0,hn⟩ ∈ strip I b := Finset.mem_filter.mpr
        ⟨site_mem_sites .., Or.inl ⟨h, by simp [Interval.site]; omega⟩⟩
      exact fun j hj P => ((supportedOn_siteOp hm _) j hj P).smul_right _
    · exact supportedOn_zero _
  have hD : SupportedOn (strip I b) D := by
    subst D
    split
    · rename_i h
      have hm : I.site ⟨n-1, Nat.sub_lt hn Nat.one_pos⟩ ∈ strip I b := Finset.mem_filter.mpr
        ⟨site_mem_sites .., Or.inr ⟨h, by simp [Interval.site]; omega⟩⟩
      exact fun j hj P => ((supportedOn_siteOp hm _) j hj P).smul_right _
    · exact supportedOn_zero _
  convert supportedOn_neg (IntervalAverage.SupportedOn.add' hC hD) using 1
  abel

end Boundary
end ImbrieModel.LLAStep
