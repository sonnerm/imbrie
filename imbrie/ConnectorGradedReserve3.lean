import imbrie.ConnectorGradedReserve2
import imbrie.ConnectorGradedProfileTailUnitary

/-! # The reserve of the connector-graded surrogate: the split and the certificate

Third part (see `ConnectorGradedReserve.lean`, `ConnectorGradedReserve2.lean` and
`reserve_split.md`).

* `marks K`: the anchors of the principals of the rotations `k < K` with a nonzero defect row.
  With canonical caps every mark is a root floor failure (`marks_rootFail`).
* `reserve_split`: at every sample with the three streams bounded by one, under per-rotation
  smallness of the caps, the reserve `preserve K` is `P.total + R.total` with `P` Hermitian
  and anchored at `marks K` within any radius `r`, and
  `R.Bounded 0 ((2r+5)·e^(−(r+2))·resMass θ A K)`; `resMass_le`: `resMass θ A K ≤ 62` for
  every depth `K`.
* `certificate_of_reserve`: the terminal certificate of `psurFrame K` with hulls
  `paid r (3·cut K) (marks K)` and
  `ε = 2·(7·sharperBase·θ)^(cut K) + ‖arity tail‖ + (2r+5)·e^(−(r+2))·resMass θ A K`.
  The arity tail enters as one term on the whole box, with its global norm.
* `certificate_witness_reserve`: the hypotheses hold for an explicit `θ` and constant caps.
* `defect_sample`: a sample with nonzero defect rows at rotation `0` (every principal is
  failed, the mark set of depth `1` is the whole box).
-/

noncomputable section
open MBL Matrix NormedSpace Finset BoundedMBL.Interaction
open BoundedMBL (pad Interaction)
open BoundedMBL.Multiscale (Region Frame)
open scoped Matrix.Norms.L2Operator
namespace ImbrieModel.GraphRotation.ConnectorGraded.Reserve
open GraphPhysicalClasses
open ImbrieModel.GraphRotation.ConnectorGraded.TailBound
open ImbrieModel.GraphRotation.ConnectorGraded.Exact
open ImbrieModel.GraphRotation.ConnectorGraded.Prof
open ImbrieModel.GraphRotation.ConnectorGraded.Bridge
open ImbrieModel.GraphRotation.ConnectorGraded.Count
open ImbrieModel.GraphRotation.ConnectorGraded.CountSharper (sharperBase one_le_sharperBase)
open ImbrieModel.Multiscale (FrozenEpoch.TerminalCertificate FiniteOrderSettlement.paid)

variable {L N : ℕ}

/-- **One term on an interval through `i` is an expansion anchored at `i`.** -/
theorem expansion_single {S : Region L} {i : Fin L} {T : Op L} (supp : MFI.SupportedOn S T)
    (ints : ∀ a ∈ S, ∀ b ∈ S, Finset.Icc a b ⊆ S) (hi : i ∈ S) (μ : ℝ) {b : ℝ}
    (hb : Real.exp (μ * S.card) * ‖T‖ ≤ b) : ObservableExpansion i μ b T := by
  let B : Interaction L (Finset (Fin L)) := {
    region := fun _ => S
    term := fun R => if R = ∅ then T else 0
    supported := fun R => by
      split_ifs <;> first | exact supp | exact fun _ _ _ => Commute.zero_right _ }
  refine ⟨B, by simp [B, total], fun _ _ => ints, fun _ _ => hi, ?_⟩
  unfold totalMass
  rw [Finset.sum_eq_single ∅]
  · simpa [B, Interaction.weight] using hb
  · intro R _ ne
    simp [B, Interaction.weight, ne]
  · simp

theorem pieceRegion_interval (k : ℕ) (p : Piece L N k) :
    ∀ a ∈ pieceRegion L N k p, ∀ b ∈ pieceRegion L N k p,
      Finset.Icc a b ⊆ pieceRegion L N k p := by
  rcases p with i | q
  · exact fun a ha b hb => Bridge.seg_interval ha hb
  · exact fun a ha b hb => Bridge.seg_interval ha hb

theorem bridgeC_le_resC : bridgeC ≤ resC := by
  unfold bridgeC resC
  have e : Real.exp 6 ≤ Real.exp 18 := Real.exp_le_exp.mpr (by norm_num)
  have s := shellBase_pos
  have e0 := Real.exp_pos 6
  nlinarith [mul_le_mul_of_nonneg_right e s.le, mul_pos e0 s]

section Run
variable (η A : ℕ → ℝ) (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)

theorem carry_zero (m n : ℕ) : carry η A γ ω o L N m n 0 = 0 := by
  simpa using carry_sum (η := η) (A := A) (γ := γ) (ω := ω) (o := o) (L := L) (N := N) m n
    (∅ : Finset Unit) (fun _ => (0 : Op L))

open Classical in
/-- **The mark set of depth `K`**: the anchors of the principals of the rotations `k < K`
with a nonzero defect row. Empty at a sample where no surrogate floor fails. -/
def marks (K : ℕ) : Region L :=
  univ.filter fun y => ∃ k < K, ∃ i : Principal (cfamily L N k) (cut (k+1)),
    Count.anchor L N k i.val = y ∧ Bad η A γ ω o L N k i

/-- The bound for the mass of the reserve anchored at one site, all rotations `k < K`. -/
def resMass (θ : ℝ) (A : ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ range K, (2 * (7 * sharperBase * (Real.exp 6 * θ)) ^ cut k + 60 * (resC * A k) ^ cut k)

variable {η A γ ω o L N}

theorem mem_marks {K : ℕ} {y : Fin L} : y ∈ marks η A γ ω o L N K ↔
    ∃ k < K, ∃ i : Principal (cfamily L N k) (cut (k+1)),
      Count.anchor L N k i.val = y ∧ Bad η A γ ω o L N k i := by
  unfold marks
  simp only [mem_filter, mem_univ, true_and]

theorem resMass_nonneg {θ : ℝ} (θ0 : 0 ≤ θ) (hA : ∀ j, 0 < A j) (K : ℕ) : 0 ≤ resMass θ A K := by
  have s := one_le_sharperBase
  have c := resC_pos
  exact sum_nonneg fun k _ => by have := (hA k).le; positivity

/-- **The mass per anchor does not grow with the depth**: at most `62`. -/
theorem resMass_le {θ : ℝ} (θ0 : 0 ≤ θ) (hA : ∀ j, 0 < A j) (K : ℕ)
    (small : 7 * sharperBase * (Real.exp 6 * θ) ≤ 1/2) (smallA : ∀ j < K, resC * A j ≤ 1/2) :
    resMass θ A K ≤ 62 := by
  have s := one_le_sharperBase
  have c := resC_pos
  have x0 : 0 ≤ 7 * sharperBase * (Real.exp 6 * θ) := by positivity
  have each (k : ℕ) (hk : k ∈ range K) :
      2 * (7 * sharperBase * (Real.exp 6 * θ)) ^ cut k + 60 * (resC * A k) ^ cut k ≤
        62 * (1/2 : ℝ) ^ (k+1) := by
    have y0 : 0 ≤ resC * A k := by have := (hA k).le; positivity
    have a : (7 * sharperBase * (Real.exp 6 * θ)) ^ cut k ≤ (1/2 : ℝ) ^ (k+1) :=
      (pow_le_pow_left₀ x0 small _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (succ_le_cut k))
    have b : (resC * A k) ^ cut k ≤ (1/2 : ℝ) ^ (k+1) :=
      (pow_le_pow_left₀ y0 (smallA k (mem_range.mp hk)) _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (succ_le_cut k))
    linarith
  refine (sum_le_sum each).trans ?_
  rw [← mul_sum]
  have geo : ∑ k ∈ range K, (1/2 : ℝ) ^ (k+1) = (1/2) * ∑ k ∈ range K, (1/2 : ℝ) ^ k := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by rw [pow_succ]; ring
  rw [geo]
  have := sum_geometric_two_le K
  linarith

/-- **R2. The split of the reserve**, at every sample with the three disorder streams bounded
by one. `P` is Hermitian and anchored at the marks within radius `r`; the site mass of `R` at
weight `0` is `(2r+5)·e^(−(r+2))·resMass`, uniformly in the volume, the arity, the number of
marks and (by `resMass_le`) the depth. -/
theorem reserve_split (hA : ∀ j, 0 < A j) {θ : ℝ} (hγ : |γ| ≤ θ)
    (hω : ∀ z, |transverse ω z| ≤ 1) (fields : ∀ x : ℤ, |field ω x| ≤ 1)
    (bonds : ∀ x : ℤ, |bond ω x| ≤ 1) (K : ℕ) (hθ : ∀ j < K, 2 * (3 * A j) ≤ θ)
    (small : 7 * sharperBase * (Real.exp 6 * θ) ≤ 1/2) (smallA : ∀ j < K, resC * A j ≤ 1/2)
    (budget : ∑ j ∈ range K, 4 * (bridgeC * A j) ^ cut j ≤ 1) (r : ℕ) :
    ∃ P R : Interaction L (((k : Fin K) × Piece L N k) × Finset (Fin L)),
      P.total + R.total = preserve η A γ ω o L N K ∧ (∀ c, (P.term c).IsHermitian) ∧
      (∀ c, P.term c ≠ 0 → ∃ i ∈ marks η A γ ω o L N K, P.region c ⊆ ball i r) ∧
      R.Bounded 0 ((2 * (r : ℝ) + 5) * Real.exp (-((r : ℝ) + 2)) * resMass θ A K) := by
  classical
  let J := (k : Fin K) × Piece L N k
  let T (j : J) : Op L := if Bad η A γ ω o L N j.1 (owner L N j.1 j.2) then
    (defBank η A γ ω o L N hA j.1).term j.2 else 0
  let X (j : J) : Op L := carry η A γ ω o L N (j.1+1) (K-1-j.1)
    (defectSum (psurGen η A γ ω o L N j.1) (T j))
  let z (j : J) : Fin L := Count.anchor L N j.1 (owner L N j.1 j.2).val
  let b (j : J) : ℝ := (defBank η A γ ω o L N hA j.1).weight 2 j.2
  have smallB (j : ℕ) (hj : j < K) : bridgeC * A j ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right bridgeC_le_resC (hA j).le).trans (smallA j hj)
  have f0 (j : ℕ) : 0 ≤ 4 * (bridgeC * A j) ^ cut j :=
    mul_nonneg (by norm_num) (pow_nonneg (mul_nonneg bridgeC_pos.le (hA j).le) _)
  have hT (j : J) : star (T j) = T j := by
    simp only [T]
    split
    · exact piece_herm hA j.1 j.2
    · exact star_zero _
  have herm (j : J) : (X j).IsHermitian :=
    carry_herm η A γ ω o L N _ _ (defectSum_herm (psurGen_skew η A γ ω o L N j.1) (hT j))
  have mk (j : J) (nz : X j ≠ 0) : z j ∈ marks η A γ ω o L N K := by
    have bad : Bad η A γ ω o L N j.1 (owner L N j.1 j.2) := by
      by_contra no
      apply nz
      have e : T j = 0 := ite_neg' no _ _
      simp only [X]
      rw [e, defectSum_zero, carry_zero]
    exact mem_marks.mpr ⟨j.1, j.1.isLt, owner L N j.1 j.2, rfl, bad⟩
  have expn (j : J) : ObservableExpansion (z j) 1 (b j) (X j) := by
    obtain ⟨k, p⟩ := j
    have kK : (k : ℕ) < K := k.isLt
    have supp : MFI.SupportedOn (pieceRegion L N k p) (T ⟨k, p⟩) := by
      simp only [T]
      split
      · exact (defBank η A γ ω o L N hA k).supported p
      · exact fun _ _ _ => Commute.zero_right _
    have hb : Real.exp (2 * ((pieceRegion L N k p).card : ℝ)) * ‖T ⟨k, p⟩‖ ≤
        (defBank η A γ ω o L N hA k).weight 2 p := by
      simp only [T]
      split
      · exact le_rfl
      · rw [norm_zero, mul_zero]
        exact Interaction.weight_nonneg ..
    have base : ObservableExpansion (Count.anchor L N k (owner L N k p).val) 2
        ((defBank η A γ ω o L N hA k).weight 2 p) (T ⟨k, p⟩) :=
      expansion_single supp (pieceRegion_interval k p) (anchor_region k p) 2 hb
    have splitB : ∑ j ∈ range K, 4 * (bridgeC * A j) ^ cut j =
        ∑ j ∈ range (k+1), 4 * (bridgeC * A j) ^ cut j +
          ∑ j ∈ range (K-1-k), 4 * (bridgeC * A (k+1+j)) ^ cut (k+1+j) := by
      rw [← sum_range_add]
      congr 2
      omega
    have first : 4 * (bridgeC * A k) ^ cut k ≤ ∑ j ∈ range (k+1), 4 * (bridgeC * A j) ^ cut j :=
      single_le_sum (f := fun j => 4 * (bridgeC * A j) ^ cut j) (fun j _ => f0 j)
        (mem_range.mpr (Nat.lt_succ_self k))
    have later0 : 0 ≤ ∑ j ∈ range (K-1-k), 4 * (bridgeC * A (k+1+j)) ^ cut (k+1+j) :=
      sum_nonneg fun j _ => f0 _
    have born := genBank_newborn (η := η) (γ := γ) (ω := ω) (o := o) (N := N) hA k
      (smallB k kK) (by linarith) le_rfl base
    have moved := carry_expansion (η := η) (γ := γ) (ω := ω) (o := o) (N := N) hA (k+1) (K-1-k)
      (fun j hj => smallB (k+1+j) (by omega)) (by linarith [f0 k]) (by linarith) born
    exact moved.weaken (by linarith)
  have mult (y : Fin L) : (∑ j, if z j = y then b j else 0) ≤ resMass θ A K := by
    rw [Fintype.sum_sigma]
    unfold resMass
    rw [← Fin.sum_univ_eq_sum_range
      (fun k => 2 * (7 * sharperBase * (Real.exp 6 * θ)) ^ cut k + 60 * (resC * A k) ^ cut k) K]
    refine sum_le_sum fun k _ => ?_
    refine le_trans (sum_le_sum fun p _ => ?_)
      (defBank_anchor_mass (η := η) (o := o) hA hγ hω fields bonds k (fun j hj => hθ j (by omega)) small
        (smallA k k.isLt) y)
    by_cases h : Count.anchor L N k (owner L N k p).val = y
    · exact (ite_pos' h _ _).le.trans (ite_pos' h _ _).ge
    · exact (ite_neg' h _ _).le.trans (ite_neg' h _ _).ge
  obtain ⟨P, R, tot, hP, anch, bd⟩ :=
    anchored_split z b X (marks η A γ ω o L N K) r herm mk expn mult
  refine ⟨P, R, ?_, hP, anch, bd⟩
  rw [tot, preserve_unroll,
    ← Fin.sum_univ_eq_sum_range
      (fun k => carry η A γ ω o L N (k+1) (K-1-k) (pdefect η A γ ω o L N k)) K,
    Fintype.sum_sigma]
  refine sum_congr rfl fun k _ => ?_
  unfold pdefect
  rw [defect_pieces hA k, defectSum_sum, carry_sum]

/-- **With canonical caps every mark is a root floor failure** of some rotation below the
depth, the event priced by `Bridge.law_root_marks`. -/
theorem marks_rootFail {η : ℕ → ℝ} (hη : ∀ j, 0 < η j) (hη1 : ∀ j, η j ≤ 1) {γ : ℝ} (hγ : γ ≠ 0)
    {ω : Disorder} (hω : ∀ z, |transverse ω z| ≤ 1) {o : ℤ} (K : ℕ) (y : Fin L)
    (hy : y ∈ marks η (canonCap η γ) γ ω o L N K) :
    ∃ k < K, ω ∈ PRootFail η (canonCap η γ) γ o L N k y := by
  obtain ⟨k, hk, i, an, t, ne⟩ := mem_marks.mp hy
  exact ⟨k, hk, i, an, defect_mark hη hη1 hγ hω L N k i t ne⟩

/-- **The terminal certificate of the surrogate frame from the reserve split.** Hulls: the
marks padded by `r + 3·cut K`. Remainder: carried rows, arity tail (one term on the whole
box, entering with its norm), and the far part of the reserve. -/
theorem certificate_of_reserve (hA : ∀ j, 0 < A j) {θ : ℝ} (hγ : |γ| ≤ θ)
    (hω : ∀ z, |transverse ω z| ≤ 1) (fields : ∀ x : ℤ, |field ω x| ≤ 1)
    (bonds : ∀ x : ℤ, |bond ω x| ≤ 1) (K : ℕ) (hθ : ∀ j < K, 2 * (3 * A j) ≤ θ)
    (small : 7 * sharperBase * (Real.exp 6 * θ) ≤ 1/2) (smallA : ∀ j < K, resC * A j ≤ 1/2)
    (budget : ∑ j ∈ range K, 4 * (bridgeC * A j) ^ cut j ≤ 1) (r : ℕ) :
    ∃ V : Frame L, FrozenEpoch.TerminalCertificate γ
      (2 * (7 * sharperBase * θ) ^ cut K + ‖(psnap η A γ ω o L N K).tail.value‖ +
        (2 * (r : ℝ) + 5) * Real.exp (-((r : ℝ) + 2)) * resMass θ A K) o ω
      (FiniteOrderSettlement.paid r (3 * cut K) (marks η A γ ω o L N K))
      (psurFrame η A γ ω o L N K) V := by
  have θ0 : 0 ≤ θ := (abs_nonneg γ).trans hγ
  have s1 := one_le_sharperBase
  have K0 : 0 ≤ 7 * sharperBase := by linarith
  have e6 : (1:ℝ) ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
  have small' : 7 * sharperBase * θ ≤ 1/2 :=
    le_trans (mul_le_mul_of_nonneg_left (by nlinarith) K0) small
  have smallB (j : ℕ) (hj : j < K) : bridgeC * A j ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right bridgeC_le_resC (hA j).le).trans (smallA j hj)
  obtain ⟨P, R₀, tot, hP, anch, bd⟩ := reserve_split (η := η) (o := o) (N := N) hA hγ hω fields
    bonds K hθ small smallA budget r
  let tailI : Interaction L Unit :=
    { region := fun _ => univ, term := fun _ => (psnap η A γ ω o L N K).tail.value,
      supported := fun _ j hj => absurd (mem_univ j) hj }
  have tb : tailI.Bounded 0 ‖(psnap η A γ ω o L N K).tail.value‖ := by
    intro i
    simp [tailI, Interaction.weight]
  have bound := bounded_append (bounded_append
    (rowBank_bounded (η := η) (o := o) (N := N) hA hγ hω K hθ small') tb) bd
  refine certificate_of_split hA K smallB budget (marks η A γ ω o L N K) r P
    (((rowBank η A γ ω o L N hA K).append tailI).append R₀) hP anch ?_ ?_ bound
  · rw [append_total, append_total, ← tot]
    have e : tailI.total = (psnap η A γ ω o L N K).tail.value := by simp [tailI, total]
    rw [e]
    abel
  · have := resMass_nonneg θ0 hA K
    positivity

end Run

/-- A certificate with a larger error. -/
theorem certificate_mono {γ ε ε' : ℝ} {o : ℤ} {ω : Disorder}
    {H : BoundedMBL.Multiscale.Hulls L} {U V : Frame L} (h : ε ≤ ε')
    (cert : FrozenEpoch.TerminalCertificate γ ε o ω H U V) :
    FrozenEpoch.TerminalCertificate γ ε' o ω H U V :=
  ⟨cert.incoming, cert.repair,
    by
      obtain ⟨D, hD, bd⟩ := cert.box
      exact ⟨D, hD, bd.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg L))⟩,
    fun i m hm => (cert.localBound i m hm).trans
      (mul_le_mul_of_nonneg_left h (by positivity))⟩

/-- **The certificate with every term of `ε` explicit.** The arity tail is bounded by the
global estimate `TailBound.psnap_tail_norm_unitary` (which carries a factor `L`, and the
arity in the exponent), the mass per anchor by `62`. No hypothesis beyond those of
`certificate_of_reserve`. -/
theorem certificate_of_reserve_explicit {η A : ℕ → ℝ} {γ : ℝ} {ω : Disorder} {o : ℤ}
    (hA : ∀ j, 0 < A j) {θ : ℝ} (hγ : |γ| ≤ θ)
    (hω : ∀ z, |transverse ω z| ≤ 1) (fields : ∀ x : ℤ, |field ω x| ≤ 1)
    (bonds : ∀ x : ℤ, |bond ω x| ≤ 1) (K : ℕ) (hθ : ∀ j < K, 2 * (3 * A j) ≤ θ)
    (small : 7 * sharperBase * (Real.exp 6 * θ) ≤ 1/2) (smallA : ∀ j < K, resC * A j ≤ 1/2)
    (budget : ∑ j ∈ range K, 4 * (bridgeC * A j) ^ cut j ≤ 1) (r : ℕ) :
    ∃ V : Frame L, FrozenEpoch.TerminalCertificate γ
      (2 * (7 * sharperBase * θ) ^ cut K + ∑ j ∈ range K, pb A L N j +
        62 * ((2 * (r : ℝ) + 5) * Real.exp (-((r : ℝ) + 2)))) o ω
      (FiniteOrderSettlement.paid r (3 * cut K) (marks η A γ ω o L N K))
      (psurFrame η A γ ω o L N K) V := by
  have θ0 : 0 ≤ θ := (abs_nonneg γ).trans hγ
  have s1 := one_le_sharperBase
  have sh := shellBase_pos
  have e36 : Real.exp 3 ≤ Real.exp 6 := Real.exp_le_exp.mpr (by norm_num)
  have hθs : Real.exp 3 * sharperBase * θ ≤ 1/2 := by
    refine le_trans ?_ small
    nlinarith [mul_nonneg (mul_nonneg (zero_le_one.trans s1) θ0) (sub_nonneg.mpr e36),
      mul_nonneg (mul_nonneg (zero_le_one.trans s1) θ0) (Real.exp_pos 6).le]
  have e18 : 2 * Real.exp 3 ≤ Real.exp 18 := by
    have split : Real.exp 18 = Real.exp 3 * Real.exp 15 := by
      rw [← Real.exp_add]
      norm_num
    rw [split]
    nlinarith [Real.add_one_le_exp (15:ℝ), Real.exp_pos 3]
  have hAs (j : ℕ) (hj : j < K) : tailC * A j ≤ 1/4 := by
    have h := smallA j hj
    have a0 := (hA j).le
    have le : tailC ≤ resC / 2 := by
      unfold tailC resC
      nlinarith [mul_le_mul_of_nonneg_right e18 sh.le]
    nlinarith [mul_le_mul_of_nonneg_right le a0]
  obtain ⟨V, cert⟩ := certificate_of_reserve (η := η) (o := o) (L := L) (N := N) hA hγ hω fields
    bonds K hθ small smallA budget r
  have tail := psnap_tail_norm_unitary (η := η) (o := o) (L := L) (N := N) hγ hω hA K hθ hθs hAs
  have le := resMass_le θ0 hA K small smallA
  have E0 : 0 ≤ (2 * (r : ℝ) + 5) * Real.exp (-((r : ℝ) + 2)) := by positivity
  have mono := mul_le_mul_of_nonneg_left le E0
  exact ⟨V, certificate_mono (by linarith) cert⟩

/-! ## The hypotheses can hold -/

/-- **Witness and corollary.** There are `θ > 0` and constant positive caps such that for
every coupling `|γ| ≤ θ`, every sample with the three streams bounded by one, every origin,
volume, arity, depth `K` and radius `r`, the surrogate frame has a terminal certificate with
hulls around the marks and
`ε = 2·(7·sharperBase·θ)^(cut K) + ‖arity tail‖ + 62·(2r+5)·e^(−(r+2))`. -/
theorem certificate_witness_reserve : ∃ (θ : ℝ) (A : ℕ → ℝ), 0 < θ ∧ (∀ j, 0 < A j) ∧
    ∀ (η : ℕ → ℝ) (γ : ℝ), |γ| ≤ θ → ∀ (ω : Disorder), (∀ z, |transverse ω z| ≤ 1) →
      (∀ x : ℤ, |field ω x| ≤ 1) → (∀ x : ℤ, |bond ω x| ≤ 1) → ∀ (o : ℤ) (L N K r : ℕ),
      ∃ V : Frame L, FrozenEpoch.TerminalCertificate γ
        (2 * (7 * sharperBase * θ) ^ cut K + ‖(psnap η A γ ω o L N K).tail.value‖ +
          (2 * (r : ℝ) + 5) * Real.exp (-((r : ℝ) + 2)) * 62) o ω
        (FiniteOrderSettlement.paid r (3 * cut K) (marks η A γ ω o L N K))
        (psurFrame η A γ ω o L N K) V := by
  have s1 := one_le_sharperBase
  have c0 := resC_pos
  have b0 := bridgeC_pos
  have e0 := Real.exp_pos 6
  let θ : ℝ := 1 / (14 * sharperBase * Real.exp 6)
  have θpos : 0 < θ := by positivity
  let a : ℝ := min (θ / 6) (1 / (8 * resC))
  have apos : 0 < a := lt_min (by positivity) (by positivity)
  have hA : ∀ j : ℕ, 0 < (fun _ : ℕ => a) j := fun _ => apos
  have small : 7 * sharperBase * (Real.exp 6 * θ) ≤ 1/2 := by
    have e : 7 * sharperBase * (Real.exp 6 * θ) = 1/2 := by
      simp only [θ]
      field_simp
      ring
    exact e.le
  have aθ : 2 * (3 * a) ≤ θ := by
    have := min_le_left (θ / 6) (1 / (8 * resC))
    linarith
  have aC : resC * a ≤ 1/8 := by
    have h := min_le_right (θ / 6) (1 / (8 * resC))
    calc resC * a ≤ resC * (1 / (8 * resC)) := mul_le_mul_of_nonneg_left h c0.le
      _ = 1/8 := by field_simp
  have aB : bridgeC * a ≤ 1/8 := (mul_le_mul_of_nonneg_right bridgeC_le_resC apos.le).trans aC
  refine ⟨θ, fun _ => a, θpos, hA, ?_⟩
  intro η γ hγ ω hω fields bonds o L N K r
  obtain ⟨V, cert⟩ := certificate_of_reserve (η := η) (o := o) (L := L) (N := N) hA hγ hω fields
    bonds K (fun _ _ => aθ) small (fun _ _ => aC.trans (by norm_num))
    (budget_sum_le hA K fun _ _ => aB) r
  have le := resMass_le θpos.le hA K small (fun _ _ => aC.trans (by norm_num))
  have E0 : 0 ≤ (2 * (r : ℝ) + 5) * Real.exp (-((r : ℝ) + 2)) := by positivity
  have mono := mul_le_mul_of_nonneg_left le E0
  exact ⟨V, ⟨cert.incoming, cert.repair,
    by
      obtain ⟨D, hD, bd⟩ := cert.box
      exact ⟨D, hD, bd.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg L))⟩,
    fun i m hm => (cert.localBound i m hm).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))⟩⟩

/-! ## A sample with a nonzero defect -/

/-- The sample with no field, no bond and transverse field one at every site. -/
def flatSample : Disorder := (fun _ => 0, (fun _ => 1, fun _ => 0))

/-- **A nonzero defect.** At the flat sample the bare gap of every flip vanishes, so at
rotation `0` every defect row equals its numerator `γ`: for every profile, origin, volume and
arity. (All window divisors vanish, the floored shells are zero, the rotation is the
identity and the whole transverse term goes to the reserve.) -/
theorem defect_sample (η A : ℕ → ℝ) (γ : ℝ) (o : ℤ) (L N : ℕ)
    (i : Principal (cfamily L N 0) (cut (0+1))) (t : Config L) :
    defectRows (cfamily L N 0) (cut (0+1)) (psnap η A γ flatSample o L N 0)
      (pcappedShell (η 0) (A 0) (cfamily L N 0) (cut (0+1)) (psnap η A γ flatSample o L N 0))
      i t = γ := by
  have g0 : gap (psnap η A γ flatSample o L N 0).energy ((cfamily L N 0).flip i.val) t = 0 := by
    rw [gap_energy_sum, Fintype.sum_option]
    have bare : gap ((psnap η A γ flatSample o L N 0).con none) ((cfamily L N 0).flip i.val) t
        = 0 := by
      change gap (bareEnergy flatSample o) _ t = 0
      simp [gap, bareEnergy, field, bond, flatSample]
    rw [bare, zero_add]
    exact Finset.sum_eq_zero fun Y _ => Empty.elim (Y : Empty)
  unfold defectRows
  rw [g0, zero_mul, sub_zero]
  change γ * transverse flatSample _ = γ
  simp [transverse, flatSample]

/-- **At the flat sample with `γ ≠ 0` every site is a mark of depth one.** -/
theorem defect_sample_marks (η A : ℕ → ℝ) {γ : ℝ} (hγ : γ ≠ 0) (o : ℤ) (L N : ℕ) :
    marks η A γ flatSample o L N 1 = univ := by
  ext y
  simp only [mem_univ, iff_true]
  have acc : accepted (cfamily L N 0).toFamily (cut (0+1)) (y : Fin L) := by
    refine ⟨?_, ?_⟩
    · change 1 < cut 1
      rw [first_cuts.2.1]
      norm_num
    · intro h
      have := congrFun h y
      change (Pi.single y 1 : Config L) y = 0 at this
      simp at this
  refine mem_marks.mpr ⟨0, Nat.zero_lt_one, ⟨y, acc⟩, rfl, (fun _ => 0), ?_⟩
  exact (defect_sample η A γ o L N ⟨y, acc⟩ (fun _ => 0)).trans_ne hγ

end ImbrieModel.GraphRotation.ConnectorGraded.Reserve
