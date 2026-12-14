import imbrie.ConnectorGradedBridge
import imbrie.FrozenEpochTerminalLaw

/-! # The surrogate snapshot as banks, and the terminal certificate from an exact form

Second part of the bridge (`ConnectorGradedBridge.lean`). The terminal settlement
`FrozenEpoch.settle_banks` consumes a frame `U` and an exact form

    inEigenbasis U boxHam = bareDiagonal + D.total + P.total + R.total

with `D` real diagonal on short intervals, `P` Hermitian terms inside balls around marks, and
`R.Bounded 0 ε`. This file supplies, for the surrogate frame `psurFrame K`, at every sample:

* `atomBank`: the atoms as an interaction; real diagonal, on intervals, nonzero terms on at
  most `3·cut K` sites (`atomBank_real`, `atomBank_intervals`, `atomBank_short`);
* `rowBank`: the carried rows as an interaction on their intervals, with site mass at weight
  `0` at most `2·(7·sharperBase·θ)^(cut K)` (`rowBank_bounded`);
* `psurFrame_form`: `inEigenbasis (psurFrame K) boxHam = bareDiagonal + atomBank.total +
  (rowBank.total + arity tail + reserve)`;
* `certificate_of_split`: if `rowBank.total + arity tail + reserve = P.total + R.total` with
  `P` Hermitian and anchored at a mark set `M` within radius `r`, and `R.Bounded 0 ε`, then
  there is `V` with `TerminalCertificate γ ε o ω (paid r (3·cut K) M) (psurFrame K) V`.
  This is the whole input of `polynomial_terminal_frame_laws` apart from the hull law.
* `certificate_witness`: the hypotheses of `certificate_of_split` can hold at every sample
  (with no marks, one remainder term on the whole box and `ε` its norm; this shows the
  interfaces fit, not that `ε` is small).

For the reserve (`Exact.preserve`):

* `defectSum_expansion` (generic) and `genBank_newborn`: `f(ad_S)(X)` of an operator with an
  expansion anchored at a site keeps one, at the cost of twice the generator mass in weight;
  `defectSum_sum`: additivity over the defect terms;
* `carry`, `preserve_unroll`: the reserve is the sum over birth rotations of the newborn
  defects conjugated by the later rotations; `genBank_push`, `carry_expansion`: that
  conjugation keeps an anchored expansion, with total weight loss the sum of the generator
  masses (`carry_witness`).

Not here: that the defect term of a failed principal is supported near its interval and
small (so that it has an anchored expansion to start from), and the split of the transported
expansions into the anchored bank `P` and the remainder `R`. See `locality_bridge.md`.
-/

noncomputable section
open MBL Matrix NormedSpace Finset BoundedMBL.Interaction
open BoundedMBL (pad Interaction)
open BoundedMBL.Multiscale (Region Frame)
open MBL.Imbrie (inEigenbasis)
open scoped Matrix.Norms.L2Operator
namespace ImbrieModel.GraphRotation.ConnectorGraded.Bridge
open IntervalGraded (Reads)
open GraphPhysicalClasses
open ImbrieModel.GraphRotation.ConnectorGraded.TailBound
open ImbrieModel.GraphRotation.ConnectorGraded.Exact
open ImbrieModel.GraphRotation.ConnectorGraded.Prof
open ImbrieModel.GraphRotation.ConnectorGraded.Count
open ImbrieModel.GraphRotation.ConnectorGraded.CountSharper (sharperBase live_reading_card_sharper)
open ImbrieModel.Multiscale (FrozenEpoch.TerminalCertificate FrozenEpoch.settle_banks
  FiniteOrderSettlement.paid)

variable {L N : ℕ}

theorem diag_eq_op (E : Config L → ℝ) : diag E = op 0 E := by
  ext s t
  by_cases h : s = t
  · subst h
    simp [diag, op]
  · have h' : ¬ t = s := fun e => h e.symm
    simp [diag, op, h, h']

theorem seg_interval {l r : ℕ} {i j : Fin L} (hi : i ∈ (seg l r : Region L))
    (hj : j ∈ (seg l r : Region L)) : Finset.Icc i j ⊆ (seg l r : Region L) := by
  intro z hz
  obtain ⟨iz, zj⟩ := Finset.mem_Icc.mp hz
  have a := mem_seg.mp hi
  have b := mem_seg.mp hj
  have iz' : i.val ≤ z.val := iz
  have zj' : z.val ≤ j.val := zj
  exact mem_seg.mpr ⟨a.1.trans iz', zj'.trans b.2⟩

section Run
variable (η A : ℕ → ℝ) (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)

/-- The atoms of the surrogate snapshot at rotation `k`, each on its interval. -/
def atomBank (hA : ∀ j, 0 < A j) (k : ℕ) : Interaction L (cfamily L N k).atoms.Label where
  region Y := seg ((cfamily L N k).atomLeft Y) ((cfamily L N k).atomRight Y)
  term Y := diag ((psnap η A γ ω o L N k).atomRows Y)
  supported Y := by
    rw [diag_eq_op]
    exact op_supported (by intro x hx; simp [maskSites] at hx)
      ((psnap_good hA γ ω o L N k (η := η)).atomReads Y)

/-- The rows of the surrogate snapshot at rotation `k`, each on its interval. -/
def rowBank (hA : ∀ j, 0 < A j) (k : ℕ) : Interaction L (cfamily L N k).Label where
  region i := seg ((cfamily L N k).left i) ((cfamily L N k).right i)
  term i := op ((cfamily L N k).flip i) ((psnap η A γ ω o L N k).rows i)
  supported i :=
    have hG := psnap_good hA γ ω o L N k (η := η)
    op_supported ((sub_pad _ 1).trans (hG.buffer i)) (hG.reads i)

variable {η A γ ω o L N}

theorem atomBank_real (hA : ∀ j, 0 < A j) (k : ℕ) :
    (atomBank η A γ ω o L N hA k).RealDiagonal := by
  intro Y
  change diag _ = _
  ext s t
  by_cases h : s = t
  · subst h
    simp [atomBank, diag]
  · simp [diag, h]

theorem atomBank_intervals (hA : ∀ j, 0 < A j) (k : ℕ) :
    (atomBank η A γ ω o L N hA k).Intervals :=
  fun _ _ _ hi _ hj => seg_interval hi hj

/-- Nonzero atoms at rotation `k` occupy at most `3·cut k` sites. -/
theorem atomBank_short (hA : ∀ j, 0 < A j) (k : ℕ) (Y : (cfamily L N k).atoms.Label)
    (nz : (atomBank η A γ ω o L N hA k).term Y ≠ 0) :
    ((atomBank η A γ ω o L N hA k).region Y).card ≤ 3 * cut k := by
  have ne : ∃ t, (psnap η A γ ω o L N k).atomRows Y t ≠ 0 := by
    by_contra none
    apply nz
    have z : (psnap η A γ ω o L N k).atomRows Y = fun _ => 0 := by
      funext t
      by_contra h
      exact none ⟨t, h⟩
    change diag _ = 0
    rw [z]
    ext s t
    simp [diag]
  have span := (psnap_good hA γ ω o L N k (η := η)).atomSpan Y ne
  have deg := atom_degree_lt L N k Y
  have card := seg_card_le (L := L) ((cfamily L N k).atomLeft Y) ((cfamily L N k).atomRight Y)
  change (seg ((cfamily L N k).atomLeft Y) ((cfamily L N k).atomRight Y) : Region L).card ≤ _
  omega

theorem rowBank_total (hA : ∀ j, 0 < A j) (k : ℕ) :
    (rowBank η A γ ω o L N hA k).total =
      (cfamily L N k).total (psnap η A γ ω o L N k).rows := rfl

theorem rowBank_intervals (hA : ∀ j, 0 < A j) (k : ℕ) :
    (rowBank η A γ ω o L N hA k).Intervals :=
  fun _ _ _ hi _ hj => seg_interval hi hj

/-- **Site mass of the carried rows**, at every sample with `|transverse| ≤ 1`: at weight `0`
(the weight `settle_banks` asks of its remainder bank) at most `2·(7·sharperBase·θ)^(cut k)`. -/
theorem rowBank_bounded (hA : ∀ j, 0 < A j) {θ : ℝ} (hγ : |γ| ≤ θ)
    (hω : ∀ z, |transverse ω z| ≤ 1) (k : ℕ) (hθ : ∀ j < k, 2 * (3 * A j) ≤ θ)
    (small : 7 * sharperBase * θ ≤ 1/2) :
    (rowBank η A γ ω o L N hA k).Bounded 0 (2 * (7 * sharperBase * θ) ^ cut k) := by
  intro x
  let F := cfamily L N k
  have θ0 : 0 ≤ θ := (abs_nonneg γ).trans hγ
  have val := (prows_value (η := η) ω o L N hγ hω k hθ fun j _ => hA j).1
  have live := (psnap_live hA γ ω o L N k (η := η)).1
  let T : Finset F.Label := univ.filter fun i =>
    x ∈ (seg (F.left i) (F.right i) : Region L) ∧ ∃ t, (psnap η A γ ω o L N k).rows i t ≠ 0
  have term (i : F.Label) : (rowBank η A γ ω o L N hA k).weight 0 i ≤
      if ∃ t, (psnap η A γ ω o L N k).rows i t ≠ 0 then θ ^ F.degree i else 0 := by
    have e : (rowBank η A γ ω o L N hA k).weight 0 i =
        ‖op (F.flip i) ((psnap η A γ ω o L N k).rows i)‖ := by
      simp [Interaction.weight, rowBank, F]
    rw [e]
    split
    · exact op_norm_le _ _ (val i)
    · rename_i none
      exact op_norm_le _ _ fun s => by
        have z : (psnap η A γ ω o L N k).rows i s = 0 := by
          by_contra h
          exact none ⟨s, h⟩
        rw [z, abs_zero]
  have count (d : ℕ) : ((T.filter fun i => F.degree i = d).card : ℝ) ≤ 1 * (7 * sharperBase) ^ d := by
    rw [one_mul]
    refine le_trans ?_ (live_reading_card_sharper L N k d x.val)
    have sub : (T.filter fun i => F.degree i = d) ⊆ liveReading L N k d x.val := by
      intro i hi
      obtain ⟨hT, hd⟩ := mem_filter.mp hi
      obtain ⟨hx, ne⟩ := (mem_filter.mp hT).2
      have := mem_seg.mp hx
      classical
      simp only [liveReading, mem_filter, mem_univ, true_and]
      exact ⟨hd, live i ne, this.1, this.2⟩
    exact_mod_cast card_le_card sub
  have base : 0 ≤ 7 * sharperBase := by have := Sched.sharperBase_pos; positivity
  calc (∑ i, if x ∈ (rowBank η A γ ω o L N hA k).region i then
          (rowBank η A γ ω o L N hA k).weight 0 i else 0)
      ≤ ∑ i : F.Label, if x ∈ (seg (F.left i) (F.right i) : Region L) then
          (if ∃ t, (psnap η A γ ω o L N k).rows i t ≠ 0 then θ ^ F.degree i else 0) else 0 :=
        sum_le_sum fun i _ => by
          change (if x ∈ (seg (F.left i) (F.right i) : Region L) then
            (rowBank η A γ ω o L N hA k).weight 0 i else 0) ≤ _
          split
          · exact term i
          · exact le_rfl
    _ = ∑ i ∈ T, θ ^ F.degree i := by
        rw [← sum_filter, ← sum_filter, filter_filter]
    _ ≤ 1 * (2 * (7 * sharperBase * θ) ^ cut k) :=
        sum_by_degree T F.degree (cut k) θ0 base zero_le_one (fun i _ => clower L N k i) count small
    _ = _ := one_mul _

/-- **The exact form of the surrogate frame**, at every sample: bare diagonal, atoms, and
the three items that must be split into an anchored bank and a small remainder (carried
rows, arity tail, reserve). -/
theorem psurFrame_form (hA : ∀ j, 0 < A j) (k : ℕ) :
    inEigenbasis (psurFrame η A γ ω o L N k) (boxHam γ ω o L) =
      bareDiagonal ω o L + (atomBank η A γ ω o L N hA k).total +
        ((rowBank η A γ ω o L N hA k).total + (psnap η A γ ω o L N k).tail.value +
          preserve η A γ ω o L N k) := by
  rw [psurFrame_rotated, psurRotated_eq]
  have hG := psnap_good hA γ ω o L N k (η := η)
  have en : diag (psnap η A γ ω o L N k).energy =
      bareDiagonal ω o L + (atomBank η A γ ω o L N hA k).total := by
    ext s t
    by_cases h : s = t
    · subst h
      simp [diag, bareDiagonal, Interaction.total, atomBank, CState.energy, energyOf,
        Fintype.sum_option, CState.con, hG.bare, Matrix.sum_apply]
    · simp [diag, bareDiagonal, Interaction.total, atomBank, Matrix.sum_apply, h]
  change diag (psnap η A γ ω o L N k).energy +
      (cfamily L N k).total (psnap η A γ ω o L N k).rows +
      (psnap η A γ ω o L N k).tail.value + preserve η A γ ω o L N k = _
  rw [en, rowBank_total]
  abel

/-- **The terminal certificate from a split of the non-diagonal part.** `M` is the mark
set, `r` the radius of the anchored bank, `ε` the site mass of the remainder. -/
theorem certificate_of_split (hA : ∀ j, 0 < A j) (k : ℕ)
    (small : ∀ j < k, bridgeC * A j ≤ 1/2)
    (total : ∑ j ∈ range k, 4 * (bridgeC * A j) ^ cut j ≤ 1)
    {κ χ : Type} [Fintype κ] [Fintype χ] (M : Region L) (r : ℕ)
    (P : Interaction L κ) (R : Interaction L χ)
    (pending : ∀ j, (P.term j).IsHermitian)
    (anchors : ∀ j, P.term j ≠ 0 → ∃ i ∈ M, P.region j ⊆ ball i r)
    (split : (rowBank η A γ ω o L N hA k).total + (psnap η A γ ω o L N k).tail.value +
      preserve η A γ ω o L N k = P.total + R.total)
    {ε : ℝ} (ε0 : 0 ≤ ε) (bound : R.Bounded 0 ε) :
    ∃ V : Frame L, FrozenEpoch.TerminalCertificate γ ε o ω
      (FiniteOrderSettlement.paid r (3 * cut k) M) (psurFrame η A γ ω o L N k) V := by
  have form : inEigenbasis (psurFrame η A γ ω o L N k) (boxHam γ ω o L) =
      bareDiagonal ω o L + (atomBank η A γ ω o L N hA k).total + P.total + R.total := by
    rw [psurFrame_form hA k, split]
    abel
  obtain ⟨V, repair, _, box, comm⟩ := FrozenEpoch.settle_banks γ o ω M r (3 * cut k)
    (atomBank η A γ ω o L N hA k) P R (psurFrame η A γ ω o L N k) (atomBank_real hA k)
    (atomBank_intervals hA k) (atomBank_short hA k) pending anchors form ε0 bound
  exact ⟨V, ⟨psurFrame_tail hA k small total, repair, box, comm⟩⟩

end Run

/-! ## The newborn reserve `f(ad_S)(E)` of an anchored defect -/

section DefectExpansion
variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype ι] [Fintype κ] in
/-- Restated from `bounded_mbl/FrameProduct.lean`, where it is private. -/
private theorem anchored_nested' (B : Interaction L ι) {X : Interaction L κ} {i : Fin L}
    (root : X.Anchored i) (n : ℕ) : (nested B X n).Anchored i := by
  induction n with
  | zero => exact root
  | succ n ih =>
    intro ⟨x, y⟩ nz
    apply Finset.mem_union_right
    apply ih y
    intro z
    exact nz (by simp [nested, bracket, z])

/-- Restated from `bounded_mbl/FrameProduct.lean`, where it is private. -/
private theorem anchored_mass' {X : Interaction L κ} {i : Fin L} (root : X.Anchored i) (μ : ℝ) :
    totalMass X μ = siteMass X μ i := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases hi : i ∈ X.region x
  · simp [hi]
  have z : X.term x = 0 := by
    by_contra nz
    exact hi (root x nz)
  simp [Interaction.weight, z, hi]

/-- **The series `f(ad_S)(X) = ∑ ad_Sⁿ(X)/(n+1)!` keeps an anchored expansion**, with the
same mass, at the cost `2a` in weight when `S` is the total of an interaction on intervals
with site mass `a`. This is `ObservableExpansion.rotate` with the weights `1/(n+1)!` of
`Exact.defectSum` in place of `1/n!`. -/
theorem defectSum_expansion {i : Fin L} {μ b : ℝ} {X : Op L} (hx : ObservableExpansion i μ b X)
    (B : Interaction L ι) (ints : B.Intervals) {a : ℝ} (ha : 0 ≤ a)
    (room : 2*a ≤ μ) (hB : B.Bounded μ a) :
    ObservableExpansion i (μ-2*a) b (defectSum B.total X) := by
  obtain ⟨Y, eq, ib, root, hb⟩ := hx
  subst X
  let ν := μ-2*a
  let P (n : ℕ) := scaled ((n+1).factorial : ℝ)⁻¹ (nested B Y n)
  have ser : HasSum (fun n => (P n).total) (defectSum B.total Y.total) :=
    (defectSum_hasSum B.total Y.total).congr_fun fun n => by
      rw [ad_pow_total]
      simp [P, scaled_total]
  have pr (n : ℕ) : (P n).Anchored i := by
    intro x nz
    exact anchored_nested' B root n x (fun z => nz (by simp [P, scaled, z]))
  have zero (n : ℕ) (x) (he : (P n).region x = ∅) : (P n).term x = 0 := by
    by_contra nz
    have p := pr n x nz
    simp [he] at p
  let m (n : ℕ) := totalMass (nested B Y n) ν/n.factorial
  obtain ⟨summ, mass⟩ := conjugation_mass_transport B Y ha room hB
  have site (j : Fin L) (n : ℕ) : siteMass (P n) ν j ≤ m n := by
    rw [show siteMass (P n) ν j = ((n+1).factorial : ℝ)⁻¹*siteMass (nested B Y n) ν j from
      scaled_mass (by positivity) _ _ _]
    have s0 := siteMass_nonneg (nested B Y n) ν j
    have le : siteMass (nested B Y n) ν j ≤ totalMass (nested B Y n) ν := by
      apply Finset.sum_le_sum
      intro x _
      split_ifs
      · exact le_rfl
      · exact Interaction.weight_nonneg ..
    have inv : ((n+1).factorial : ℝ)⁻¹ ≤ (n.factorial : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))
    calc _ ≤ (n.factorial : ℝ)⁻¹ * totalMass (nested B Y n) ν :=
          mul_le_mul inv le s0 (by positivity)
      _ = m n := by simp only [m]; rw [div_eq_inv_mul]
  obtain ⟨R, rt, rb, reg, terms⟩ := resum (b := b) P (sub_nonneg.mpr room) ser zero (fun j => by
    have sm := Summable.of_nonneg_of_le (fun n => siteMass_nonneg (P n) ν j) (site j) summ
    exact ⟨sm, (sm.tsum_le_tsum (site j) summ).trans (mass.trans hb)⟩)
  have anchored : R.Anchored i := by
    intro S nz
    rw [reg]
    by_contra no
    apply nz
    rw [terms]
    have z (n : ℕ) : piece (P n) S = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      split_ifs with eq
      · by_contra ne
        exact no (eq ▸ pr n x ne)
      · rfl
    simp [z]
  exact ⟨R, rt, resum_intervals P (fun n => intervals_scaled (nested_intervals ints ib n) _) R
    reg terms, anchored, (anchored_mass' anchored ν).le.trans (rb i)⟩

/-- `f(ad_S)` is additive over a finite sum of defects. -/
theorem defectSum_sum {α : Type*} (S : Op L) (s : Finset α) (f : α → Op L) :
    defectSum S (∑ i ∈ s, f i) = ∑ i ∈ s, defectSum S (f i) := by
  have h := hasSum_sum (fun i (_ : i ∈ s) => defectSum_hasSum S (f i))
  refine (defectSum_hasSum S (∑ i ∈ s, f i)).unique (h.congr_fun fun n => ?_)
  rw [map_sum, Finset.smul_sum]

end DefectExpansion

section Newborn
variable {η A : ℕ → ℝ} {γ : ℝ} {ω : Disorder} {o : ℤ}

/-- **The newborn reserve of a defect term stays anchored**: `f(ad_{S_k})` of an operator
with an expansion anchored at `i` has one too, at the cost of the generator mass. -/
theorem genBank_newborn (hA : ∀ j, 0 < A j) (k : ℕ) (small : bridgeC * A k ≤ 1/2)
    {i : Fin L} {v b : ℝ} {X : Op L} (lo : 4 * (bridgeC * A k) ^ cut k ≤ v) (hi : v ≤ 2)
    (hx : ObservableExpansion i v b X) :
    ObservableExpansion i (v - 4 * (bridgeC * A k) ^ cut k) b
      (defectSum (psurGen η A γ ω o L N k) X) := by
  have x0 : 0 ≤ 2 * (bridgeC * A k) ^ cut k :=
    mul_nonneg zero_le_two (pow_nonneg (mul_nonneg bridgeC_pos.le (hA k).le) _)
  have step := defectSum_expansion hx (genBank η A γ ω o L N hA k) (genBank_intervals hA k) x0
    (by linarith) ((genBank_bounded hA k small).weaken hi)
  rw [genBank_total] at step
  rw [show v - 4 * (bridgeC * A k) ^ cut k = v - 2 * (2 * (bridgeC * A k) ^ cut k) by ring]
  exact step

end Newborn

/-! ## Transport of the reserve -/

section Reserve
variable (η A : ℕ → ℝ) (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)

/-- Conjugation by the surrogate rotations `m, m+1, …, m+n−1`, in that order. -/
def carry (m : ℕ) : ℕ → Op L → Op L
  | 0, X => X
  | n+1, X => exp (psurGen η A γ ω o L N (m+n)) * carry m n X * exp (-psurGen η A γ ω o L N (m+n))

variable {η A γ ω o L N}

theorem carry_sum {ι : Type*} (m n : ℕ) (s : Finset ι) (f : ι → Op L) :
    carry η A γ ω o L N m n (∑ i ∈ s, f i) = ∑ i ∈ s, carry η A γ ω o L N m n (f i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change _ * carry η A γ ω o L N m n (∑ i ∈ s, f i) * _ = ∑ i ∈ s, _ * carry η A γ ω o L N m n (f i) * _
    rw [ih, Finset.mul_sum, Finset.sum_mul]

/-- **The reserve is the sum of the transported newborn defects**, at every sample:
`Res_K = ∑_{k<K} e^{S_{K−1}}⋯e^{S_{k+1}} · f(ad_{S_k})(E_k) · e^{−S_{k+1}}⋯e^{−S_{K−1}}`. -/
theorem preserve_unroll (K : ℕ) :
    preserve η A γ ω o L N K =
      ∑ k ∈ range K, carry η A γ ω o L N (k+1) (K-1-k) (pdefect η A γ ω o L N k) := by
  induction K with
  | zero => simp [preserve_zero]
  | succ K ih =>
    rw [preserve_succ, ih, Finset.mul_sum, Finset.sum_mul, sum_range_succ]
    congr 1
    · refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.mp hk
      have e : K+1-1-k = (K-1-k)+1 := by omega
      have idx : k+1+(K-1-k) = K := by omega
      rw [e]
      change _ = exp (psurGen η A γ ω o L N (k+1+(K-1-k))) * _ *
        exp (-psurGen η A γ ω o L N (k+1+(K-1-k)))
      rw [idx]
    · have e : K+1-1-K = 0 := by omega
      rw [e]
      rfl

/-- **One surrogate rotation moves an anchored expansion by twice its generator mass**, in
the direction in which the reserve is conjugated. -/
theorem genBank_push (hA : ∀ j, 0 < A j) (k : ℕ) (small : bridgeC * A k ≤ 1/2)
    {i : Fin L} {v b : ℝ} {X : Op L} (lo : 4 * (bridgeC * A k) ^ cut k ≤ v) (hi : v ≤ 2)
    (hx : ObservableExpansion i v b X) :
    ObservableExpansion i (v - 4 * (bridgeC * A k) ^ cut k) b
      (exp (psurGen η A γ ω o L N k) * X * exp (-psurGen η A γ ω o L N k)) := by
  have x0 : 0 ≤ 2 * (bridgeC * A k) ^ cut k :=
    mul_nonneg zero_le_two (pow_nonneg (mul_nonneg bridgeC_pos.le (hA k).le) _)
  have step := hx.rotate (genBank η A γ ω o L N hA k) (genBank_intervals hA k) x0
    (by linarith) ((genBank_bounded hA k small).weaken hi)
  rw [genBank_total] at step
  rw [show v - 4 * (bridgeC * A k) ^ cut k = v - 2 * (2 * (bridgeC * A k) ^ cut k) by ring]
  exact step

/-- **Transport of an anchored expansion through later rotations.** An operator with an
expansion anchored at `i` keeps it, with the same mass, after the rotations `m, …, m+n−1`,
at the cost of their summed generator masses in weight. Applied to the newborn defect of a
failed principal anchored at `i`, this is the statement "the reserve stays near its mark". -/
theorem carry_expansion (hA : ∀ j, 0 < A j) (m n : ℕ)
    (small : ∀ j < n, bridgeC * A (m+j) ≤ 1/2) {i : Fin L} {v b : ℝ} {X : Op L} (hi : v ≤ 2)
    (lo : ∑ j ∈ range n, 4 * (bridgeC * A (m+j)) ^ cut (m+j) ≤ v)
    (hx : ObservableExpansion i v b X) :
    ObservableExpansion i (v - ∑ j ∈ range n, 4 * (bridgeC * A (m+j)) ^ cut (m+j)) b
      (carry η A γ ω o L N m n X) := by
  induction n with
  | zero => simpa [carry] using hx
  | succ n ih =>
    have term0 (j : ℕ) : 0 ≤ 4 * (bridgeC * A (m+j)) ^ cut (m+j) :=
      mul_nonneg (by norm_num) (pow_nonneg (mul_nonneg bridgeC_pos.le (hA _).le) _)
    have s0 : 0 ≤ ∑ j ∈ range n, 4 * (bridgeC * A (m+j)) ^ cut (m+j) :=
      sum_nonneg fun j _ => term0 j
    rw [sum_range_succ] at lo
    have old := ih (fun j hj => small j (by omega)) (by linarith [term0 n])
    have step := genBank_push (η := η) (γ := γ) (ω := ω) (o := o) (N := N) hA (m+n)
      (small n (by omega)) (by linarith) (by linarith) old
    rw [sum_range_succ, show ∀ x y z : ℝ, x - (y + z) = x - y - z by intros; ring]
    exact step

end Reserve

/-- **Witness for `carry_expansion`.** With constant caps `1/(8·bridgeC)`, a bare Pauli
operator conjugated by any stretch of surrogate rotations, at any sample, keeps an expansion
anchored at its site at weight `1`. -/
theorem carry_witness : ∃ A : ℕ → ℝ, (∀ j, 0 < A j) ∧
    ∀ (η : ℕ → ℝ) (γ : ℝ) (ω : Disorder) (o : ℤ) (L N m n : ℕ) (i : Fin L) (a : Fin 3),
      ObservableExpansion i 1 (Real.exp (2 * ((ball i 0).card : ℝ)) * ‖siteOp i (pauli a)‖)
        (carry η A γ ω o L N m n (siteOp i (pauli a))) := by
  have c0 := bridgeC_pos
  let A₀ : ℕ → ℝ := fun _ => 1 / (8 * bridgeC)
  have hA : ∀ j : ℕ, 0 < A₀ j := fun _ => by positivity
  refine ⟨A₀, hA, ?_⟩
  intro η γ ω o L N m n i a
  have val : bridgeC * (1 / (8 * bridgeC)) = 1/8 := by field_simp
  have base : ObservableExpansion i 2
      (Real.exp (2 * ((ball i 0).card : ℝ)) * ‖siteOp i (pauli a)‖) (siteOp i (pauli a)) :=
    observableExpansion_ball i 0 (by
      intro j hj P
      apply Anderson.siteOp_commute _ P (pauli a)
      rintro rfl
      simp [ball] at hj) 2
  have term0 (j : ℕ) : 0 ≤ 4 * (bridgeC * A₀ j) ^ cut j :=
    mul_nonneg (by norm_num) (pow_nonneg (mul_nonneg c0.le (hA j).le) _)
  have total : ∑ j ∈ range n, 4 * (bridgeC * A₀ (m+j)) ^ cut (m+j) ≤ 1 := by
    have shift := Finset.sum_Ico_eq_sum_range (fun j => 4 * (bridgeC * A₀ j) ^ cut j) m (m+n)
    rw [Nat.add_sub_cancel_left] at shift
    rw [← shift]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => term0 j).trans
      (budget_sum_le hA (m+n) fun j _ => val.le)
    exact mem_range.mpr (Finset.mem_Ico.mp hj).2
  exact (carry_expansion (η := η) (γ := γ) (ω := ω) (o := o) (N := N) hA m n
    (fun j _ => by change bridgeC * (1 / (8 * bridgeC)) ≤ 1/2; rw [val]; norm_num)
    le_rfl (total.trans (by norm_num)) base).weaken (by linarith)

/-- **The interfaces fit.** For constant caps `1/(8·bridgeC)`, at every sample, depth,
volume and arity, the hypotheses of `certificate_of_split` hold with no marks, one remainder
term on the whole box and `ε` its norm. Nothing is claimed about the size of `ε`. -/
theorem certificate_witness : ∃ A : ℕ → ℝ, (∀ j, 0 < A j) ∧
    ∀ (η : ℕ → ℝ) (γ : ℝ) (ω : Disorder) (o : ℤ) (L N k : ℕ), ∃ (ε : ℝ) (V : Frame L),
      FrozenEpoch.TerminalCertificate γ ε o ω
        (FiniteOrderSettlement.paid 0 (3 * cut k) (∅ : Region L)) (psurFrame η A γ ω o L N k) V := by
  have c0 := bridgeC_pos
  let A₀ : ℕ → ℝ := fun _ => 1 / (8 * bridgeC)
  have hA : ∀ j : ℕ, 0 < A₀ j := fun _ => by positivity
  refine ⟨A₀, hA, ?_⟩
  intro η γ ω o L N k
  have val : bridgeC * (1 / (8 * bridgeC)) = 1/8 := by field_simp
  let rest : Op L := (rowBank η A₀ γ ω o L N hA k).total + (psnap η A₀ γ ω o L N k).tail.value +
    preserve η A₀ γ ω o L N k
  let P : Interaction L Empty :=
    { region := fun _ => ∅, term := fun _ => 0, supported := fun _ _ _ _ => Commute.zero_right _ }
  let R : Interaction L Unit :=
    { region := fun _ => univ, term := fun _ => rest,
      supported := fun _ j hj => absurd (mem_univ j) hj }
  have bound : R.Bounded 0 ‖rest‖ := by
    intro i
    simp [R, Interaction.weight]
  obtain ⟨V, cert⟩ := certificate_of_split (η := η) (γ := γ) (ω := ω) (o := o) (N := N) hA k
    (fun j _ => by change bridgeC * (1 / (8 * bridgeC)) ≤ 1/2; rw [val]; norm_num)
    (budget_sum_le hA k fun j _ => val.le) (∅ : Region L) 0 P R
    (fun j => j.elim) (fun j => j.elim) (by simp [P, R, Interaction.total, rest])
    (norm_nonneg rest) bound
  exact ⟨‖rest‖, V, cert⟩

end ImbrieModel.GraphRotation.ConnectorGraded.Bridge
