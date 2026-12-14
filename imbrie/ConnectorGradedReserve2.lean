import imbrie.ConnectorGradedReserve

/-! # The reserve of the connector-graded surrogate: the defect pieces and the split

Second part (see `ConnectorGradedReserve.lean` and `reserve_split.md`).

**R1, as it is true.** The defect row of a principal `i` of rotation `k`,
`E_i = b_i − gap_i · ∑_σ g⟨i,σ⟩`, is *not* local and *not* small: the sum runs over all shells
of `i`, whose windows reach to the ends of the box, and on a failed principal there is no
cancellation between `b_i` and the shells. What is true: `op(a_i, E_i)` is the sum of the
*pieces*

* `op(a_i, b_i)` on the interval of `i`, of norm `≤ θ^deg i`;
* `op(a_i, −gap_i · g⟨i,σ⟩)` for each shell `σ`, on the window of `σ` widened by `3·cut k`
  on both sides (the surrogate energy gap reads the interval and the atoms meeting the mask,
  which have fewer than `3·cut k` sites: `gap_energy_reads`), of norm
  `≤ 10·|mask|·(3·A k)^grade` (`gap_energy_abs`: `|gap| ≤ 10·|mask|` when fields and bonds
  are bounded by `1`);

each Hermitian (`piece_herm`), supported on an interval containing the anchor of `i`
(`anchor_region`). The pieces of all principals anchored at one site have total mass at
weight `2` at most `2·(7·sharperBase·e⁶·θ)^(cut k) + 60·(resC·A k)^(cut k)`
(`defBank_anchor_mass`), the same counts as for the carried rows and the generator.

**R2.** `reserve_split`, `certificate_of_reserve`: see the statements.
-/

noncomputable section
open MBL Matrix NormedSpace Finset BoundedMBL.Interaction
open BoundedMBL (pad Interaction)
open BoundedMBL.Multiscale (Region Frame)
open scoped Matrix.Norms.L2Operator
namespace ImbrieModel.GraphRotation.ConnectorGraded.Reserve
open IntervalGraded (Reads)
open GraphPhysicalClasses
open ImbrieModel.GraphRotation.ConnectorGraded.TailBound
open ImbrieModel.GraphRotation.ConnectorGraded.Exact
open ImbrieModel.GraphRotation.ConnectorGraded.Prof
open ImbrieModel.GraphRotation.ConnectorGraded.Bridge
open ImbrieModel.GraphRotation.ConnectorGraded.Count
open ImbrieModel.GraphRotation.ConnectorGraded.CountSharper
  (sharperBase one_le_sharperBase live_reading_card_sharper)
attribute [local instance] Classical.propDecidable

variable {L N : ℕ}

/-! ## The gap of the surrogate energy: what it reads and how large it is -/

theorem gap_energy_sum {F : CFamily L} (X : CState F N) (a t : Config L) :
    gap X.energy a t = ∑ c, gap (X.con c) a t := by
  simp [gap, CState.energy, energyOf, sum_sub_distrib]

/-- **The gap reads the interval widened by three times the largest atom degree.** The bare
part reads the collar of the mask; an atom contributes only if it meets the mask, and then
it lies within its own span of the interval. -/
theorem gap_energy_reads {ω : Disorder} {o : ℤ} {F : CFamily L} {X : CState F N}
    (hG : Good ω o F X) (c : ℕ) (hc : ∀ Y, F.atoms.degree Y ≤ c) (i : F.Label) :
    Reads (seg (F.left i - 3 * c) (F.right i + 3 * c)) (gap X.energy (F.flip i)) := by
  intro t t' agree
  rw [gap_energy_sum, gap_energy_sum]
  refine sum_congr rfl fun con _ => ?_
  have inner : (seg (F.left i) (F.right i) : Region L) ⊆
      seg (F.left i - 3 * c) (F.right i + 3 * c) := by
    intro j hj
    have := mem_seg.mp hj
    exact mem_seg.mpr ⟨by omega, by omega⟩
  rcases con with _ | Y
  · change gap X.bare _ t = gap X.bare _ t'
    rw [hG.bare]
    exact ((bare_gap_reads ω o _).mono ((hG.buffer i).trans inner)) t t' agree
  · change gap (X.atomRows Y) _ t = gap (X.atomRows Y) _ t'
    by_cases hz : ∃ s, X.atomRows Y s ≠ 0
    · by_cases dis : Disjoint (seg (F.atomLeft Y) (F.atomRight Y) : Region L)
          (maskSites (F.flip i))
      · rw [gap_zero (hG.atomReads Y) dis, gap_zero (hG.atomReads Y) dis]
      · obtain ⟨m, hm, hm'⟩ := not_disjoint_iff.mp dis
        have span := hG.atomSpan Y hz
        have deg := hc Y
        have m1 := mem_seg.mp hm
        have m2 := mem_seg.mp (hG.buffer i (sub_pad _ 1 hm'))
        exact gap_congr (hG.atomReads Y) _ fun j hj => agree j (by
          have := mem_seg.mp hj
          exact mem_seg.mpr ⟨by omega, by omega⟩)
    · have z : ∀ s, X.atomRows Y s = 0 := fun s => by
        by_contra h
        exact hz ⟨s, h⟩
      simp [gap, z]

/-- **The gap of the surrogate energy is at most ten per flipped site**: six from the bare
energy (fields and bonds bounded by one), four from the atoms through the mask. -/
theorem gap_energy_abs {ω : Disorder} {o : ℤ} {F : CFamily L} {X : CState F N}
    (hG : Good ω o F X) (fields : ∀ x : ℤ, |field ω x| ≤ 1) (bonds : ∀ x : ℤ, |bond ω x| ≤ 1)
    {θ Kc : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ Kc) (small : Kc * θ ≤ 1/2)
    (hM : ∀ Y s, |X.atomRows Y s| ≤ θ ^ F.atoms.degree Y)
    (hcount : ∀ (d : ℕ) (x : Fin L), ((univ.filter fun Y => F.atoms.degree Y = d ∧
      (∃ s, X.atomRows Y s ≠ 0) ∧ F.atomLeft Y ≤ x.val ∧ x.val ≤ F.atomRight Y).card : ℝ) ≤
        Kc ^ d)
    (a t : Config L) : |gap X.energy a t| ≤ 10 * ((maskSites a).card : ℝ) := by
  rw [gap_energy_sum, Fintype.sum_option]
  have bare : |gap (X.con none) a t| ≤ 6 * ((maskSites a).card : ℝ) := by
    change |gap X.bare a t| ≤ _
    rw [hG.bare]
    exact IntervalGraded.Hole.bare_gap_abs_le ω o fields bonds a t
  let pred : Fin L → F.atoms.Label → Prop := fun m Y =>
    (∃ s, X.atomRows Y s ≠ 0) ∧ F.atomLeft Y ≤ m.val ∧ m.val ≤ F.atomRight Y
  have each (Y : F.atoms.Label) : |gap (X.con (some Y)) a t| ≤
      ∑ m ∈ maskSites a, if pred m Y then 2 * θ ^ F.atoms.degree Y else 0 := by
    change |gap (X.atomRows Y) a t| ≤ _
    have nn : 0 ≤ ∑ m ∈ maskSites a, if pred m Y then 2 * θ ^ F.atoms.degree Y else 0 :=
      sum_nonneg fun m _ => by split <;> positivity
    by_cases hz : ∃ s, X.atomRows Y s ≠ 0
    · by_cases dis : Disjoint (seg (F.atomLeft Y) (F.atomRight Y) : Region L) (maskSites a)
      · rw [gap_zero (hG.atomReads Y) dis, abs_zero]
        exact nn
      · obtain ⟨m, hm, hm'⟩ := not_disjoint_iff.mp dis
        have pm : pred m Y := ⟨hz, mem_seg.mp hm⟩
        have b : |gap (X.atomRows Y) a t| ≤ 2 * θ ^ F.atoms.degree Y := by
          unfold gap
          have := abs_sub (X.atomRows Y t) (X.atomRows Y (t+a))
          linarith [hM Y t, hM Y (t+a)]
        calc _ ≤ 2 * θ ^ F.atoms.degree Y := b
          _ = if pred m Y then 2 * θ ^ F.atoms.degree Y else 0 := (ite_pos' pm _ _).symm
          _ ≤ _ := single_le_sum
            (f := fun m => if pred m Y then 2 * θ ^ F.atoms.degree Y else 0)
            (fun m _ => by split <;> positivity) hm'
    · have z : ∀ s, X.atomRows Y s = 0 := fun s => by
        by_contra h
        exact hz ⟨s, h⟩
      simp only [gap, z, sub_zero, abs_zero]
      exact nn
  have tail (m : Fin L) : ∑ Y ∈ univ.filter (pred m), θ ^ F.atoms.degree Y ≤
      2 * (Kc * θ) ^ 0 := by
    refine Bounds.degree_tail F.atoms.degree _ 0 hθ hK small (fun _ _ => Nat.zero_le _)
      fun d => ?_
    refine le_trans ?_ (hcount d m)
    exact_mod_cast card_le_card fun Y hY => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hY
      obtain ⟨h3, h4, h5⟩ := (mem_filter.mp h1).2
      exact mem_filter.mpr ⟨mem_univ _, h2, h3, h4, h5⟩
  have atoms : ∑ Y, |gap (X.con (some Y)) a t| ≤ 4 * ((maskSites a).card : ℝ) := by
    calc _ ≤ ∑ Y, ∑ m ∈ maskSites a, if pred m Y then 2 * θ ^ F.atoms.degree Y else 0 :=
          sum_le_sum fun Y _ => each Y
      _ = ∑ m ∈ maskSites a, ∑ Y, if pred m Y then 2 * θ ^ F.atoms.degree Y else 0 := sum_comm
      _ = ∑ m ∈ maskSites a, 2 * ∑ Y ∈ univ.filter (pred m), θ ^ F.atoms.degree Y := by
          refine sum_congr rfl fun m _ => ?_
          rw [mul_sum, sum_filter]
      _ ≤ ∑ _m ∈ maskSites a, 2 * (2 * (Kc * θ) ^ 0) :=
          sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (tail m) (by norm_num)
      _ = _ := by rw [sum_const, nsmul_eq_mul, pow_zero]; ring
  calc _ ≤ |gap (X.con none) a t| + |∑ Y, gap (X.con (some Y)) a t| := abs_add_le _ _
    _ ≤ |gap (X.con none) a t| + ∑ Y, |gap (X.con (some Y)) a t| :=
        add_le_add le_rfl (abs_sum_le_sum_abs _ _)
    _ ≤ 6 * ((maskSites a).card : ℝ) + 4 * ((maskSites a).card : ℝ) := add_le_add bare atoms
    _ = _ := by ring

/-! ## The pieces of the defect -/

section Run
variable (η A : ℕ → ℝ) (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)

/-- A principal of rotation `k` with a nonzero defect row. -/
def Bad (k : ℕ) (i : Principal (cfamily L N k) (cut (k+1))) : Prop :=
  ∃ t, defectRows (cfamily L N k) (cut (k+1)) (psnap η A γ ω o L N k)
    (pcappedShell (η k) (A k) (cfamily L N k) (cut (k+1)) (psnap η A γ ω o L N k)) i t ≠ 0

/-- The pieces of the defect of rotation `k`: one per principal (its numerator) and one per
shell (minus the gap times the shell). -/
abbrev Piece (k : ℕ) :=
  Principal (cfamily L N k) (cut (k+1)) ⊕ (shells (cfamily L N k) (cut (k+1))).Label

/-- The principal a piece belongs to. -/
def owner (k : ℕ) : Piece L N k → Principal (cfamily L N k) (cut (k+1))
  | .inl i => i
  | .inr q => q.1

def pieceRow (k : ℕ) : Piece L N k → Config L → ℝ
  | .inl i => (psnap η A γ ω o L N k).rows i.val
  | .inr q => fun t => -(gap (psnap η A γ ω o L N k).energy ((cfamily L N k).flip q.1.val) t *
      pcappedShell (η k) (A k) (cfamily L N k) (cut (k+1)) (psnap η A γ ω o L N k) q t)

/-- The interval of a principal; the window of a shell widened by `3·cut k`. -/
def pieceRegion (k : ℕ) : Piece L N k → Region L
  | .inl i => seg ((cfamily L N k).left i.val) ((cfamily L N k).right i.val)
  | .inr q => seg (shellLeft (cfamily L N k) (cut (k+1)) q - 3 * cut k)
      (shellRight (cfamily L N k) (cut (k+1)) q + 3 * cut k)

variable {L N}

theorem shell_window_sub (k : ℕ) (q : (shells (cfamily L N k) (cut (k+1))).Label) :
    (seg (shellLeft (cfamily L N k) (cut (k+1)) q) (shellRight (cfamily L N k) (cut (k+1)) q) :
      Region L) ⊆ pieceRegion L N k (.inr q) := by
  intro j hj
  have := mem_seg.mp hj
  exact mem_seg.mpr ⟨by omega, by omega⟩

theorem shell_gap_sub (k : ℕ) (q : (shells (cfamily L N k) (cut (k+1))).Label) :
    (seg ((cfamily L N k).left q.1.val - 3 * cut k) ((cfamily L N k).right q.1.val + 3 * cut k) :
      Region L) ⊆ pieceRegion L N k (.inr q) := by
  intro j hj
  have := mem_seg.mp hj
  have w := window_in (r₀ := (cfamily L N k).right q.1.val) q.2 (le_refl ((cfamily L N k).left q.1.val))
  refine mem_seg.mpr ⟨?_, ?_⟩
  · unfold shellLeft
    omega
  · unfold shellRight
    omega

variable (L N)

/-- **The pieces of the defect of rotation `k` as an interaction.** -/
def defBank (hA : ∀ j, 0 < A j) (k : ℕ) : Interaction L (Piece L N k) where
  region := pieceRegion L N k
  term p := op ((cfamily L N k).flip (owner L N k p).val) (pieceRow η A γ ω o L N k p)
  supported p := by
    have hG := psnap_good hA γ ω o L N k (η := η)
    rcases p with i | q
    · exact op_supported ((sub_pad _ 1).trans (hG.buffer i.val)) (hG.reads i.val)
    · have P := Prof.ppieces (η := η k) (A := A k) hG (cut (k+1))
      refine op_supported (((sub_pad _ 1).trans (P.gmask q)).trans (shell_window_sub k q)) ?_
      intro t t' agree
      change -(gap (psnap η A γ ω o L N k).energy ((cfamily L N k).flip q.1.val) t *
          pcappedShell (η k) (A k) (cfamily L N k) (cut (k+1)) (psnap η A γ ω o L N k) q t) =
        -(gap (psnap η A γ ω o L N k).energy ((cfamily L N k).flip q.1.val) t' *
          pcappedShell (η k) (A k) (cfamily L N k) (cut (k+1)) (psnap η A γ ω o L N k) q t')
      rw [P.greads q t t' (fun j hj => agree j (shell_window_sub k q hj)),
        gap_energy_reads hG (cut k) (fun Y => (atom_degree_lt L N k Y).le) q.1.val t t'
          (fun j hj => agree j (shell_gap_sub k q hj))]

variable {η A γ ω o L N}

/-- **Every piece is Hermitian**, at every sample. -/
theorem piece_herm (hA : ∀ j, 0 < A j) (k : ℕ) (p : Piece L N k) :
    star ((defBank η A γ ω o L N hA k).term p) = (defBank η A γ ω o L N hA k).term p := by
  change star (op _ _) = op _ _
  rw [op_star]
  congr 1
  funext s
  rcases p with i | q
  · exact psnap_sym η A γ ω o L N k i.val s
  · change -(gap _ _ (s + (cfamily L N k).flip q.1.val) *
        pcappedShell (η k) (A k) (cfamily L N k) (cut (k+1)) (psnap η A γ ω o L N k) q
          (s + (cfamily L N k).flip q.1.val)) = -(gap _ _ s * _)
    have h : pcappedShell (η k) (A k) (cfamily L N k) (cut (k+1)) (psnap η A γ ω o L N k) q
        (s + (cfamily L N k).flip q.1.val) =
        -pcappedShell (η k) (A k) (cfamily L N k) (cut (k+1)) (psnap η A γ ω o L N k) q s :=
      pcappedShell_anti (psnap_sym η A γ ω o L N k) (cfamily_maskIn L N k) _ _ _ q s
    rw [gap_add, h]
    ring

/-- **The anchor of the owner lies in the region of the piece.** -/
theorem anchor_region (k : ℕ) (p : Piece L N k) :
    Count.anchor L N k (owner L N k p).val ∈ pieceRegion L N k p := by
  rcases p with i | q
  · exact mem_seg.mpr (anchor_mem k i.val)
  · have h := anchor_mem k q.1.val
    change Count.anchor L N k q.1.val ∈ _
    exact shell_gap_sub k q (mem_seg.mpr ⟨by omega, by omega⟩)

/-- **The defect is the sum of the pieces of the failed principals.** -/
theorem defect_pieces (hA : ∀ j, 0 < A j) (k : ℕ) :
    defectOp (cfamily L N k) (cut (k+1)) (psnap η A γ ω o L N k)
        (pcappedShell (η k) (A k) (cfamily L N k) (cut (k+1)) (psnap η A γ ω o L N k)) =
      ∑ p : Piece L N k, if Bad η A γ ω o L N k (owner L N k p) then
        (defBank η A γ ω o L N hA k).term p else 0 := by
  let F := cfamily L N k
  let hi := cut (k+1)
  let X := psnap η A γ ω o L N k
  let g := pcappedShell (η k) (A k) F hi X
  rw [defectOp_eq, Fintype.sum_sum_type]
  unfold Family.total
  change _ = (∑ i : Principal F hi, if Bad η A γ ω o L N k i then op (F.flip i.val) (X.rows i.val)
      else 0) +
    ∑ q : (i : Principal F hi) × ShellIdx (Con F) (F.left i.val) (L-1-F.right i.val),
      if Bad η A γ ω o L N k q.1 then
        op (F.flip q.1.val) (fun t => -(gap X.energy (F.flip q.1.val) t * g q t)) else 0
  rw [Fintype.sum_sigma, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  change op (F.flip i.val) (defectRows F hi X g i) =
    (if Bad η A γ ω o L N k i then op (F.flip i.val) (X.rows i.val) else 0) +
      ∑ σ : ShellIdx (Con F) (F.left i.val) (L-1-F.right i.val),
        if Bad η A γ ω o L N k i then
          op (F.flip i.val) (fun t => -(gap X.energy (F.flip i.val) t * g ⟨i, σ⟩ t)) else 0
  by_cases bad : Bad η A γ ω o L N k i
  · rw [ite_pos' bad, sum_congr rfl fun σ _ => ite_pos' bad _ _, ← op_sum, op_add']
    congr 1
    funext t
    simp only [defectRows, mul_sum, sum_neg_distrib]
    ring
  · rw [ite_neg' bad, sum_congr rfl fun σ _ => ite_neg' bad _ _, sum_const_zero, add_zero]
    have z : defectRows F hi X g i = fun _ => 0 := by
      funext t
      by_contra ne
      exact bad ⟨t, ne⟩
    rw [z]
    ext s t
    simp [op]

/-! ## Sizes of the pieces and their mass at one anchor -/

/-- The constant of the shell pieces at weight `2`: `6·e¹⁸·shellBase`. -/
def resC : ℝ := 6 * Real.exp 18 * shellBase

theorem resC_pos : 0 < resC := mul_pos (mul_pos (by norm_num) (Real.exp_pos 18)) shellBase_pos

/-- **A numerator piece at weight `2`**: at most `(e⁶·θ)^deg`, and zero for a zero row. -/
theorem principal_piece_weight (hA : ∀ j, 0 < A j) {θ : ℝ} (hγ : |γ| ≤ θ)
    (hω : ∀ z, |transverse ω z| ≤ 1) (k : ℕ) (hθ : ∀ j < k, 2 * (3 * A j) ≤ θ)
    (i : Principal (cfamily L N k) (cut (k+1))) :
    (defBank η A γ ω o L N hA k).weight 2 (.inl i) ≤
      if ∃ t, (psnap η A γ ω o L N k).rows i.val t ≠ 0 then
        (Real.exp 6 * θ) ^ (cfamily L N k).degree i.val else 0 := by
  let F := cfamily L N k
  have hG := psnap_good hA γ ω o L N k (η := η)
  have θ0 : 0 ≤ θ := (abs_nonneg γ).trans hγ
  have val := (prows_value (η := η) ω o L N hγ hω k hθ fun j _ => hA j).1
  change Real.exp (2 * ((seg (F.left i.val) (F.right i.val) : Region L).card : ℝ)) *
    ‖op (F.flip i.val) ((psnap η A γ ω o L N k).rows i.val)‖ ≤ _
  split
  · rename_i ne
    have span : F.right i.val + 1 ≤ F.left i.val + 3 * F.degree i.val := hG.span i.val ne
    have card := seg_card_le (L := L) (F.left i.val) (F.right i.val)
    have c3 : ((seg (F.left i.val) (F.right i.val) : Region L).card : ℝ) ≤
        ((F.degree i.val : ℕ) : ℝ) * 3 := by
      exact_mod_cast (by omega : (seg (F.left i.val) (F.right i.val) : Region L).card ≤
        F.degree i.val * 3)
    have e : Real.exp (2 * ((seg (F.left i.val) (F.right i.val) : Region L).card : ℝ)) ≤
        Real.exp 6 ^ F.degree i.val := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [mul_pow]
    exact mul_le_mul e (op_norm_le _ _ (val i.val)) (norm_nonneg _) (by positivity)
  · rename_i none
    have z : ‖op (F.flip i.val) ((psnap η A γ ω o L N k).rows i.val)‖ ≤ 0 :=
      op_norm_le _ _ fun s => by
        have z : (psnap η A γ ω o L N k).rows i.val s = 0 := by
          by_contra h
          exact none ⟨s, h⟩
        rw [z, abs_zero]
    nlinarith [Real.exp_pos (2 * ((seg (F.left i.val) (F.right i.val) : Region L).card : ℝ)),
      norm_nonneg (op (F.flip i.val) ((psnap η A γ ω o L N k).rows i.val))]

/-- **A shell piece at weight `2`**: at most `30·(6·e¹⁸·A k)^grade`, and zero for a zero
shell. The region has at most `9·grade` sites, the gap is at most `30·grade`. -/
theorem shell_piece_weight (hA : ∀ j, 0 < A j) {θ : ℝ} (hγ : |γ| ≤ θ)
    (hω : ∀ z, |transverse ω z| ≤ 1) (fields : ∀ x : ℤ, |field ω x| ≤ 1)
    (bonds : ∀ x : ℤ, |bond ω x| ≤ 1) (k : ℕ) (hθ : ∀ j < k, 2 * (3 * A j) ≤ θ)
    (small : 7 * sharperBase * θ ≤ 1/2) (q : (shells (cfamily L N k) (cut (k+1))).Label) :
    (defBank η A γ ω o L N hA k).weight 2 (.inr q) ≤
      if ∃ t, prowsG η A γ ω o L N k q t ≠ 0 then
        30 * (6 * Real.exp 18 * A k) ^ (shells (cfamily L N k) (cut (k+1))).degree q else 0 := by
  let F := cfamily L N k
  let hi := cut (k+1)
  let X := psnap η A γ ω o L N k
  let g := pcappedShell (η k) (A k) F hi X
  let d := (shells F hi).degree q
  have hG := psnap_good hA γ ω o L N k (η := η)
  have θ0 : 0 ≤ θ := (abs_nonneg γ).trans hγ
  have K0 : 0 ≤ 7 * sharperBase := by have := one_le_sharperBase; linarith
  have vals := prows_value (η := η) (A := A) ω o L N hγ hω k hθ (fun j _ => hA j)
  have gapb (t : Config L) := gap_energy_abs hG fields bonds θ0 K0 small vals.2
    (phcount o L N hA ω k) (F.flip q.1.val) t
  have dlow : cut k ≤ d := shells_lower F (cut k) hi (clower L N k) q
  have d1 : 1 ≤ d := (cut_pos k).trans dlow
  change Real.exp (2 * ((pieceRegion L N k (.inr q)).card : ℝ)) *
    ‖op (F.flip q.1.val) (fun t => -(gap X.energy (F.flip q.1.val) t * g q t))‖ ≤
      if ∃ t, g q t ≠ 0 then 30 * (6 * Real.exp 18 * A k) ^ d else 0
  split
  · rename_i ne
    obtain ⟨t, ht⟩ := ne
    have phys := pphysical_ne (hA k) hi q t ht
    have hn : X.rows q.1.val t ≠ 0 := by
      intro z
      apply phys
      change shell _ _ _ _ _ t q.2 = 0
      unfold shell
      rw [z, zero_mul]
    have span : shellRight F hi q + 1 ≤ shellLeft F hi q + 3 * d := shells_span hG hi q ⟨t, phys⟩
    have card := seg_card_le (L := L) (shellLeft F hi q - 3 * cut k) (shellRight F hi q + 3 * cut k)
    have c9 : ((pieceRegion L N k (.inr q)).card : ℝ) ≤ ((d : ℕ) : ℝ) * 9 := by
      exact_mod_cast (by
        change (seg (shellLeft F hi q - 3 * cut k) (shellRight F hi q + 3 * cut k) :
          Region L).card ≤ d * 9
        omega)
    have e : Real.exp (2 * ((pieceRegion L N k (.inr q)).card : ℝ)) ≤ Real.exp 18 ^ d := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by linarith)
    have mask : ((maskSites (F.flip q.1.val)).card : ℝ) ≤ 3 * (d : ℝ) := by
      have m : (maskSites (F.flip q.1.val)).card ≤ 3 * F.degree q.1.val :=
        pmask_card_le (η := η) (γ := γ) o L N hA ω k q.1.val ⟨t, hn⟩
      have le : F.degree q.1.val ≤ d := Nat.le_add_right _ _
      exact_mod_cast (by omega : (maskSites (F.flip q.1.val)).card ≤ 3 * d)
    have two : (d : ℝ) ≤ 2 ^ d := by exact_mod_cast Nat.lt_two_pow_self.le
    have A0 := (hA k).le
    have row (s : Config L) : |-(gap X.energy (F.flip q.1.val) s * g q s)| ≤
        30 * (2 ^ d * (3 * A k) ^ d) := by
      rw [abs_neg, abs_mul]
      have gs : |g q s| ≤ (3 * A k) ^ d := pshell_value (hA k) hi X q s d1
      have p0 : 0 ≤ (3 * A k) ^ d := by positivity
      calc |gap X.energy (F.flip q.1.val) s| * |g q s|
          ≤ (10 * ((maskSites (F.flip q.1.val)).card : ℝ)) * (3 * A k) ^ d :=
            mul_le_mul (gapb s) gs (abs_nonneg _) (by positivity)
        _ ≤ (10 * (3 * (2 : ℝ) ^ d)) * (3 * A k) ^ d :=
            mul_le_mul_of_nonneg_right (by linarith) p0
        _ = _ := by ring
    calc _ ≤ Real.exp 18 ^ d * (30 * (2 ^ d * (3 * A k) ^ d)) :=
          mul_le_mul e (op_norm_le _ _ row) (norm_nonneg _) (by positivity)
      _ = 30 * (6 * Real.exp 18 * A k) ^ d := by
          rw [show 6 * Real.exp 18 * A k = Real.exp 18 * (2 * (3 * A k)) by ring,
            mul_pow (Real.exp 18) _ d, mul_pow 2 _ d]
          ring
  · rename_i none
    have z : ‖op (F.flip q.1.val) (fun t => -(gap X.energy (F.flip q.1.val) t * g q t))‖ ≤ 0 :=
      op_norm_le _ _ fun s => by
        have z : g q s = 0 := by
          by_contra h
          exact none ⟨s, h⟩
        rw [z, mul_zero, neg_zero, abs_zero]
    nlinarith [Real.exp_pos (2 * ((pieceRegion L N k (.inr q)).card : ℝ)),
      norm_nonneg (op (F.flip q.1.val) (fun t => -(gap X.energy (F.flip q.1.val) t * g q t)))]

/-- **The mass of the defect pieces anchored at one site**, at weight `2`, at every sample
with all three streams bounded by one: the same counts as for the carried rows
(`rowBank_bounded`) and the generator (`genBank_bounded`). No floor is used: the bound holds
for the pieces of all principals, failed or not. -/
theorem defBank_anchor_mass (hA : ∀ j, 0 < A j) {θ : ℝ} (hγ : |γ| ≤ θ)
    (hω : ∀ z, |transverse ω z| ≤ 1) (fields : ∀ x : ℤ, |field ω x| ≤ 1)
    (bonds : ∀ x : ℤ, |bond ω x| ≤ 1) (k : ℕ) (hθ : ∀ j < k, 2 * (3 * A j) ≤ θ)
    (small : 7 * sharperBase * (Real.exp 6 * θ) ≤ 1/2) (smallA : resC * A k ≤ 1/2) (y : Fin L) :
    (∑ p : Piece L N k, if Count.anchor L N k (owner L N k p).val = y then
      (defBank η A γ ω o L N hA k).weight 2 p else 0) ≤
      2 * (7 * sharperBase * (Real.exp 6 * θ)) ^ cut k + 60 * (resC * A k) ^ cut k := by
  let F := cfamily L N k
  let hi := cut (k+1)
  have θ0 : 0 ≤ θ := (abs_nonneg γ).trans hγ
  have K0 : 0 ≤ 7 * sharperBase := by have := one_le_sharperBase; linarith
  have e6 : (1:ℝ) ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
  have small' : 7 * sharperBase * θ ≤ 1/2 := by
    refine le_trans ?_ small
    exact mul_le_mul_of_nonneg_left (by nlinarith) K0
  rw [Fintype.sum_sum_type]
  refine add_le_add ?_ ?_
  · -- numerators
    let f (l : F.Label) : ℝ :=
      if y ∈ (seg (F.left l) (F.right l) : Region L) ∧
          ∃ t, (psnap η A γ ω o L N k).rows l t ≠ 0 then (Real.exp 6 * θ) ^ F.degree l else 0
    have f0 (l : F.Label) : 0 ≤ f l := by simp only [f]; split <;> positivity
    have point (i : Principal F hi) :
        (if Count.anchor L N k (owner L N k (.inl i)).val = y then
          (defBank η A γ ω o L N hA k).weight 2 (.inl i) else 0) ≤ f i.val := by
      split
      · rename_i an
        refine (principal_piece_weight hA hγ hω k hθ i).trans ?_
        split
        · rename_i ne
          have mem : y ∈ (seg (F.left i.val) (F.right i.val) : Region L) := by
            rw [← an]
            exact mem_seg.mpr (anchor_mem k i.val)
          exact (ite_pos' (⟨mem, ne⟩ : _ ∧ _) _ _).ge
        · exact f0 _
      · exact f0 _
    let T : Finset F.Label := univ.filter fun l =>
      y ∈ (seg (F.left l) (F.right l) : Region L) ∧ ∃ t, (psnap η A γ ω o L N k).rows l t ≠ 0
    have live := (psnap_live hA γ ω o L N k (η := η)).1
    have count (d : ℕ) : ((T.filter fun l => F.degree l = d).card : ℝ) ≤
        1 * (7 * sharperBase) ^ d := by
      rw [one_mul]
      refine le_trans ?_ (live_reading_card_sharper L N k d y.val)
      have sub : (T.filter fun l => F.degree l = d) ⊆ liveReading L N k d y.val := by
        intro l hl
        obtain ⟨hT, hd⟩ := mem_filter.mp hl
        obtain ⟨hx, ne⟩ := (mem_filter.mp hT).2
        have := mem_seg.mp hx
        simp only [liveReading, mem_filter, mem_univ, true_and]
        exact ⟨hd, live l ne, this.1, this.2⟩
      exact_mod_cast card_le_card sub
    calc (∑ i : Principal F hi, if Count.anchor L N k (owner L N k (.inl i)).val = y then
          (defBank η A γ ω o L N hA k).weight 2 (.inl i) else 0)
        ≤ ∑ i : Principal F hi, f i.val := sum_le_sum fun i _ => point i
      _ = ∑ l ∈ univ.map (Function.Embedding.subtype _), f l :=
          (sum_map univ (Function.Embedding.subtype _) f).symm
      _ ≤ ∑ l, f l := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ => f0 l
      _ = ∑ l ∈ T, (Real.exp 6 * θ) ^ F.degree l := (sum_filter _ _).symm
      _ ≤ 1 * (2 * (7 * sharperBase * (Real.exp 6 * θ)) ^ cut k) :=
          sum_by_degree T F.degree (cut k) (by positivity) K0 zero_le_one
            (fun l _ => clower L N k l) count small
      _ = _ := one_mul _
  · -- shells
    set Y : ℝ := 6 * Real.exp 18 * A k with hY
    have Y0 : 0 ≤ Y := by have := (hA k).le; positivity
    have eY : shellBase * Y = resC * A k := by rw [hY, resC]; ring
    have point (q : (shells F hi).Label) :
        (if Count.anchor L N k (owner L N k (.inr q)).val = y then
          (defBank η A γ ω o L N hA k).weight 2 (.inr q) else 0) ≤
        if y ∈ (seg (shellLeft F hi q) (shellRight F hi q) : Region L) ∧
            ∃ t, prowsG η A γ ω o L N k q t ≠ 0 then 30 * Y ^ (shells F hi).degree q else 0 := by
      have r0 : 0 ≤ (if y ∈ (seg (shellLeft F hi q) (shellRight F hi q) : Region L) ∧
          ∃ t, prowsG η A γ ω o L N k q t ≠ 0 then 30 * Y ^ (shells F hi).degree q else 0) := by
        split <;> positivity
      split
      · rename_i an
        refine (shell_piece_weight hA hγ hω fields bonds k hθ small' q).trans ?_
        split
        · rename_i ne
          have mem : y ∈ (seg (shellLeft F hi q) (shellRight F hi q) : Region L) := by
            rw [← an]
            have h : F.left q.1.val ≤ (Count.anchor L N k q.1.val).val ∧
                (Count.anchor L N k q.1.val).val ≤ F.right q.1.val := anchor_mem k q.1.val
            have w := window_in (r₀ := F.right q.1.val) q.2 (le_refl (F.left q.1.val))
            change Count.anchor L N k q.1.val ∈ _
            refine mem_seg.mpr ⟨?_, ?_⟩
            · unfold shellLeft
              omega
            · unfold shellRight
              omega
          exact (ite_pos' (⟨mem, ne⟩ : _ ∧ _) _ _).ge
        · exact r0
      · exact r0
    calc (∑ q : (shells F hi).Label, if Count.anchor L N k (owner L N k (.inr q)).val = y then
          (defBank η A γ ω o L N hA k).weight 2 (.inr q) else 0)
        ≤ ∑ q : (shells F hi).Label,
          if y ∈ (seg (shellLeft F hi q) (shellRight F hi q) : Region L) ∧
            ∃ t, prowsG η A γ ω o L N k q t ≠ 0 then 30 * Y ^ (shells F hi).degree q else 0 :=
          sum_le_sum fun q _ => point q
      _ = ∑ q ∈ thru η A γ ω o L N k y, 30 * Y ^ (shells F hi).degree q := (sum_filter _ _).symm
      _ = 30 * ∑ q ∈ thru η A γ ω o L N k y, Y ^ (shells F hi).degree q := (mul_sum _ _ _).symm
      _ ≤ 30 * (1 * (2 * (shellBase * Y) ^ cut k)) :=
          mul_le_mul_of_nonneg_left
            (sum_by_degree _ _ (cut k) Y0 shellBase_pos.le zero_le_one
              (fun q _ => shells_lower F (cut k) hi (clower L N k) q)
              (fun d => by rw [one_mul]; exact thru_card hA k d y) (by rw [eY]; exact smallA))
            (by norm_num)
      _ = _ := by rw [eY]; ring

end Run

end ImbrieModel.GraphRotation.ConnectorGraded.Reserve
