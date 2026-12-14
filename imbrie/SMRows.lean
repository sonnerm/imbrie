import imbrie.SLRows
import imbrie.ext.bounded_mbl.DressedWindowMoment

noncomputable section
open MeasureTheory Set Finset
open BoundedMBL.DressedWindowMoment
open scoped ENNReal

namespace ImbrieModel.SMRows
open SLRows

variable {κ ι : Type*}

/-- Incremental weighted row dominance for the rows in `U`, along joint dilations of the
blocks `b`, on pairs of points of `D`. Rows outside `U` play no role. -/
def RowsExpandOn [DecidableEq ι] (b : κ → Option ι) (U : Finset ι) (D : Set (κ → ℝ))
    (F : (κ → ℝ) → ι → ℝ) (g : ι → ℝ) (α : ι → ι → ℝ) : Prop :=
  ∀ x ∈ D, ∀ u : ι → ℝ, (∀ v, 0 < u v) → dilB b u x ∈ D →
    ∀ N : ι → ℝ, (∀ v ∈ U, IsNorm b x v (N v)) → ∀ v ∈ U,
      g v * (|u v - 1| * N v) - ∑ k ∈ U.erase v, α v k * (|u k - 1| * N k) ≤
        |F (dilB b u x) v - F x v|

/-- Restriction of the blocks to the rows in `T`; other blocks become spectators. -/
def bT [DecidableEq ι] (b : κ → Option ι) (T : Finset ι) : κ → Option {i // i ∈ T} :=
  fun k => match b k with
    | some i => if h : i ∈ T then some ⟨i, h⟩ else none
    | none => none

theorem bT_eq_some [DecidableEq ι] (b : κ → Option ι) (T : Finset ι) (k : κ)
    (v : {i // i ∈ T}) : bT b T k = some v ↔ b k = some v.1 := by
  unfold bT
  rcases hk : b k with _ | i
  · simp
  · by_cases h : i ∈ T
    · simp [h, Subtype.ext_iff]
    · have : i ≠ v.1 := fun e => h (e ▸ v.2)
      simp [h, this]

/-- Extension of a dilation of `T`-blocks by one outside `T`. -/
def extU [DecidableEq ι] (T : Finset ι) (u : {i // i ∈ T} → ℝ) : ι → ℝ :=
  fun i => if h : i ∈ T then u ⟨i, h⟩ else 1

theorem dilB_bT [DecidableEq ι] (b : κ → Option ι) (T : Finset ι) (u : {i // i ∈ T} → ℝ)
    (x : κ → ℝ) : dilB (bT b T) u x = dilB b (extU T u) x := by
  funext k
  unfold dilB bT extU
  rcases hk : b k with _ | i
  · simp
  · by_cases h : i ∈ T <;> simp [h]

theorem isNorm_bT [DecidableEq ι] (b : κ → Option ι) (T : Finset ι) (x : κ → ℝ)
    (v : {i // i ∈ T}) (n : ℝ) : IsNorm (bT b T) x v n ↔ IsNorm b x v.1 n := by
  unfold IsNorm
  simp only [bT_eq_some]

theorem exists_isNorm (b : κ → Option ι) [Fintype κ] (x : κ → ℝ) (v : ι)
    (h : ∃ k, b k = some v) [DecidablePred fun k => b k = some v] :
    ∃ n, IsNorm b x v n := by
  classical
  obtain ⟨k0, hk0⟩ := h
  have ne : (Finset.univ.filter fun k => b k = some v).Nonempty := ⟨k0, by simp [hk0]⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image _ (fun k => |x k|) ne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hmax
  exact ⟨|x k|, fun j hj => hmax j hj, k, hk, rfl⟩

theorem sum_erase_sub [DecidableEq ι] (T : Finset ι) (v : {i // i ∈ T}) (f : ι → ℝ) :
    ∑ k ∈ Finset.univ.erase v, f k.1 = ∑ k ∈ T.erase v.1, f k := by
  refine Finset.sum_bij (fun k _ => k.1) ?_ ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_erase.2 ⟨fun e => (Finset.mem_erase.1 hk).1 (Subtype.ext e), k.2⟩
  · intro a _ b _ e; exact Subtype.ext e
  · intro k hk
    have := Finset.mem_erase.1 hk
    exact ⟨⟨k, this.2⟩, Finset.mem_erase.2 ⟨fun e => this.1 (congrArg Subtype.val e),
      Finset.mem_univ _⟩, rfl⟩
  · intro k _; rfl

/-- **Rectangle bound with per-row block-size normalization on every subfamily of a group of rows with radial pivots in disjoint
blocks**, from the multi-block polar decomposition. -/
theorem rectangle [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (polar : ∀ T : Finset ι, MultiPolar κ {i // i ∈ T})
    (P : DisorderLaw) (coord : κ → ℤ × Fin 3) (b : κ → Option ι) (U : Finset ι)
    (nonempty : ∀ v ∈ U, ∃ k, b k = some v) (D : Set (κ → ℝ)) (mD : MeasurableSet D)
    (F : (κ → ℝ) → ι → ℝ) (mF : ∀ i ∈ U, Measurable fun x => F x i)
    (g w : ι → ℝ) (α : ι → ι → ℝ) {η : ℝ} (hg : ∀ v ∈ U, 0 < g v) (hw : ∀ v ∈ U, 0 < w v)
    (hη : η < 1) (hα : ∀ v ∈ U, ∀ k ∈ U, 0 ≤ α v k)
    (dom : ∀ v ∈ U, ∑ k ∈ U.erase v, α v k * w k ≤ η * (g v * w v))
    (rows : RowsExpandOn b U D F g α) :
    RectangleBound (Measure.pi fun i => P.marginal (coord i)) (fun i x => F x i * ((Finset.univ.filter fun k => b k = some i).card : ℝ) / g i) D
      ((2 * (P.densityBound : ℝ≥0∞)) ^ Fintype.card κ) (ENNReal.ofReal (2 / (1 - η))) U := by
  intro T hT r
  have hTU : ∀ i : {i // i ∈ T}, i.1 ∈ U := fun i => hT i.2
  set dd : ι → ℝ := fun i => ((Finset.univ.filter fun k => b k = some i).card : ℝ) with hdd
  have ddpos : ∀ v : {i // i ∈ T}, 0 < dd v.1 := fun v => by
    obtain ⟨k, hk⟩ := nonempty v.1 (hTU v)
    have : 0 < (Finset.univ.filter fun k => b k = some v.1).card :=
      Finset.card_pos.2 ⟨k, by simp [hk]⟩
    simpa [hdd] using this
  have hne : ∀ v : {i // i ∈ T}, ∃ k, bT b T k = some v := fun v => by
    obtain ⟨k, hk⟩ := nonempty v.1 (hTU v)
    exact ⟨k, (bT_eq_some b T k v).2 hk⟩
  -- rows for the restricted family
  have rows' : RowsExpand (bT b T) D (fun x (v : {i // i ∈ T}) => F x v.1)
      (fun v => g v.1) (fun v k => α v.1 k.1) := by
    intro x hx u' hu' hD N' hN' v'
    classical
    let N : ι → ℝ := fun i =>
      if h : i ∈ T then N' ⟨i, h⟩
      else if h : ∃ n, IsNorm b x i n then h.choose else 0
    have hNT : ∀ i (h : i ∈ T), N i = N' ⟨i, h⟩ := fun i h => by simp [N, h]
    have hpos : ∀ v, 0 < extU T u' v := fun v => by
      unfold extU
      by_cases h : v ∈ T
      · simp [h, hu']
      · simp [h]
    rw [dilB_bT] at hD
    have key := rows x hx (extU T u') hpos hD N ?_ v'.1 (hTU v')
    · rw [dilB_bT]
      have e1 : extU T u' v'.1 = u' v' := by simp [extU]
      have e2 : N v'.1 = N' v' := hNT _ v'.2
      rw [e1, e2] at key
      refine le_trans (le_of_eq ?_) key
      congr 1
      have hsub : T.erase v'.1 ⊆ U.erase v'.1 := Finset.erase_subset_erase _ hT
      rw [← Finset.sum_subset hsub (fun k hk hkT => by
        have : k ∉ T := fun h => hkT (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hk).1, h⟩)
        simp [extU, this])]
      have := sum_erase_sub T v' (fun k => α v'.1 k * (|extU T u' k - 1| * N k))
      rw [← this]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [extU, k.2, hNT k.1 k.2]
    · intro v hv
      by_cases h : v ∈ T
      · rw [hNT v h]; exact (isNorm_bT b T x ⟨v, h⟩ _).1 (hN' ⟨v, h⟩)
      · have hex : ∃ n, IsNorm b x v n := exists_isNorm b x v (nonempty v hv)
        have : N v = hex.choose := by simp [N, h, hex]
        rw [this]; exact hex.choose_spec
  have hdom : ∀ v : {i // i ∈ T}, ∑ k ∈ Finset.univ.erase v, α v.1 k.1 * w k.1 ≤
      η * (g v.1 * w v.1) := by
    intro v
    refine le_trans ?_ (dom v.1 (hTU v))
    have e := sum_erase_sub T v (fun k => α v.1 k * w k)
    rw [e]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase _ hT) ?_
    intro k hk _
    have hk' := (Finset.mem_erase.1 hk).2
    exact mul_nonneg (hα _ (hTU v) k hk') (hw k hk').le
  have meas : MeasurableSet {x | x ∈ D ∧ ∀ v : {i // i ∈ T}, |F x v.1 - 0| ≤ r v.1 * g v.1 / dd v.1} := by
    have : {x | x ∈ D ∧ ∀ v : {i // i ∈ T}, |F x v.1 - 0| ≤ r v.1 * g v.1 / dd v.1} =
        D ∩ ⋂ v : {i // i ∈ T}, {x | |F x v.1 - 0| ≤ r v.1 * g v.1 / dd v.1} := by
      ext x; simp
    rw [this]
    refine mD.inter (MeasurableSet.iInter fun v => measurableSet_le ?_ measurable_const)
    have := mF v.1 (hTU v)
    fun_prop
  have main := law_rows_le (polar T) P coord (bT b T) hne D
    (fun x (v : {i // i ∈ T}) => F x v.1) (fun v => g v.1) (fun v => w v.1)
    (fun v k => α v.1 k.1) (fun v => hg _ (hTU v)) (fun v => hw _ (hTU v)) hη
    (fun v k => hα _ (hTU v) _ (hTU k)) hdom rows' (fun _ => 0) (fun v => r v.1 * g v.1 / dd v.1) meas
  have set_eq : {x | x ∈ D ∧ ∀ v : {i // i ∈ T}, |F x v.1 - 0| ≤ r v.1 * g v.1 / dd v.1} =
      D ∩ {ω | ∀ i ∈ T, |F ω i * dd i / g i| ≤ r i} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, sub_zero, Subtype.forall]
    refine and_congr_right fun _ => forall₂_congr fun i hi => ?_
    have hd0 : 0 < dd i := ddpos ⟨i, hi⟩
    rw [abs_div, abs_mul, abs_of_pos (hg i (hT hi)), abs_of_pos hd0,
      div_le_iff₀ (hg i (hT hi)), le_div_iff₀ hd0]
  rw [set_eq] at main
  refine main.trans ?_
  have hη' : 0 < 1 - η := by linarith
  have blk : ∀ v : {i // i ∈ T},
      ((Finset.univ.filter fun k => bT b T k = some v).card : ℝ≥0∞) = ENNReal.ofReal (dd v.1) := by
    intro v
    have : (Finset.univ.filter fun k => bT b T k = some v) =
        Finset.univ.filter fun k => b k = some v.1 := by
      ext k; simp [bT_eq_some]
    rw [this, hdd, ENNReal.ofReal_natCast]
  have fac : ∀ v : {i // i ∈ T},
      ((Finset.univ.filter fun k => bT b T k = some v).card : ℝ≥0∞) *
        ENNReal.ofReal (2 * (r v.1 * g v.1 / dd v.1) / ((1 - η) * g v.1)) =
      ENNReal.ofReal (2 / (1 - η)) * ENNReal.ofReal (r v.1) := by
    intro v
    have h1 := (hg _ (hTU v)).ne'
    have h2 := (ddpos v).ne'
    rw [blk, ← ENNReal.ofReal_mul (ddpos v).le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [mul_comm _ (_ ^ Fintype.card κ), mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [← Finset.prod_mul_distrib]
  simp only [fac]
  exact le_of_eq (Finset.prod_coe_sort T (fun i => ENNReal.ofReal (2 / (1 - η)) * ENNReal.ofReal (r i)))

end ImbrieModel.SMRows
