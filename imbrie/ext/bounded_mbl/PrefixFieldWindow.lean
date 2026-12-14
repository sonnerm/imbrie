import imbrie.ext.bounded_mbl.EndpointResampling
import imbrie.ext.bounded_mbl.GapWindowFiber

/-! # Physical gap windows from finite field records -/

open MBL Matrix MBL.Imbrie MBL.LightCone MeasureTheory Set
open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section
namespace BoundedMBL
variable {L : ℕ}

/-- The physical XXZ gap of two labels in a frame chosen before reading the field. -/
def fixedFieldGap (J Δ : ℝ) (ω : Disorder) (o : ℕ) (i : Fin L)
    (U : unitaryGroup (Config L) ℂ) (s t : Config L) (y : ℝ) : ℂ :=
  frameGap U (boxHam J Δ (Function.update ω (o+i.val) y) o L) s t

theorem fixedFieldGap_sub (J Δ : ℝ) (ω : Disorder) (o : ℕ) (i : Fin L)
    (U : unitaryGroup (Config L) ℂ) (s t : Config L) (x y : ℝ) :
    fixedFieldGap J Δ ω o i U s t x-fixedFieldGap J Δ ω o i U s t y =
      ((x-y:ℝ):ℂ)*frameGap U (siteOp i (pauli 2)) s t := by
  let H z := boxHam J Δ (Function.update ω (o+i.val) z) o L
  have eq := congrArg (inEigenbasis U) (boxHam_update_sub J Δ ω o i x y)
  change inEigenbasis U (H x-H y)=_ at eq
  rw [inEigenbasis_sub] at eq
  have rhs : inEigenbasis U (((x-y:ℝ):ℂ) • siteOp i (pauli 2)) =
      ((x-y:ℝ):ℂ) • inEigenbasis U (siteOp i (pauli 2)) := by
    simp only [inEigenbasis,Matrix.mul_smul,Matrix.smul_mul]
  rw [rhs] at eq
  have e (a : Config L) := congrArg (fun M : Op L => M a a) eq
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at e
  change (_-_)-(_-_) = _*(_-_)
  linear_combination e s-e t

/-- Local charge stability is sufficient even when the frame is a large
rotation on an interior resonant block. -/
theorem fixed_charge_lower (U : unitaryGroup (Config L) ℂ) (i : Fin L) (s t : Config L)
    (flip : s i≠t i) :
    2-2*‖inEigenbasis U (siteOp i (pauli 2))-siteOp i (pauli 2)‖ ≤
      ‖frameGap U (siteOp i (pauli 2)) s t‖ := by
  let Z := siteOp i (pauli 2)
  let Q := inEigenbasis U Z
  have sign : ‖Z s s-Z t t‖=2 := by
    simp only [Z,Anderson.siteOp_pauli_two,diagonal_apply_eq]
    generalize s i=a at flip ⊢
    generalize t i=b at flip ⊢
    fin_cases a <;> fin_cases b <;> norm_num [Anderson.zsign] at *
  have eq : Z s s-Z t t = ((Q s s-Q t t)-(Q-Z) s s)+(Q-Z) t t := by
    simp only [Matrix.sub_apply]; abel
  have h := (norm_add_le ((Q s s-Q t t)-(Q-Z) s s) ((Q-Z) t t)).trans
    (add_le_add (norm_sub_le (Q s s-Q t t) ((Q-Z) s s)) (le_refl _))
  rw [← eq,sign] at h
  change 2-2*‖Q-Z‖≤‖Q s s-Q t t‖
  linarith only [h,entry_le_norm (Q-Z) s s,entry_le_norm (Q-Z) t t]

/-- An arbitrary internal block rotation that commutes with the exterior
charge has exact slope two for a transition flipping the exterior site. -/
theorem exterior_charge_slope (U : unitaryGroup (Config L) ℂ) (i : Fin L)
    (comm : Commute (U : Op L) (siteOp i (pauli 2))) (s t : Config L) (flip : s i≠t i) :
    ‖frameGap U (siteOp i (pauli 2)) s t‖=2 := by
  have fixed : inEigenbasis U (siteOp i (pauli 2))=siteOp i (pauli 2) := by
    rw [inEigenbasis,comm.eq,Matrix.mul_assoc,← Unitary.coe_star,Unitary.coe_mul_star_self,mul_one]
  rw [frameGap,fixed,Anderson.siteOp_pauli_two,diagonal_apply_eq,diagonal_apply_eq]
  generalize s i=a at flip ⊢
  generalize t i=b at flip ⊢
  fin_cases a <;> fin_cases b <;> norm_num [Anderson.zsign] at *

/-- The same charge disturbance prices the off-diagonal part of a newly
installed field increment when its bare diagonal part is retained. -/
theorem frozen_field_remainder (U : unitaryGroup (Config L) ℂ) (i : Fin L) (h : ℝ) :
    ‖inEigenbasis U ((h:ℂ) • siteOp i (pauli 2))-(h:ℂ) • siteOp i (pauli 2)‖ =
      |h| * ‖inEigenbasis U (siteOp i (pauli 2))-siteOp i (pauli 2)‖ := by
  simp only [inEigenbasis,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs]

/-- Midpoint after reading enough digits to subdivide a parent into cells
of length h. The cells are closed at the left endpoint. -/
def fieldMidpoint (l h x : ℝ) := l+((⌊(x-l)/h⌋:ℤ)+1/2:ℝ)*h

theorem fieldMidpoint_error (l x : ℝ) {h : ℝ} (hp : 0<h) :
    |fieldMidpoint l h x-x|≤h/2 := by
  have a := (le_div_iff₀ hp).mp (Int.floor_le ((x-l)/h))
  have b := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one ((x-l)/h))
  unfold fieldMidpoint
  rw [abs_le]; constructor <;> linarith only [a,b]

theorem fieldMidpoint_of_mem (l : ℝ) {h x : ℝ} (hp : 0<h) (k : ℤ)
    (inside : x∈Ico (l+(k:ℝ)*h) (l+((k:ℝ)+1)*h)) :
    fieldMidpoint l h x=l+((k:ℝ)+1/2)*h := by
  unfold fieldMidpoint
  rw [Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hp).mpr (by linarith only [inside.1]),
    (div_lt_iff₀ hp).mpr (by linarith only [inside.2])⟩]

/-- Prefix data on one field line. Other fields and the parent cell can be
used to choose the labels, target, frame, and child resolution. -/
structure FieldRecord (L : ℕ) where
  left : ℝ
  radius : ℝ
  mesh : ℝ
  frame : unitaryGroup (Config L) ℂ
  source : Config L
  target : Config L
  center : ℂ

namespace FieldRecord
def cell (T : FieldRecord L) := Ico T.left (T.left+2*T.radius)
def slope (T : FieldRecord L) (i : Fin L) := ‖frameGap T.frame (siteOp i (pauli 2)) T.source T.target‖
def gap (T : FieldRecord L) (J Δ : ℝ) (ω : Disorder) (o : ℕ) (i : Fin L) :=
  fixedFieldGap J Δ ω o i T.frame T.source T.target

/-- Mark using the child midpoint only. The padding covers every true hit
in that child even if the suffix is subsequently left unread. -/
def mark (T : FieldRecord L) (J Δ : ℝ) (ω : Disorder) (o : ℕ) (i : Fin L) (w : ℝ) :=
  {x ∈ T.cell | ‖T.gap J Δ ω o i (fieldMidpoint T.left T.mesh x)-T.center‖≤w+T.slope i*(T.mesh/2)}

private theorem change (T : FieldRecord L) (J Δ : ℝ) (ω : Disorder) (o : ℕ) (i : Fin L) (x y : ℝ) :
    ‖T.gap J Δ ω o i x-T.gap J Δ ω o i y‖=|x-y| *T.slope i := by
  rw [gap,fixedFieldGap_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]; rfl

theorem true_hit_marks (T : FieldRecord L) (J Δ : ℝ) (ω : Disorder) (o : ℕ) (i : Fin L) {w x : ℝ}
    (hp : 0<T.mesh) (incell : x∈T.cell) (hit : ‖T.gap J Δ ω o i x-T.center‖≤w) :
    x∈T.mark J Δ ω o i w := by
  refine ⟨incell,?_⟩
  let m := fieldMidpoint T.left T.mesh x
  have tri := norm_sub_le_norm_sub_add_norm_sub (T.gap J Δ ω o i m) (T.gap J Δ ω o i x) T.center
  rw [T.change] at tri
  have err := mul_le_mul_of_nonneg_right (fieldMidpoint_error T.left x hp) (show 0≤T.slope i from norm_nonneg _)
  dsimp only [m] at tri
  change _≤w+T.slope i*(T.mesh/2)
  linarith only [tri,hit,err]

/-- Fraction of the parent cell charged by an actual record-measurable
mark. For 2^k equal children the mesh/radius term is 2/2^k. -/
theorem mark_volume (T : FieldRecord L) (J Δ : ℝ) (ω : Disorder) (o : ℕ) (i : Fin L)
    {w : ℝ} (ww : 0≤w) (rp : 0<T.radius) (hp : 0<T.mesh) (pos : 0<T.slope i) :
    volume (T.mark J Δ ω o i w) ≤ ENNReal.ofReal ((w/T.slope i+T.mesh)/T.radius)*volume T.cell := by
  have len : volume T.cell=ENNReal.ofReal (2*T.radius) := by
    rw [cell,Real.volume_Ico]; congr 1; ring
  rw [len,← ENNReal.ofReal_mul (by positivity)]
  refine (Real.volume_le_diam _).trans (Metric.ediam_le ?_)
  intro x hx y hy
  rw [edist_dist,Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  let G := T.gap J Δ ω o i
  let m := fieldMidpoint T.left T.mesh
  have dist (z : ℝ) (hz : z∈T.mark J Δ ω o i w) : ‖G z-T.center‖≤w+T.slope i*T.mesh := by
    have tri := norm_sub_le_norm_sub_add_norm_sub (G z) (G (m z)) T.center
    change ‖T.gap J Δ ω o i z-T.gap J Δ ω o i (m z)‖+_ ≥ _ at tri
    rw [T.change,abs_sub_comm z] at tri
    have err := mul_le_mul_of_nonneg_right (fieldMidpoint_error T.left z hp) pos.le
    have mark : ‖G (m z)-T.center‖≤w+T.slope i*(T.mesh/2) := hz.2
    change |m z-z| * T.slope i≤_ at err
    linarith only [tri,err,mark]
  have tri := norm_sub_le_norm_sub_add_norm_sub (G x) T.center (G y)
  rw [norm_sub_rev T.center (G y)] at tri
  change ‖T.gap J Δ ω o i x-T.gap J Δ ω o i y‖≤_ at tri
  rw [T.change] at tri
  have bd : |x-y| *T.slope i≤2*(w+T.slope i*T.mesh) := by linarith only [tri,dist x hx,dist y hy]
  calc
    _ ≤ (2*(w+T.slope i*T.mesh))/T.slope i := (le_div_iff₀ pos).mpr bd
    _ = _ := by field_simp

end FieldRecord

/-- The surviving history on each frozen line admits disjoint parent cells.
Only the point 1, which has zero probability, may escape the half-open grid. -/
def HasFieldRecordCover (J Δ : ℝ) (o : ℕ) (i : Fin L) (past next : Set Disorder) (w p : ℝ) : Prop :=
  ∀ ω : Disorder, ∃ (N : ℕ) (T : Fin N → FieldRecord L),
      (Pairwise fun a b => Disjoint (T a).cell (T b).cell) ∧
      (∀ a, (T a).cell ⊆ {x | Function.update ω (o+i.val) x∈past} ∩ Icc (-1) 1) ∧
      ({x | Function.update ω (o+i.val) x∈next} ∩ Icc (-1) 1 ⊆
        (⋃ a,(T a).mark J Δ ω o i w) ∪ {1}) ∧
      ∀ a, 0<(T a).radius ∧ 0<(T a).mesh ∧ 0<(T a).slope i ∧
          (w/(T a).slope i+(T a).mesh)/(T a).radius≤p

/-- A past event has disjoint parent cells in each frozen field line.
Different cells can choose different frames and labels. The probability
bound is relative to the past event, so a later step can reuse this site
once earlier decisions are already part of its field record. -/
theorem prefix_record_step (J Δ : ℝ) (o : ℕ) (i : Fin L) (past next : Set Disorder)
    (pm : MeasurableSet past) (nm : MeasurableSet next) {w p : ℝ} (ww : 0≤w)
    (record : HasFieldRecordCover J Δ o i past next w p) :
    law next≤ENNReal.ofReal p*law past := by
  rw [law_resample_set next nm (o+i.val),law_resample_set past pm (o+i.val),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ω
  obtain ⟨N,T,dis,inc,cover,bud⟩ := record ω
  let P := {x : ℝ | Function.update ω (o+i.val) x∈past} ∩ Icc (-1) 1
  let E := {x : ℝ | Function.update ω (o+i.val) x∈next} ∩ Icc (-1) 1
  have total : ∑ a, volume (T a).cell≤volume P := by
    have eq := measure_iUnion (μ := volume) dis (fun _ => measurableSet_Ico)
    rw [tsum_fintype] at eq
    rw [← eq]
    exact measure_mono (iUnion_subset inc)
  have priced : volume E≤ENNReal.ofReal p*volume P := by
    have cover' := (measure_mono (μ := volume) cover).trans (measure_union_le ..)
    rw [measure_singleton,add_zero] at cover'
    refine (cover'.trans (measure_iUnion_fintype_le ..)).trans ?_
    calc
      _ ≤ ∑ a, ENNReal.ofReal p*volume (T a).cell := Finset.sum_le_sum fun a _ => by
        obtain ⟨rp,hp,sp,price⟩ := bud a
        exact ((T a).mark_volume J Δ ω o i ww rp hp sp).trans
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal price) _)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_right total _
  change WeakLink.unif {x | Function.update ω (o+i.val) x∈next}≤_ * WeakLink.unif {x | Function.update ω (o+i.val) x∈past}
  have mn : MeasurableSet {x : ℝ | Function.update ω (o+i.val) x∈next} := (measurable_update _) nm
  have mp : MeasurableSet {x : ℝ | Function.update ω (o+i.val) x∈past} := (measurable_update _) pm
  rw [WeakLink.unif,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    Measure.restrict_apply mn,Measure.restrict_apply mp]
  exact (mul_le_mul_right priced _).trans_eq (mul_left_comm ..)


/-- Product law for a chronological sequence of record-measurable marks.
The site, box, field resolution, frame and labels may change with the
stage. Reusing a site requires the same parent-cell cover of past history. -/
theorem prefix_record_history (J Δ : ℝ) (len offset : ℕ → ℕ) (site : ∀ j,Fin (len j))
    (history : ℕ → Set Disorder) (me : ∀ j,MeasurableSet (history j)) (w price : ℕ → ℝ)
    (wn : ∀ j,0≤w j) (cover : ∀ j, HasFieldRecordCover J Δ (offset j) (site j)
      (history j) (history (j+1)) (w j) (price j)) (n : ℕ) :
    law (history n)≤(∏ j∈Finset.range n,ENNReal.ofReal (price j))*law (history 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step := prefix_record_step J Δ (offset n) (site n) _ _ (me n) (me (n+1)) (wn n) (cover n)
    refine (step.trans (mul_le_mul_right ih _)).trans_eq ?_
    rw [Finset.prod_range_succ]; ac_rfl

end BoundedMBL
