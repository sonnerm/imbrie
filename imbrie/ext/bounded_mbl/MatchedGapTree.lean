import imbrie.ext.bounded_mbl.JointCutSpectrum
import imbrie.ext.bounded_mbl.LabelChargeSecant

/-! # Tree windows for strongly matched exact pairs without spectral isolation -/

open MBL MBL.Imbrie Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
variable {L : ℕ}

private abbrev Frame (L : ℕ) := unitaryGroup (Config L) ℂ
private def totalFrame (U : Frame L) :=
  ∀ i j, blockCharge Finset.univ i≠blockCharge Finset.univ j → (U:Op L) i j=0

private def pairTest (S : Finset (Fin L)) (s t : Config L) (center : ℂ) (ε : ℝ)
    (H P : Op L) (U : Frame L) : Prop :=
  totalFrame U ∧ (inEigenbasis U H).IsDiag ∧
    (∀ k, k=s ∨ k=t → 3/4 ≤ ‖((U:Op L)*star P) k k‖^2 ∧ labelChargeMoment S U k ≤ 1/16) ∧
    ‖frameGap U H s t-center‖ ≤ ε

private theorem closed_pairTest (S : Finset (Fin L)) (s t : Config L) (center : ℂ) (ε : ℝ) :
    IsClosed {p : Op L × Op L | ∃ U, pairTest S s t center ε p.1 p.2 U} := by
  let G := Frame L
  have compact : IsCompact (G : Set (Op L)) :=
    (isCompact_closedBall (0 : Op L) 1).of_isClosed_subset isClosed_unitary (by
      intro X hX
      simpa [Metric.mem_closedBall] using (CStarRing.norm_coe_unitary (⟨X,hX⟩ : unitary (Op L))).le)
  let : CompactSpace G := isCompact_iff_compactSpace.mp compact
  let T := (Op L × Op L) × G
  let U (z : T) : Op L := z.2
  have uc : Continuous U := continuous_subtype_val.comp continuous_snd
  have dc : Continuous (fun z : T => inEigenbasis z.2 z.1.1) := (uc.mul (continuous_fst.comp continuous_fst)).mul uc.star
  have pc : Continuous (fun z : T => U z*star z.1.2) := uc.mul (continuous_snd.comp continuous_fst).star
  have sec : IsClosed {z : T | totalFrame z.2} := by
    simp only [totalFrame,Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (uc.matrix_elem i j) continuous_const
  have di : IsClosed {z : T | (inEigenbasis z.2 z.1.1).IsDiag} := by
    simp only [Matrix.IsDiag,Pairwise,Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (dc.matrix_elem i j) continuous_const
  have cm k : Continuous (fun z : T => labelChargeMoment S z.2 k) :=
    continuous_finsetSum _ fun j _ => ((uc.matrix_elem k j).norm.pow 2).mul continuous_const
  let F := {z : T | pairTest S s t center ε z.1.1 z.1.2 z.2}
  have rows : IsClosed {z : T | ∀ k, k=s ∨ k=t →
      3/4 ≤ ‖(U z*star z.1.2) k k‖^2 ∧ labelChargeMoment S z.2 k ≤ 1/16} := by
    simp only [Set.ofPred_forall,Set.ofPred_and]
    exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      (isClosed_le continuous_const ((pc.matrix_elem k k).norm.pow 2)).inter (isClosed_le (cm k) continuous_const)
  have closed : IsClosed F := sec.inter (di.inter (rows.inter
    (isClosed_le (((dc.matrix_elem s s).sub (dc.matrix_elem t t)).sub continuous_const).norm continuous_const)))
  have eq : {p : Op L × Op L | ∃ U, pairTest S s t center ε p.1 p.2 U} = Prod.fst '' F := by
    ext p
    exact ⟨fun ⟨u,hu⟩ => ⟨(p,u),hu,rfl⟩,fun ⟨⟨_,u⟩,hu,rfl⟩ => ⟨u,hu⟩⟩
  exact eq ▸ isClosedMap_fst_of_compactSpace _ closed

namespace SplitBox
variable (b : SplitBox L)

/-- The reference can depend on all centered child fields. One exact
charge-preserving physical frame must pass the row tests for both sources. -/
def matchedGap (J Δ : ℝ) (P : (Fin L → ℝ) → unitaryGroup (Config L) ℂ)
    (s t : Config L) (center : ℂ) (ε : ℝ) : Set Disorder :=
  {ω | ∃ U, pairTest b.left s t center ε (boxHam J Δ ω b.offset L) (P (b.shape ω)) U}

theorem mem_matchedGap (J Δ : ℝ) (P : (Fin L → ℝ) → unitaryGroup (Config L) ℂ)
    (s t : Config L) (center : ℂ) (ε : ℝ) (ω : Disorder) :
    ω ∈ b.matchedGap J Δ P s t center ε ↔ ∃ U : unitaryGroup (Config L) ℂ,
      (∀ i j, blockCharge Finset.univ i≠blockCharge Finset.univ j → (U:Op L) i j=0) ∧
      (inEigenbasis U (boxHam J Δ ω b.offset L)).IsDiag ∧
      (∀ k, k=s ∨ k=t → 3/4 ≤ ‖((U:Op L)*star (P (b.shape ω):Op L)) k k‖^2 ∧ labelChargeMoment b.left U k ≤ 1/16) ∧
      ‖frameGap U (boxHam J Δ ω b.offset L) s t-center‖ ≤ ε := Iff.rfl

theorem measurable_matchedGap (J Δ : ℝ) (P : (Fin L → ℝ) → unitaryGroup (Config L) ℂ)
    (mp : Measurable P) (s t : Config L) (center : ℂ) (ε : ℝ) :
    MeasurableSet (b.matchedGap J Δ P s t center ε) := by
  have mh : Measurable (fun ω => boxHam J Δ ω b.offset L) := by
    apply Measurable.of_eval_matrix
    exact fun i j => measurable_sweep_entry (fun _ => id) (fun _ => 0) J Δ b.offset 0 i j
  exact (mh.prodMk (measurable_subtype_coe.comp (mp.comp b.measurable_shape)))
    (closed_pairTest b.left s t center ε).measurableSet

theorem matched_gap_diameter (J Δ : ℝ) (P : (Fin L → ℝ) → unitaryGroup (Config L) ℂ)
    (s t : Config L) (diff : 1 < |blockCharge b.left s-blockCharge b.left t|)
    (center : ℂ) (ε : ℝ) (ω : Disorder) (x y : ℝ)
    (hx : shiftFields (regionFields b.offset b.left) x ω ∈ b.matchedGap J Δ P s t center ε)
    (hy : shiftFields (regionFields b.offset b.left) y ω ∈ b.matchedGap J Δ P s t center ε) :
    |x-y| ≤ 2*(ε/(|blockCharge b.left s-blockCharge b.left t|-1)) := by
  let ν h := shiftFields (regionFields b.offset b.left) h ω
  have shift : shiftFields (regionFields b.offset b.left) (x-y) (ν y)=ν x := by
    funext j; by_cases hj : j ∈ regionFields b.offset b.left <;> simp [ν,shiftFields,hj]
  obtain ⟨U,_,du,ou,wx⟩ := hx
  obtain ⟨V,_,dv,ov,wy⟩ := hy
  simp only [b.shape_left] at ou ov
  have sec := matched_gap_secant J Δ b.offset b.left (ν y) (x-y) U V (P (b.shape ω)) s t
    (shift ▸ du) dv (fun k hk => (ou k hk).1) (fun k hk => (ov k hk).1) (fun k hk => (ou k hk).2)
  rw [shift] at sec
  have tr := norm_sub_le (frameGap U (boxHam J Δ (ν x) b.offset L) s t-center)
    (frameGap V (boxHam J Δ (ν y) b.offset L) s t-center)
  rw [sub_sub_sub_cancel_right] at tr
  exact (by rw [← mul_div_assoc,le_div_iff₀ (sub_pos.mpr diff)]
            exact sec.trans (tr.trans (by linarith only [wx,wy])))

private theorem matched_common (J Δ : ℝ) (P : (Fin L → ℝ) → unitaryGroup (Config L) ℂ)
    (s t : Config L) (total : blockCharge Finset.univ s=blockCharge Finset.univ t)
    (center : ℂ) (ε h : ℝ) {ω ν : Disorder} (fields : ∀ r : Fin L, ν (b.offset+r.val)=ω (b.offset+r.val)+h) :
    ν ∈ b.matchedGap J Δ P s t center ε ↔ ω ∈ b.matchedGap J Δ P s t center ε := by
  let d (j : Config L) := ((h*blockCharge Finset.univ j:ℝ):ℂ)
  have same : b.shape ν=b.shape ω := by
    funext r; by_cases hr : r ∈ b.left <;> simp [shape,fields,hr]
  have hs : boxHam J Δ ν b.offset L=boxHam J Δ ω b.offset L+diagonal d := by
    rw [← boxHam_shiftFields]
    unfold boxHam chainHam
    apply Finset.sum_congr rfl
    intro r _; simp [shiftFields,mem_regionFields,fields]
  have transform (U : Frame L) (cons : totalFrame U) :
      inEigenbasis U (boxHam J Δ ν b.offset L)=inEigenbasis U (boxHam J Δ ω b.offset L)+diagonal d := by
    have comm : (U:Op L)*diagonal d=diagonal d*(U:Op L) := by
      ext i j
      by_cases eq : blockCharge Finset.univ i=blockCharge Finset.univ j
      · simp [diagonal_mul,mul_diagonal,d,eq,mul_comm]
      · simp [diagonal_mul,mul_diagonal,cons i j eq]
    rw [hs]; simp only [inEigenbasis,mul_add,add_mul,comm,Matrix.mul_assoc (diagonal d),
      show (U:Op L)*star (U:Op L)=1 from Unitary.coe_mul_star_self U,mul_one]
  apply exists_congr
  intro U
  refine and_congr_right fun cons => ?_
  have diag : (inEigenbasis U (boxHam J Δ ν b.offset L)).IsDiag ↔ (inEigenbasis U (boxHam J Δ ω b.offset L)).IsDiag := by
    simp only [transform U cons,Matrix.IsDiag,Pairwise,Matrix.add_apply]
    exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun ne => by simp [diagonal_apply_ne _ ne]
  rw [diag]
  simp only [same,frameGap,transform U cons,Matrix.add_apply,diagonal_apply_eq,d,total,add_sub_add_right_eq_sub]

/-- Both children pay the same window cost. No source separation, bound on
hopping, or nondegeneracy of the restored spectrum is assumed. -/
theorem matched_gap_tree_window (J Δ : ℝ) (P : (Fin L → ℝ) → unitaryGroup (Config L) ℂ)
    (mp : Measurable P) (s t : Config L) (total : blockCharge Finset.univ s=blockCharge Finset.univ t)
    (diff : 1 < |blockCharge b.left s-blockCharge b.left t|) (center : ℂ) (ε : ℝ) (A B : CutHistory)
    (ls : A.sites=regionFields b.offset b.left) (rs : B.sites=regionFields b.offset b.leftᶜ) :
    ∃ w : CutHistory.SliceWindow A B, w.event=b.matchedGap J Δ P s t center ε ∧
      w.cost=ENNReal.ofReal (ε/(|blockCharge b.left s-blockCharge b.left t|-1)) := by
  exact b.window_of_shift_diameter _ (b.measurable_matchedGap J Δ P mp s t center ε) _
    (fun h => b.matched_common J Δ P s t total center ε h)
    (b.matched_gap_diameter J Δ P s t diff center ε) A B ls rs

end SplitBox
end BoundedMBL
