import imbrie.ext.bounded_mbl.RepairedBlockSpectrum
import imbrie.ext.bounded_mbl.MeasurableCoreBasis

/-! # A measurable exact frame for the jointly pinned repaired blocks -/

open MBL MBL.Imbrie Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Classical

noncomputable section
namespace BoundedMBL.RepairedBlockSpectrum

private theorem measurable_pinch {L : ℕ} {τ : Type*} [Fintype τ] [DecidableEq τ]
    (P : Fin L → τ) (J Δ : ℝ) : Measurable (fun x => sectorPinch (charge P) (matrix J Δ x)) := by
  apply Measurable.of_eval_matrix
  intro s t
  by_cases h : charge P s = charge P t
  · simp only [sectorPinch,Matrix.of_apply,ite_eq_left h]
    simp only [matrix,boxHam,chainHam,Matrix.sum_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Nat.zero_add,fields,Fin.is_lt,↓reduceDIte,Fin.eta]
    fun_prop
  · simp only [sectorPinch,Matrix.of_apply,ite_eq_right h]
    exact measurable_const

/-- A Borel choice of a labeled frame. The selector's inputs include both
matrix and ordered energies, so it preserves the labels at ties as well. -/
private theorem measurable_labeled_frame {L : ℕ} {Ω κ : Type*} [MeasurableSpace Ω] [DecidableEq κ]
    (q : Config L → κ) (H : Ω → Op L) (e : Ω → Config L → ℝ)
    (mH : Measurable H) (me : Measurable e)
    (frames : ∀ ω, ∃ U : unitaryGroup (Config L) ℂ,
      (∀ s t, q s ≠ q t → (U : Op L) s t = 0) ∧
      inEigenbasis U (H ω) = diagonal (fun s => (e ω s : ℂ))) :
    ∃ f : Ω → unitaryGroup (Config L) ℂ, Measurable f ∧ ∀ ω,
      (∀ s t, q s ≠ q t → (f ω : Op L) s t = 0) ∧
      inEigenbasis (f ω) (H ω) = diagonal (fun s => (e ω s : ℂ)) := by
  let G := unitaryGroup (Config L) ℂ
  let X := {A : Op L × (Config L → ℝ) // ∃ U : G,
    (∀ s t, q s ≠ q t → (U : Op L) s t = 0) ∧
    inEigenbasis U A.1 = diagonal (fun s => (A.2 s : ℂ))}
  have compact : IsCompact (G : Set (Op L)) :=
    (isCompact_closedBall (0 : Op L) 1).of_isClosed_subset isClosed_unitary (by
      intro Y hY
      simpa [Metric.mem_closedBall] using (CStarRing.norm_coe_unitary (⟨Y,hY⟩ : unitary (Op L))).le)
  let : CompactSpace G := isCompact_iff_compactSpace.mp compact
  let A (p : X × G) := p.1.val.1
  let E (p : X × G) := p.1.val.2
  let U (p : X × G) : Op L := p.2.val
  have hU : Continuous U := continuous_subtype_val.comp continuous_snd
  have hA : Continuous A := continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have hE : Continuous E := continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
  have hrot : Continuous (fun p : X × G => inEigenbasis p.2 (A p)) := (hU.mul hA).mul hU.star
  have hdiag (s t : Config L) : Continuous (fun p : X × G => (diagonal (fun a => (E p a : ℂ))) s t) := by
    by_cases eq : s=t
    · subst t
      simp only [diagonal_apply_eq]
      exact Complex.continuous_ofReal.comp ((continuous_apply s).comp hE)
    · simp only [diagonal_apply_ne _ eq]
      exact continuous_const
  let R : Set (X × G) := {p | (∀ s t, q s ≠ q t → U p s t = 0) ∧
    inEigenbasis p.2 (A p) = diagonal (fun s => (E p s : ℂ))}
  have closed : IsClosed R := by
    have off : IsClosed {p : X × G | ∀ s t, q s ≠ q t → U p s t = 0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_eq (hU.matrix_elem s t) continuous_const
    have dg : IsClosed {p : X × G | inEigenbasis p.2 (A p) = diagonal (fun s => (E p s : ℂ))} := by
      exact isClosed_eq hrot (continuous_matrix hdiag)
    exact off.inter dg
  obtain ⟨g,mg,hg⟩ := compact_selector R closed (fun x => x.property)
  let input (ω : Ω) : X := ⟨(H ω,e ω),frames ω⟩
  exact ⟨g ∘ input,mg.comp (mH.prodMk me).subtype_mk,fun ω => hg (input ω)⟩

/-- One exact labeled sector frame is measurable entrywise and is unchanged
by any shift constant on each block. -/
theorem measurable_common_frame {L : ℕ} {τ : Type*} [Fintype τ] [DecidableEq τ]
    (P : Fin L → τ) (anchor : τ → Fin L) (right : Function.RightInverse anchor P) (J Δ : ℝ) :
    ∃ U : (Fin L → ℝ) → unitaryGroup (Config L) ℂ,
      (∀ s t, Measurable (fun x => (U x : Op L) s t)) ∧
      (∀ x (h : τ → ℝ), U (x + fun j => h (P j)) = U x) ∧
      (∀ x s t, charge P s ≠ charge P t → (U x : Op L) s t = 0) ∧
      ∀ x, inEigenbasis (U x) (sectorPinch (charge P) (matrix J Δ x)) =
        diagonal (fun s => (energy P anchor J Δ x s : ℂ)) := by
  obtain ⟨V,mV,v⟩ := measurable_labeled_frame (charge P) _ _ (measurable_pinch P J Δ)
    (measurable_pi_iff.mpr (measurable_energy P anchor J Δ)) (common_frame P anchor J Δ)
  let U x := V (centered P anchor x)
  have mc : Measurable (centered P anchor) := by
    unfold centered
    fun_prop
  refine ⟨U,fun s t => ((measurable_subtype_coe.comp mV).eval_matrix (i := s) (j := t)).comp mc,
    ?_,fun x => (v (centered P anchor x)).1,?_⟩
  · intro x h
    change V (centered P anchor (x + fun j => h (P j))) = V (centered P anchor x)
    apply congrArg V
    funext j
    simp [centered,right (P j)]
  · intro x
    let y := centered P anchor x
    let q (s : Config L) : ℂ := anchorValue P anchor x s
    have pin : sectorPinch (charge P) (matrix J Δ x) = sectorPinch (charge P) (matrix J Δ y) + diagonal q := by
      rw [recover P anchor J Δ x]
      ext s t
      by_cases eq : s=t
      · subst t; simp [sectorPinch,y,q]
      · simp [sectorPinch,y,q,diagonal_apply_ne _ eq]
    have comm : Commute (V y : Op L) (diagonal q) := by
      ext s t
      rw [mul_diagonal,diagonal_mul]
      by_cases eq : charge P s = charge P t
      · simp [q,anchorValue,eq,mul_comm]
      · simp [(v y).1 s t eq]
    have yx : y + (fun j => x (anchor (P j))) = x := by
      funext j
      simp [y,centered]
    have en (s : Config L) : energy P anchor J Δ y s + anchorValue P anchor x s = energy P anchor J Δ x s := by
      have e := energy_shift P anchor right J Δ y (fun k => x (anchor k)) s
      rw [yx] at e
      exact e.symm
    change inEigenbasis (V y) _ = _
    rw [pin]
    have dg := (v y).2
    unfold inEigenbasis at dg ⊢
    rw [mul_add,add_mul,dg,comm.eq,mul_assoc (diagonal q),
      show (V y : Op L)*star (V y : Op L)=1 from Unitary.coe_mul_star_self (V y),mul_one,diagonal_add]
    congr 1
    funext s
    change (energy P anchor J Δ y s : ℂ) + (anchorValue P anchor x s : ℂ) =
      (energy P anchor J Δ x s : ℂ)
    rw [← Complex.ofReal_add,en]

end BoundedMBL.RepairedBlockSpectrum
