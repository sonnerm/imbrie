import imbrie.QAGaugePinch
import imbrie.QAGaugeTrackRead
import imbrie.QAGaugeStitch

/-! # Tracking compressed residuals through the weak pass -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL PX PX.PW
namespace QAGauge.Track

variable {L : ℕ} {G : Finset (Fin L)} {Z Z' : GState L} {a : Track Z}
  {P P' : Params} {D : ℝ}

def PartialCost (G : Finset (Fin L)) (a : Track Z) (E : I1RLDefs.LocIso (QUNear.UL L) Z Z') (D : ℝ) : Prop :=
  ∃ p : Z.st.aIdx → ℝ, (∀ i, 0 ≤ p i) ∧ (∀ i, a.pick i →
    BlockCost G (Z.st.atom i).op (Z'.st.atom (QUNear.eaU E i)).op (a.mark i) (p i)) ∧ ∑ i, p i ≤ D

theorem PartialCost.initial {E : I1RLDefs.LocIso (QUNear.UL L) Z Z'} (ha : a.total E ≤ D) : PartialCost G a E D := by
  refine ⟨a.debit E,a.debit_nonneg E,?_,ha⟩
  intro i hi
  rw [debit,ite_eq_left hi]
  exact BlockCost.of_full le_rfl

theorem PartialCost.pass (c : QUNv.PCtx P P' Z Z') (π : I1WPass.Prim Z.st) (π' : I1WPass.Prim Z'.st)
    (E : I1RLDefs.LocIso (QUNear.UL L) (FC.cpassC P Z π (QUNv.lF P Z)) (FC.cpassC P' Z' π' (QUNv.lF P' Z')))
    (ha : a.NonPos) {m : ℕ} (hm : 0 < m) (h : PartialCost G a c.e D) :
    PartialCost G (a.pass (P := P) π (QUNv.lF P Z)) (stitch m (QUNv.passIsoN c π π') E) D := by
  obtain ⟨p,hp,h,hd⟩ := h
  refine ⟨Sum.elim p (fun _ => 0),?_,?_,?_⟩
  · rintro (i|q)
    · exact hp i
    · exact le_rfl
  · rintro (i|q) hi
    · have hg : ((FC.cpassC P Z π (QUNv.lF P Z)).st.atom (.inl i)).grade < m := by
        change (Z.st.atom i).grade < m
        rw [Atom.grade]
        cases hk : (Z.st.atom i).kind with
        | pos p s α I => exact (ha i hi ⟨p,s,α,I,hk⟩).elim
        | _ => exact hm
      erw [ea_stitch,ite_eq_left hg,QULocNF.op_atomE P' Z',QUNear.eaU_apply,QUNv.passIsoN_ea]
      exact h i hi
    · exact False.elim hi
  · refine (Fintype.sum_sum_type _).trans_le ?_
    simp only [Sum.elim_inl,Sum.elim_inr,Finset.sum_const_zero,add_zero]
    exact hd

theorem BlockCost.read {A A' : Op L} {f : Config L → ℝ} (h : BlockCost G A A' f D)
    {u v : Config L} (hu : ∀ i ∉ G, u i = v i) :
    |((A' u u).re - (A' v v).re) - ((A u u).re - (A v v).re) - (f u - f v)| ≤ 2 * D := by
  obtain ⟨g,hg,hp⟩ := h
  have he := hg u v (fun i hi => hu i (Finset.mem_compl.1 hi))
  refine le_trans (le_of_eq ?_) ((QUP5.abs_row_sub_le
    (I1FTens.pinch Gᶜ A' - I1FTens.pinch Gᶜ A) (shiftOp (f+g)) u v).trans
      (mul_le_mul_of_nonneg_left hp (by norm_num)))
  congr 1
  simp only [Matrix.sub_apply,Complex.sub_re,I1FTens.pinch_apply,implies_true, ↓reduceIte,shiftOp,
    Matrix.diagonal_apply_eq,Complex.ofReal_re,Pi.add_apply,he]
  ring

theorem PartialCost.read {ρ : QPFRow.FormalRow} {w w' : I1WRun.WSt ρ.L}
    {G : Finset (Fin ρ.L)} {a : Track w.Y} {E : I1RLDefs.LocIso (QUNear.UL ρ.L) w.Y w'.Y}
    (h : PartialCost G a E D) (hu : ∀ i ∉ G, ρ.u w.Y.st.plus i = ρ.u' w.Y.st.plus i) :
    |∑ i ∈ a.selected, QFEgNeed.dRow (ρ := ρ) w w' E i - a.signal (ρ.u w.Y.st.plus) (ρ.u' w.Y.st.plus)| ≤
      2 * D := by
  obtain ⟨p,hp,h,hd⟩ := h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by norm_num))
  unfold selected signal
  rw [Finset.sum_filter,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hi : a.pick i
  · simp only [piece,hi,↓reduceIte]
    exact (h i hi).read hu
  · simp only [piece,hi,↓reduceIte,Pi.zero_apply,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (hp i)

end QAGauge.Track
