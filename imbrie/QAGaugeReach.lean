import imbrie.QAGaugeSurvival
import imbrie.QRLEFactsAsm

/-! # The radius of the original interval in each column

Visible positive atoms have a site on the changed set in their
original interval. If this site belongs to the chosen core, the atom
survived that birth only by being younger. Outside it one can use
the separation in the admissible plan. This gives a grade or distance
floor for the envelope measured at promotion.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX PX.PW PX.RS

namespace QAGauge

section Geom
variable {L : ℕ} {Y : GState L} {c : QPT2Cat.T2Class} {h : QPT2Cat.KRow}
  {j : Y.st.aIdx} {p : ℕ} {s y : Fin L} {α : ℝ} {I : Finset (Fin L)}

theorem Survivor.tag {P : PX.Params} {a : FH.BirthRec}
    (hs : Survivor P c.hist h.t Y) (hm : Monotone P.a)
    (hj : (Y.st.atom j).kind = .pos p s α I) (ha : a ∈ c.hist) (ht : a.k < h.t)
    (hy : y ∈ I) (hb : (y.val : ℤ) ∈ QPGeoFz.qS a) : P.a (a.k + 1) ≤ p := by
  have hclip : y ∈ clip L a.B := mem_clip.2 (Finset.mem_Icc.1 hb)
  obtain ⟨i,hi⟩ := List.mem_iff_get.1 (QRLE.mem_birthsAt_self ha)
  let τ : I1OpStep.TIx L (I1OpRun.birthsAt c.hist a.k) := ⟨i,by rw [hi]; exact ⟨y,hclip⟩⟩
  have he : I1OpStep.tB τ = a.B := by change ((I1OpRun.birthsAt c.hist a.k).get i).2.1 = _; rw [hi]
  refine (hm (by omega : a.k+1 ≤ a.k+2)).trans (hs.grade _ _ _ _ _ hj a.k ht τ ?_)
  rw [he]
  exact Finset.not_disjoint_iff.2 ⟨y,hy,hclip⟩

def exitGrade (M : ℕ) (f : ℝ) := max 1 ⌊2*f / (M : ℝ)⌋₊

end Geom
end QAGauge
