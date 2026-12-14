import imbrie.QPBXTermsC

/-! Budget splitting along a list of connector-exposing expressions. -/

set_option autoImplicit false
noncomputable section

namespace QAEncoder.Anchors
variable {L : ℕ}

def Split (R : QPBXTC.CEx L → ℝ → Prop) (l : List (QPBXTC.CEx L)) (b : ℝ) : Prop :=
  ∀ (m) (es : Fin m → QPBXTC.CEx L), List.ofFn es = l →
    ∃ bs : Fin m → ℝ, (∀ i, R (es i) (bs i)) ∧ ∑ i, bs i ≤ b

theorem Split.nil {R : QPBXTC.CEx L → ℝ → Prop} {b : ℝ} (hb : 0 ≤ b) : Split R [] b := by
  rintro (_ | m) es he
  · exact ⟨fun _ => 0, fun i => i.elim0, by simpa using hb⟩
  · rw [List.ofFn_succ] at he; cases he

theorem Split.cons {R : QPBXTC.CEx L → ℝ → Prop} {l : List (QPBXTC.CEx L)} {b x y : ℝ} {e : QPBXTC.CEx L}
    (h : R e x) (hs : Split R l y) (hb : x + y ≤ b) : Split R (e :: l) b := by
  rintro (_ | m) es he
  · cases he
  · rw [List.ofFn_succ] at he
    obtain ⟨rfl,htail⟩ := List.cons.inj he
    obtain ⟨bs,hb₁,hb₂⟩ := hs m _ htail
    refine ⟨Fin.cons x bs,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using h
      · simpa only [Fin.cons_succ] using hb₁ j
    · rw [Fin.sum_univ_succ]
      simpa only [Fin.cons_zero,Fin.cons_succ] using
        (add_le_add_right hb₂ x).trans hb

end QAEncoder.Anchors
