import imbrie.QAPairRun

/-! # Two-point bounds for every rotation tail -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel ImbrieModel.CrowdedRun PX.SB

namespace QAPair
variable {D : Setup} {L : ℕ}

theorem tail (J : Move D) (N : ℕ) :
    ∀ (k : ℕ) (j : (I1ZRoster.rTailFam (I1YRoster.yRun N J.mask D.o L k).tail).idx),
      Reg J 1 (fun x => (tailFam (Prefix.run D.χ D.n N J.mask D.γ x D.o L k).tail).term
        ((I1ZSkel.tailIso _ _ (I1YSkel.run_relY D.χ D.n N J.mask D.γ x D.o L k).tail).e.symm j))
        ((I1ZRoster.rTailFam (I1YRoster.yRun N J.mask D.o L k).tail).term j)
  | 0, j => Empty.elim j
  | k + 1, j => by
    have ih := tail J N k
    have hr := run J N (L := L) k
    obtain ⟨hgs, hoff, hord⟩ := adv N (k + 1) hr (QULa.yRun_hard N k)
    rcases j with ⟨i, m, p⟩ | ⟨kk, p⟩
    · have e1 : ∀ x, (tailFam (Prefix.run D.χ D.n N J.mask D.γ x D.o L (k + 1)).tail).term
          ((I1ZSkel.tailIso _ _ (I1YSkel.run_relY D.χ D.n N J.mask D.γ x D.o L (k + 1)).tail).e.symm
            (Sum.inl ⟨i, m, p⟩)) =
          Prefix.scale ((m.factorial : ℝ)⁻¹)
            ((Prefix.layer (Prefix.generators D.χ D.n x D.o (k + 1) (Prefix.run D.χ D.n N J.mask D.γ x D.o L k))
              [(tailFam (Prefix.run D.χ D.n N J.mask D.γ x D.o L k).tail).term
                ((I1ZSkel.tailIso _ _ (I1YSkel.run_relY D.χ D.n N J.mask D.γ x D.o L k).tail).e.symm i)] m).getD p.val
              (QPMRStart.dT false)) := fun x =>
        (QPMRStart.ev_add_inl _ _ _).trans (QPMRStart.ev_rotate _ _ i m p)
      have hl := ls_layer hgs (ls_single (ih i)) m
      simp only [e1]
      exact scale (hl.get p.val p.2) ((m.factorial : ℝ)⁻¹) ((m.factorial : ℚ)⁻¹)
        (by push_cast; rfl) (by positivity)
    · have e1 : ∀ x, (tailFam (Prefix.run D.χ D.n N J.mask D.γ x D.o L (k + 1)).tail).term
          ((I1ZSkel.tailIso _ _ (I1YSkel.run_relY D.χ D.n N J.mask D.γ x D.o L (k + 1)).tail).e.symm
            (Sum.inr ⟨kk, p⟩)) =
          ((Prefix.correction (Prefix.generators D.χ D.n x D.o (k + 1) (Prefix.run D.χ D.n N J.mask D.γ x D.o L k))
              (((Prefix.run D.χ D.n N J.mask D.γ x D.o L k).regular.filter (Prefix.select (k + 1))).map
                Prefix.offPart)
              (((Prefix.run D.χ D.n N J.mask D.γ x D.o L k).diagonal ++
                ((Prefix.run D.χ D.n N J.mask D.γ x D.o L k).regular.filter (Prefix.select (k + 1))).map
                  Prefix.diagonalPart) ++
                (Prefix.run D.χ D.n N J.mask D.γ x D.o L k).regular.filter
                  (fun a => !Prefix.select (k + 1) a)) (kk + N)).getD p.val (QPMRStart.dT false)) := fun x =>
        (QPMRStart.ev_add_inr _ _ _).trans (QPMRStart.ev_series _ _)
      have hl := ls_correction hgs hoff hord (kk + N)
      simp only [e1]
      exact hl.get p.val p.2
end QAPair
