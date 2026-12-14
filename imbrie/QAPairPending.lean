import imbrie.QAPairOrigin

/-! # One residual per moving pending term -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel ImbrieModel.CrowdedRun PX.SB

namespace QAPair
variable {D : Setup} {L : ℕ} {J : Move D}

theorem raiseFactor {f : Disorder → Prefix.Regular L} {y : I1ZRoster.RT L} (hf : Reg J 1 f y) :
    Reg J 98 f y := by
  refine ⟨hf.1, hf.2.1, fun s => ?_⟩
  have h := hf.2.2 s
  have hw : wt D 98 y = 98 * wt D 1 y := by unfold wt; ring
  simp only [Bool.false_eq_true, ↓reduceIte, hw] at h ⊢
  have hn : wt D 1 y ≤ 98 * wt D 1 y := by linarith [h.nonneg]
  have hc (w : Disorder) : 0 ≤ cap D.o w y.visit := le_min zero_le_one (QUJetOcc.radius_nonneg _ _)
  exact ⟨h.nonneg.trans hn,
    h.left.trans (mul_le_mul_of_nonneg_left (by gcongr) (hc _)),
    h.right.trans (mul_le_mul_of_nonneg_left (by gcongr) (hc _)),
    h.delta.trans (mul_le_mul_of_nonneg_right hn (div_nonneg J.δ0 J.mp.le))⟩

theorem origins (J : Move D) (N : ℕ) :
    ∀ k, ELS J 98 (fun x => QPMRStart.OLev (I1YSkel.prunOLY D.χ D.n N J.mask D.γ x D.o L k))
      (I1YRoster.yPrun N J.mask D.o L k)
  | 0 => by
    have hl : LS J 1 (fun x => (Prefix.leaves D.γ x D.o L).filter fun a => !J.mask (D.o + a.visit.lo))
        ((I1ZRoster.rLeaves L).filter fun a => !J.mask (D.o + a.visit.lo)) :=
      ls_filter (ls_leaves J L) (fun a y ha => by simp [(I1ZSkel.sk_eq_iff.mp ha).2.1])
    refine (els_zipWith hl (fun _ => QPMRStart.entryOf (fun x => ⟨0, x, SFam.ofList [x]⟩)
      (fun y => ⟨0, y, I1ZRoster.RFam.ofList [y]⟩) (fun _ _ h => I1ZSkel.FIso.ofList (I1ZSkel.lsk_single h)))
      (fun y => ⟨0, y, I1ZRoster.RFam.ofList [y]⟩) ?_).congr fun x => ?_
    · intro f y _ hf
      refine ⟨fun x _ => f x, fun x => ?_, fun j => ?_⟩
      · simp only [QPMRStart.entryOf, hf.1 x, ↓reduceDIte]
        congr 1
        funext j
        obtain ⟨jv, hjv⟩ := j
        have : jv = 0 := by simpa using hjv
        subst this
        exact QPMRStart.ev_ofList _ _
      · obtain ⟨jv, hjv⟩ := j
        have : jv = 0 := by simpa using hjv
        subst this
        exact raiseFactor hf
    · exact (QPMRStart.olev_ofMap _ _ _ _ _ _ _ _).symm
  | k + 1 => by
    have ih := origins J N k
    have hr := run J N (L := L) k
    obtain ⟨hgs, hoff, -⟩ := adv N (k + 1) hr (QULa.yRun_hard N k)
    refine (els_append (els_rot ih hgs) (els_zipWith hoff (fun x => QPMRStart.entryOf
      (fun a => ⟨k + 1, Prefix.residual D.χ D.n x D.o a, SFam.integral
        (Prefix.generators D.χ D.n x D.o (k + 1) (Prefix.run D.χ D.n N J.mask D.γ x D.o L k))
        (Prefix.residual D.χ D.n x D.o a)⟩)
      (fun y => ⟨k + 1, y, I1ZRoster.RFam.integral (I1YRoster.yGens (k + 1) (I1YRoster.yRun N J.mask D.o L k)) y⟩)
      (fun a y hay => I1ZSkel.FIso.integral (x := Prefix.residual D.χ D.n x D.o a) (hgs.lsk x) hay))
      (fun y => ⟨k + 1, y, I1ZRoster.RFam.integral (I1YRoster.yGens (k + 1) (I1YRoster.yRun N J.mask D.o L k)) y⟩) ?_)).congr
      fun x => ?_
    · intro f y hy hf
      refine ⟨fun x j => (SFam.integral
        (Prefix.generators D.χ D.n x D.o (k + 1) (Prefix.run D.χ D.n N J.mask D.γ x D.o L k))
        (Prefix.residual D.χ D.n x D.o (f x))).term ((I1ZSkel.FIso.integral (x := Prefix.residual D.χ D.n x D.o (f x)) (hgs.lsk x) (hf.1 x)).e.symm j),
        fun x => ?_, fun j => ?_⟩
      · simp only [QPMRStart.entryOf, hf.1 x, ↓reduceDIte]
      · obtain ⟨m, pp⟩ := j
        have hl := ls_layer hgs (ls_single (residual hf ((QULa.hl_off (QULa.hl_filter _ (QULa.yRun_hard N k).2.1)) _ hy))) m
        have e2 : (fun x => (SFam.integral
            (Prefix.generators D.χ D.n x D.o (k + 1) (Prefix.run D.χ D.n N J.mask D.γ x D.o L k))
            (Prefix.residual D.χ D.n x D.o (f x))).term
              ((I1ZSkel.FIso.integral (x := Prefix.residual D.χ D.n x D.o (f x)) (hgs.lsk x) (hf.1 x)).e.symm ⟨m, pp⟩)) =
            fun x => Prefix.scale (((m + 1).factorial : ℝ)⁻¹)
              ((Prefix.layer (Prefix.generators D.χ D.n x D.o (k + 1)
                (Prefix.run D.χ D.n N J.mask D.γ x D.o L k)) [Prefix.residual D.χ D.n x D.o (f x)] m).getD
                pp.val (QPMRStart.dT false)) := funext fun x => QPMRStart.ev_integral _ _ m pp
        rw [e2]
        exact scale (hl.get pp.val pp.2) (((m+1).factorial : ℝ)⁻¹) (((m+1).factorial : ℚ)⁻¹) (by push_cast; rfl) (by positivity)
    · show _ = QPMRStart.OLev (I1ZSkel.OL.append _ _)
      rw [QPMRStart.olev_append]
      congr 1
      · exact (QPMRStart.olev_mapRot _ _).symm
      · exact (QPMRStart.olev_ofMap _ _ _ _ _ _ _ _).symm

end QAPair
