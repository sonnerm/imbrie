import imbrie.QFEtR5Frz
import imbrie.SLPolar
import imbrie.QUO2aRun
import imbrie.QPRLT1
import imbrie.QPD8bRad
import imbrie.QPT1Price
import imbrie.FCRun
import imbrie.QPT1Def
/-! # QFEtProvM · `ProvInModeStmt` and `HresModeStmt` (worker `QFEtProvM`, round five, track engtyi)
New file; nothing existing is edited.
* `provInMode : QFEtR5Frz.ProvInModeStmt` (field by field).
* `hresMode_of : ModeEqStmt → OwnModeF3gStmt → HresModeStmt`.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open ImbrieModel PX QPT1Def
open QPT1Price QPRLT1 ImbrieModel.SLPolar QUO2aRun QPD8b
namespace QFEtProvM

/-- **`ProvIn` reads the provider and the modes only through the copy.** -/
theorem provInMode : QFEtR5Frz.ProvInModeStmt := by
  intro F par' γ L e r y R1 R2 cn1 cn2 hR hrun hP
  have hrun' : ∀ k ≤ jOf F.par e,
      wRunR par' (WT F par' γ (ofBox e y)) R1 cn1 (ofBox e y) 0
        (QUGCeRun.startL F par' γ L e r y) I1Geom.reg0 (decH r.1) k =
      wRunR par' (WT F par' γ (ofBox e y)) R2 cn2 (ofBox e y) 0
        (QUGCeRun.startL F par' γ L e r y) I1Geom.reg0 (decH r.1) k := fun k hk => hrun k hk
  have hRR : ∀ k, k < jOf F.par e → R1 k = R2 k := fun k hk =>
    funext fun q => funext fun Z => hR k hk q Z
  exact
  { step := fun k hk => by
      have h1 := hrun' k hk.le
      have h2 := hrun' (k + 1) (Nat.succ_le_of_lt hk)
      have := hP.step k hk
      unfold QRS5Z.ZCStepP at this ⊢
      rw [h1, h2]
      exact this
    reg := fun k hk => by
      have := hP.reg k hk
      rw [hrun k hk.le]
      exact this
    pass := fun k hk => by
      have := hP.pass k hk
      rw [hrun k hk.le]
      exact this
    hg := fun k hk => by
      have := hP.hg k hk
      rw [hrun k hk.le]
      exact this
    asg := hP.asg
    rot := fun k hk => by
      have := hP.rot k hk
      rw [hrun k hk.le, hRR k hk]
      exact this
    span0 := hP.span0 }

/-- **`hres` of the core rows at `modeOf T`**, from `ModeEqStmt` and `OwnModeF3gStmt`. -/
theorem hresMode_of (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw)
    (hmode : QFEtR5Frz.ModeEqStmt) (hown : QFEtR5Frz.OwnModeF3gStmt Crec P) :
    QFEtR5Frz.HresModeStmt Crec P := by
  intro hs γ hγ L e n r hneC D hD S T hTT hring x hx u hu hux
  obtain ⟨hA, hB⟩ := QFTyIAudit1S5.hres_D8_F3g_closed (par' := QUConst.qStar.par1) P hγ
    (hneC.mono (QPD4.rowBaseC_sub _ _ _ _ _ _ _)) hD S T hTT x hx u hu hux
  refine ⟨?_, ?_⟩
  · exact QFEtProvM.provInMode _ _ _ _ _ _ _
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e (dil S u x))
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e (dil S u x))
      (modeOf T) (fun _ _ => false) (fun _ _ _ _ => rfl)
      (fun N hN => hown hs γ hγ L e n r hneC (dil S u x) (hD hux) (modeOf T) N hN) hA
  · have hownx : ∀ (cn : TabMode) N, N ≤ jOf (QXFinal3.F3g Crec P QUConst.qStar).par e →
        runR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
          (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x) cn x N =
        runR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
          (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x) (fun _ _ => false) x N :=
      fun cn N hN => hown hs γ hγ L e n r hneC x (hD hx) cn N hN
    have hagree : ∀ k, k < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e → ∀ q Z,
        ringFrz (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
          (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (modeOf T) x (dil S u x) k q Z =
        ringFrz (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
          (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) x (dil S u x) k q Z := by
      intro k hk q Z
      simp only [ringFrz, mixProv, frzProv]
      split_ifs
      · rfl
      · show (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x) k q
            (FC.wPassC QUConst.qStar.par1 _ (runR (QXFinal3.F3g Crec P QUConst.qStar)
              QUConst.qStar.par1 γ L e r.1 (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x)
              (modeOf T) x k)) =
          (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x) k q
            (FC.wPassC QUConst.qStar.par1 _ (runR (QXFinal3.F3g Crec P QUConst.qStar)
              QUConst.qStar.par1 γ L e r.1 (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x)
              (fun _ _ => false) x k))
        rw [hownx (modeOf T) k hk.le]
    refine QFEtProvM.provInMode _ _ _ _ _ _ _ _ _ (modeOf T) (fun _ _ => false) hagree ?_ hB
    intro N hN
    calc _ = runR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
          (ringFrz (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
            (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) x (dil S u x))
          (modeOf T) (dil S u x) N :=
          QUO2aRun.wRunR_congr _ _ _ _ _ _ _ _
            (fun j hj q _ => hagree j (lt_of_lt_of_le hj hN) q _) (fun _ _ _ _ => rfl)
      _ = _ := hmode _ _ _ _ _ _ _ _ _ _ (fun j hj => hring x hx u hu hux j (lt_of_lt_of_le hj hN))

end QFEtProvM
