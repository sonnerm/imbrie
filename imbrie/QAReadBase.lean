import imbrie.QALocalBirth
import imbrie.QATestsFormal

/-!
# Locality data for the Type I history

A canonical row has a restricted admissible history. This gives the
one-state facts of the birth locality argument without any capped-shell
hypothesis. For the assignment clause, transfer from the witness to an
arbitrary disorder using the invariance of the roster.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QAReadBase

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {b : FH.BirthRec}

local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1

/-- All the control data in this structure concern one birth of the
history. They are independent of the two disorders being compared. -/
structure ReadAt (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw)
    (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (r : QPRLK.RowKey'') (b : FH.BirthRec) : Prop where
  range : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ
  row : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) p₀ γ L e n r).Nonempty
  mem : b ∈ QPRLT1.decH r.1.1
  early : b.k < QPT1Price.jOf (QXFinal3.F3g Crec P QUConst.qStar).par e
  left : 0 ≤ b.S.hi
  box : QUBxRowsRef.bbox (QXFinal3.F3g Crec P QUConst.qStar) γ L b.k b.S ⊆ QPT1Def.resBox e

variable (h : ReadAt Crec P γ L e n r b)

include h in
theorem restricted :
    ∃ (g : ℕ → PP.Iv → PP.Iv) (H : FH.Hist),
      FH.Adm (FH.FPar.ofReg (F₀).par) g (fun _ _ => true) FH.CC.empty H ∧
      (QALocalBirth.cls r.1).hist = FH.Hist.restrict (QPT1Price.Qiv e) H := by
  obtain ⟨ω, j, hW, _, _⟩ := QFTyIDr.wit_of_rowBaseC h.row
  obtain ⟨g, hA⟩ := QPBX.adm_rHY (QUDRFin.legal_F3g P QUConst.qStar h.range) hW.1 L j
  exact ⟨g, _, hA, QATests.decH_canonical hW rfl⟩

include h in
theorem near (ω : Disorder) (j : ℕ) (hj : j ≤ b.k) :
    I1RPPass.NearOK (QPT1Def.WT F₀ p₀ γ ω).P (QRLE.KmR F₀ γ L b j) (QRLE.KR F₀ γ L b j)
      (QRLE.rS T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j).Y := by
  obtain ⟨g, H, hA, hh⟩ := restricted h
  have hL := QUDRFin.legal_F3g P QUConst.qStar h.range
  have hat := QRLE.atHyp_F3g (Crec := Crec) P QUConst.qStar γ
  have hd := QULt.allDiam_complCg (L := L) (Crec := Crec) P QUConst.qStar p₀ hL hA (QPT1Price.Qiv e) ω
    (QPT2Cat.maskFn (QPT2Cat.Qu e) (QALocalBirth.cls r.1)) j
  have he : QRLE.rS T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j =
      QPT1Def.runT F₀ p₀ γ L ω (QPT2Cat.maskFn (QPT2Cat.Qu e) (QALocalBirth.cls r.1)) (FH.Hist.restrict (QPT1Price.Qiv e) H) j := by
    rw [show QRLE.rS T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j = QRM11L.runD T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j from
      QRLE.run_mSide _ _ _ _ _ _ _ _]
    unfold QRM11L.runD
    rw [hh]
    rfl
  rw [he]
  exact QRLE.nearOK_runT (T := T₀) hL hA (QPT1Price.Qiv e) ω _ j hd
    (QRLE.reach_KmR_KR b h.left hj (QRLE.rKm_pass hat b hj) (fun _ hm => QRLE.rKm_below hat b hm hj))

include h in
theorem clos (ω : Disorder) (j : ℕ) (hj : j ≤ b.k) :
    QLShell.AllClos (QRLE.KmR F₀ γ L b j) (QRLE.KR F₀ γ L b j) (QRLE.rS T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j).Y := by
  obtain ⟨g, H, hA, hh⟩ := restricted h
  have hL := QUDRFin.legal_F3g P QUConst.qStar h.range
  have hd : QLPass.AllDiam (617 * QPConstEx.aT (j + 1))
      (QPT1Def.runT F₀ p₀ γ L ω (QPT2Cat.maskFn (QPT2Cat.Qu e) (QALocalBirth.cls r.1)) (QALocalBirth.cls r.1).hist j).Y := by
    rw [hh]
    exact QULt.allDiam_complCg (L := L) (Crec := Crec) P QUConst.qStar p₀ hL hA (QPT1Price.Qiv e) ω _ j
  have h1 := QRLE.passMargin_of_aT F₀ γ rfl rfl rfl rfl (fun k => QULd.gk_parT k) b hj
  rw [show QRLE.rS T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j = QRM11L.runD T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j from
    QRLE.run_mSide _ _ _ _ _ _ _ _]
  exact QRLE.allClos_of_boxes b h.left hj hd h1
    (QRLE.earlier_of_boxArith (QRLE.boxArith_F3g (Crec := Crec) P QUConst.qStar γ) b hj h1)

include h in
theorem inter (ω : Disorder) (j : ℕ) :
    I1RLRun.InterOK (QRLE.zS T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j) := by
  obtain ⟨g, H, hA, hh⟩ := restricted h
  have hL := QUDRFin.legal_F3g P QUConst.qStar h.range
  have ht := QULt.interC2 (T := T₀) hL hA (QPT1Price.Qiv e) (L := L) ω (QPT2Cat.maskFn (QPT2Cat.Qu e) (QALocalBirth.cls r.1)) j
  have hfp : (T₀).fp.ϑ = (T₀).ϑ := rfl
  rw [QRLE.zS, QRLE.zst_mSide]
  unfold QRM11L.zD QRM11L.runD QRM11L.startD
  rw [QRLE.WT_eq_wpar T₀ F₀ γ ω hfp, hh]
  exact ht

include h in
theorem guard (ω : Disorder) (m : ℕ) (hm : m ≤ b.k) :
    QUSv.GuardSepZ (QPT1Def.WT F₀ p₀ γ ω).P (QRLE.zS T₀ F₀ γ L e (QALocalBirth.cls r.1) ω m)
      (I1OpRun.birthsAt (QALocalBirth.cls r.1).hist m) (QRLE.KmR F₀ γ L b m) := by
  obtain ⟨ω₀, j, hW, _, hpos⟩ := QFTyIDr.wit_of_rowBaseC h.row
  have hL := QUDRFin.legal_F3g P QUConst.qStar h.range
  have hj := QUSur.jOf_wit hL hW
  have hmj : m < j + 1 := by have := h.early; omega
  have hv : QRLE.KmR F₀ γ L b m ⊆ QUFinP.KmBg Crec P QUConst.qStar 4000 0 L e j m := by
    intro z hz
    exact QFGeoAsgStmt.reach_KmR_KmT2 (Crec := Crec) P QUConst.qStar γ e (QALocalBirth.cls r.1)
      ω₀ j b h.left h.box hm z hz z (by omega) (by omega)
  have h0 := QUZx.asgMR_witA hL hW hmj
    ((QUZi.ivmidZ_F3Bg P QUConst.qStar h.range hW hpos (cp := 4000) (r0 := 0)
      (by norm_num) (by norm_num) (by norm_num)).2.2.2.1 m hmj)
    ((QULr.reachAtom_Bg P QUConst.qStar h.range (cp := 4000) (r0 := 0) (by norm_num) hW hmj).mono
      hv (Finset.Subset.refl _))
  obtain ⟨g, H, hA, hh⟩ := restricted h
  have hfp : (T₀).fp.ϑ = (T₀).ϑ := rfl
  have h0' : QULh.AsgMR (QPT1Def.WT F₀ (T₀).fp γ (QPLR.wL e ω₀)).P
      (QRM11L.zD T₀ F₀ γ L e (QALocalBirth.cls r.1) (QPLR.wL e ω₀) m) (I1OpRun.birthsAt (QALocalBirth.cls r.1).hist m)
        (QRLE.KmR F₀ γ L b m) := h0
  rw [QRLE.zS, QRLE.zst_mSide]
  change QUSv.GuardSepZ (QPT1Def.WT F₀ (T₀).fp γ ω).P _ _ _
  unfold QRM11L.zD QRM11L.runD QRM11L.startD at h0' ⊢
  rw [QRLE.WT_eq_wpar T₀ F₀ γ (QPLR.wL e ω₀) hfp, hh] at h0'
  rw [QRLE.WT_eq_wpar T₀ F₀ γ ω hfp, hh]
  exact QRLE.guardSepZ_cls_any (T := T₀) hL hA (QPT1Price.Qiv e) _ (QPLR.wL e ω₀) ω m h0'

end QAReadBase
