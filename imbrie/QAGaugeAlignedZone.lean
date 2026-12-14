import imbrie.QAEncoderDirect
import imbrie.QAEncoderProtectedGate
import imbrie.QAGaugeDomain
import imbrie.QAGaugeDomainKept

/-! # The domain tests imply unblocked gates on the protected region -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX
namespace QAAligned

theorem own_eq_local {T : QPT2Cat.T2Par} {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {c : QPT2Cat.T2Class}
    (hϑ : T.ϑ = T.fp.ϑ) (h : QPT2Cat.KRow) {r : QPT1Price.RowKey} {x : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ}
    (hm : QPRLT1.maskL e r = QPT2Cat.maskFn (QPT2Cat.Qu e) c) {k : ℕ}
    (hb : ∀ k' < k, I1OpRun.birthsAt (QPRLT1.decH r.1) k' = I1OpRun.birthsAt c.hist k') :
    QRD7.runAG (QPFRow.rowII T F γ L e c h) x k = QUGCbStmt.runLD F T.fp γ L e r (F.D L) (QPMR2.extB e x) k := by
  rw [QRD7.runAG, QPFRow.runG_own_rowII hϑ h x k]
  unfold QUGCbStmt.runLD QPT2Cat.frun
  rw [QPMR2.ofBox_extB, hm, QPGateL.wpar_eq hϑ]
  unfold FC.wRunPC
  exact QRM12ZL.wRunC_births (fun k' hk' => (hb k' hk').symm)

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar

theorem kept_zone (hγ : (F₀).InRange γ) (cut : QPBXTCStop.CutFam (F₀) γ) :
    QAGauge.Box.Kept (F₀) γ cut fun L e _ c => ∀ r ∈ c.rows,
      let ρ := QPFRow.rowII (T₀) (F₀) γ L e c r
      let D := QAGauge.Box.dom (T₀) (F₀) γ L e c
      ∀ x ∈ D, ∀ k ≤ ρ.clock,
        QUZ.ZC (QAGauge.preBox L e k) (QRD7.runAG ρ x k) ∧ QUZ.RegF (QRD7.runAG ρ x k) ∧
          QAProtected.Prices.ClearOn (QRD7.runAG ρ x k) (inner L e k) := by
  intro L ω j i t hcap u hu hne keep hlt r hr ρ D x hx k hk
  let pv := fun _ : PX.FH.BirthRec => true
  let e := QPT2Cover.key (F₀) γ ω L j i
  let c := QPBXTCCert.recC (F₀) γ L ω j i pv keep u
  let R := QRM12ZL.rKey (F₀) γ ω L j e
  have hcd := QRM12ZL.locData_recC (F₀) γ L ω j i pv keep u
  have hleg := QUDRFin.legal_F3g P QUConst.qStar hγ
  have hτ : 0 < (F₀).bp.τ0 := QPConstEx.τT_pos P.densityBound
  have hW := QPD4.rowWit_canon (par' := (T₀).fp) hleg hτ (T₀).fp.ϑ_one (L := L) hcap.1 j
    (e := e) (j := j) rfl ∅ ∅
  have hm : QPT2Cat.maskFn (QPT2Cat.Qu e) c = QPRLT1.maskL e R := QRCC0.maskFn_eq_maskL hcd R rfl
  have hy : QPT1Def.BirthTestsIn (F₀) (T₀).fp γ L (QPRLT1.ofBox e (QPMR2.extB e x)) (QPRLT1.maskL e R) (QPRLT1.decH R.1) e := by
    rw [QPMR2.ofBox_extB]
    exact QRGC.clsTestsIn_recC_F3g P QUConst.qStar hγ hcap.1 i pv keep u hx.1
  have hk' : k < j := lt_of_le_of_lt hk (hlt r hr)
  have hb : ∀ m < k, I1OpRun.birthsAt (QPRLT1.decH R.1) m = I1OpRun.birthsAt c.hist m := by
    intro m hmk
    change I1OpRun.birthsAt (QPRLT1.decH (QRM12ZL.rKey (F₀) γ ω L j e).1) m = I1OpRun.birthsAt (QPBXTCCert.recC (F₀) γ L ω j i pv keep u).hist m
    rw [hcd.1, QPRLT1.decH_of_rowWit hW]
    unfold QPT2Code.locHist
    exact (QRM12ZL.birthsAt_restrict_le (QRCC0.key_lo_le i) _ (hmk.trans hk').le).symm
  have he : QRD7.runAG ρ x k = QUGCbStmt.runLD (F₀) (T₀).fp γ L e R ((F₀).D L) (QPMR2.extB e x) k :=
    own_eq_local rfl r hm.symm hb
  rw [he]
  have hL := QRCapL.capFail_pos hcap
  have h := QUZi.rowIn_F3B_witg P QUConst.qStar hγ hW hL (cp := 4000) (r0 := 0)
    (by decide) le_rfl (by decide)
  have hz := QRM12ZL.zc_run_tests hleg hW (I1HistAdm.ofReg_mono _) hL h hy
  exact ⟨hz.1 k (Nat.le_succ_of_le hk'.le), QUZi.regF_loc hW _ _ (Nat.lt_succ_of_lt hk'),
    QUZx.miss_dom hW h.kg1 h.kgm hy k⟩

end QAAligned
