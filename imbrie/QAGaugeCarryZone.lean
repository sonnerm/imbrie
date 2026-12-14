import imbrie.QAGaugeCarryLocal
import imbrie.QAGaugeDepth
import imbrie.QAGaugeG6
import imbrie.QAGaugeTrackRow
import imbrie.QFInrRegII

/-! # Mass in the actual Type II pass zones -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAGauge

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem allRec_chargeMass (sp : ℕ → ℝ) (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P q).InRange γ) (cut : QPBXTCStop.CutFam (QXFinal3.F3g Crec P q) γ)
    (hl : QULt.ClsStepB (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ 0 4000) :
    QPBXTCCertP.AllRec (QXFinal3.F3g Crec P q) γ cut fun L e _ c => ∀ h ∈ c.rows,
      let ρ := QRM12N.rowC (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ sp L e c h
      ∀ x y, ∀ k < ρ.clock,
        Track.LocalMass (afterZone L e k) ((Track.pair ρ x y).zA k) QPConstEx.CresT (32 * QPConstExCI.DsT) := by
  intro L ω j i t hcap pv u hu _ keep h hr ρ x y k hk
  let T := QXFinal3.T3g Crec P q
  let F := QXFinal3.F3g Crec P q
  let e := QPT2Cover.key F γ ω L j i
  let c := QPBXTCCert.recC F γ L ω j i pv keep u
  let ω₀ := QPT2Cat.ext (QPT2Cat.QuC e) ω
  have hL := QXFinal.legal_X P.densityBound hγ
  have hct : h.t ≤ j := QRM12ZC.row_clock_le hu pv keep hr
  have hk' : k < j := Nat.lt_of_lt_of_le hk hct
  have hR : QFInrRegDef.RowRegII ρ x ρ.clock :=
    QFInrRegII.regRecII_F3g P q hγ L ω j i t hcap pv keep u sp h x h.t (Nat.le_succ_of_le hct)
  have hRt := QULt.t2RunsNC_ofg P q hγ (cp := 4000) (r0 := 0) (by norm_num) hl
    (QULt.rqT2B_F3g P q hγ (cp := 4000) (r0 := 0) (by norm_num) le_rfl (by norm_num))
  have hmid := hRt.mid L ω j i t (by omega) hcap c (QRM12ZL.locData_recC F γ L ω j i pv keep u) k (by omega)
  have hV : afterZone L e k ⊆ QULt.KmT2 0 (QULd.pF 4000) (QUGSep.gk F.par) QULq.gdB L ω j e c k :=
    fun s hs => after_reach e c ω j k s hs s (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  obtain ⟨E⟩ := loc_pass (T := T) (h := h) (sp := sp) (c := c) (e := e) hL rfl ω₀ (x := x) hR y hV hmid
  apply Track.local_mass E
  rw [physical_full (T := T) hL T.fp.ϑ_one (QPConstEx.τT_pos P.densityBound) hcap.1 L j k hk'.le]
  exact Track.physical_sample_mass (F := F) hL hcap.1 L k rfl QPConstExCI.one_le_DsT (dprev_bound P q hγ)

end QAGauge
