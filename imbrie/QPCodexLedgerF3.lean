import imbrie.QPCodexLedgerDecay
import imbrie.QPSpineSel
import imbrie.QXFinal3

/-! # M13 at the frozen F3 constants

The ledger uses a higher power of ε than the sufficient test `C4_DAe`.
The existing crowding cutoff pays for `1/τT`, and `θcT` pays for `CresT`.
This closes `LedgOK` at `ledSp` on the existing F3 range. -/

set_option autoImplicit false

open MBL ImbrieModel QXFinal3

namespace QPCodex

/-- The frozen ledger closes on all of F3. This removes M13 without changing
`F3`, `ledSp`, or the hypotheses used to bound individual rows. -/
theorem ledgOK_sp (P : DisorderLaw) {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ) :
    QPGeoFz.LedgOK (QPSpine.ledSp P γ) (QUFin.Cs hγ) := by
  let ε := ((F3 P QUConst.qStar).P γ).ε
  let τ := QPConstEx.τT P.densityBound
  have hε : 0 < ε := (QXFinal.eps_X hγ).1
  have hτ : 0 < τ := QPConstEx.τT_pos _
  have hτ1 : τ ≤ 1 := (QPConstEx.τT_le _).trans (by norm_num)
  have hM := QPBXTCCres.four_le_Mres
  have hK := PX.SL.four_lt_KshS.le
  have hC_M := QPBXTCCresFin.CresT_le
  have hεb : ε ≤ QPConstEx.εb P.densityBound :=
    (QPConstEx.eps_of_inRange (QXFinal.inRange_T hγ)).2.le
  have hCrowd : ε ≤ τ ^ (2 : ℕ) := hεb.trans (QPConstEx.εb_le_eCrowd _)
  have hResidual : ε ≤ 1 / (32 * PX.SL.KshS * QPBXTCCres.Mres) :=
    hεb.trans ((QPConstEx.εb_le_δT _).trans
      (QPConstEx.δT_le_θT.trans QPBXTCCresFin.θT_le_θc))
  have hsmall : ε ≤ 1 / 10 ^ 12 :=
    hεb.trans ((QPConstEx.εb_le_δT _).trans
      (QPConstEx.δT_le_θT.trans QPConstEx.θT_le_small))
  have hCr : 0 ≤ QPConstEx.CresT := by linarith [QPConstEx.CresT_ge_two]
  have hε1 : ε ≤ 1 := hsmall.trans (by norm_num)
  have hκ := QPGeoFz.κFz_val P
  refine
    { eps_pos := hε
      eps_lt := by change ε < 1; linarith
      A_nonneg := by
        change 0 ≤ 96 * (1813 * (1 + QPConstEx.CresT)) / τ
        positivity
      D_nonneg := by change 0 ≤ (3 / 2 : ℝ); norm_num
      r_nonneg := by change 0 ≤ 1 + QPGeoFz.κFz P; rw [hκ]; norm_num
      r_le := by change 1 + QPGeoFz.κFz P ≤ 160; rw [hκ]; norm_num
      lam_lt := by
        change QPGeoFz.κFz P + 108 / 10 ^ 6 < 160 - (1 + QPGeoFz.κFz P)
        rw [hκ]
        norm_num
      const := ?_
      bt_eq := QPGeoFz.bt_fz P hγ
      small := ?_ }
  · change
      (3 / 2 : ℝ) * (96 * (1813 * (1 + QPConstEx.CresT)) / τ) *
        ε ^ (160 - (1 + QPGeoFz.κFz P)) ≤
      1 - ε ^ (160 - (1 + QPGeoFz.κFz P) - (QPGeoFz.κFz P + 108 / 10 ^ 6))
    exact ledger_decay_of_cutoffs hε hτ hτ1 hCr hC_M hM hK hCrowd hResidual hsmall
      (by rw [hκ]; norm_num) (by rw [hκ]; norm_num)
  · change ε ^ (1 + QPGeoFz.κFz P) ≤ 1 / 10
    have hr : 1 ≤ 1 + QPGeoFz.κFz P := by rw [hκ]; norm_num
    have he := Real.rpow_le_rpow_of_exponent_ge hε hε1 hr
    rw [Real.rpow_one] at he
    linarith

end QPCodex

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPCodex
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem ledgOK_spg (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) :
    QPGeoFz.LedgOK (QPSpine.ledSpg Crec P γ) (QUFin.Csg Crec hγ) := by
  let ε := ((F3g Crec P QUConst.qStar).P γ).ε
  let τ := QPConstEx.τT P.densityBound
  have hε : 0 < ε := (QXFinal.eps_X hγ).1
  have hτ : 0 < τ := QPConstEx.τT_pos _
  have hτ1 : τ ≤ 1 := (QPConstEx.τT_le _).trans (by norm_num)
  have hM := QPBXTCCres.four_le_Mres
  have hK := PX.SL.four_lt_KshS.le
  have hC_M := QPBXTCCresFin.CresT_le
  have hεb : ε ≤ QPConstEx.εb P.densityBound :=
    (QPConstEx.eps_of_inRange (QXFinal.inRange_T hγ)).2.le
  have hCrowd : ε ≤ τ ^ (2 : ℕ) := hεb.trans (QPConstEx.εb_le_eCrowd _)
  have hResidual : ε ≤ 1 / (32 * PX.SL.KshS * QPBXTCCres.Mres) :=
    hεb.trans ((QPConstEx.εb_le_δT _).trans
      (QPConstEx.δT_le_θT.trans QPBXTCCresFin.θT_le_θc))
  have hsmall : ε ≤ 1 / 10 ^ 12 :=
    hεb.trans ((QPConstEx.εb_le_δT _).trans
      (QPConstEx.δT_le_θT.trans QPConstEx.θT_le_small))
  have hCr : 0 ≤ QPConstEx.CresT := by linarith [QPConstEx.CresT_ge_two]
  have hε1 : ε ≤ 1 := hsmall.trans (by norm_num)
  have hκ := (QPGeoFz.κFz_valg (Crec := Crec)) P
  refine
    { eps_pos := hε
      eps_lt := by change ε < 1; linarith
      A_nonneg := by
        change 0 ≤ 96 * (1813 * (1 + QPConstEx.CresT)) / τ
        positivity
      D_nonneg := by change 0 ≤ (3 / 2 : ℝ); norm_num
      r_nonneg := by change 0 ≤ 1 + (QPGeoFz.κFzg Crec) P; rw [hκ]; norm_num
      r_le := by change 1 + (QPGeoFz.κFzg Crec) P ≤ 160; rw [hκ]; norm_num
      lam_lt := by
        change (QPGeoFz.κFzg Crec) P + 108 / 10 ^ 6 < 160 - (1 + (QPGeoFz.κFzg Crec) P)
        rw [hκ]
        norm_num
      const := ?_
      bt_eq := (QPGeoFz.bt_fzg (Crec := Crec)) P hγ
      small := ?_ }
  · change
      (3 / 2 : ℝ) * (96 * (1813 * (1 + QPConstEx.CresT)) / τ) *
        ε ^ (160 - (1 + (QPGeoFz.κFzg Crec) P)) ≤
      1 - ε ^ (160 - (1 + (QPGeoFz.κFzg Crec) P) - (QPGeoFz.κFzg Crec P + 108 / 10 ^ 6))
    exact ledger_decay_of_cutoffs hε hτ hτ1 hCr hC_M hM hK hCrowd hResidual hsmall
      (by rw [hκ]; norm_num) (by rw [hκ]; norm_num)
  · change ε ^ (1 + (QPGeoFz.κFzg Crec) P) ≤ 1 / 10
    have hr : 1 ≤ 1 + (QPGeoFz.κFzg Crec) P := by rw [hκ]; norm_num
    have he := Real.rpow_le_rpow_of_exponent_ge hε hε1 hr
    rw [Real.rpow_one] at he
    linarith

end QPCodex
