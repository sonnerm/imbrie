import imbrie.QPCIRegNear
import imbrie.QPCIScRun
import imbrie.QPCIScFinal
import imbrie.QPConstExRate
import imbrie.QPConstExCI
import imbrie.QPConstExCut
import imbrie.QPConstExRule
import imbrie.QXFinal

/-! # QPCIRegFinal (package SCENE2): `SceneHypR` at the run and `QPCI.Scene` at FIN's family

Round QA (2026-12-07), package **SCENE2**. Log: `QP_SCENE2_log.md`.

* **`sceneHypR_run`**: `SceneHypR F γ c (κR F)` from `LegalRunHyp`, `0 < K_cmp`, the constant
  conditions on `c`, and the one open field `IsoHyp.iso` (CP2 §6.3). Fields `cells`, `pend_in`,
  `table_off` (`QPCIRegGeo`) and `near` (`QPCIRegNear`, `κ = κR F = 20 s G/K_cmp`) are proved.
* Constants at `QXFinal.FX ρ0 εx`, `c = QPConstExCI.cT S CremX ε`: `K_strip = 300 ≤ 12145 = K_cmp`,
  `D_k Γ ≤ D_* Γ ≤ Γ̄/4` (`C_norm ≥ 4D_*`), `Γ̄ ≤ ε^{80.5} ≤ 1` (CONST2's `cut_facts`), and
  `C_rem := CremX = 4/3 + 4κ_X/9`, `κ_X = 60·216/12145` (`= κR (FX …)`), the honest value of SCENE's
  `series_le`. No cut beyond CONST2's `εCI S CremX` (and CONST3's `εAll`, which is below it).
* **`scene_FX`**: `QPCI.Scene (FX ρ0 εx) γ (cT S CremX (epsOf γ))` for `εx ≤ εCI S CremX`, `γ` in range,
  from `IsoHyp`. `scene_FX_all`: the same under CONST3's cut `εx ≤ εAll ρ0 S CremX`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal
open PX PX.RS

namespace QPCI.Reg

open QPCI.Sc

/-- **The one register field of `SceneHypR` not proved here** (CP2 §6.3, isolation): at a failing
test, a pending record of grade `< b` whose origin is not inside `C` and whose base meets
`S_B ∩ Λ` is zero.

Paper route (CP2 §6.3): a nonzero such record has a nonzero live origin with an owner `C' ≠ C`
(a waiting interval of the intermediate register containing `I_o`); the passed c1 test gives
`gap(B, C') > ⌊A a^ρ⌋` (`PP.A4d.cand_closed`); the extent contains `I_o` and meets `S_B`
(`|S_B| ≤ G a`), so `gap(B, C') ≤ G a + |I(ext)|`, contradicting c1 once `|I(ext)| ≤ C_org a`
(CP2 (19)). Not proved because (i) the owner in `R1` needs a forward-coverage invariant of the
rounds (`rsB_Inv` only says every waiting interval of `R1` contains one of `R.g1`), and (ii) the
site length (19) of an extent is not a consequence of the cell invariants available here: with
`≤ 10 s p` cells of `≤ G a` sites each one only gets `|I(ext)| ≲ 30 q_+ G a²`, which `A a^ρ`
(`ρ < 2`) does not dominate for large `a`; (19) needs CP's current-clock unfolding. -/
structure IsoHyp (F : QPRun.RuleFam) (γ : ℝ) : Prop where
  iso : ∀ L ω j C B R1, AtTest F γ ω L j C B R1 → ∀ q,
    ((QPRaise.passZ F γ ω L j).st.pend.entry q).grade < (F.P γ).a (j + 2) →
    ¬ ((QPRaise.passZ F γ ω L j).ori q).I ⊆ clip L C →
      MeetsP (QPRaise.passZ F γ ω L j) (NB F γ ω L j B) q →
      ((QPRaise.passZ F γ ω L j).st.pend.entry q).op = 0

variable {F : QPRun.RuleFam} {γ C0 θ0 β' : ℝ} {K : Count.Consts}

/-- **`SceneHypR` at the run** with `κ = κR F`: `cells`, `pend_in`, `table_off`, `near` proved;
`iso` from `IsoHyp`; the constant fields from the explicit hypotheses. -/
theorem sceneHypR_run {c : CIPar} (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' K)
    (hK : 0 < F.bp.Kcmp) (hks : c.Ks ≤ F.bp.Kcmp) (hiso : IsoHyp F γ)
    (hDΓ : ∀ k, (F.P γ).Dprev k * (F.P γ).Γ ≤ c.Gbar / 4) (hG : c.Gbar ≤ 1)
    (hC : 4 / 3 + 4 * κR F / 9 ≤ c.Crem) : SceneHypR F γ c (κR F) where
  ks_le := hks
  cells := fun _ _ _ _ _ _ hat c hc => cells_run h hat c hc
  pend_in := fun _ _ _ _ _ _ hat q hq => pend_in_run h hat q hq
  table_off := fun _ _ _ _ _ _ hat a K' ρ hk hK' => table_off_run h hat a K' ρ hk hK'
  iso := hiso.iso
  near := fun _ _ _ _ _ _ hat n hnZ p => near_run h hK hat n hnZ p
  κ_nonneg := κR_nonneg F
  D_nonneg := fun k => PX.Dprev_nonneg _ k
  DΓ := hDΓ
  Gbar_le := hG
  Crem_ge := hC

/-- **`QPCI.Scene` at the run** from `LegalRunHyp`, `IsoHyp` and the constant conditions. -/
theorem scene_reg {c : CIPar} (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' K)
    (hK : 0 < F.bp.Kcmp) (hks : c.Ks ≤ F.bp.Kcmp) (hiso : IsoHyp F γ)
    (hDΓ : ∀ k, (F.P γ).Dprev k * (F.P γ).Γ ≤ c.Gbar / 4) (hG : c.Gbar ≤ 1)
    (hC : 4 / 3 + 4 * κR F / 9 ≤ c.Crem) : Scene F γ c :=
  scene_final h (sceneHypR_run h hK hks hiso hDΓ hG hC)

/-! ## The constants at FIN's family -/

open QXFinal QPConstEx QPConstExCI

/-- `κ` at FIN's family: `20 · 3 · 216 / 12145`. -/
def κX : ℝ := 60 * 216 / 12145

/-- **`C_rem` at FIN's family**: the honest value `4/3 + 4κ/9` of SCENE's `series_le`. -/
def CremX : ℝ := 4 / 3 + 4 * κX / 9

theorem CremX_nonneg : 0 ≤ CremX := by unfold CremX κX; norm_num

theorem κR_FX (ρ0 : ℝ≥0) (εx : ℝ) : κR (FX ρ0 εx) = κX := by
  show 20 * 3 * (216 : ℝ) / ((12145 : ℕ) : ℝ) = 60 * 216 / 12145
  norm_num

theorem kcmp_pos_FX (ρ0 : ℝ≥0) (εx : ℝ) : 0 < (FX ρ0 εx).bp.Kcmp := by
  show 0 < (12145 : ℕ); norm_num

theorem ks_le_FX (ρ0 : ℝ≥0) (S Crem εx ε : ℝ) : (cT S Crem ε).Ks ≤ (FX ρ0 εx).bp.Kcmp := by
  show (300 : ℕ) ≤ 12145; norm_num

/-- `D_k Γ ≤ D_* Γ ≤ Γ̄/4` at FIN's family (every `k`, every `γ` in range). -/
theorem dΓ_FX (ρ0 : ℝ≥0) {S Crem εx γ : ℝ} (hγ : (FX ρ0 εx).InRange γ) (k : ℕ) :
    ((FX ρ0 εx).P γ).Dprev k * ((FX ρ0 εx).P γ).Γ ≤ (cT S Crem (epsOf γ)).Gbar / 4 := by
  have h := legal_X ρ0 hγ
  have hD := Params.Dprev_le_star θT KT h.valid h.small_θ h.compat k
  have hΓ : 0 ≤ ((FX ρ0 εx).P γ).Γ := Params.Γ_nonneg h.valid
  have hDs : Real.exp (((FX ρ0 εx).P γ).Cinvt * ((FX ρ0 εx).P γ).Λ) = DsT := by
    show Real.exp ((PT (epsOf γ)).Cinvt * (PT (epsOf γ)).Λ) = _
    rw [PT_Λ]; rfl
  rw [hDs] at hD
  have hC4 := CnormT_ge_D.1
  have e : (cT S Crem (epsOf γ)).Gbar = CnormT * ((FX ρ0 εx).P γ).Γ := rfl
  rw [e]
  calc ((FX ρ0 εx).P γ).Dprev k * ((FX ρ0 εx).P γ).Γ ≤ DsT * ((FX ρ0 εx).P γ).Γ :=
        mul_le_mul_of_nonneg_right hD hΓ
    _ ≤ CnormT / 4 * ((FX ρ0 εx).P γ).Γ := mul_le_mul_of_nonneg_right (by linarith) hΓ
    _ = CnormT * ((FX ρ0 εx).P γ).Γ / 4 := by ring

/-- `Γ̄ ≤ 1` at FIN's family under CONST2's cut. -/
theorem gbar_le_FX (ρ0 : ℝ≥0) {S Crem εx γ : ℝ} (hS : 0 ≤ S) (hC : 0 ≤ Crem) (hx : 0 < εx)
    (hxc : εx ≤ εCI S Crem) (hγ : (FX ρ0 εx).InRange γ) : (cT S Crem (epsOf γ)).Gbar ≤ 1 := by
  have h0 : 0 < epsOf γ := epsOf_pos hγ.1
  have hlt : epsOf γ < εx := (eps_lt_x (FX_pos hx) hγ).trans_le (min_le_right _ _)
  obtain ⟨-, hlt1, -, hGle, -⟩ := cut_facts hS hC h0 (hlt.le.trans hxc)
  exact hGle.trans (Real.rpow_le_one h0.le hlt1.le (by norm_num))

/-- **`QPCI.Scene` at FIN's family** (`c = cT S CremX ε`, `ε = |γ|^{1/162}`), under CONST2's cut
`εx ≤ εCI S CremX`, from `IsoHyp`. -/
theorem scene_FX (ρ0 : ℝ≥0) {S εx γ : ℝ} (hS : 0 ≤ S) (hx : 0 < εx)
    (hxc : εx ≤ εCI S CremX) (hγ : (FX ρ0 εx).InRange γ) (hiso : IsoHyp (FX ρ0 εx) γ) :
    QPCI.Scene (FX ρ0 εx) γ (cT S CremX (epsOf γ)) :=
  scene_reg (legal_X ρ0 hγ) (kcmp_pos_FX ρ0 εx) (ks_le_FX ρ0 S CremX εx _) hiso
    (dΓ_FX ρ0 hγ) (gbar_le_FX ρ0 hS CremX_nonneg hx hxc hγ)
    (by rw [κR_FX]; exact le_refl _)

/-- `scene_FX` under CONST3's cut `εx ≤ εAll ρ0 S CremX` (`≤ εCI S CremX`). -/
theorem scene_FX_all (ρ0 : ℝ≥0) {S εx γ : ℝ} (hS : 0 ≤ S) (hx : 0 < εx)
    (hxc : εx ≤ QPConstExRate.εAll ρ0 S CremX) (hγ : (FX ρ0 εx).InRange γ)
    (hiso : IsoHyp (FX ρ0 εx) γ) : QPCI.Scene (FX ρ0 εx) γ (cT S CremX (epsOf γ)) :=
  scene_FX ρ0 hS hx (hxc.trans (min_le_left _ _)) hγ hiso

/-- Non-vacuity of the cut: `εCI S CremX > 0`. -/
theorem εCI_CremX_pos (S : ℝ) : 0 < εCI S CremX := εCI_pos CremX_nonneg

end QPCI.Reg
