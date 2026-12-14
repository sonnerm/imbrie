import imbrie.QAGaugeCarryTime
import imbrie.QAGaugeSurvival
import imbrie.QAGaugeTrackRow
import imbrie.QAGaugeRosterND

/-! # Row-level later and pass properties for selected births -/

set_option autoImplicit false
noncomputable section
open PX
namespace QAGauge.Track

section Row
variable {ρ : QPFRow.FormalRow} {x y : ρ.κ → ℝ} {j : ℕ}

theorem raw_later (ε : ℝ) (j : ℕ) :
    j < min ((QPConstEx.PT ε).a (j+2)) ((QPConstEx.PT ε).ashell (j+2)) := by
  rw [QPConstEx.PT_ashell]
  change j < min (QPConstEx.aT (j+2)) _
  have h := QPConstEx.aT_ge_lin (j+2)
  have hs := QPConstEx.ashT_ge_succ (j+1)
  rw [show 1+(j+1) = j+2 by omega] at hs
  omega

theorem row_later (hR : QFInrRegDef.RowRegII ρ x ρ.clock)
    (h : ∀ j, j < min ((ρ.F.P ρ.γ).a (j+2)) ((ρ.F.P ρ.γ).ashell (j+2))) (y : ρ.κ → ℝ) :
    Later (pair ρ x y) ρ.clock := by
  intro j _
  have he : ((pair ρ x y).rA (j+1)).Y.st.k = j+2 :=
    (survivor_run ρ hR.valid.a_mono.monotone (QUO2aRun.frzProv (QFEgNeed.baseFr (QRRA.routeAC ρ) x))
      (QUO2aRun.modeOf ρ.tst) x (j+1)).2
  rw [he]
  exact h j

theorem row_pass (hR : QFInrRegDef.RowRegII ρ x ρ.clock)
    (hx : QRD7.LocRunHypG ρ x) (hj : j < ρ.clock) (y : ρ.κ → ℝ) :
    let T := pair ρ x y
    Survivor T.W.P ρ.hist j (T.zA j) ∧ PendingInside T.W.P (T.zA j) (T.bs j) ∧ PW.P2 (T.zA j) := by
  intro T
  let R := QUO2aRun.frzProv (QFEgNeed.baseFr (QRRA.routeAC ρ) x)
  let cn := QUO2aRun.modeOf ρ.tst
  obtain ⟨hs,hk⟩ := survivor_run ρ hR.valid.a_mono.monotone R cn x j
  have hr := QRS5P.runMR_of_reg (par := ρ.par') (W := QPFRow.W ρ x) (R := R) (cn := cn)
    (ω := ρ.emb x) (o := 0) (ρ.F.D ρ.L) hR.valid hR.start hR.hs hR.hA ρ.clock hR.hfd hR.hck j hj.le
  exact ⟨hs.pass hR.valid.a_mono.monotone hk _ _,(row_stepGeo hR hx R cn hj).pend,
    GF.p2_cpassC _ _ _ _ hR.valid hr.roster⟩

end Row
end QAGauge.Track
