import imbrie.QRLEPrim
import imbrie.QRLEPass
import imbrie.QRLEStep
import imbrie.QRLEGate
import imbrie.QRLEZero
import imbrie.QRLESclF
import imbrie.QRLEOriF
import imbrie.QRLECons

/-! # QRLEOps · the locality engine, all per-operation statements proved

Log: `imbrie/QR_LE_log.md` §7. `locOps par : LocOps par` (START, PRIM, PASS, STEP, GATE, ZERO), and the engine's
conclusions with only the clock facts left: `locInv_run` (from `LocRun`), `birthLocHomR_of_facts`,
`birthLocOwnR_of_facts` (from the frozen leaf `HomLocFacts`), `runSclF_of_sclOps` (the filtered `RunScl` from
QRGLScl's seven statements `SclOps`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel

namespace QRLE

/-- **The engine's six operations, all proved.** -/
theorem locOps (par : I1FRun.Params) : LocOps par :=
  ⟨locStart, locPrim par, locPass, locStep, locGate, locZero⟩

/-- **The invariant along two related runs**, from the clock facts alone. -/
theorem locInv_run {par : I1FRun.Params} {L o : ℕ} {H : List PX.FH.BirthRec} {s s' : Side L}
    {K Km Zr Zr' Zq Zq' : ℕ → Finset (Fin L)} {N : ℕ} (h : LocRun par o H s s' K Km Zr Zr' Zq Zq' N) :
    ∀ j ≤ N, LocInv (K j) (run par o H s j) (run par o H s' j) :=
  locInv_of_ops (locOps par) h

/-- **`BirthLocHomR` from the fact leaf alone.** -/
theorem birthLocHomR_of_facts {T : QPT2Cat.T2Par} {F : QPRun.RuleFam} {γ : ℝ} {G : QPBXTCCertP.DRGeoP} {C : I1BRun.Consts} {dstar : ℝ}
    {L : ℕ} {e : CD.Key} {n : ℕ} {c : QPT2Cat.T2Class} (hF : HomLocFacts T F γ G C dstar L e n c) :
    QRGLHom.BirthLocHomR T F γ G C dstar L e n c :=
  birthLocHomR_of_engine (locOps T.fp) hF

/-- **`BirthLocOwnR` from the fact leaf alone** (the bridge discharged at record classes). -/
theorem birthLocOwnR_of_facts {T : QPT2Cat.T2Par} {F : QPRun.RuleFam} {γ : ℝ} {G : QPBXTCCertP.DRGeoP} {C : I1BRun.Consts} {dstar : ℝ}
    {L : ℕ} {e : CD.Key} {n : ℕ} {c : QPT2Cat.T2Class} (hF : HomLocFacts T F γ G C dstar L e n c)
    (hpiv : ∀ b ∈ c.piv, b ∈ c.hist) : QRM11L.BirthLocOwnR T F γ G C dstar L e n c :=
  birthLocOwnR_of_engine (locOps T.fp) hF hpiv

/-- **The filtered `RunScl`** from QRGLScl's seven statements (FILT and the origins proved here). -/
theorem runSclF_of_sclOps {T : QPT2Cat.T2Par} {F : QPRun.RuleFam} {γ : ℝ} (h : QRGLScl.SclOps T F γ)
    (hD : ∀ L, QRM11L.DScale (F.D L)) : ∀ L e c, RunSclF T F γ L e c :=
  runSclF_of_ops h sclFilt (pendOriF T F γ) hD

end QRLE
