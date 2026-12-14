import imbrie.QRLEFacts
import imbrie.QPRun
import imbrie.QPBXTCCertP
import imbrie.QPT2CatDef
import imbrie.I1OpRun

/-! # QRLEFactsR · RAD split into a history fact and a family inequality (FROZEN)

Log: `imbrie/QR_HLF_log.md` §4. New file; no existing file edited.

`HLFRadStmt` asks equal radii `rad ω (boxS … (j+1) S_q)` at the births `q` of clock `j` whose block meets `K (j+1)`.
The radius reads the fields/transverse fields of the box sites and the bonds `J_{lo−1..hi}`; `AgreeRd b` gives
them on `bbox b` (and `J_{−1}` when `0 ∈ bbox b`). The box of such a `q` lies in `bbox b` (with its left bond)
when the guard has at most `gk j` sites (`HLFGuardLenStmt`, history) and `padB (j+1) + gk j ≤ padB (k+1)` for
`j < k` (`PadArith`, the family's schedule; at `F3`: `(K_cmp + C_inv + 3) a_{j+1} ≥ 216 a_{j+1}` from one term of
the reach). The radius of `K (j+1)` is exactly `padB (b.k+1) − padB (j+1) − gk j`, so the one-site slack of the left
bond comes from `len ≤ gk j` counting sites. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP QPRun

namespace QRLE
open QPBXTCCertP QPT2Cat I1OpRun

/-- **PADARITH (FROZEN).** The birth-box radius grows by at least a guard length per clock. -/
def PadArith (F : RuleFam) (γ : ℝ) : Prop :=
  ∀ j k : ℕ, j < k → padB F γ (j + 1) + QUGSep.gk F.par j ≤ padB F γ (k + 1)

/-- **GUARDLEN (FROZEN).** The guards of the births of clock `j ≤ b.k` (block meeting `Λ`) have at most `gk j`
sites. -/
def HLFGuardLenStmt (T : T2Par) (F : RuleFam) (γ : ℝ) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ)
    (e : CD.Key) (n : ℕ) (c : T2Class) : Prop :=
  HLFCtx T F γ G C dstar L e n c fun b => ∀ j ≤ b.k, ∀ q ∈ birthsAt c.hist j, (clip L q.2.1).Nonempty →
    q.2.2.len ≤ QUGSep.gk F.par j

end QRLE
