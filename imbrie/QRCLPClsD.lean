import imbrie.QRCLEdge
import imbrie.QRD3R
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPRLT2
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QULtIv
import imbrie.QPS6eIv
import imbrie.QRCovFar

/-! # QRCLPClsD · diagonality of a filtered run's pass state from `ClockLocNDS` below `k`; the class flip leaves

Round of 2026-12-09, item `QRCLP` (item 12'a of `QRCLP_workorder.md`). Log: `QR_CL_log.md`, section
"PassDiag restructuring".

The class analogue of `QRCLP.passDiagLow`: along the filtered run `runF`, `ClockLocNDS` at the clocks `< k`
gives `RunSS`, DT's frame clauses and (F-b) at `k` (`QPS6eLgR.h1_runF_nd` at `N = k`); with the register clause
and the guards-in-cells clause at `k` (register facts, no `opIn`) DT2 gives the diagonal split at `k`, hence
`SInv` of the pass state, hence every atom of `wPassC (runF k)` is diagonal (`diag_pass_runF_low`). The two class
flip leaves `ClsFlipZC`, `ClsFlipZF` are stated here. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators Classical

namespace QRCLP

open ImbrieModel PX PX.PW PX.RS I1OpStep I1OpRun I1WRun PX.FC
open QPRun QPT2Cat QPT2Cover QPRLT2
open QULt (Z2 KT2 KmT2 KgT2)
open QPS6eIv (R2F Z2F C2F flC)
open QRCov (KmC ZC ZF)
open QRD3R (OpInAt)

variable {L : ℕ}

section RunF
variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist} {fl : ℕ → GState L → GState L}

/-- **Every atom of the pass state of clock `k` of a filtered run is diagonal**, from `ClockLocNDS` at the clocks
BELOW `k` and the two register clauses at `k` (`ClockH`, guards in cells). -/
theorem diag_pass_runF_low (hfl : QPS6eRun.ZeroFilter fl) (hϑ : par.ϑ = W.ϑ) (hε : 0 ≤ W.P.ε)
    (h0 : GF.StartS Y0) (hsingle : ∀ c, ∃ i, Y0.st.part.cell c = {i}) (hc0 : (cc F0).cores = [])
    (hB0 : I1VFrame.FBf Y0.st (cc F0)) (k : ℕ)
    (hc : ∀ j < k, QPS6eLgR.ClockLocNDS par W (QPS6eIv.runF par W D ω o Y0 F0 H fl j) (birthsAt H j))
    (hreg : I1TStep.ClockH (QPS6eIv.runF par W D ω o Y0 F0 H fl k).F (birthsAt H k))
    (hg : ∀ Pc ∈ (QPS6eIv.runF par W D ω o Y0 F0 H fl k).F.cores, (clip L Pc.iv).Nonempty →
      ∃ c, clip L Pc.guard ⊆ (QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y.st.part.cell c) :
    ∀ a : (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H fl k)).st.aIdx,
      ((wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H fl k)).st.atom a).op.IsDiag := by
  intro a
  obtain ⟨hR, -, hI, hB⟩ := QPS6eLgR.h1_runF_nd hfl hϑ hε h0 hsingle hc0 hB0 k hc k le_rfl
  have hd := PX.DT.diagAll_of par hI.frame hreg.regDisj hI.ord hB (fun k => hR.s.diag k) hR.herm hI.tabLoc
    hI.gap
  have hπ := PX.GF.SP2.primOK_TC par W.P _ hR.s.passSupp hR.FA hR.herm hR.x2 hg hreg.K3
    (PX.DT.gd_diag_of_diagAll hd)
  exact (PX.GF.SP2.sinv_cpassC W.P _ _ _ hπ hR.s).diag a

end RunF

/-! ## The class flip leaves -/

/-- **(Item 12'b, completed half, OPEN) Flip invariance of the completed class state** at every decoupled free
site (`QRCov.freeDec` of `ZC k`), at clocks `1 ≤ k ≤ j`, given the class `opIn` below `k`. Paper: `QRCLEdge`'s
run invariant `FlipSt` along the filtered class run `R2F` (start: `startFlip` at the mask `maskFn`, the sample
`ext (QuC e) ω` is decoupled off `[lo e, hi e + 1]`, `QRCol.ext_out`; pass: `cpassFlip` + `CompPrimFlipS`, the run
invariants from `QPS6eLgR.h1_runF_nd`; step: `stepFlip`; filter `flC = zeroBad`: zeroes pending operators) with
class versions of `FreeBack`/`CoreFree`. -/
def ClsFlipZC (T : T2Par) (F : RuleFam) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1, 1 ≤ k → (∀ m < k, OpInAt T F γ L ω j i c m) →
      ∀ z ∈ QRCov.freeDec (ZC T F γ L ω j i c k) (key F γ ω L j i), QRCL.FlipSt z (ZC T F γ L ω j i c k).st

/-- **(Item 12'b, formal half, OPEN) Flip invariance of the formal class state** (`gpassF` of the formal run
`Z2`: rule primitives `I1WPass.rulePrim`, `gd = pinch`, `A = Weak.A`), same quantifiers. -/
def ClsFlipZF (T : T2Par) (F : RuleFam) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1, 1 ≤ k → (∀ m < k, OpInAt T F γ L ω j i c m) →
      ∀ z ∈ QRCov.freeDec (ZF T F γ L ω j i c k) (key F γ ω L j i), QRCL.FlipSt z (ZF T F γ L ω j i c k).st

end QRCLP
