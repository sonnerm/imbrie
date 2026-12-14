import imbrie.QPLiveMF3
import imbrie.QPLiveMChron
import imbrie.QPLiveMRoot
import imbrie.QPLiveMBorn
import imbrie.QPBXEncFChkFix

/-! # QPLiveMTop · LIVE-MASS-R at `F3` with one open piece

Roadmap leaf M2, log `QP_LIVEM_log.md`. No existing file is edited.

`liveMassR_F3_618` takes five run pieces. Four are now proved at `F3`:

* `LiveChronR`: `QPLiveM.liveChronR_F3O` (every rule, no hypothesis);
* `LiveInRootR`: `QPLiveM.liveInRootR_of_legal` at `QXFinal.legal_X`;
* `BornRunR … 525 10^{-12}`: `QPLiveM.bornRunR_F3`;
* `RootWinR … 10^6`: `QPLiveM.rootWinR_F3`.

**`liveMassR_F3_of_ply`**: `LivePlyR (YRuleF3CO γ) 2 → LiveMassRStmt (YRuleF3CO γ) 618`. The ply bound
(L4 + L5 (a)–(c)) is the only open piece of LIVE-MASS-R. -/

set_option autoImplicit false

noncomputable section
open MBL ImbrieModel QPBXEncFChk

namespace QPLiveM

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par}

/-- **LIVE-MASS-R at `F3`, `Kl = 618`, from the ply bound alone.** -/
theorem liveMassR_F3_of_ply {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ)
    (hP : LivePlyR (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) 2) :
    LiveMassRStmt (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) 618 :=
  liveMassR_F3_618 hγ (liveChronR_F3O γ)
    (liveInRootR_of_legal (QXFinal.legal_X P.densityBound hγ) _) hP (bornRunR_F3 hγ)
    (rootWinR_F3 hγ)

end F3

end QPLiveM
