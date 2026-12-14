import imbrie.QPBXEncFChkFix
import imbrie.QPBXTCLinkF3
import imbrie.QPCodexLivePositions
import imbrie.QPCodexPrivateWindow
import imbrie.QPLiveMRed
import imbrie.QPLiveMTop

/-! # The nonterminal live mass on the physical F3 run

The private-cell theorem applies to each member of the original live list.
Tree positions preserve the multiplicities of its simultaneously active
members. The resulting overlap bound supplies the last input to the
nonterminal mass estimate. -/

set_option autoImplicit false
noncomputable section
open ImbrieModel QPLiveM QPBXEncFChk QPBXTCLink

namespace QPCodex

variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

/-- No site belongs to more than two whole-run charges at a fixed clock
in the existing nonterminal F3 ledger. -/
theorem livePlyR_F3 (hγ : (QXFinal3.F3 P q).InRange γ) :
    LivePlyR (YRuleF3CO (P := P) (q := q) γ) 2 :=
  livePlyR_of_privateCell_F3 hγ fun _ _ _ i t hf _ hx =>
    liveEntry_privateCell_F3 hγ i t hf hx

/-- The nonterminal contribution to the revised M3 mass is at most 618
times the grade of each capped root. -/
theorem nonterminalLiveMass_F3 (hγ : (QXFinal3.F3 P q).InRange γ) :
    LiveMassRStmt (YRuleF3CO (P := P) (q := q) γ) 618 :=
  liveMassR_F3_of_ply hγ (livePlyR_F3 hγ)

end QPCodex
