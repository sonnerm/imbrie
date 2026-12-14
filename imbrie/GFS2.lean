import imbrie.I1OpStep
import imbrie.RSPart

/-!
# GFS2 · item S2 of the GF round: `PCoh` after the step (statement copy of `GFStep.pcoh_opStep`)
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.GF

open PX.PW PX.RS I1OpStep

variable {L : ℕ}

theorem gfS2_pcoh (P : Params) (D : Diag L) (c : PP.StepCfg) (Z : GState L) (F : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv))
    (hd : (commitBs c F bs).cells.Pairwise (fun c c' => ¬ c.Meets c')) :
    PCoh (opStep P D c Z F bs).1.st (opStep P D c Z F bs).2 := by
  have hd' : (cc (commitBs c F bs)).cells.Pairwise (fun c c' => ¬ c.Meets c') := hd
  constructor
  · intro c0 hc
    rcases partOf_cases L _ hd' c0 with h | h
    · exact h.2
    · exact Bool.noConfusion (h.1 ▸ hc : false = true)
  · intro c0 hc
    rcases partOf_cases L _ hd' c0 with h | h
    · exact Bool.noConfusion (h.1 ▸ hc : true = false)
    · exact h.2

end PX.GF
