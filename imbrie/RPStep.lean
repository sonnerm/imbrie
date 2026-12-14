import imbrie.RPDefs

/-! # RP · the rule's strong step over any pass

RS's `ruleData` reads the intermediate state `gpass P Y`. `ruleDataG … pass Y R` is the same
construction on `pass Y` (a verbatim copy of `RSDefs` §Step with `gpass P` replaced by `pass`). The
seeds are read from `Y` (the selection of the pass, `Weak.sel P Y.st`), as in RS. -/

noncomputable section
open scoped Classical

namespace PX.RP

open MBL Matrix ImbrieModel PX.PW PX.RS

section Step
variable {L : ℕ} (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L)
  (pass : Pass L) (Y : GState L) (R : PP.Reg)

/-- The oracles of the clock, read from `pass Y`. -/
def oracleG : PP.Oracle where
  seeds := seedList P Y R
  guard := guardIv (pass Y) R
  gate := gate (pass Y) R

def regLogG : PP.Reg × List PP.Event :=
  PP.strongRegLog (cfg par Y.st.k) (oracleG P gate pass Y R) R

def regG : PP.Reg := (regLogG P par gate pass Y R).1

def bsG : List (PP.Iv × PP.Iv × PP.Iv) := births (regLogG P par gate pass Y R).2

abbrev TIdxG := {τ : Fin (bsG P par gate pass Y R).length //
  (clip L ((bsG P par gate pass Y R).get τ).2.1).Nonempty}

variable {P par gate pass Y R}

def bCG (τ : TIdxG P par gate pass Y R) : PP.Iv := ((bsG P par gate pass Y R).get τ.1).1
def bBG (τ : TIdxG P par gate pass Y R) : PP.Iv := ((bsG P par gate pass Y R).get τ.1).2.1

variable (P par gate pass Y R)

def partG : Partition L := partOf L (regG P par gate pass Y R).cells

def tCellG (τ : TIdxG P par gate pass Y R) : Fin (partG P par gate pass Y R).n :=
  (partG P par gate pass Y R).cellOf ((clip L (bBG τ)).min' τ.2)

def rotG (C B : PP.Iv) : unitaryGroup (Config L) ℂ :=
  BHFibers.controlled (clip L B) fun e =>
    D.U (clip L B) (BHFibers.slice (clip L B) (birthOp P (pass Y) C B) e)

def ruleStrongG : StrongData (pass Y).inter where
  part := partG P par gate pass Y R
  isPart := flagOf L (regG P par gate pass Y R).cells (partG P par gate pass Y R)
  T := fun c' =>
    if h : ∃ τ : TIdxG P par gate pass Y R, tCellG P par gate pass Y R τ = c' then
      rotG P D pass Y (bCG (Classical.choose h)) (bBG (Classical.choose h))
    else 1
  plus := (pass Y).st.plus
  tIdx := TIdxG P par gate pass Y R
  tFin := inferInstance
  tCell := tCellG P par gate pass Y R
  tCore := fun τ => clip L (bBG τ)
  asgA := fun j =>
    if h : ∃ τ : TIdxG P par gate pass Y R, AsgAtom (pass Y) (bBG τ) j then
      some (Classical.choose h)
    else none
  asgQ := fun q =>
    if h : ∃ τ : TIdxG P par gate pass Y R, AsgPend P (pass Y) (bCG τ) q then
      some (Classical.choose h)
    else none

def retG (o : (pass Y).geo.oIdx) : Bool :=
  decide ((pass Y).geo.live o = true ∧
    ∃ τ : TIdxG P par gate pass Y R, ((pass Y).geo.origin o).I ⊆ clip L (bCG τ))

/-- **The rule's strong step on `pass Y`.** -/
def ruleDataG : GData (pass Y) :=
  { ruleStrongG P par D gate pass Y R with
    rel := fun q => decide (P.b (pass Y).st.k ≤ ((pass Y).st.pend.entry q).grade) &&
      retG P par gate pass Y R ((pass Y).orig q)
    ret := retG P par gate pass Y R
    geo' := geoView (pass Y).geo (retG P par gate pass Y R) (regG P par gate pass Y R)
    omap := id }

end Step

end PX.RP
