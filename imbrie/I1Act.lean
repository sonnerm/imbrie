import imbrie.SJParams
import imbrie.SHRun

/-! # I1Act · Physical values and invariants along the rule's actual run

**The object** is the run from the prefix: the state after `j` steps `SH.runX P par D gate n ω o
plus j` (`(RP.runStW P par D gate (SB.start …) (SB.startReg …) j).1`), its register `runR … j`,
the state after the (ZN) weak pass `RP.gpassZ P (SH.runX … j)`, and the rule's step `RP.ruleDataG`.

**Physical values** (`formal_run.md` 3.1, l.282–284): the state stores operators in the working
frame; the physical value of `F` is `Φ = S^* F S` (`phys`), `S` the product of the cell gates. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace I1Act

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP
open Birth.Stage (Numerics)

/-! ## Conjugation by a unitary -/

section Conj
variable {L : ℕ}

/-- The operator norm is invariant under `A ↦ T A T^*`. -/
theorem norm_uconj (T : unitaryGroup (Config L) ℂ) (A : Op L) :
    ‖(T : Op L) * A * star (T : Op L)‖ = ‖A‖ := by
  rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

end Conj

/-! ## Physical values -/

section Phys
variable {L : ℕ}

/-- **The physical value** `Φ = S^* F S` of a working-frame operator `F` of the state `X`
(`formal_run.md` 3.1). -/
def phys (X : State L) (F : Op L) : Op L := star (X.S : Op L) * F * (X.S : Op L)

theorem phys_sum {ι : Type*} (X : State L) (s : Finset ι) (f : ι → Op L) :
    phys X (∑ i ∈ s, f i) = ∑ i ∈ s, phys X (f i) := by
  unfold phys
  rw [Finset.mul_sum, Finset.sum_mul]

/-- `‖Φ‖ = ‖F‖`: every norm bound of the state is a bound on the physical value. -/
theorem norm_phys (X : State L) (F : Op L) : ‖phys X F‖ = ‖F‖ := by
  unfold phys
  rw [CStarRing.norm_mul_coe_unitary, ← Unitary.coe_star, CStarRing.norm_coe_unitary_mul]

end Phys

/-! ## The rule's run from the prefix -/

section Run
variable {L : ℕ} {P : Params} {par : PP.RegParams} {n : Numerics} {Cp : ℝ} {ω : Disorder}
  {o : ℤ}

/-- The register after `j` steps of the rule's run from the prefix (the state is `SH.runX`). -/
abbrev runR (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L) (n : Numerics)
    (ω : Disorder) (o : ℤ) (plus : Config L) (j : ℕ) : PP.Reg :=
  (runStW P par D gate (SB.start P n ω o L par plus) (SB.startReg P n ω o L par) j).2

variable (plus : Config L) (D : Diag L) (gate : GateRule L) (θ0 : ℝ) (K : Count.Consts)
  (h : SB.Hyp P par n Cp ω) (hSm : P.Small θ0) (hK : P.Compat K)
include h hSm hK

/-- `GInv` along the run (a projection of `SJ.run_from_prefix`; not new). -/
theorem ginv_run (j : ℕ) : GInv P ω o (SH.runX P par D gate n ω o plus j) :=
  (SJ.run_from_prefix (o := o) plus D gate θ0 K h hSm hK j).2.1

/-- `RInv` along the run (a projection of `SJ.run_from_prefix`; not new). -/
theorem rinv_run (j : ℕ) :
    RInv par (SH.runX P par D gate n ω o plus j) (runR P par D gate n ω o plus j) :=
  (SJ.run_from_prefix (o := o) plus D gate θ0 K h hSm hK j).2.2.1

/-- The invariants of the state after the weak pass at every step (`RP.gpassZ_laws`; not new). -/
theorem inter_run (j : ℕ) :
    InterWF P ω o (gpassZ P (SH.runX P par D gate n ω o plus j)).inter ∧
      PendInter P (gpassZ P (SH.runX P par D gate n ω o plus j)) := by
  have hL := gpassZ_laws (L := L) P ω o θ0 K h.valid hSm hK h.unit
  have hG := ginv_run (o := o) plus D gate θ0 K h hSm hK j
  exact ⟨hL.inter _ hG, hL.pend _ hG⟩

/-- The next state of the run is the output of the rule's step (never of the fallback). -/
theorem runX_succ (j : ℕ) :
    SH.runX P par D gate n ω o plus (j + 1) =
      (ruleDataG P par D gate (gpassZ P) (SH.runX P par D gate n ω o plus j)
        (runR P par D gate n ω o plus j)).out := by
  have e := (SJ.run_from_prefix (o := o) plus D gate θ0 K h hSm hK j).2.2.2.2.2
  show (safeDataZ P par D gate (SH.runX P par D gate n ω o plus j)
    (runR P par D gate n ω o plus j)).out = _
  exact congrArg GData.out e

end Run

end I1Act
