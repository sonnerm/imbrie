import imbrie.QPCITest
import imbrie.QPFacts

/-! # QPCISceneHerm (package CI2a): W12 at the test state, `QPCI.HermPhys`

Round QA (2026-12-07), package **CI2a** (follow-up of CI2). Log: `QP_CI2A_log.md`.

`HermPhys F γ` asks that `S* F S` be Hermitian for every atom and every pending record of the test
state `passZ F γ ω L j = gpassZ (runAt j)`. No covering argument (`I1FModel.w12_of_covers`) is
needed: the invariant (J0) of the intermediate state of the (ZN) pass already says that every atom
and every pending record of `passZ` is Hermitian (`RPZero.gpassZ_laws`, field `inter`, from `GInv`
of the run's state, `QPFacts.run_inv`), and conjugation by a unitary keeps Hermitian operators
Hermitian. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Matrix MBL
open ImbrieModel PX PX.RP

namespace QPCI

variable {F : QPRun.RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {K : Count.Consts}

/-- `S* X S` is Hermitian when `X` is. -/
theorem herm_conj_of {L : ℕ} (S : unitaryGroup (Config L) ℂ) {X : Op L} (hX : X.IsHermitian) :
    (star (S : Op L) * X * (S : Op L)).IsHermitian := by
  change star _ = _
  have e : star X = X := hX.eq
  rw [star_mul, star_mul, star_star, e, mul_assoc]

/-- **(J0) of the test state** (`InterWF` of the (ZN) pass of the run's state at step `j`). -/
theorem passZ_interWF (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) :
    InterWF (F.Pr γ ω) ω 0 (QPRaise.passZ F γ ω L j).inter := by
  have hG := (QPFacts.run_inv h hω L j).1
  have hV : (F.Pr γ ω).Valid := PX.SH.withRq_valid F.bp h.valid
  exact (gpassZ_laws (L := L) (F.Pr γ ω) ω 0 θ0 K hV
    (PX.SJ.withRq_small F.bp (F.P γ) ω 0 h.small_θ)
    (PX.SJ.withRq_compat F.bp (F.P γ) ω 0 h.compat) hω).inter _ hG

/-- **W12 at the test state** (`QPCI.HermPhys`), from `LegalRunHyp`. -/
theorem hermPhys (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) : HermPhys F γ where
  atom := fun L _ hω _ j _ _ _ _ a =>
    herm_conj_of _ ((passZ_interWF h hω L j).j0.atom_herm a)
  pend := fun L _ hω _ j _ _ _ _ q =>
    herm_conj_of _ ((passZ_interWF h hω L j).j0.pend q).1

end QPCI
