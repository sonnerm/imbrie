import imbrie.QRCSDStmt

/-! # QRCSDPar · the run-level parity state (item 5; E1 of `QR_CSR_log.md`; FROZEN; the statement `RunParStmt` was removed, see `imbrie_attic/_removed_decls/QRCSDPar.lean`)

Log: `QR_CSD_log.md` §5. Every record of the run (ordinary AND pending: start pending members, `rRec`, RWord,
QWord, ZWord, released `relRec`, carried records; Job R §1: the run's pass keeps old pending records unchanged, D4)
has a DEFINITE flip parity at every site whose cell is singleton and birthless at every clock so far, and every
atom keeps such a site (parity `false`). The run is the filtered completed run `QPS6eIv.runF` from the canonical
start `FC.fstartY` along an arbitrary history, at any filter that zeroes or rescales pending records (`PendZR`):
the identity (unfiltered run, Type I / M12 points, route C's class run) and the ghost filter (option (e)).

Proof route (delegated, `QR_CSD_log.md` §7): induction on the clock over `QRCSPar` / `QRCSParT`:
start records `term_par`, atoms diagonal; the pass (`FC.cpassC` with `compPrimT`): `compPrimT_A_par`, a seed
lemma `sOp_par_T` for every seed kind and every parity, `wOp_par_T`, `R`, `rRec`, Q/Z words (`nest_par_gen`),
promotions `splitT_par_false` (needs `hS` from the gate of a free cell and `hcore`: a free site lies in no core);
the step (`opStep`): carrying and releases by `Tall` (`tall_par_of_strong`-type, gate `1` on a free cell), new
tables supported off free sites; the filter: `ParAt.smul`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QRCSD

open MBL ImbrieModel PX PX.PW PX.RS I1WRun QRCSPar
open Birth.Stage (Numerics)

variable {L : ℕ}

/-- **Definite parities in a state at `x`**: every ordinary and every pending record has a definite flip parity at
`x`, and every atom keeps `x`. -/
def ParState (X : State L) (x : Fin L) : Prop :=
  (∀ g : X.ord.idx, ∃ b, ParAt x b (X.ord.entry g).op) ∧
  (∀ q : X.pend.idx, ∃ b, ParAt x b (X.pend.entry q).op) ∧
  (∀ a : X.aIdx, ParAt x false (X.atom a).op)

/-- The filtered completed run from the canonical start at mask `μ` (as `QPS6eIv.R2F`, any parameters). -/
abbrev RunC (par : I1FRun.Params) (W : WPar) (D : Diag L) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ)
    (plus : Config L) (H : I1Hist.Hist) (fl : ℕ → GState L → GState L) (k : ℕ) : WSt L :=
  QPS6eIv.runF par W D ω o (FC.fstartY W.P n μ ω o L plus) I1Geom.reg0 H fl k

end QRCSD
