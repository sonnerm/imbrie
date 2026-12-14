import imbrie.I1JIso
import imbrie.I1QStep
import imbrie.I1QLegal
import imbrie.I1YInvB
import imbrie.FHInst
import imbrie.I1ZInst
import imbrie.I1QRel
import imbrie.I1JPass
import imbrie.I1QNat
import imbrie.I1QPass
import imbrie.SJRule

/-! # I1JRun · Lemma R (i) for the formal run with (f3), unconditional (stage J-2)

Round `i1c`, worker Z4. Log `I1J_log.md` §J-2.

`formal_run.md` §3.2 l.341: **Lemma R (i)**, "the roster of `Op^ex` up to clock `t` is a function of
`(H_{≤t}, μ)`"; its proof (l.345–346): "under (f3), (f4) no norm and no vanishing is read". In Lean
the roster of a state is `I1ZDefs.rosterView` and "a function of `(H, μ)`" can only hold up to renaming
of index types (`I1Q_log.md` §Q-1: the `RWord`/`ZWord` summands), i.e. as `I1QRel.SameRoster`.

For the run with (f3), `I1JPass.opRunF`, no admission answers are needed:

* **`lemmaR_i_runF`** (general start): two formal runs with (f3), the same history `H`, tags `a`,
  register start `x0`, parameters with the same roster numbers, `P` valid, related starts with the
  pending records of the first finitely many per grade: related at every clock. **No hypothesis on
  answers.**
* **`lemmaR_i_startY_F`**: from the stripped start of `I1YDefs.startY` (the
  paper's roster; the coordinator's preferred start): two samples whose masks
  agree on `Λ` (any numerics, registers, same `a_0`).
* **`lemmaR_i_legalF`**: at the legal set `withRq bp PSJ ·` (crowding on from PX clock 1), two samples
  whose masks agree on `Λ`, the first a unit box: related at every clock, every history (with no
  hypothesis on admission answers).
* **`nv_lemmaR_i_PSJ`**: non-vacuity at `PSJ` with the one-site samples `ωzero`, `ωsoft` (same mask,
  different values) and the six-birth history `FH.ckH`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1JRun

open MBL ImbrieModel PX PX.FH I1QRel I1JPass I1JIso
open I1QNat (SameMeta)
open I1QPass (PendGF)
open I1QStep (step_sameRoster pendGF_step)
open Birth.Stage (Numerics)

variable {L : ℕ}

/-! ## One formal step with (f3) -/

/-- **One formal step with (f3) preserves the relation** (no hypothesis on answers). -/
theorem opStepF_sameRoster {P P' : Params} {Y Y' : PW.GState L} (e : RIso Y Y')
    (hm : SameMeta P P') (hP : P.Valid) (hgf : PendGF Y.st) (D D' : RS.Diag L)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (x : CC) :
    SameRoster (opStepF P D bs x Y) (opStepF P' D' bs x Y') := by
  obtain ⟨e'⟩ := gpassF_sameRoster e hm hP hgf
  exact step_sameRoster e' hm D D' bs x x.toReg x.toReg

theorem pendGF_opStepF {P : Params} (hP : P.Valid) (D : RS.Diag L)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (x : CC) (Y : PW.GState L) (hgf : PendGF Y.st) :
    PendGF (opStepF P D bs x Y).st :=
  pendGF_step P D (gpassF P Y) bs x x.toReg (pendGF_gpassF hP Y hgf)

/-- The pending records stay finitely many per grade along the formal run with (f3). -/
theorem pendGF_runF {P : Params} (hP : P.Valid) (D : RS.Diag L) (a : ℕ → ℕ) (Z0 : PW.GState L)
    (x0 : CC) (H : Hist) (hgf : PendGF Z0.st) : ∀ j, PendGF (opRunF P D a Z0 x0 H j).st
  | 0 => hgf
  | j + 1 => pendGF_opStepF hP D (H.trips j) (fRegFrom a x0 H (j + 1)) _
      (pendGF_runF hP D a Z0 x0 H hgf j)

/-! ## J-2: Lemma R (i), unconditional -/

/-- **J-2. Lemma R (i) for the formal run with (f3), from a general start.** Two formal runs with
the same history, tags and register start (any diagonalisation rules), parameters with the same
roster numbers, `P` valid, related starts with the pending records of the first finitely many per
grade, are related at every clock. No hypothesis on admission answers. -/
theorem lemmaR_i_runF {P P' : Params} (hP : P.Valid) (hm : SameMeta P P') (D D' : RS.Diag L)
    (a : ℕ → ℕ) (x0 : CC) (H : Hist) {Z0 Z0' : PW.GState L} (h0 : SameRoster Z0 Z0')
    (hgf : PendGF Z0.st) (j : ℕ) :
    SameRoster (opRunF P D a Z0 x0 H j) (opRunF P' D' a Z0' x0 H j) := by
  induction j with
  | zero => exact h0
  | succ j ih =>
    obtain ⟨e⟩ := ih
    exact opStepF_sameRoster e hm hP (pendGF_runF hP D a Z0 x0 H hgf j) D D' (H.trips j)
      (fRegFrom a x0 H (j + 1))

/-! ## From the starts with a syntactic roster -/

/-- Two samples whose masks agree on `Λ` give related starts with the paper's roster
(`I1YDefs.lemmaR_startY`). -/
theorem startY_sameRoster {P P' : Params} (hK : SB.K P = SB.K P') {n n' : Numerics}
    {ω ω' : Disorder} {o : ℤ} {par par' : PP.RegParams} {plus : Config L}
    (hmask : ∀ i : Fin L, SB.mask n ω (o + i) = SB.mask n' ω' (o + i)) :
    SameRoster (stripW (I1YDefs.startY P n ω o L par plus))
      (stripW (I1YDefs.startY P' n' ω' o L par' plus)) :=
  sameRoster_of_eq (I1YDefs.lemmaR_startY L (par := par) (par' := par') hK hmask)

/-- The pending records of the start with the paper's roster are finitely many per grade
(`I1YInvB.y_ghist`). -/
theorem startY_pendGF (P : Params) (n : Numerics) (ω : Disorder) (o : ℤ) (L : ℕ)
    (par : PP.RegParams) (plus : Config L) :
    PendGF (stripW (I1YDefs.startY P n ω o L par plus)).st :=
  (I1YInvB.y_ghist (P := P) (n := n) (ω := ω) (o := o) (L := L) (plus := plus)).pendGF

/-- **J-2 from the start with the paper's roster** (`I1YDefs.startY`): two samples whose masks
agree on `Λ`, parameters with the same roster numbers and `a_0`, `P` valid: the formal runs with
(f3) from the stripped starts are related at every clock, for every history. -/
theorem lemmaR_i_startY_F {P P' : Params} (hP : P.Valid) (hm : SameMeta P P')
    (hK : SB.K P = SB.K P') {n n' : Numerics} {ω ω' : Disorder} {o : ℤ} {par par' : PP.RegParams}
    {plus : Config L} (hmask : ∀ i : Fin L, SB.mask n ω (o + i) = SB.mask n' ω' (o + i))
    (D D' : RS.Diag L) (a : ℕ → ℕ) (x0 : CC) (H : Hist) (j : ℕ) :
    SameRoster (opRunF P D a (stripW (I1YDefs.startY P n ω o L par plus)) x0 H j)
      (opRunF P' D' a (stripW (I1YDefs.startY P' n' ω' o L par' plus)) x0 H j) :=
  lemmaR_i_runF hP hm D D' a x0 H (startY_sameRoster hK hmask) (startY_pendGF P n ω o L par plus) j

/-! ## At the legal set -/

/-- **J-2 at the legal set** (`withRq bp PSJ ·`, `k_c = 1`): two samples whose masks agree on `Λ`,
the first a unit box; the formal runs with (f3) from the starts with the paper's roster, any
history, any diagonalisation rules: related at every clock, with no hypothesis on admission
answers. -/
theorem lemmaR_i_legalF (bp : RP.BoxPar) {ω ω' : Disorder} (hω : AJGood.UnitBox ω) {o : ℤ}
    (plus : Config L) (hmask : ∀ i : Fin L, SB.mask SL.nSJ ω (o + i) = SB.mask SL.nSJ ω' (o + i))
    (D D' : RS.Diag L) (H : Hist) (j : ℕ) :
    SameRoster (opRunF (RT.withRq bp SL.PSJ ω o) D (FPar.ofReg SL.parS).a
        (stripW (I1YDefs.startY (RT.withRq bp SL.PSJ ω o) SL.nSJ ω o L SL.parS plus)) CC.empty H j)
      (opRunF (RT.withRq bp SL.PSJ ω' o) D' (FPar.ofReg SL.parS).a
        (stripW (I1YDefs.startY (RT.withRq bp SL.PSJ ω' o) SL.nSJ ω' o L SL.parS plus))
        CC.empty H j) :=
  lemmaR_i_startY_F (SJ.withRq_valid bp SL.PSJ ω o (SL.legal_params ω hω).2.1)
    (I1QLegal.sameMeta_withRq bp SL.PSJ ω ω' o) rfl hmask D D' _ CC.empty H j

/-! ## Non-vacuity at the legal set -/

/-- The one-site samples `ωzero` (`Γ_0 = 0`) and `ωsoft` (`Γ_0 = 1/4`) have the same mask at
`τ_0 = 1/2` (`SL.nSJ`): both soft. -/
theorem mask_SJ (i : Fin 1) :
    SB.mask SL.nSJ I1ZInst.ωzero (0 + i) = SB.mask SL.nSJ SB.ωsoft (0 + i) := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  unfold SB.mask Birth.Stage.hardMask
  have ht : SL.nSJ.τ0 = 1 / 2 := rfl
  have h0 : transverse I1ZInst.ωzero (0 + ((0 : Fin 1) : ℤ)) = 0 := rfl
  have h1 : transverse SB.ωsoft (0 + ((0 : Fin 1) : ℤ)) = 1 / 4 := rfl
  rw [ht, h0, h1]
  norm_num [abs_of_pos]

theorem ωzero_ne_ωsoft : I1ZInst.ωzero ≠ SB.ωsoft := by
  intro h
  have : transverse I1ZInst.ωzero 0 = transverse SB.ωsoft 0 := by rw [h]
  have h0 : transverse I1ZInst.ωzero 0 = 0 := rfl
  have h1 : transverse SB.ωsoft 0 = 1 / 4 := rfl
  rw [h0, h1] at this
  norm_num at this

/-- **Non-vacuity of J-2 at the legal set** (`k_c = 1`, crowding live): the formal runs with (f3)
from the starts with the paper's roster at the one-site samples `ωzero` and `ωsoft` (same mask,
different values), with the six-birth history `FH.ckH`, are related at every clock. -/
theorem nv_lemmaR_i_PSJ (bp : RP.BoxPar) (plus : Config 1) (D D' : RS.Diag 1) (j : ℕ) :
    SameRoster (opRunF (RT.withRq bp SL.PSJ I1ZInst.ωzero 0) D (FPar.ofReg SL.parS).a
        (stripW (I1YDefs.startY (RT.withRq bp SL.PSJ I1ZInst.ωzero 0) SL.nSJ I1ZInst.ωzero 0 1
          SL.parS plus)) CC.empty ckH j)
      (opRunF (RT.withRq bp SL.PSJ SB.ωsoft 0) D' (FPar.ofReg SL.parS).a
        (stripW (I1YDefs.startY (RT.withRq bp SL.PSJ SB.ωsoft 0) SL.nSJ SB.ωsoft 0 1
          SL.parS plus)) CC.empty ckH j) ∧
      SL.PSJ.kc = 1 ∧ I1ZInst.ωzero ≠ SB.ωsoft ∧ ckH ≠ [] :=
  ⟨lemmaR_i_legalF bp I1ZInst.ωzero_unit plus mask_SJ D D' ckH j, I1QLegal.PSJ_crowded,
    ωzero_ne_ωsoft, by decide⟩

end I1JRun
