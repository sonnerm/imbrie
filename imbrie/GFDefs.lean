import imbrie.FCRun
import imbrie.I1HistAdm
import imbrie.FHTier2
import imbrie.I1TAdm

/-!
# GFDefs · (G4), finiteness and (A2) at a general history: the definitions (GF round, root)

Design: `imbrie/GF_design.md`. Work order: `imbrie/GF_workorder.md`. Log: `imbrie/GF_log.md`.

The operator clauses of `I1TAdmOp.OpH` at a clock of the completed run `FC.wRunC` that do not read a
value are (A0) `C ⊆ B`, (A2) (the guard contains the bookings of the assigned atoms), (P2) (nonempty
origins), (G4) (the base of an assigned pending record lies in `B`) and finiteness (finitely many
nonzero assigned pending records). This file fixes what they are derived from:

* **`RosterSt P X`, `Roster P Y`**: the *roster invariant* (`i1z_roster_inventory.md` Lemma RC, the
  metadata part of the rule's (J2), (J3), (P2), (P3) and per-grade finiteness). Every clause reads
  grades, anchors, bookings, bases, cells and origins, never a value. It is carried by the completed
  pass `FC.cpassC P Y π lng` for **every** primitive `π` and refusal `lng` (`GFPass`) and by the strong
  step `I1OpStep.opStep` (`GFStep`), hence along `wRunC` and along the formal run `I1JPass.opRunF`
  alike (`GFRun`).
* **`StartM P Y0 F0`**: the metadata start (PX clock `1`, empty formal register, partition coherence,
  the roster invariant). The canonical start `fstartY` at the rule's mask satisfies it under `HypY`
  (`GFStart`).
* **`gC`**: G5's guard `RS.guardIv` computed on the state of `wRunC` after the completed pass, with the
  run's formal register (the guard oracle of the run itself; cf. upstream's `FH.fGuard` for the formal
  run with the rule's pass).
* **`AdmC`**: the paper's admissibility (`formal_run.md` Definition 2.4, (A1)–(A5)), as upstream's
  `FH.Adm` with **the run's own guard oracle `gC`** for (A2) and **the mask oracle `FH.hardRule`** for
  (A3), from the empty register. It implies `I1Geom.Adm` (`adm_of_admC`, through upstream's
  `I1HistAdm.adm_of_FH`), and on every birth of every clock the computed guard (`guard_of_admC`).
  The counterexample of `dt_diag.md` §1 is `I1Geom.Adm` but not
  `AdmC`: there the bond is booked on `{0, 1}` and the declared guard clips to `{0}`, while the computed
  guard contains every booking of an assigned atom (`I1UBirth.asgSites_sub_guard`).
* `SuppC`: the three support clauses of `OpH` (values; T7's `SInv` route, DT's induction). They are
  not this round's; `GFOp.opH_wRunC` takes them as the only hypothesis on values.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.GF

open ImbrieModel PX PX.PW PX.RS PX.FC

variable {L : ℕ}

/-! ## The roster invariant -/

/-- **The roster invariant of a state** (metadata only): for ordinary records the anchor lies in the
booking, the booking is a booking (consecutive nonempty cells), (J3) `|Σ| ≤ s p` and `p ≥ 1`; for
positive atoms the booking is a booking and (J3) `|Σ| ≤ s p`; every pending base is a booking; the
pending records are finitely many per grade. -/
structure RosterSt (P : Params) (X : State L) : Prop where
  ordAnc : ∀ i, (X.ord.entry i).anchor ∈ X.part.phys (X.ord.entry i).book
  ordBk : ∀ i, X.part.IsBooking (X.ord.entry i).book
  ordJ3 : ∀ i, (X.ord.entry i).book.card ≤ P.s * (X.ord.entry i).grade
  ordPos : ∀ i, 1 ≤ (X.ord.entry i).grade
  posBk : ∀ j p x α I0, (X.atom j).kind = .pos p x α I0 → X.part.IsBooking (X.atom j).book
  posJ3 : ∀ j p x α I0, (X.atom j).kind = .pos p x α I0 → (X.atom j).book.card ≤ P.s * p
  pendBk : ∀ q, X.part.IsBooking (X.pend.entry q).base
  pendGF : ∀ p, Set.Finite {q | (X.pend.entry q).grade = p}

/-- **The roster invariant of a state with origins**: `RosterSt`, (P2), (P3). -/
structure Roster (P : Params) (Y : GState L) : Prop where
  st : RosterSt P Y.st
  p2 : P2 Y
  p3 : P3 P Y

/-- **The metadata start** of a completed run: PX clock `1`, empty formal register, the partition
coherent with it (every cell a free singleton), the roster invariant. -/
structure StartM (P : Params) (Y0 : GState L) (F0 : PP.Reg) : Prop where
  k : Y0.st.k = 1
  reg : I1OpStep.cc F0 = I1Geom.reg0
  pcoh : PCoh Y0.st (I1OpStep.cc F0)
  roster : Roster P Y0

/-! ## The run's guard oracle and the paper's admissibility -/

section Adm
variable (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **The guard oracle of the completed run**: G5's guard `S_B` (`RS.guardIv`) of a quantum interval
`B` at rule clock `j`, computed on the state of `wRunC` after the completed pass of clock `j`, with the
cells of the run's formal register. A function of the roster (`guardIv` reads bookings, kinds and
cells only). -/
def gC (j : ℕ) (B : PP.Iv) : PP.Iv :=
  guardIv (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (wRunC par W D ω o Y0 F0 H j).F B

/-- **The paper's admissibility of a history for the completed run** (`formal_run.md` Definition 2.4):
upstream's `FH.Adm` from the empty register with the run's own guard oracle `gC` ((A2): `S = Guard_k(B)`
computed from the roster after the weak pass) and the mask oracle `FH.hardRule` at PX clock `1 + j`
((A3): `Q_B ∩ Λ` contains a site with `|Γ_x| ≥ τ_0`). -/
def AdmC : Prop :=
  PX.FH.Adm (PX.FH.FPar.ofReg W.par) (gC par W D ω o Y0 F0 H) (PX.FH.hardRule W.bp W.P ω o L 1)
    PX.FH.CC.empty H

end Adm

/-- **The support clauses of `OpH`** (values; not this round's). -/
structure SuppC (Z : GState L) (F : PP.Reg) : Prop where
  suppA : ∀ j, ¬ (Z.st.atom j).IsTable →
    MFI.SupportedOn (Z.st.part.phys (Z.st.atom j).book) (Z.st.atom j).op
  suppT : ∀ j K ρ, (Z.st.atom j).kind = .table K ρ → ∀ Pc ∈ F.cores, clip L Pc.iv = K →
    MFI.SupportedOn (clip L Pc.guard) (Z.st.atom j).op
  suppP : ∀ q, MFI.SupportedOn (Z.st.part.phys (Z.st.pend.entry q).base) (Z.st.pend.entry q).op

/-! ## What `AdmC` gives (proved) -/

section AdmFacts
variable {par : I1FRun.Params} {W : I1WRun.WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist}

/-- `AdmC` gives the geometric admissibility of upstream (`I1Geom.Adm`) and the order of the
history. -/
theorem adm_of_admC (h : AdmC par W D ω o Y0 F0 H) : I1Geom.Adm W.par H ∧ I1Hist.Ordered H :=
  I1HistAdm.adm_of_FH h

/-- The record of a birth of clock `j`. -/
theorem rec_of_tix {j : ℕ} (τ : I1OpStep.TIx L (I1OpRun.birthsAt H j)) :
    ∃ β ∈ H, β.k = j ∧ (I1OpRun.birthsAt H j).get τ.1 = (β.C, β.B, β.S) :=
  I1TAdm.mem_birthsAt.mp (List.get_mem _ _)

/-- **(A2) as the computed guard on every birth of clock `j`** (`I1MRun.ClockIn.guard` for `wRunC`). -/
theorem guard_of_admC (h : AdmC par W D ω o Y0 F0 H) (j : ℕ)
    (τ : I1OpStep.TIx L (I1OpRun.birthsAt H j)) :
    I1VCompose.tS τ = guardIv (wPassC par W (wRunC par W D ω o Y0 F0 H j))
      (wRunC par W D ω o Y0 F0 H j).F (I1OpStep.tB τ) := by
  obtain ⟨β, hβ, hk, he⟩ := rec_of_tix τ
  have hg := (h.recs β hβ).guard
  have hS : I1VCompose.tS τ = β.S := by
    show ((I1OpRun.birthsAt H j).get τ.1).2.2 = β.S
    rw [he]
  have hB : I1OpStep.tB τ = β.B := by
    show ((I1OpRun.birthsAt H j).get τ.1).2.1 = β.B
    rw [he]
  rw [hS, hB, hg, hk]
  rfl

/-- **(A0) `C ⊆ B` on every birth of clock `j`.** -/
theorem CB_of_admC (h : AdmC par W D ω o Y0 F0 H) (j : ℕ) :
    ∀ q ∈ I1OpRun.birthsAt H j, q.1.Sub q.2.1 := by
  intro q hq
  obtain ⟨β, hβ, -, rfl⟩ := I1TAdm.mem_birthsAt.mp hq
  exact (h.recs β hβ).CB

/-- **(A2) in RS's form at clock `j`**: the guard of every birth contains the bookings of its
assigned atoms. -/
theorem a2_of_admC (h : AdmC par W D ω o Y0 F0 H) (j : ℕ)
    (τ : I1OpStep.TIx L (I1OpRun.birthsAt H j)) :
    asgSites (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (I1OpStep.tB τ) ⊆
      clip L (I1VCompose.tS τ) := by
  rw [guard_of_admC h j τ]
  exact I1UBirth.asgSites_sub_guard _ _ _

end AdmFacts

end PX.GF
