import imbrie.PWStep
import imbrie.PPDefs
import imbrie.BHFibers

/-! # RS · the rule's strong step on a state with its register: definitions

`rule_spec.md` 1.5 (G1–G7), 1.6; `RS_workorder.md`, `RS_log.md`. No `sorry` in this file.

The **register** is the `PP.Reg` of `PPDefs` (intervals of `ℤ`), carried beside the `PW.GState`
(volume `Fin L`). The connection:

* `clip L I`: the sites of `Λ = Fin L` in an integer interval; `ivOf S`: the integer interval of a
  nonempty site interval of `Λ`.
* `Sched P par`: `P.s = 3` and **`P.a k = par.a k`** (so the `a_pre = par.a 0` of the register is
  the `a_0` of `PX.Params`; `RS_log.md` §3.1). `cfg par k`: the integer configuration of the step at
  PX clock `k` (`a = par.a k`, `b = par.a (k+1)`); `cfg par (k+1) = par.cfg k` by `rfl`.
* `partOf L cells`: the partition of `Fin L` whose cells are the clips of the stored cells and the
  free sites; `flagOf`: `part` iff the cell meets a stored cell.
* the oracles of one clock, read from the state: `seedList` (one seed per selected record of the
  weak pass, interval `snap (I(B_g))`, `nz = (R_g ≠ 0)`), `guardIv` (G5: the cells meeting `B` or
  the booking of an assigned bare or positive atom), and a `GateRule` (any Boolean function of the
  state, the register, `C`, `B`; `gapGate` is the rule's gate with the threshold and the mask
  clause as parameters).
* `birthOp`: the birth matrix `K_B` (assigned atoms and assigned pending records, G5); `rot`: the
  rotation `T_B`, the controlled unitary of `BHFibers` on `B ∩ Λ` whose blocks are given by a
  diagonalisation rule `Diag` applied to the slices of `K_B`.
* `ruleStrong`, `ruleData`: the step as `StrongData` / `GData` of `gpass P Y`.
* `geoView`: the `PW.Geo` of a register (waiting objects and cores clipped; the requirement field
  holds the mass in `ℤ`, `RS_log.md` §3.4).
* `RInv`: the register invariant inside the state: `RegInv` (`WFReg` of `PP`), `PCoh` (cells),
  `TCoh` (tables and cores: a table is supported on the clip of its frozen guard, (X2)),
  `OCoh` (origins), `WΛ` (every waiting interval meets `Λ`). -/

noncomputable section
open scoped Classical
open Finset

namespace PX.RS

open MBL Matrix ImbrieModel PX.PW

/-! ## Intervals of `ℤ` and sites of `Fin L` -/

/-- The sites of `Λ = Fin L` in an integer interval. -/
def clip (L : ℕ) (I : PP.Iv) : Finset (Fin L) :=
  univ.filter fun i : Fin L => I.lo ≤ (i.val : ℤ) ∧ (i.val : ℤ) ≤ I.hi

theorem mem_clip {L : ℕ} {I : PP.Iv} {i : Fin L} :
    i ∈ clip L I ↔ I.lo ≤ (i.val : ℤ) ∧ (i.val : ℤ) ≤ I.hi := by
  simp [clip]

theorem clip_mono {L : ℕ} {I J : PP.Iv} (h : I.Sub J) : clip L I ⊆ clip L J := by
  intro i hi
  rw [mem_clip] at hi ⊢
  obtain ⟨h1, h2⟩ := h
  omega

/-- The integer interval spanned by a set of sites (`[0, 0]` for the empty set). -/
def ivOf {L : ℕ} (S : Finset (Fin L)) : PP.Iv :=
  if h : S.Nonempty then
    ⟨((S.min' h).val : ℤ), ((S.max' h).val : ℤ), by
      have := Fin.le_def.1 (S.min'_le _ (S.max'_mem h))
      exact_mod_cast this⟩
  else ⟨0, 0, le_rfl⟩

/-- The hull of an integer interval and a set of sites. -/
def hullS {L : ℕ} (I : PP.Iv) (S : Finset (Fin L)) : PP.Iv :=
  if S.Nonempty then I.hull (ivOf S) else I

/-! ## Parameters -/

/-- **The schedule link** between the parameters of the state and of the register:
`s = 3` and `P.a k = par.a k`. PX clock `0` plays the stage below the first regular stage of the
register (`a_pre = par.a 0 = P.a 0`); PX clock `k + 1` is the register's `Strong_k`. -/
structure Sched (P : Params) (par : PP.RegParams) : Prop where
  s : P.s = PP.sCells
  a : ∀ k, P.a k = par.a k

/-- The integer configuration of the step at PX clock `k`: `a = par.a k`, `b = par.a (k+1)`. -/
def cfg (par : PP.RegParams) (k : ℕ) : PP.StepCfg where
  a := par.a k
  b := par.a (k + 1)
  sep := fun t => ⌊par.A * (t : ℝ) ^ par.p⌋₊
  collar := ⌈par.K0 * (par.a k : ℝ)⌉₊
  span := ⌊par.D0 * (par.a k : ℝ)⌋₊

/-- PX clock `k + 1` is `Strong_k` of `PPDefs`. -/
theorem cfg_succ (par : PP.RegParams) (k : ℕ) : cfg par (k + 1) = par.cfg k := rfl

/-- The register before PX clock `0`. -/
def emptyReg : PP.Reg := ⟨[], [], [], []⟩

/-- The invariant of the register before the step of PX clock `k`: empty at clock `0`, `WFReg par k`
of `PPDefs` before clock `k + 1`. -/
def RegInv (par : PP.RegParams) : ℕ → PP.Reg → Prop
  | 0, R => R = emptyReg
  | k + 1, R => PP.WFReg par k R

/-! ## The partition of `Fin L` given by the stored cells -/

/-- The cut points: `0`, `L`, and every `i` such that the sites `i - 1`, `i` do not lie in one
stored cell. -/
def cutSet (L : ℕ) (cells : List PP.Iv) : Finset ℕ :=
  (range (L + 1)).filter fun i =>
    i = 0 ∨ i = L ∨ ¬ ∃ d ∈ cells, d.lo < (i : ℤ) ∧ (i : ℤ) ≤ d.hi

theorem zero_mem_cutSet (L : ℕ) (cells : List PP.Iv) : 0 ∈ cutSet L cells := by
  simp [cutSet]

theorem last_mem_cutSet (L : ℕ) (cells : List PP.Iv) : L ∈ cutSet L cells := by
  simp [cutSet]

theorem le_of_mem_cutSet {L : ℕ} {cells : List PP.Iv} {i : ℕ} (h : i ∈ cutSet L cells) : i ≤ L := by
  have := (Finset.mem_filter.1 h).1
  simp only [Finset.mem_range] at this
  omega

theorem cutSet_card (L : ℕ) (cells : List PP.Iv) :
    (cutSet L cells).card = (cutSet L cells).card - 1 + 1 := by
  have : 0 < (cutSet L cells).card := Finset.card_pos.2 ⟨0, zero_mem_cutSet L cells⟩
  omega

/-- **The partition of `Fin L` of a register**: cells are the clips of the stored cells and the
sites in no stored cell. -/
def partOf (L : ℕ) (cells : List PP.Iv) : Partition L where
  n := (cutSet L cells).card - 1
  cut := fun j => (cutSet L cells).orderEmbOfFin (cutSet_card L cells) j
  mono := ((cutSet L cells).orderEmbOfFin (cutSet_card L cells)).strictMono
  zero := by
    have h := Finset.orderEmbOfFin_zero (cutSet_card L cells) (Nat.succ_pos _)
    show (cutSet L cells).orderEmbOfFin (cutSet_card L cells) 0 = 0
    rw [show (0 : Fin ((cutSet L cells).card - 1 + 1)) = ⟨0, Nat.succ_pos _⟩ from rfl, h]
    exact le_antisymm (Finset.min'_le _ _ (zero_mem_cutSet L cells)) (Nat.zero_le _)
  last := by
    have h := Finset.orderEmbOfFin_last (cutSet_card L cells) (Nat.succ_pos _)
    show (cutSet L cells).orderEmbOfFin (cutSet_card L cells) (Fin.last _) = L
    rw [show (Fin.last ((cutSet L cells).card - 1)) =
      ⟨(cutSet L cells).card - 1 + 1 - 1, Nat.sub_lt (Nat.succ_pos _) Nat.one_pos⟩ from rfl, h]
    exact le_antisymm (Finset.max'_le _ _ _ fun i hi => le_of_mem_cutSet hi)
      (Finset.le_max' _ _ (last_mem_cutSet L cells))

/-- The flag `part` of a cell: it meets a stored cell. -/
def flagOf (L : ℕ) (cells : List PP.Iv) (Q : Partition L) (c : Fin Q.n) : Bool :=
  decide (∃ d ∈ cells, (Q.cell c ∩ clip L d).Nonempty)

/-! ## The diagonalisation rule and the gate -/

/-- **A diagonalisation rule**: for every finite set of sites `Q` and every matrix on the labels of
`Q`, a unitary that diagonalises it when it is Hermitian. The rule's choice (ordered spectrum,
the `j`-th eigenvector to the `j`-th configuration, Borel phases; G6, (X6)) is one such rule;
`Diag.spectral` is another. Nothing in the gated interface depends on which is taken. -/
structure Diag (L : ℕ) where
  U : ∀ Q : Finset (Fin L), BHFibers.Block Q → unitaryGroup (BHFibers.Inside Q) ℂ
  spec : ∀ (Q : Finset (Fin L)) (A : BHFibers.Block Q), A.IsHermitian →
    ((U Q A).val * A * star (U Q A).val).IsDiag

/-- The rule of `BHFibers` (spectral theorem after centring). -/
def Diag.spectral (L : ℕ) : Diag L where
  U := fun _ A => BHFibers.basis (BHFibers.center A)
  spec := fun _ A h => BHFibers.diagonalize A h

/-- A gate: a Boolean function of the intermediate state, the register, the waiting interval `C`
and the candidate `B`. -/
abbrev GateRule (L : ℕ) := GState L → PP.Reg → PP.Iv → PP.Iv → Bool

/-! ## Assignment, the birth matrix, the guard (G5) -/

section Asg
variable {L : ℕ} (P : Params) (Z : GState L)

/-- **G5, atoms**: a bare or positive atom is assigned to `B` iff its booking contains a cell that
meets `B`; a table iff its quantum interval meets `B` (for a candidate this is `S_τ ∩ B ≠ ∅`, by
A2b and (K4): `RS_log.md` §4). -/
def AsgAtom (B : PP.Iv) (j : Z.st.aIdx) : Prop :=
  match (Z.st.atom j).kind with
  | .table K _ => (K ∩ clip L B).Nonempty
  | _ => ∃ c ∈ (Z.st.atom j).book, (Z.st.part.cell c ∩ clip L B).Nonempty

/-- **G5, pending records**: grade `< b`, live origin, `I_o ⊆ C`. Zero or not. -/
def AsgPend (C : PP.Iv) (q : Z.st.pend.idx) : Prop :=
  (Z.st.pend.entry q).grade < P.b Z.st.k ∧ Z.geo.live (Z.orig q) = true ∧ (Z.ori q).I ⊆ clip L C

/-- **The birth matrix** `K_B` of the candidate `B` of the waiting interval `C`, as an operator on
the volume: the sum of the assigned items. -/
def birthOp (C B : PP.Iv) : Op L :=
  (∑ j ∈ univ.filter (fun j => AsgAtom Z B j), (Z.st.atom j).op) +
    ∑' q, if AsgPend P Z C q then (Z.st.pend.entry q).op else 0

/-- The sites of the bookings of the assigned bare and positive atoms. -/
def asgSites (B : PP.Iv) : Finset (Fin L) :=
  (univ.filter fun j => AsgAtom Z B j ∧ ¬ (Z.st.atom j).IsTable).biUnion
    fun j => Z.st.part.phys (Z.st.atom j).book

/-- **G5, the guard** `S_B`: the union of the cells (of `ℤ`) meeting `B` or the booking of an
assigned atom. Defined for every `B`. -/
def guardIv (R : PP.Reg) (B : PP.Iv) : PP.Iv :=
  PP.snap R.cells (hullS (PP.snap R.cells B) (asgSites Z B))

/-- **The rule's gate** (G5, D7.6) with the threshold and the mask clause as parameters: passes
iff `hard B` and every slice of the birth matrix on `B ∩ Λ` is Hermitian with all gaps of its
spectrum `≥ thr B`. The rule has `thr B = r_{Q_B} ε^{κ_B a}` and `hard B` = "`Q_B ∩ Λ` contains a
hard site" (boxes and the mask are not in Lean). -/
def gapGate (thr : PP.Iv → ℝ) (hard : PP.Iv → Bool) : GateRule L := fun Z _ C B =>
  hard B && decide (∀ e : BHFibers.Outside (clip L B),
    ∃ h : (BHFibers.slice (clip L B) (birthOp P Z C B) e).IsHermitian,
      ∀ x y, x ≠ y → thr B ≤ |h.eigenvalues x - h.eigenvalues y|)

end Asg

/-! ## The oracles of one clock -/

section Step
variable {L : ℕ} (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L)
  (Y : GState L) (R : PP.Reg)

/-- The seed of a selected record: interval `snap (I(B_g))`, grade, `R_g ≠ 0`. -/
def seedOf (i : Y.st.ord.idx) : PP.Seed :=
  ⟨PP.snap R.cells (ivOf (Y.st.part.phys (Weak.base Y.st i))), (Y.st.ord.entry i).grade,
    decide (Weak.R P Y.st i ≠ 0)⟩

/-- The seeds of the clock (G1): one per selected record of the weak pass. -/
def seedList : List PP.Seed := (Weak.sel P Y.st).toList.map (seedOf P Y R)

/-- **The oracles of the clock, read from the state.** -/
def oracle : PP.Oracle where
  seeds := seedList P Y R
  guard := guardIv (gpass P Y) R
  gate := gate (gpass P Y) R

/-- The register step of the clock: the register after it and its log. -/
def regLog : PP.Reg × List PP.Event :=
  PP.strongRegLog (cfg par Y.st.k) (oracle P gate Y R) R

/-- The register after the step. -/
def reg' : PP.Reg := (regLog P par gate Y R).1

/-- The births `(C, B, S)` of a log. -/
def births (log : List PP.Event) : List (PP.Iv × PP.Iv × PP.Iv) :=
  log.filterMap fun e => match e with
    | .birth C B S => some (C, B, S)
    | _ => none

/-- The births of the step. -/
def bs : List (PP.Iv × PP.Iv × PP.Iv) := births (regLog P par gate Y R).2

/-- The new tables: the births whose quantum interval meets `Λ`. -/
abbrev TIdx := {τ : Fin (bs P par gate Y R).length //
  (clip L ((bs P par gate Y R).get τ).2.1).Nonempty}

variable {P par gate Y R}

/-- `C_τ`, `B_τ`, `S_τ`. -/
def bC (τ : TIdx P par gate Y R) : PP.Iv := ((bs P par gate Y R).get τ.1).1
def bB (τ : TIdx P par gate Y R) : PP.Iv := ((bs P par gate Y R).get τ.1).2.1
def bS (τ : TIdx P par gate Y R) : PP.Iv := ((bs P par gate Y R).get τ.1).2.2

variable (P par gate Y R)

/-- The partition after the step. -/
def part' : Partition L := partOf L (reg' P par gate Y R).cells

/-- The cell of a new table: the cell of the leftmost site of `B ∩ Λ`. -/
def tCell (τ : TIdx P par gate Y R) : Fin (part' P par gate Y R).n :=
  (part' P par gate Y R).cellOf ((clip L (bB τ)).min' τ.2)

/-- **The rotation `T_B`** (G6): controlled on the labels off `B ∩ Λ`, each block the rule `D`
applied to the slice of the birth matrix. -/
def rot (C B : PP.Iv) : unitaryGroup (Config L) ℂ :=
  BHFibers.controlled (clip L B) fun e =>
    D.U (clip L B) (BHFibers.slice (clip L B) (birthOp P (gpass P Y) C B) e)

/-- **The operator side of the rule's strong step** as `StrongData` of the intermediate state. -/
def ruleStrong : StrongData (gpass P Y).inter where
  part := part' P par gate Y R
  isPart := flagOf L (reg' P par gate Y R).cells (part' P par gate Y R)
  T := fun c' =>
    if h : ∃ τ : TIdx P par gate Y R, tCell P par gate Y R τ = c' then
      rot P D Y (bC (Classical.choose h)) (bB (Classical.choose h))
    else 1
  plus := (gpass P Y).st.plus
  tIdx := TIdx P par gate Y R
  tFin := inferInstance
  tCell := tCell P par gate Y R
  tCore := fun τ => clip L (bB τ)
  asgA := fun j =>
    if h : ∃ τ : TIdx P par gate Y R, AsgAtom (gpass P Y) (bB τ) j then some (Classical.choose h)
    else none
  asgQ := fun q =>
    if h : ∃ τ : TIdx P par gate Y R, AsgPend P (gpass P Y) (bC τ) q then some (Classical.choose h)
    else none

/-- **Retirement** (G6): a live origin with `I_o ⊆ C` for a committed `C`. -/
def ret (o : (gpass P Y).geo.oIdx) : Bool :=
  decide ((gpass P Y).geo.live o = true ∧
    ∃ τ : TIdx P par gate Y R, ((gpass P Y).geo.origin o).I ⊆ clip L (bC τ))

end Step

/-- **The `PW.Geo` of a register**: origins and their names from the state (with the retired ones
no longer live), waiting objects and cores of the register clipped to `Λ`. The requirement field
holds the register's mass `max(|C|, ν)` with `|C|` counted in `ℤ` (`RS_log.md` §3.4), so that
`Geo.mass` is the mass of the rule (1.5: lengths of the register are taken in `ℤ`). -/
def geoView {L : ℕ} (G : Geo L) (ret : G.oIdx → Bool) (R' : PP.Reg) : Geo L where
  oIdx := G.oIdx
  origin := G.origin
  live := fun o => G.live o && !ret o
  wIdx := Fin R'.waiting.length
  wInt := fun w => clip L (R'.waiting.get w).iv
  wReq := fun w => (R'.waiting.get w).mass
  cIdx := Fin R'.cores.length
  core := fun c => clip L (R'.cores.get c).iv
  tag := fun c => (R'.cores.get c).tag
  guard := fun c => clip L (R'.cores.get c).guard

/-- **The rule's strong step** (`rule_spec.md` 1.5, G1–G7) on the intermediate state of the pass
on `Y`, with register `R`: the gated datum. Assigned: `AsgPend` (grade `< b`, origin in a
committed `C`); released: grade `≥ b` and origin retired. -/
def ruleData {L : ℕ} (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L)
    (Y : GState L) (R : PP.Reg) : GData (gpass P Y) :=
  { ruleStrong P par D gate Y R with
    rel := fun q => decide (P.b (gpass P Y).st.k ≤ ((gpass P Y).st.pend.entry q).grade) &&
      ret P par gate Y R ((gpass P Y).orig q)
    ret := ret P par gate Y R
    geo' := geoView (gpass P Y).geo (ret P par gate Y R) (reg' P par gate Y R)
    omap := id }

/-! ## The register invariant inside the state -/

section Inv
variable {L : ℕ}

/-- **Cells**: a cell flagged `part` is the clip of a stored cell; a singleton is a site in no
stored cell. -/
structure PCoh (X : State L) (R : PP.Reg) : Prop where
  stored : ∀ c, X.isPart c = true → ∃ d ∈ R.cells, X.part.cell c = clip L d
  free : ∀ c, X.isPart c = false → ∃ i, X.part.cell c = {i} ∧ ∀ d ∈ R.cells, i ∉ clip L d

/-- **Tables and cores** ((X2) of `rule_spec.md` 1.2): the quantum interval of a table is the clip
of a current core, it meets `Λ`, and the table is supported on the clip of the frozen guard. -/
def TCoh (X : State L) (R : PP.Reg) : Prop :=
  ∀ j K ρ, (X.atom j).kind = .table K ρ → ∃ Pc ∈ R.cores, K = clip L Pc.iv ∧ K.Nonempty ∧
    MFI.SupportedOn (clip L Pc.guard) (X.atom j).op

/-- **Origins**: every live origin of the state that was nonzero at creation has a nonempty
interval and is, with its interval, a live nonzero origin of the register. (Nonemptiness is used
for "not retired ⇒ in no committed `C`": an origin with empty interval would lie in every `C`.) -/
def OCoh (G : Geo L) (R : PP.Reg) : Prop :=
  ∀ o, G.live o = true → (G.origin o).nz = true → (G.origin o).I.Nonempty ∧
    ∃ e ∈ R.origins, e.live = true ∧ e.nz = true ∧ (G.origin o).I = clip L e.iv

/-- Every waiting interval meets `Λ`. -/
def WΛ (L : ℕ) (R : PP.Reg) : Prop := ∀ w ∈ R.waiting, (clip L w.iv).Nonempty

/-- **The register invariant inside the state**, between steps. -/
structure RInv (par : PP.RegParams) (Y : GState L) (R : PP.Reg) : Prop where
  reg : RegInv par Y.st.k R
  part : PCoh Y.st R
  table : TCoh Y.st R
  orig : OCoh Y.geo R
  wait : WΛ L R

end Inv

end PX.RS
