import imbrie.FCRule
import imbrie.RUDefs

/-!
# QXRadius · the readout radius `R_i` shared by the two halves (QA round, designer DD)

The one radius that both halves of the target are stated for: `AJTarget.DeterministicOn` (files
`QD*`) and `CDTarget.MachineReadout` (files `QP*`) are about the events `{ω | R Θ γ L i ω ≤ m}`
for the **same** `R Θ`. Paper source: `CP2_Register_Readout.md` §1 ("Finite-valued radius
convention"), `CP2_Deterministic.md` §1:

    R_i(ω) = sup_k min(L, r_k(i))   if ω is unit and Conv,
    R_i(ω) = L                       otherwise,

with `r_k(i)` the radius from the physical site `i` of its full integer register cell after clock
`k` (zero if `i` lies in no stored cell, i.e. its cell is a singleton).

Lean objects (decisions of `QD_DD_log.md`, D1–D5):

* `RunPar`: everything the canonical run reads besides the sample, the volume and the origin:
  box parameters `bp`, state parameters `P` (`P.ε`, `P.B` carry the coupling `P.γ = ε^B`),
  register parameters `par`, prefix numbers `n`, and per volume the plus label and the
  diagonalisation rule. A **family** `Θ : ℝ → RunPar` assigns them to the coupling.
* `run θ ω L`: the canonical run of `state_of_proof.md` §8 (decisions 11–14): the rule's run
  from the (ZN) start `startY` at the rule's window and gate, `PX.FC.rXY`, at origin `o = 0`.
* `cellRad Rg x`: the radius from the integer site `x` of the register cell through `x`.
  Register coordinates are volume coordinates (`PX.RS.clip L I` reads `i.val`).
* `Conv θ ω L`: the uniform `Conv` of `rule_spec.md` 3.c.4 for this run, i.e. `RU.GRunW.FloorDiv`
  of the run (`conv_iff_floorDiv`, by `Iff.rfl`): for every `N`, from some step on every live
  origin nonzero at creation has grade `> N`. (`ST.floorDiv_iff_once` shows it is the
  name-free `Once` at `PSJ`.)
* `Sector θ ω L := AJGood.UnitBox ω ∧ Conv θ ω L` ("unit and Conv"). The unit condition is the
  global `AJGood.UnitBox` of the run theorems; it differs from
  `Unit_Λ̂` only on a `law P`-null set, where `R = L` (D3 of the log).
* `capR θ L i ω`: `Nat.find` of the bound `∀ k, min L (cellRad (run θ ω L k).2 i) ≤ m` on the
  sector, `L` off it. `R Θ γ L i ω := capR (Θ γ) L i ω`, in the argument order of
  `CDTarget.twoHalves_of_machine`.

Proved here (no hypothesis): `capR_le_self`, `capR_of_not_sector`, `capR_le_iff`,
`sector_of_capR_lt`, `cellRad_le_of_capR_le`, `le_cellRad`, `conv_iff_floorDiv`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QXRadius

open MBL ImbrieModel PX PX.PW PX.RS PX.RP

/-- **The parameters of the canonical run** besides sample, volume and origin. -/
structure RunPar where
  /-- box parameters of the rule's window and gate (`RT.withRq`, `RP.ruleGate`). -/
  bp : BoxPar
  /-- state parameters; the run's coupling is `P.γ = P.ε ^ P.B`. -/
  P : PX.Params
  /-- register parameters. -/
  par : PP.RegParams
  /-- prefix numbers (`n.ε = P.ε` is a field of `FC.LegalRunHypL`). -/
  n : Birth.Stage.Numerics
  /-- the fixed plus label, per volume. -/
  plus : (L : ℕ) → Config L
  /-- the diagonalisation rule of the strong step, per volume. -/
  D : (L : ℕ) → Diag L

/-- **The canonical run** in volume `L` at origin `0`: `FC.rXY` (the rule's run from `startY`). -/
abbrev run (θ : RunPar) (ω : Disorder) (L : ℕ) : ℕ → GState L × PP.Reg :=
  PX.FC.rXY θ.bp θ.P θ.par θ.n ω 0 (θ.plus L) (θ.D L)

/-- The radius from `x` of one integer interval, `0` if `x ∉ [lo, hi]`. -/
def ivRad (x : ℤ) (d : PP.Iv) : ℕ :=
  if d.lo ≤ x ∧ x ≤ d.hi then max (x - d.lo).toNat (d.hi - x).toNat else 0

/-- **The radius from the integer site `x` of its register cell**: the largest radius from `x`
of a stored cell containing `x`, and `0` if there is none (the cell of `x` is `{x}`). -/
def cellRad (Rg : PP.Reg) (x : ℤ) : ℕ := (Rg.cells.map (ivRad x)).foldr max 0

/-- **`Conv`** for the canonical run: the uniform form (`RU.GRunW.FloorDiv` of the run). -/
def Conv (θ : RunPar) (ω : Disorder) (L : ℕ) : Prop :=
  ∀ N : ℕ, ∃ k0, ∀ k ≥ k0, ∀ o', (run θ ω L k).1.geo.live o' = true →
    ((run θ ω L k).1.geo.origin o').nz = true → N < ((run θ ω L k).1.geo.origin o').n

/-- **The sector** on which the radius is read from the run: unit box and `Conv`. -/
def Sector (θ : RunPar) (ω : Disorder) (L : ℕ) : Prop := AJGood.UnitBox ω ∧ Conv θ ω L

theorem exists_bound (θ : RunPar) (ω : Disorder) (L : ℕ) (i : Fin L) :
    ∃ m : ℕ, ∀ k, min L (cellRad (run θ ω L k).2 (i.val : ℤ)) ≤ m :=
  ⟨L, fun _ => min_le_left _ _⟩

/-- **The capped radius** `sup_k min(L, r_k(i))` on the sector, `L` off it. -/
def capR (θ : RunPar) (L : ℕ) (i : Fin L) (ω : Disorder) : ℕ :=
  if Sector θ ω L then Nat.find (exists_bound θ ω L i) else L

/-- **The shared radius family** (argument order of `CDTarget.twoHalves_of_machine`). -/
def R (Θ : ℝ → RunPar) : ℝ → ∀ L, Fin L → Disorder → ℕ :=
  fun γ L i ω => capR (Θ γ) L i ω

variable {θ : RunPar} {ω : Disorder} {L : ℕ} {i : Fin L}

/-- `Conv` is `RU.GRunW.FloorDiv` of the run (as a `GRunW` over `gpassZ`). -/
theorem conv_iff_floorDiv (hmono : StrictMono (RT.withRq θ.bp θ.P ω 0).a) :
    Conv θ ω L ↔ RU.GRunW.FloorDiv (ruleRunW (RT.withRq θ.bp θ.P ω 0) θ.par (θ.D L)
      (ruleGate θ.bp (RT.withRq θ.bp θ.P ω 0) ω 0)
      (I1YDefs.startY (RT.withRq θ.bp θ.P ω 0) θ.n ω 0 L θ.par (θ.plus L))
      (SB.startReg (RT.withRq θ.bp θ.P ω 0) θ.n ω 0 L θ.par) hmono) :=
  Iff.rfl

theorem capR_le_self : capR θ L i ω ≤ L := by
  unfold capR
  split_ifs with h
  · exact Nat.find_min' _ (fun _ => min_le_left _ _)
  · exact le_rfl

theorem capR_of_not_sector (h : ¬ Sector θ ω L) : capR θ L i ω = L := by
  unfold capR
  simp only [h, ↓reduceIte]

/-- On the sector, `R_i ≤ m` iff `min(L, r_k(i)) ≤ m` at every step. -/
theorem capR_le_iff (hS : Sector θ ω L) (m : ℕ) :
    capR θ L i ω ≤ m ↔ ∀ k, min L (cellRad (run θ ω L k).2 (i.val : ℤ)) ≤ m := by
  unfold capR
  simp only [hS, ↓reduceIte]
  rw [Nat.find_le_iff]
  constructor
  · rintro ⟨m', hm', h⟩ k
    exact (h k).trans hm'
  · intro h
    exact ⟨m, le_rfl, h⟩

/-- A radius below `L` is read on the sector. -/
theorem sector_of_capR_lt (h : capR θ L i ω < L) : Sector θ ω L := by
  by_contra hS
  rw [capR_of_not_sector hS] at h
  exact lt_irrefl _ h

/-- `R_i ≤ m < L` bounds the integer cell radius at every step. -/
theorem cellRad_le_of_capR_le {m : ℕ} (h : capR θ L i ω ≤ m) (hm : m < L) (k : ℕ) :
    cellRad (run θ ω L k).2 (i.val : ℤ) ≤ m := by
  have hS := sector_of_capR_lt (lt_of_le_of_lt h hm)
  have hk := (capR_le_iff hS m).1 h k
  rcases le_total L (cellRad (run θ ω L k).2 (i.val : ℤ)) with hL | hL
  · rw [min_eq_left hL] at hk; omega
  · rwa [min_eq_right hL] at hk

theorem foldr_max_le_iff (l : List ℕ) (m : ℕ) : l.foldr max 0 ≤ m ↔ ∀ a ∈ l, a ≤ m := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- Every stored cell through `x` has radius at most `cellRad`. -/
theorem le_cellRad (Rg : PP.Reg) {d : PP.Iv} (hd : d ∈ Rg.cells) {x : ℤ}
    (hx : d.lo ≤ x ∧ x ≤ d.hi) : max (x - d.lo).toNat (d.hi - x).toNat ≤ cellRad Rg x := by
  have h := (foldr_max_le_iff (Rg.cells.map (ivRad x)) (cellRad Rg x)).1 le_rfl (ivRad x d)
    (List.mem_map.2 ⟨d, hd, rfl⟩)
  unfold ivRad at h
  simpa only [hx, and_self, ↓reduceIte] using h

end QXRadius
