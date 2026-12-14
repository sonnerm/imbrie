import imbrie.QUSvZone
import imbrie.QUExtSupp
import imbrie.QULkBox
import imbrie.QUGCeZone
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.I1RLDefs

/-! # QUSvRun · the zone invariant along a completed run, and the overhang budget at the box families

Round of 2026-12-07 21:00 (UPDATE 22:25), worker `QUSv`. Log: `imbrie/QU_SV_log.md`.

The zone of the local run shrinks twice per clock:
* at the PASS, by the nominal supports of the atoms that leave the zone (`zonePass Z Y`): the completed
  pass builds every new item from items booked with it, EXCEPT the commutators with the diagonal energy
  `D = Σ_j d_j` of all atoms, through which an atom acting off its booking (inside the old overhang) can
  feed its own nominal support into a record it overlaps only outside the zone. This is the named
  hypothesis `ZPassC` (paper argument in the log, §3);
* at the STEP, by the guards that leave the value box (`QUSvZone.zoneStep`), and by nothing else
  (`QUSvZone.zinv_step_box`, proved).

Budget at the box families (`QULk.KT`, `KgT`, `KmT`): the pass shrinkage is one atom diameter (`617 a_{k+1}`
at `F3`, `QULp.allDiam_complL`), inside QULk's reach margin `Km k → Kg k` (`c_p a_{k+1}`, `c_p ≥ 617`):
`box_sub_zonePass`; the step shrinkage is one guard (`≤ g k`), inside QULk's guard margin `2 g k` between
`Km k` and `K (k+1)`: `guard_off_of_margin`, `box_sub_zoneStep`. So the existing families carry the
overhang with no change (`zinv_run_box`).

Contents: `zonePass`, `zonePass_sub`, `box_sub_zonePass`, `guard_off_of_margin`, `box_sub_zoneStep`;
`ZPassC`; **`zinv_run`** (the zone invariant at every clock of ANY completed run from the start, the pass
hypothesis, the booking clauses `GuardSepZ` and the new cells being the guards), **`zinv_run_box`** (the
same with the zones `K k` of a family with reach margin and guard margin), `zinv_run_QULk` (at QULk's
families). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUSv

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1OpRun I1WRun I1RLDefs

variable {L : ℕ}

/-! ## 1. The zones and the budget -/

/-- **The zone after the pass**: the sites of `Z` lying in the nominal support of no atom that leaves
`Z`. -/
def zonePass (Z : Finset (Fin L)) (Y : GState L) : Finset (Fin L) :=
  Z.filter fun y => ∀ j, y ∈ aSupp Y j → aSupp Y j ⊆ Z

theorem zonePass_sub (Z : Finset (Fin L)) (Y : GState L) : zonePass Z Y ⊆ Z :=
  fun _ hy => (Finset.mem_filter.1 hy).1

/-- **A box with a reach margin of one atom diameter inside the zone lies in the zone after the pass**
(QULk's `reachMargin` with QULp's diameter bound `AllDiam`). -/
theorem box_sub_zonePass {Km Kg Z : Finset (Fin L)} {Y : GState L} {D : ℕ} (hd : QLPass.AllDiam D Y)
    (hreach : ∀ x ∈ Km, ∀ y : Fin L, y.val ≤ x.val + D → x.val ≤ y.val + D → y ∈ Kg)
    (hKg : Kg ⊆ Z) : Km ⊆ zonePass Z Y := by
  intro x hx
  refine Finset.mem_filter.2 ⟨hKg (hreach x hx x (Nat.le_add_right _ _) (Nat.le_add_right _ _)),
    fun j hj y hy => hKg (hreach x hx y (hd j x hj y hy) (hd j y hy x hj))⟩

/-- **A guard of at most `g` sites that leaves `Kv` misses every box with a margin `2 g` in `Kv`**
(`QUGSep.Margin`). -/
theorem guard_off_of_margin {K Kv : Finset (Fin L)} {g : ℕ} (hm : QUGSep.Margin K Kv g) {S : PP.Iv}
    (hS : S.len ≤ g) (hout : ¬ clip L S ⊆ Kv) : Disjoint (clip L S) K := by
  rw [Finset.disjoint_left]
  intro y hy hyK
  apply hout
  intro z hz
  obtain ⟨h1a, h1b⟩ := mem_clip.1 hy
  obtain ⟨h2a, h2b⟩ := mem_clip.1 hz
  have hl := QUGSep.len_le hS
  exact hm y hyK z (by omega) (by omega)

/-- **The next box lies in the zone after the step** (guards of the clock of at most `g` sites, a
margin `2 g` of the next box `K` in the value box `Kv`). -/
theorem box_sub_zoneStep {K Kv : Finset (Fin L)} {g : ℕ} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    (hK : K ⊆ Kv) (hm : QUGSep.Margin K Kv g) (hlen : ∀ τ : TIx L bs, (I1VCompose.tS τ).len ≤ g) :
    K ⊆ zoneStep Kv bs := by
  intro y hy
  refine mem_zoneStep.2 ⟨hK hy, fun τ hyτ => ?_⟩
  by_contra hout
  exact Finset.disjoint_left.1 (guard_off_of_margin hm (hlen τ) hout) hyτ hy

/-- **No guard straddles the box ⟹ the step costs nothing**: if every guard of the clock lies in `V` or
misses `V`, the zone after the step is `V` itself. -/
theorem zoneStep_eq_of_uniform {V : Finset (Fin L)} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    (h : ∀ τ : TIx L bs, clip L (I1VCompose.tS τ) ⊆ V ∨ Disjoint (clip L (I1VCompose.tS τ)) V) :
    zoneStep V bs = V := by
  apply Finset.Subset.antisymm (zoneStep_sub V bs)
  intro y hy
  refine mem_zoneStep.2 ⟨hy, fun τ hyτ => ?_⟩
  rcases h τ with h1 | h1
  · exact h1
  · exact absurd hy (Finset.disjoint_left.1 h1 hyτ)

/-- **QUGCe's zone boxes never cut a guard**: a set inside one cell of the final partition lies in a box
`QUGCeZone.boxZ` or misses it (membership is decided by the cell). With `QUGCeGuard.guard_in_cell` and
`zoneStep_eq_of_uniform`, the step overhang allowance of `QUGCeLeak` is `ov = 0`. -/
theorem uniform_boxZ {PF : Partition L} {RC : Finset (Fin PF.n)} {ρ : ℕ} {S : Finset (Fin L)}
    (hS : ∃ f, S ⊆ PF.cell f) : S ⊆ QUGCeZone.boxZ PF RC ρ ∨ Disjoint S (QUGCeZone.boxZ PF RC ρ) := by
  obtain ⟨f, hf⟩ := hS
  by_cases hc : ∀ c ∈ RC, ρ < Nat.dist (f : ℕ) (c : ℕ)
  · left
    intro y hy
    rw [QUGCeZone.mem_boxZ, PF.cellOf_eq (hf hy)]
    exact hc
  · right
    rw [Finset.disjoint_left]
    intro y hy hyB
    rw [QUGCeZone.mem_boxZ, PF.cellOf_eq (hf hy)] at hyB
    exact hc hyB

/-! ## 2. Along a completed run -/

/-- **The completed pass in zone form** (the named hypothesis of the route at one state): the pass maps
the zone invariant at `Z` to the zone invariant at `zonePass Z` (the zone minus the nominal supports of
the atoms leaving it). -/
def ZPassC (par : I1FRun.Params) (W : WPar) (x : WSt L) (Z : Finset (Fin L)) : Prop :=
  ZInv Z x.Y.st → ZInv (zonePass Z x.Y) (FC.wPassC par W x).st

section Run
variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist}

/-- **The exact start** (`GF.StartS` of the start: T7's `SInv`, no table), the input `h0s`, `h0t` of
`zinv_run_box`; for the local start at every mask it is `QUSup.startS_fstartY_any`. -/
theorem exact_start (h0 : GF.StartS Y0) :
    I1MPass.SInv (FC.wRunC par W D ω o Y0 F0 H 0).Y.st ∧
      QUDRSupp.TabSupp (FC.wRunC par W D ω o Y0 F0 H 0).Y.st :=
  ⟨h0.s, fun j hj => absurd hj (h0.notab j)⟩

/-- **The zone invariant at every clock of a completed run** (zones `K k` before the pass, `Km k` after
it), from the start, the pass in the form "`ZInv (K k)` before ⟹ `ZInv (Km k)` after", the booking clauses
`GuardSepZ` at the value box `Km k` of the state after the pass, the new cell of every birth being the clip
of its guard, and the next zone inside the zone after the step. No `opIn`, no (BL), no `AdmC`. -/
theorem zinv_run (K Km : ℕ → Finset (Fin L)) (N : ℕ)
    (h0 : ZInv (K 0) (FC.wRunC par W D ω o Y0 F0 H 0).Y.st)
    (hpass : ∀ k < N, ZInv (K k) (FC.wRunC par W D ω o Y0 F0 H k).Y.st →
      ZInv (Km k) (FC.wPassC par W (FC.wRunC par W D ω o Y0 F0 H k)).st)
    (hgs : ∀ k < N, GuardSepZ W.P (FC.wPassC par W (FC.wRunC par W D ω o Y0 F0 H k)) (birthsAt H k)
      (Km k))
    (hcell : ∀ k < N, ∀ τ : TIx L (birthsAt H k),
      (sPart L (QUExt.regC par W D ω o Y0 F0 H k)).cell
        (sCell (QUExt.regC par W D ω o Y0 F0 H k) (birthsAt H k) τ) = clip L (I1VCompose.tS τ))
    (hnext : ∀ k < N, K (k + 1) ⊆ zoneStep (Km k) (birthsAt H k)) :
    ∀ k ≤ N, ZInv (K k) (FC.wRunC par W D ω o Y0 F0 H k).Y.st := by
  intro k
  induction k with
  | zero => intro _; exact h0
  | succ k ih =>
    intro hk
    have hZ := hpass k (by omega) (ih (by omega))
    have hs := zinv_step_box W.P D (FC.wPassC par W (FC.wRunC par W D ω o Y0 F0 H k))
      (QUExt.regC par W D ω o Y0 F0 H k) (birthsAt H k) hZ subset_rfl (hgs k (by omega))
      (hcell k (by omega))
    exact hs.anti (hnext k (by omega))

/-- **The pass hypothesis in the box form** from `ZPassC` at the zone `K k`, an atom-diameter bound `Dk`
of the state before the pass and a reach margin `Dk` of `Km k` in `Kg k ⊆ K k`. -/
theorem pass_box {x : WSt L} {Km Kg K : Finset (Fin L)} {Dk : ℕ} (hp : ZPassC par W x K)
    (hd : QLPass.AllDiam Dk x.Y)
    (hreach : ∀ y ∈ Km, ∀ z : Fin L, z.val ≤ y.val + Dk → y.val ≤ z.val + Dk → z ∈ Kg)
    (hgK : Kg ⊆ K) (h : ZInv K x.Y.st) : ZInv Km (FC.wPassC par W x).st :=
  (hp h).anti (box_sub_zonePass hd hreach hgK)

/-- **The zone invariant along a completed run at a box family** (`K`, `Kg`, `Km`): `ZInv (K k)` at every
clock and `ZInv (Km k)` after every pass, from the exact start (`GF.StartS`-type supports: `SInv`,
`TabSupp`), `ZPassC` at the zones `K k`, the atom diameters `Dk k` before each pass, the reach margin `Dk k`
of `Km k` in `Kg k ⊆ K k`, the nesting `K (k+1) ⊆ Km k` with the guard margin `2 g k`, guards of clock `k`
of at most `g k` sites, the booking clauses `GuardSepZ` at `Km k` and the new cells being the guards. -/
theorem zinv_run_box (K Kg Km : ℕ → Finset (Fin L)) (Dk g : ℕ → ℕ) (N : ℕ)
    (h0s : I1MPass.SInv (FC.wRunC par W D ω o Y0 F0 H 0).Y.st)
    (h0t : QUDRSupp.TabSupp (FC.wRunC par W D ω o Y0 F0 H 0).Y.st)
    (hp : ∀ k < N, ZPassC par W (FC.wRunC par W D ω o Y0 F0 H k) (K k))
    (hd : ∀ k < N, QLPass.AllDiam (Dk k) (FC.wRunC par W D ω o Y0 F0 H k).Y)
    (hreach : ∀ k, ∀ y ∈ Km k, ∀ z : Fin L, z.val ≤ y.val + Dk k → y.val ≤ z.val + Dk k → z ∈ Kg k)
    (hgK : ∀ k, Kg k ⊆ K k) (hKm1 : ∀ k, K (k + 1) ⊆ Km k)
    (hm : ∀ k, QUGSep.Margin (K (k + 1)) (Km k) (g k))
    (hlen : ∀ k < N, ∀ τ : TIx L (birthsAt H k), (I1VCompose.tS τ).len ≤ g k)
    (hgs : ∀ k < N, GuardSepZ W.P (FC.wPassC par W (FC.wRunC par W D ω o Y0 F0 H k)) (birthsAt H k)
      (Km k))
    (hcell : ∀ k < N, ∀ τ : TIx L (birthsAt H k),
      (sPart L (QUExt.regC par W D ω o Y0 F0 H k)).cell
        (sCell (QUExt.regC par W D ω o Y0 F0 H k) (birthsAt H k) τ) = clip L (I1VCompose.tS τ)) :
    (∀ k ≤ N, ZInv (K k) (FC.wRunC par W D ω o Y0 F0 H k).Y.st) ∧
      (∀ k < N, ZInv (Km k) (FC.wPassC par W (FC.wRunC par W D ω o Y0 F0 H k)).st) := by
  have hpass : ∀ k < N, ZInv (K k) (FC.wRunC par W D ω o Y0 F0 H k).Y.st →
      ZInv (Km k) (FC.wPassC par W (FC.wRunC par W D ω o Y0 F0 H k)).st :=
    fun k hk => pass_box (hp k hk) (hd k hk) (hreach k) (hgK k)
  have hrun := zinv_run K Km N (ZInv.of_exact h0s h0t (K 0)) hpass hgs hcell
    (fun k hk => box_sub_zoneStep (hKm1 k) (hm k) (hlen k hk))
  exact ⟨hrun, fun k hk => hpass k hk (hrun k hk.le)⟩

end Run

/-! ## 3. At QULk's families -/

/-- **The overhang budget at QULk's families holds with no change of the families**: the reach margin of
`KmT k` in `KgT k` is `p k` (`QULk.reachMargin`), the guard margin of `KT (k+1)` in `KmT k` is `2 g k`
(`QULk.margin`); so the zone invariant runs along a completed run at the zones `KT k` (before the pass) and
`KmT k` (after the pass), given an atom diameter `≤ p k` before each pass (at `F3`: `617 a_{k+1} ≤ c_p
a_{k+1}`, `QULp.allDiam_complL`), guards of clock `k` of at most `g k` sites, and the hypotheses of
`zinv_run_box`. -/
theorem zinv_run_QULk {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ}
    {Y0 : GState L} {F0 : PP.Reg} {H : I1Hist.Hist} (r0 : ℕ) (p g gd : ℕ → ℕ) (e : CD.Key) (j N : ℕ)
    (h0s : I1MPass.SInv (FC.wRunC par W D ω o Y0 F0 H 0).Y.st)
    (h0t : QUDRSupp.TabSupp (FC.wRunC par W D ω o Y0 F0 H 0).Y.st)
    (hp : ∀ k < N, ZPassC par W (FC.wRunC par W D ω o Y0 F0 H k) (QULk.KT r0 p g gd L e j k))
    (hd : ∀ k < N, QLPass.AllDiam (p k) (FC.wRunC par W D ω o Y0 F0 H k).Y)
    (hlen : ∀ k < N, ∀ τ : TIx L (birthsAt H k), (I1VCompose.tS τ).len ≤ g k)
    (hgs : ∀ k < N, GuardSepZ W.P (FC.wPassC par W (FC.wRunC par W D ω o Y0 F0 H k)) (birthsAt H k)
      (QULk.KmT r0 p g gd L e j k))
    (hcell : ∀ k < N, ∀ τ : TIx L (birthsAt H k),
      (sPart L (QUExt.regC par W D ω o Y0 F0 H k)).cell
        (sCell (QUExt.regC par W D ω o Y0 F0 H k) (birthsAt H k) τ) = clip L (I1VCompose.tS τ)) :
    (∀ k ≤ N, ZInv (QULk.KT r0 p g gd L e j k) (FC.wRunC par W D ω o Y0 F0 H k).Y.st) ∧
      (∀ k < N, ZInv (QULk.KmT r0 p g gd L e j k)
        (FC.wPassC par W (FC.wRunC par W D ω o Y0 F0 H k)).st) :=
  zinv_run_box (QULk.KT r0 p g gd L e j) (QULk.KgT r0 p g gd L e j) (QULk.KmT r0 p g gd L e j) p g N
    h0s h0t hp hd (fun k => QULk.reachMargin r0 p g gd L e j k) (fun k => QULk.KgT_sub_KT r0 p g gd L e j k)
    (fun k => QULk.KT_succ_sub_KmT r0 p g gd L e j k) (fun k => QULk.margin r0 p g gd L e j k) hlen hgs
    hcell

end QUSv
