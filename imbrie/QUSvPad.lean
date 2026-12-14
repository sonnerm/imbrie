import imbrie.QUSvRun
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.I1RLDefs

/-! # QUSvPad · the pass zone with a one-site pad (`QU_PLAN_COLLAR.md` §3 `zonePass1`, §4 C4)

Round of 2026-12-07 21:00 (UPDATE 22:25), worker `QUSv`. Log: `imbrie/QU_SV_log.md`.

The planning file `QU_PLAN_COLLAR.md` (C4) finds one more leak of the completed pass than `QUSvRun.zonePass`
allows for: at a record NOT inside the zone, (J5) may fail, and a bare bond straddling the edge of its shell
booking adds one site beyond the nominal support. Its pass zone `zonePass1` also removes the sites within
distance `1` of an atom that leaves the zone. Here: `zonePass1` verbatim,
**`box_sub_zonePass1`** (a box with reach margin `D + 1` in `Kg ⊆ Z` lies in the padded zone, `D` the atom
diameter), `ZPassC1` (the pass hypothesis at the padded zone),
`pass_box1`, **`zinv_run_box1`** (the induction of `QUSvRun.zinv_run_box` with the padded pass zone: reach
margin `Dk k + 1`; at QULk's families this asks `617 a_{k+1} + 1 ≤ p k`, i.e. `c_p ≥ 618`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUSv

open ImbrieModel PX PX.PW PX.RS I1OpStep I1OpRun I1WRun I1RLDefs

variable {L : ℕ}

/-- **The zone after the pass, padded by one site** (`QU_PLAN_COLLAR.md` §3, verbatim): the sites of `Z`
at distance `> 1` from every atom that leaves `Z`. -/
def zonePass1 (Z : Finset (Fin L)) (Y : GState L) : Finset (Fin L) :=
  Z.filter fun y => ∀ j, (∃ z ∈ aSupp Y j, Nat.dist z.val y.val ≤ 1) → aSupp Y j ⊆ Z

/-- **A box with a reach margin of one atom diameter plus one site inside the zone lies in the padded zone
after the pass.** -/
theorem box_sub_zonePass1 {Km Kg Z : Finset (Fin L)} {Y : GState L} {D : ℕ} (hd : QLPass.AllDiam D Y)
    (hreach : ∀ x ∈ Km, ∀ y : Fin L, y.val ≤ x.val + (D + 1) → x.val ≤ y.val + (D + 1) → y ∈ Kg)
    (hKg : Kg ⊆ Z) : Km ⊆ zonePass1 Z Y := by
  intro x hx
  refine Finset.mem_filter.2 ⟨hKg (hreach x hx x (Nat.le_add_right _ _) (Nat.le_add_right _ _)),
    fun j ⟨z, hz, hzx⟩ y hy => hKg (hreach x hx y ?_ ?_)⟩
  · have h1 := hd j z hz y hy
    have h2 : z.val ≤ x.val + 1 := by
      unfold Nat.dist at hzx
      omega
    omega
  · have h1 := hd j y hy z hz
    have h2 : x.val ≤ z.val + 1 := by
      unfold Nat.dist at hzx
      omega
    omega

/-- **The completed pass in zone form with the padded zone** (`QU_PLAN_COLLAR.md` C4). -/
def ZPassC1 (par : I1FRun.Params) (W : WPar) (x : WSt L) (Z : Finset (Fin L)) : Prop :=
  ZInv Z x.Y.st → ZInv (zonePass1 Z x.Y) (FC.wPassC par W x).st

section Run
variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist}

/-- **The pass hypothesis in the box form from `ZPassC1`**, an atom diameter `Dk` and a reach margin
`Dk + 1`. -/
theorem pass_box1 {x : WSt L} {Km Kg K : Finset (Fin L)} {Dk : ℕ} (hp : ZPassC1 par W x K)
    (hd : QLPass.AllDiam Dk x.Y)
    (hreach : ∀ y ∈ Km, ∀ z : Fin L, z.val ≤ y.val + (Dk + 1) → y.val ≤ z.val + (Dk + 1) → z ∈ Kg)
    (hgK : Kg ⊆ K) (h : ZInv K x.Y.st) : ZInv Km (FC.wPassC par W x).st :=
  (hp h).anti (box_sub_zonePass1 hd hreach hgK)

/-- **`QUSvRun.zinv_run_box` with the padded pass zone** (reach margin `Dk k + 1`). -/
theorem zinv_run_box1 (K Kg Km : ℕ → Finset (Fin L)) (Dk g : ℕ → ℕ) (N : ℕ)
    (h0s : I1MPass.SInv (FC.wRunC par W D ω o Y0 F0 H 0).Y.st)
    (h0t : QUDRSupp.TabSupp (FC.wRunC par W D ω o Y0 F0 H 0).Y.st)
    (hp : ∀ k < N, ZPassC1 par W (FC.wRunC par W D ω o Y0 F0 H k) (K k))
    (hd : ∀ k < N, QLPass.AllDiam (Dk k) (FC.wRunC par W D ω o Y0 F0 H k).Y)
    (hreach : ∀ k, ∀ y ∈ Km k, ∀ z : Fin L, z.val ≤ y.val + (Dk k + 1) → y.val ≤ z.val + (Dk k + 1) →
      z ∈ Kg k)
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
    fun k hk => pass_box1 (hp k hk) (hd k hk) (hreach k) (hgK k)
  have hrun := zinv_run K Km N (ZInv.of_exact h0s h0t (K 0)) hpass hgs hcell
    (fun k hk => box_sub_zoneStep (hKm1 k) (hm k) (hlen k hk))
  exact ⟨hrun, fun k hk => hpass k hk (hrun k hk.le)⟩

end Run

end QUSv
