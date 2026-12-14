import imbrie.PPA4c
import imbrie.PPA4d
import imbrie.PPA4e

/-!
# PPA4: Theorem K (`rule_spec.md` 3.a.1–3.a.5)

`WFReg k R → WFReg (k+1) (strongReg k R)` for every seeds-and-oracles as in 5.4 A.3
(`Oracle.Admissible`).  The proof is the induction over the rounds of `runFuel`; the statements
below are the steps of that induction, then the theorem itself.  A4 uses A2 (K4), A3 ((U′): the
guard length), and A1 (the step is a function that ends).
-/

namespace PP

/-- **A4 (the commit)** (`3.a.2`–`3.a.5`): a round of a stable `WFReg par k` register that commits
yields `WFReg par (k+1)`: (K1) by the tests (c1), (c2) (`3.a.4`), (K2) (`3.a.2`), (K3) (`3.a.3`,
guard length via (U′)), (K4) (`3.a.1`), (K5) (new tags are `a_k`), (W) (the remaining waiting
objects are not eligible), disjointness of the new guards and of the new cells (`3.a.5`), (O). -/
theorem A4_round_done (par : RegParams) (k : ℕ) (R : Reg) (o : Oracle)
    (hWF : WFReg par k R) (hS : R.Stable (par.cfg k)) (hO : o.Admissible (par.cfg k) R)
    (R' : Reg) (evs : List Event) (h : R.round (par.cfg k) o = .done R' evs) :
    WFReg par (k + 1) R' :=
  { k1 := A4c.done_k1 par k R o hWF hS hO R' evs h
    k2 := A4d.done_k2 par k R o hWF hS hO R' evs h
    k3 := A4d.done_k3 par k R o hWF hS hO R' evs h
    k4 := A4c.done_k4 par k R o hWF hS hO R' evs h
    k5 := A4c.done_k5 par k R o hWF hS hO R' evs h
    tag_sched := A4c.done_tag_sched par k R o hWF hS hO R' evs h
    w := A4c.done_w par k R o hWF hS hO R' evs h
    wait_disjoint := A4c.done_wait_disjoint par k R o hWF hS hO R' evs h
    cells_disjoint := A4d.done_cells_disjoint par k R o hWF hS hO R' evs h
    o := A4c.done_o par k R o hWF hS hO R' evs h }

/-- **A4 = Theorem K** (`3.a.1`–`3.a.5`): for every seeds and oracles as in 5.4 A.3,
`WFReg par k R → WFReg par (k+1) (strongReg …)`; the result is `done` (A1), so `strongReg` is the
register of the step and not the fallback. -/
theorem A4_theoremK (par : RegParams) (k : ℕ) (R : Reg) (o : Oracle)
    (hWF : WFReg par k R) (hO : o.Admissible (par.cfg k) R) :
    WFReg par (k + 1) (strongReg (par.cfg k) o R) :=
  A4e.theoremK par k R o hWF hO

end PP
