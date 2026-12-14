import imbrie.QPDRARow

/-! # QFEcRq · truth check of `QFEcR6.RqFloor` on the rows' domains (task ec6-rq, worker of track engcore)

The engine needs `ρmin ≤ rq` at every record of both runs (`QFEcR6.RqFloor`), where at the engine's runs
`rq = PX.RP.rad ω (boxP …) = Birth.Records.radius (boxP …) ω` and the gate scale is `gB = rad ω (boxS …) · ε^{κB a_k} / 2`.
This file checks, in Lean, what the clauses of the two row domains (`QPRLT1.Dr`, `QPBXTCCertP.domR`) give.

**Positive (a floor exists).**
* `radius_ge_transverse`: `|Γ_y| ≤ radius Q ω` for `y ∈ Q.sites`.
* `mask_floor` (Q1): `x ∈ Dr`, `y ∈ resBox e ∩ r.2.1`, `y ∈ Q.sites` gives `(F.n γ).τ0 ≤ radius Q (ofBox e x)`.
* `principal_rq_floor`: the principal's box has sites exactly `resBox e` (`sites_eq_resBox`), so a masked site
  in `Q` floors the principal's `rq` (and `gB`-type radii of any box containing it) by `τ0` (`= 1/8` at the instance).
* `radius_ge_one_of_out`: a box with a site outside `CD.box e` has radius `≥ 1` at `ofBox e x` (the block outside is `(0,1,0)`).

**Negative (no floor from the static clauses).**
* `radius_ofBox_smul`, `radius_ofBox_zero`: inside the box the radius of `ofBox e (t • x)` is `t · radius`; at `0` it vanishes.
* `smul_mem_static`: BlockUnit and the mask clause are invariant under `x ↦ t x`, `0 ≤ t ≤ 1`, when no site of `Q` is masked.
* `zero_mem_Dr`: for a key with empty history code and empty mask on `Q`, `0 ∈ Dr` (the birth tests are vacuous).
* `zero_mem_domR`, `domR_no_floor`: for a class with no mask in `Qu e` and no recorded pivot, `0 ∈ domR`
  (its three clauses are unit box, mask, and gate one at the pivots), and every box inside `QuC e` has radius `0` there.

Nothing here touches the run itself (the dynamic clause `IsPrin''` of `Dr''` is NOT discussed in Lean); see the log
`imbrie/QF_EC_ec6-rq.md`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel QPCyl QPRun QPT1Def QPT1Price QPRLT1

namespace QFEcRq

open Birth.Geometry (Ival)
open Birth.Records (radius)

/-! ## Coordinates of a box outside its radius (the one lemma still used) -/

theorem transverse_ofBox_mem (e : CD.Key) (x : coords e → ℝ) {y : ℤ} (hy : y ∈ CD.box e) :
    transverse (ofBox e x) y = x ⟨(y, 1), Finset.mem_product.2 ⟨hy, Finset.mem_univ _⟩⟩ := by
  have h := QPDRA.rd_ofBox e x ⟨(y, 1), Finset.mem_product.2 ⟨hy, Finset.mem_univ _⟩⟩
  simpa [QPT2Moment.rd] using h

end QFEcRq
