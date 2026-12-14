import imbrie.ConnectorGradedBridge
import imbrie.PrefixInventoryStep

/-! # RF · the prefix's stage generators as interval interactions (item D1 of the RU round)

`SB.start.st.U = (SB.out …).U` is `Prefix.run`'s frame. `Prefix.advance χ n ω o j s` multiplies
the frame on the left by `Prefix.rotation (Prefix.generators χ n ω o j s)`; `Prefix.generators` is
a top-level definition (`Prefix.lean` l.97), so the stage generators need no new construction,
only a reading as a `BoundedMBL.Interaction`. Nothing existing is changed.

* `bufRegion x`: the sites of the box in the buffer `[lo − 1, hi + 1]` of the visit. A prefix
  term `op flip row` flips only inside the visit and its row reads the buffer (`Prefix.Reads`:
  the bare gap reads the bonds and fields next to the visit), so it is supported there
  (`term_supported`, from `Bridge.op_supported`). The visit alone would not do.
* `genInt gs`: a list of generators as an interaction indexed by `Fin gs.length`.
* `stageGens … m`: the generators of prefix stage `m + 1` (built from `Prefix.run … m`);
  `stageRot … m = Prefix.rotation (stageGens … m)`, `stageInt … m = genInt (stageGens … m)`.
* `ell C lam B m = 3 e^{lam (m+3)} · C (G^m B)^{m+1}` (`G = growth C`): the strength of stage
  `m + 1` at rate `lam`. Source: `run_inputs.genInv` (through-site amplitude sum of the degree
  `m+1` generators `≤ C (G^m B)^{m+1}`, `B = |γ|/δ_*`), `Short` (visit length `≤ m + 1`, so
  buffer `≤ m + 3` sites), and the factor 3 for the three sites `i − 1, i, i + 1` whose visit
  puts `i` in the buffer. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.RF

open MBL Matrix ImbrieModel
open Birth.Stage (Numerics Cutoff)
open Birth.Geometry (Ival)

section Gen
variable {L : ℕ}

/-- The buffer of a prefix term's visit, as sites of the box. -/
def bufRegion {b : Bool} (x : Prefix.Term L b) : Finset (Fin L) :=
  Finset.univ.filter fun i => Prefix.InBuffer x.visit i

/-- A prefix term is supported on the buffer of its visit. -/
theorem term_supported {b : Bool} (x : Prefix.Term L b) :
    MFI.SupportedOn (bufRegion x) x.value := by
  apply GraphRotation.ConnectorGraded.Bridge.op_supported
  · intro i hi
    simp only [GraphRotation.maskSites, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [bufRegion, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra h
    apply hi
    apply x.inside
    intro hm
    apply h
    unfold Prefix.InBuffer
    unfold Ival.Mem at hm
    omega
  · intro s t hst
    exact x.reads s t fun i hi =>
      hst i (by simp only [bufRegion, Finset.mem_filter, Finset.mem_univ, true_and]; exact hi)

/-- A list of prefix generators as an interaction on the buffers of their visits. -/
def genInt (gs : List (Prefix.Generator L)) : BoundedMBL.Interaction L (Fin gs.length) where
  region k := bufRegion (gs.get k)
  term k := (gs.get k).value
  supported _ := term_supported _

end Gen

section Stage
variable (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ) (ω : Disorder) (o : ℤ)
  (L : ℕ)

/-- The generators of prefix stage `m + 1`. -/
def stageGens (m : ℕ) : List (Prefix.Generator L) :=
  Prefix.generators χ n ω o (m + 1) (Prefix.run χ n N mask γ ω o L m)

/-- The rotation of prefix stage `m + 1`. -/
def stageRot (m : ℕ) : unitaryGroup (Config L) ℂ :=
  Prefix.rotation (stageGens χ n N mask γ ω o L m)

/-- The generators of prefix stage `m + 1` as an interaction. -/
def stageInt (m : ℕ) : BoundedMBL.Interaction L (Fin (stageGens χ n N mask γ ω o L m).length) :=
  genInt (stageGens χ n N mask γ ω o L m)

end Stage

/-- The strength of prefix stage `m + 1` at rate `lam`, with cutoff-profile bound `C` and
`B = |γ|/δ_*`. -/
def ell (C lam B : ℝ) (m : ℕ) : ℝ :=
  3 * Real.exp (lam * ((m : ℝ) + 3)) * (C * (Prefix.Inventory.growth C ^ m * B) ^ (m + 1))

end PX.RF
