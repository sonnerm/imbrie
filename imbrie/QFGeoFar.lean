import imbrie.QRM12N
import imbrie.QPFRow
import imbrie.QUO2aRun
import imbrie.QUO2aStmt

/-! # QFGeoFar · geo W5/W7 design: P5 from single-frame sensitivities (the far-frame form), by telescoping

Log: `imbrie/QF_GEO_log_r1F.md` §5. New file; no existing file edited. QA workflow, geo, round 1 (Fable lead).

`RestLeaf`'s W5 is `QRM12N.SensOff (routeAC ρ) D Pr Hom J` and its `Hom`, `J` are existential. The planned route
(`QRM12N.sensOff_of_S2Res`) goes through `QRRA.S2Res` at the identity filter, which is unsatisfiable at a row whose
run retains one shell (`QFGeoS2FinRes.not_s2Res_of_shell`). Of the other route's reduction (the one-frame sensitivity design, removed as unused) this file keeps:

* `phiR_congr_ixG`: `Φ` of a route reads the frame tuple only at the frozen births `IxG rt`;
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QFGeoFar
open QUO2aRun QUO2a QPFRow

section One
variable {ρ : FormalRow}

/-- **`Φ` reads the frame tuple only at the frozen births of the route** (births of the history below the row's
clock that lie in `rt.T`). -/
theorem phiR_congr_ixG (rt : RouteG ρ) (y : ρ.κ → ℝ) {p p' : Bix → Frm ρ.L}
    (h : ∀ b ∈ IxG rt, p b = p' b) : PhiR rt y p = PhiR rt y p' := by
  have hrun : wRunR ρ.par' (QPFRow.W ρ y) (mixProv rt.T (frzProv p) (ownG ρ y)) rt.cn (ρ.emb y) 0
        (start ρ y) I1Geom.reg0 ρ.hist ρ.clock =
      wRunR ρ.par' (QPFRow.W ρ y) (mixProv rt.T (frzProv p') (ownG ρ y)) rt.cn (ρ.emb y) 0
        (start ρ y) I1Geom.reg0 ρ.hist ρ.clock :=
    wRunR_congr ρ.par' (QPFRow.W ρ y) (ρ.emb y) 0 (start ρ y) I1Geom.reg0 ρ.hist ρ.clock
      (fun j hj q hq => by
        by_cases hT : rt.T (j, q)
        · simp only [mixProv, frzProv, hT, ↓reduceIte]
          exact h (j, q) (Finset.mem_filter.2 ⟨(mem_bixG ρ).2 ⟨hj, hq⟩, hT⟩)
        · simp only [mixProv, hT, ↓reduceIte])
      (fun _ _ _ _ => rfl)
  show readG ρ (runG ρ (mixProv rt.T (frzProv p) (ownG ρ y)) rt.cn y ρ.clock) =
    readG ρ (runG ρ (mixProv rt.T (frzProv p') (ownG ρ y)) rt.cn y ρ.clock)
  unfold runG
  rw [hrun]

end One

end QFGeoFar
