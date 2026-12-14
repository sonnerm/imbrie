import imbrie.QAEncoderDirect
import imbrie.QPFRow
import imbrie.QRD7Row

/-! # Pairing a row with its own aligned run, using unmodified tables -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open QPFRow QRD7
namespace QAAligned

section
variable {ρ : FormalRow} {x y : ρ.κ → ℝ}

/-- Only the second endpoint requires simplicity for the phase relation. -/
theorem rel_read (hD : ρ.F.D ρ.L = QPDFull.Dfull ρ.L)
    (lx : LocRunHypG ρ x) (ly : LocRunHypG ρ y)
    (hs : ∀ j < ρ.clock, SimpleG ρ ρ.tst y j) :
    (∀ j ≤ ρ.clock, ∃ Ψ, QPD7.GRelF Ψ (runAG ρ y j) ((pair ρ x y).rB j)) ∧
      readG ρ ((pair ρ x y).rB ρ.clock) = QPFRow.val ρ y := by
  let rt := QPFRowGen.routeARTG ρ
  have bundle : ∀ j < ρ.clock, ClockLocG ρ rt.T rt.cn (refOwn ρ) x y j :=
    fun j hj => clockLocG_of_loc ρ rt.T rt.cn (refOwn ρ) x y ly hj (hs j hj)
      (refLocG_of_BL ρ rt.T x y j (own_supp_loc_gen ρ x lx hj).2.2.1)
      (fun _ hc => absurd hc (by simp [rt, QPFRowGen.routeARTG]))
  have H := fun j hj => stepHypF_gen ρ hD rt (refOwn ρ) (fun _ => rfl) x y j (bundle j hj)
  have hp := QPD7.run_relF ρ.par' (W ρ y) (ownG ρ y) (gaugeProvG ρ rt.T rt.pv x y)
    rt.cn (ρ.emb y) 0 (start ρ y) I1Geom.reg0 ρ.hist ρ.clock ly.1.FA H
  refine ⟨hp, ?_⟩
  have hz := QPD7.eref_runF ρ.par' (W ρ y) (ownG ρ y) (gaugeProvG ρ rt.T rt.pv x y)
    rt.cn (ρ.emb y) 0 (start ρ y) I1Geom.reg0 ρ.hist ρ.clock ly.1.FA H
  obtain ⟨Ψ, ⟨⟨gs, U, hY, -⟩, -, -⟩, -, -⟩ := hp ρ.clock le_rfl
  have hplus : (runG ρ (gaugeProvG ρ rt.T rt.pv x y) rt.cn y ρ.clock).Y.st.plus =
      (runG ρ (ownG ρ y) (fun _ _ => false) y ρ.clock).Y.st.plus := by
    show (QUO2aRun.wRunR ρ.par' (W ρ y) (gaugeProvG ρ rt.T rt.pv x y) rt.cn (ρ.emb y) 0 (start ρ y)
      I1Geom.reg0 ρ.hist ρ.clock).Y.st.plus = _
    rw [hY]
    rfl
  symm
  show readG ρ (runG ρ (ownG ρ y) (fun _ _ => false) y ρ.clock) =
    readG ρ (runG ρ (gaugeProvG ρ rt.T rt.pv x y) rt.cn y ρ.clock)
  unfold readG
  rw [hplus]
  exact congrArg₂ (· - ·) (hz _).symm (hz _).symm

theorem rel (hD : ρ.F.D ρ.L = QPDFull.Dfull ρ.L)
    (lx : LocRunHypG ρ x) (ly : LocRunHypG ρ y)
    (hs : ∀ j < ρ.clock, SimpleG ρ ρ.tst y j) :
    ∀ j ≤ ρ.clock, ∃ Ψ, QPD7.GRelF Ψ (runAG ρ y j) ((pair ρ x y).rB j) :=
  (rel_read hD lx ly hs).1

end
end QAAligned
