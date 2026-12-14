import imbrie.PWHist
import imbrie.PWJ10
import imbrie.PWStepA
import imbrie.PWStepB
import imbrie.PWStepC
import imbrie.PWStepD
import imbrie.RPDefs

/-! # RP · T1′ over any pass (proved)

* `GRunW.clock`: the clock advances by one per step (from the clock law of the pass).
* **`GRunW.inv`**: if the pass satisfies `PassLaws` and the first state satisfies `GInv`, every
  state satisfies `GInv`. The induction of `PWRunT1.GRun.inv_upTo`, with the `gweak_*` items
  replaced by the laws (the step lemmas `gstrong_*`, `gstrong_j10G`, `ghist_budget` are used as
  they stand: they are stated for any intermediate `Z`). -/

noncomputable section
open scoped Classical

namespace PX.RP

open ImbrieModel PX.PW

variable {P : Params} {ω : Disorder} {o : ℤ} {L : ℕ} {pass : Pass L}

theorem GRunW.clock (R : GRunW P L pass) (hL : ∀ Y, (pass Y).st.k = Y.st.k) (k : ℕ) :
    (R.st k).st.k = (R.st 0).st.k + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [R.next k]
    show (pass (R.st k)).st.k + 1 = _
    rw [hL, ih]; rfl

/-- **T1′ over a pass**: one step preserves `GInv`. -/
theorem GRunW.inv_succ (R : GRunW P L pass) (θ0 : ℝ) (hP : P.Valid) (hS : P.Small θ0)
    (hC : 0 ≤ P.Cinvt) (hω : AJGood.UnitBox ω) (hL : PassLaws P ω o pass) (n : ℕ)
    (hn : GInv P ω o (R.st n)) : GInv P ω o (R.st (n + 1)) := by
  set Y := R.st n
  set g := R.step n
  have hg := R.gated n
  have hI := hL.inter Y hn
  have hHZ := hL.hist Y hn
  have hGZ := hL.gf Y hn
  have hpZ := hL.pend Y hn
  have hJZ := hL.j10 Y hn
  have hJ' : J10G P g.out := gstrong_j10G P g hg hJZ hpZ.ofl hpZ.live
  have hpre : WFpre P ω o g.outSt ∧ GHist P ω o g.outSt ∧ PendWF P g.out ∧
      g.outSt.GradedFinite :=
    ⟨⟨gstrong_j0 P ω o g hP hI hg, gstrong_j1 P ω o g hP hI hg, gstrong_j2 P ω o g hP hI hg,
      gstrong_j3 P ω o g hP hI hg hpZ, gstrong_j4 P ω o g hP hI hg, gstrong_j5 P ω o g hP hI hg,
      gstrong_j6 P ω o g hP hI hg, gstrong_j7 P ω o g hP hI hg,
      gstrong_j8t P ω o g hP hI hg, gstrong_j9 P ω o g hP hI hg⟩,
      gstrong_hist P ω o g hP hI hg hHZ,
      ⟨gstrong_p2 P ω o g hP hI hg hpZ, gstrong_p3 P ω o g hP hI hg hpZ,
        gstrong_reg P ω o g hP hI hg hpZ, gstrong_O P g hg hpZ.live, gstrong_W P g hg,
        gstrong_ofl P g hg hpZ.ofl, gstrong_zero P g hg hpZ.zero⟩,
      gstrong_gradedFinite P ω o g hP hI hg hGZ hHZ⟩
  have e : R.st (n + 1) = g.out := R.next n
  obtain ⟨w, hH', hp', hG'⟩ := hpre
  rw [e]
  refine ⟨⟨w.j0, w.j1, w.j2, w.j3, w.j4, w.j5, w.j6, w.j7, ⟨w.j8t, ?_⟩, w.j9, hJ'.j10⟩, hH', hp',
    hG', hJ'⟩
  exact ghist_budget P ω o θ0 hP hS hC hω w.j0 hJ'.j10 hH'

/-- **T1′ over a pass**: from `GInv` at the first state, `GInv` at every state. -/
theorem GRunW.inv (R : GRunW P L pass) (θ0 : ℝ) (hP : P.Valid) (hS : P.Small θ0)
    (hC : 0 ≤ P.Cinvt) (hω : AJGood.UnitBox ω) (hL : PassLaws P ω o pass)
    (h0 : GInv P ω o (R.st 0)) (k : ℕ) : GInv P ω o (R.st k) := by
  induction k with
  | zero => exact h0
  | succ k ih => exact R.inv_succ θ0 hP hS hC hω hL k ih

end PX.RP
