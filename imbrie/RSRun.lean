import imbrie.PWRunT1
import imbrie.PWStepPres
import imbrie.PWWeakPres

/-! # RS · fallback step and intermediate-state invariants (`RS_workorder.md`)

* `fallback`: a gated step that exists on every intermediate state (same partition, `T = 1`, every
  cell flagged `part`, every live nonzero origin waiting with requirement `b`); `fallback_isGated`
  needs only `a_k < b_k`.
* `inter_of_ginv`: `InterWF` and `PendInter` of `gpass P Y` from `GInv P ω o Y`. -/

noncomputable section
open scoped Classical

namespace PX.RS

open MBL Matrix ImbrieModel PX.PW

/-! ## A gated step on every state -/

section Fallback
variable {L : ℕ} (P : Params) (Z : GState L)

/-- The trivial step with every cell flagged `part` (so `FlagOk` needs no hypothesis). -/
def fallbackS (I : Inter L) : StrongData I := { trivialStep I with isPart := fun _ => true }

/-- The fallback step. -/
def fallback : GData Z :=
  { fallbackS Z.inter with
    rel := fun _ => false
    ret := fun _ => false
    geo' := waitGeo P Z
    omap := id }

theorem fallback_isGated (hab : P.a Z.st.k < P.b Z.st.k) : IsGated P (fallback P Z) where
  strong :=
    { coarsen := Partition.Refines.refl _
      T_supp := fun _ _ _ _ => Commute.one_right _
      T_one := fun _ _ _ => rfl
      herm := fun τ => (show Empty from τ).elim
      diag := fun τ => (show Empty from τ).elim
      supp := fun τ => (show Empty from τ).elim
      core := fun τ => (show Empty from τ).elim
      comm := fun j _ => by
        show Commute ((BHComponents.gates (Z.inter.st.part.parts fun _ => 1) :
          unitaryGroup _ ℂ) : Op L) _
        rw [gates_one]; exact Commute.one_left _
      seedBase := fun i R hR => by simp [GState.inter] at hR
      locA := fun _ _ h => by simp [fallback, fallbackS, trivialStep] at h
      locQ := fun _ _ h => by simp [fallback, fallbackS, trivialStep] at h }
  flag := fun c' h => by
    have h' : true = false := h
    exact absurd h' (by simp)
  asg := fun _ _ h => by simp [fallback, fallbackS, trivialStep] at h
  rel := fun _ h => by simp [fallback] at h
  whole := fun _ h => by simp [fallback] at h
  retLive := fun _ h => by simp [fallback] at h
  retCell := fun _ h => by simp [fallback] at h
  onto := fun o' => ⟨o', rfl⟩
  origin' := fun _ => rfl
  live' := fun o => by simp [fallback, waitGeo]
  waits' := fun o h1 h2 => ⟨⟨o, h1, h2⟩, subset_rfl⟩
  floor' := fun w => by
    show P.a Z.st.k < max _ _
    exact lt_of_lt_of_le hab (le_max_right _ _)

end Fallback

section Inter
variable {L : ℕ} {P : Params} {ω : Disorder} {o : ℤ}

/-- The invariants of the intermediate state from T1′ at the state before the pass (the step of
`GRun.inv_upTo` that produces `InterWF` and `PendInter`). -/
theorem inter_of_ginv (θ0 : ℝ) (K : Count.Consts) (hP : P.Valid) (hSm : P.Small θ0)
    (hK : P.Compat K) (hω : AJGood.UnitBox ω) {Y : GState L} (hG : GInv P ω o Y) :
    InterWF P ω o (gpass P Y).inter ∧ PendInter P (gpass P Y) := by
  obtain ⟨hX, hH, hpw, hGf, _⟩ := hG
  have hC : 0 ≤ P.Cinvt := hK.cinvt_nonneg
  exact ⟨gweak_inter P ω o θ0 hP hSm hC hω hX hH hGf,
    ⟨gweak_p2 P ω o hP hω hX hGf hpw.p2, gweak_p3 P ω o hP hω hX hGf hpw.p3,
      gweak_reg P ω o hP hω hX hGf hpw.reg, gweak_live P hpw.o.live,
      gweak_ofl P hP hpw.ofl, gweak_zero P hpw.zero⟩⟩

end Inter

end PX.RS
