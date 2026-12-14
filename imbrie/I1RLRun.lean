import imbrie.I1RLStepAux

/-! # I1RLRun · commits near `K`, `InterOK`, and `BareOK` for the formal run

Round `i1c`, worker Z5. Log `I1RL_log.md` §RL-4.

* `meets_of_near`, `clock_near`, `trips_near`, `trips_a0`: commits of a clock near `K ⊆ clip L Q`
  agree for histories with the same restriction to `Q`, and preserve `C ⊆ B ⊆ S`.
* `InterOK`: intermediate-state invariants `(P2)` and `Σ_q ⊆ B_q`.
* `BareOK`: every bare atom carries the bare term of its source.
-/

set_option autoImplicit false

open scoped Classical

namespace I1RLRun

open ImbrieModel PX PX.PW PX.RS PX.FH I1RLStepAux

variable {L : ℕ}

/-! ## The commits of one clock near `K` -/

theorem meets_of_near {K : Finset (Fin L)} {Q : PP.Iv} (hK : K ⊆ clip L Q) {r : BirthRec}
    (h : NearK K r.trip) : r.S.Meets Q := by
  obtain ⟨s, hs⟩ := h
  rw [Finset.mem_inter] at hs
  have h1 : r.S.lo ≤ (s.val : ℤ) ∧ (s.val : ℤ) ≤ r.S.hi := mem_clip.1 hs.1
  have h2 := mem_clip.1 (hK hs.2)
  exact ⟨by omega, by omega⟩

theorem clock_near {K : Finset (Fin L)} {Q : PP.Iv} (hK : K ⊆ clip L Q) (H : Hist) (j : ℕ) :
    (H.clock j).filter (fun r => decide (NearK K r.trip)) =
      ((H.restrict Q).clock j).filter (fun r => decide (NearK K r.trip)) := by
  simp only [Hist.clock, Hist.restrict, List.filter_filter]
  apply List.filter_congr
  intro r _
  by_cases hn : NearK K r.trip
  · simp only [hn, meets_of_near hK hn, decide_true, Bool.true_and, Bool.and_true]
  · simp only [hn, decide_false, Bool.false_and]

/-- **The commits of a clock near `K ⊆ clip L Q` are the same** for two histories with the same restriction
to `Q`. -/
theorem trips_near {H H' : Hist} {Q : PP.Iv} (hH : H.restrict Q = H'.restrict Q) {K : Finset (Fin L)}
    (hK : K ⊆ clip L Q) (j : ℕ) :
    (H.trips j).filter (fun c => decide (NearK K c)) =
      (H'.trips j).filter (fun c => decide (NearK K c)) := by
  unfold Hist.trips
  rw [List.filter_map, List.filter_map]
  congr 1
  have e1 := clock_near hK H j
  have e2 := clock_near hK H' j
  simp only [Function.comp_def] at e1 e2 ⊢
  rw [e1, e2, hH]

theorem trips_a0 {H : Hist} (hA : ∀ r ∈ H, r.C.Sub r.B ∧ r.B.Sub r.S) (j : ℕ) :
    ∀ c ∈ H.trips j, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2 := by
  intro c hc
  unfold Hist.trips at hc
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
  exact hA r (List.mem_of_mem_filter hr)

/-! ## The reduction -/

/-- The invariants of an intermediate state that the strong step uses: (P2) and `Σ_q ⊆ B_q`. -/
def InterOK (Z : GState L) : Prop :=
  PW.P2 Z ∧ ∀ q, (Z.st.pend.entry q).book ⊆ (Z.st.pend.entry q).base

/-! ## Values of bare atoms -/

/-- Every bare atom carries the bare term of its source. -/
def BareOK (ω : Disorder) (o : ℤ) (Y : GState L) : Prop :=
  ∀ j src, (Y.st.atom j).kind = .bare src → (Y.st.atom j).op = bareTerm ω o src

end I1RLRun
