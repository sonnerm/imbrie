import imbrie.QRS4CUniq

/-! # The grade of a positive atom meeting an earlier birth

The original footprint stays within the current booking. At a birth
that footprint cannot cross the quantum interval and survive assignment.
Later promotions start at the next grade floor.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL Matrix PX PX.PW PX.RS

namespace QAGauge

section Survivor
variable {L : ℕ} {Y : GState L} {P : PX.Params} {H : I1Hist.Hist} {k : ℕ}

/-- The old support is retained even if the new booking is much larger. -/
structure Survivor (P : PX.Params) (H : I1Hist.Hist) (k : ℕ) (Y : GState L) : Prop where
  inside : ∀ j p s α I, (Y.st.atom j).kind = .pos p s α I → I ⊆ Y.st.part.phys (Y.st.atom j).book
  grade : ∀ j p s α I, (Y.st.atom j).kind = .pos p s α I →
    ∀ m < k, ∀ τ : I1OpStep.TIx L (I1OpRun.birthsAt H m), ¬ Disjoint I (clip L (I1OpStep.tB τ)) → P.a (m+2) ≤ p

theorem Survivor.pass (h : Survivor P H k Y) (hm : Monotone P.a) (hk : Y.st.k = k+1)
    (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop) :
    Survivor P H k (FC.cpassC P Y π lng) := by
  constructor
  · rintro (j | i) p s α I he
    · exact h.inside j p s α I he
    · change AtomKind.pos (Y.st.ord.entry i.1).grade _ _ (Y.st.part.phys (Y.st.ord.entry i.1).book) =
        AtomKind.pos p s α I at he
      exact (AtomKind.pos.inj he).2.2.2.symm.subset
  · rintro (j | i) p s α I he
    · exact h.grade j p s α I he
    · change AtomKind.pos (Y.st.ord.entry i.1).grade _ _ _ = AtomKind.pos p s α I at he
      have hsel : i.1 ∈ Weak.sel P Y.st := (Finset.mem_filter.1 i.2).1
      have hp : P.a Y.st.k ≤ (Y.st.ord.entry i.1).grade := (WeakA.mem_selSet_of_mem_sel P hsel).1
      rw [hk,(AtomKind.pos.inj he).1] at hp
      intro m hm' _ _
      exact (hm (by omega : m+2 ≤ k+1)).trans hp

theorem Survivor.step (h : Survivor P H k Y) (R : PP.Reg)
    (rot : Fin (I1OpRun.birthsAt H k).length → unitaryGroup (Config L) ℂ)
    (cn : (QUO2aRun.stepDataT P Y R (I1OpRun.birthsAt H k) rot).tIdx → Bool) :
    Survivor P H (k+1) (QUO2aRun.outR (QUO2aRun.stepDataT P Y R (I1OpRun.birthsAt H k) rot) cn) := by
  constructor
  · rintro (j | τ) p s α I he
    · exact (h.inside j.1 p s α I he).trans (Y.st.part.phys_subset_rebook _ _)
    · rw [QRS4C.outR_kind_inr] at he
      cases he
  · rintro (j | τ) p s α I he
    · rw [QRS4C.outR_kind_inl] at he
      intro m hm τ hhit
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hm' | rfl
      · exact h.grade j.1 p s α I he m hm' τ hhit
      obtain ⟨x,hx,hB⟩ := Finset.not_disjoint_iff.1 hhit
      have hx' := h.inside _ _ _ _ _ he hx
      have ha : AsgAtom Y (I1OpStep.tB τ) j.1 := by
        apply (I1RLStep.asgAtom_iff _ _ _).2
        unfold I1RLStep.aset
        rw [he]
        exact ⟨x,Finset.mem_inter.2 ⟨hx',hB⟩⟩
      have hex : ∃ τ : I1OpStep.TIx L (I1OpRun.birthsAt H m), AsgAtom Y (I1OpStep.tB τ) j.1 := ⟨τ,ha⟩
      have hu : (if h : ∃ τ : I1OpStep.TIx L (I1OpRun.birthsAt H m), AsgAtom Y (I1OpStep.tB τ) j.1
          then some (Classical.choose h) else none) = none := j.2
      simp [hex] at hu
    · rw [QRS4C.outR_kind_inr] at he
      cases he

end Survivor

theorem survivor_run (ρ : QPFRow.FormalRow) (hm : Monotone (ρ.F.P ρ.γ).a)
    (R : QUO2aRun.Prov ρ.L) (cn : QUO2aRun.TabMode) (y : ρ.κ → ℝ) (k : ℕ) :
    Survivor (QPFRow.W ρ y).P ρ.hist k (QPFRow.runG ρ R cn y k).Y ∧
      (QPFRow.runG ρ R cn y k).Y.st.k = k+1 := by
  induction k with
  | zero =>
    refine ⟨⟨?_,fun _ _ _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim⟩,rfl⟩
    intro j p s α I h
    exact (Finset.subset_insert s I).trans (QUGSep.posIn_fstartY (QPFRow.W ρ y).P (ρ.F.n ρ.γ)
      ρ.mask (ρ.emb y) 0 ρ.L (ρ.F.plus ρ.L) j p s α I h)
  | succ k ih =>
    let a := QPFRow.runG ρ R cn y k
    let bs := I1OpRun.birthsAt ρ.hist k
    let Z := FC.wPassC ρ.par' (QPFRow.W ρ y) a
    have hp : Survivor (QPFRow.W ρ y).P ρ.hist k Z := ih.1.pass hm ih.2 _ _
    exact ⟨hp.step (QUP3.regAt (QPFRow.W ρ y) bs a)
      (fun i => R k (bs.get i) Z) (fun τ => cn k (bs.get τ.1)),congrArg Nat.succ ih.2⟩

end QAGauge
