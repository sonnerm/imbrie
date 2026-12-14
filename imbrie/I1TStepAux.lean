import imbrie.I1OpStep
import imbrie.I1WRun

/-!
# I1TStepAux: bookkeeping for the birth step of `𝔚` (worker T5, A-1)

Lists, the gates stored by `𝔚` (`I1WRun.setGates`), the cores of the register after the commits of one
clock (`I1OpStep.commitBs`), the births of a clock that create a table in the order of the clock
(`tixList`), and the hypothesis `StepH` of the birth step (each field a clause of the paper read on
the state after the completed pass; where each holds: `imbrie/I1T_log.md` §3). Log: `I1T_log.md`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1TStepAux

open ImbrieModel PX.PW PX.RS I1OpStep I1WRun

variable {L : ℕ}

/-! ## Lists -/

theorem filterMap_ite {α β : Type*} (l : List α) (p : α → Prop) [DecidablePred p] (f : α → β) :
    l.filterMap (fun a => if p a then some (f a) else none) = (l.filter fun a => decide (p a)).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a
    · simp [h, ih]
    · simp [h, ih]

/-- The births of a clock that create a table (`B ∩ Λ ≠ ∅`), in the order of the clock. -/
def tixList (bs : List (PP.Iv × PP.Iv × PP.Iv)) : List (TIx L bs) :=
  (List.finRange bs.length).filterMap fun i =>
    if h : (clip L (bs.get i).2.1).Nonempty then some ⟨i, h⟩ else none

theorem mem_tixList {bs : List (PP.Iv × PP.Iv × PP.Iv)} (τ : TIx L bs) : τ ∈ tixList bs := by
  unfold tixList
  rw [List.mem_filterMap]
  exact ⟨τ.1, List.mem_finRange _, by simp only [τ.2, ↓reduceDIte]⟩

theorem tixList_nodup (bs : List (PP.Iv × PP.Iv × PP.Iv)) : (tixList (L := L) bs).Nodup := by
  unfold tixList
  refine List.Nodup.filterMap ?_ (List.nodup_finRange _)
  intro a a' b h h'
  split_ifs at h h' with ha ha'
  · have e1 : (⟨a, ha⟩ : TIx L bs) = b := Option.mem_some_iff.mp h
    have e2 : (⟨a', ha'⟩ : TIx L bs) = b := Option.mem_some_iff.mp h'
    exact (congrArg Subtype.val e1).trans (congrArg Subtype.val e2).symm
  · exact absurd h' (by simp)
  · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- The births creating a table, as a list of births of the clock. -/
theorem map_tixList (bs : List (PP.Iv × PP.Iv × PP.Iv)) {γ : Type*}
    (h : PP.Iv × PP.Iv × PP.Iv → γ) :
    (tixList (L := L) bs).map (fun τ => h (bs.get τ.1)) =
      (bs.filter fun q => decide (clip L q.2.1).Nonempty).map h := by
  unfold tixList
  rw [List.map_filterMap]
  have hr : (bs.filter fun q => decide (clip L q.2.1).Nonempty).map h =
      (List.finRange bs.length).filterMap
        (fun i => if (clip L (bs.get i).2.1).Nonempty then some (h (bs.get i)) else none) := by
    rw [filterMap_ite]
    conv_lhs => rw [← List.map_get_finRange bs, List.filter_map, List.map_map]
    rfl
  rw [hr]
  apply congrArg (fun f => List.filterMap f (List.finRange bs.length))
  funext i
  by_cases hi : (clip L (bs.get i).2.1).Nonempty
  · simp only [hi, ↓reduceDIte, ↓reduceIte, Option.map_some]
  · simp only [hi, ↓reduceDIte, ↓reduceIte, Option.map_none]

theorem pairwise_of_ne {α β : Type*} {l : List α} (hl : l.Nodup) (f : α → β) {R : β → β → Prop}
    (h : ∀ a b, a ≠ b → R (f a) (f b)) : (l.map f).Pairwise R := by
  rw [List.pairwise_map]
  exact hl.imp fun hne => h _ _ hne

/-! ## The gates stored by `𝔚` -/

theorem setGates_cons (W : WPar) (ω : Disorder) (o : ℤ) (Z : GState L) (gt : PP.Iv → ℝ × ℝ)
    (q : PP.Iv × PP.Iv × PP.Iv) (bs : List (PP.Iv × PP.Iv × PP.Iv)) :
    setGates W ω o Z gt (q :: bs) =
      setGates W ω o Z (Function.update gt q.2.1 (birthGate W ω o Z q)) bs := rfl

/-- A key that no birth of the clock writes keeps its gate. -/
theorem setGates_apply (W : WPar) (ω : Disorder) (o : ℤ) (Z : GState L) :
    ∀ (bs : List (PP.Iv × PP.Iv × PP.Iv)) (gt : PP.Iv → ℝ × ℝ) (x : PP.Iv),
      (∀ q ∈ bs, q.2.1 ≠ x) → setGates W ω o Z gt bs x = gt x := by
  intro bs
  induction bs with
  | nil => intro _ _ _; rfl
  | cons q bs ih =>
    intro gt x hx
    rw [setGates_cons, ih _ x fun q' hq' => hx q' (List.mem_cons_of_mem _ hq'),
      Function.update_of_ne (hx q List.mem_cons_self).symm]

/-- The gate stored for a birth is its own when no other birth of the clock has its `B`. -/
theorem setGates_at (W : WPar) (ω : Disorder) (o : ℤ) (Z : GState L) :
    ∀ (bs : List (PP.Iv × PP.Iv × PP.Iv)) (gt : PP.Iv → ℝ × ℝ) (q : PP.Iv × PP.Iv × PP.Iv),
      q ∈ bs → (∀ q' ∈ bs, q'.2.1 = q.2.1 → q' = q) →
        setGates W ω o Z gt bs q.2.1 = birthGate W ω o Z q := by
  intro bs
  induction bs with
  | nil => intro _ _ hq; exact absurd hq List.not_mem_nil
  | cons q0 bs ih =>
    intro gt q hq hu
    rw [setGates_cons]
    by_cases hq' : q ∈ bs
    · exact ih _ q hq' fun q' hq'' => hu q' (List.mem_cons_of_mem _ hq'')
    · have hq0 : q = q0 := by
        rcases List.mem_cons.mp hq with h | h
        · exact h
        · exact absurd h hq'
      subst hq0
      rw [setGates_apply W ω o Z bs _ q.2.1 fun q' hq'' e => hq' (hu q' (List.mem_cons_of_mem _ hq'') e
        ▸ hq''), Function.update_self]

/-! ## The cores of the register after the commits of a clock -/

theorem commitBs_cons (c : PP.StepCfg) (F : PP.Reg) (q : PP.Iv × PP.Iv × PP.Iv)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) :
    commitBs c F (q :: bs) = commitBs c (F.commitOne c q.1 q.2.1 q.2.2) bs := rfl

/-- The new core of a birth. -/
def newCore (c : PP.StepCfg) (q : PP.Iv × PP.Iv × PP.Iv) : PP.Core := ⟨q.2.1, c.a, q.2.2⟩

/-- **The cores after the commits of a clock**: the old cores inside no committed `B`, then the new
cores in the order of the clock (no committed `B` lies in a later one). -/
theorem commitBs_cores (c : PP.StepCfg) : ∀ (bs : List (PP.Iv × PP.Iv × PP.Iv)) (F : PP.Reg),
    bs.Pairwise (fun q q' => ¬ q.2.1.Sub q'.2.1) →
    (commitBs c F bs).cores =
      F.cores.filter (fun Pc => bs.all fun q => !decide (Pc.iv.Sub q.2.1)) ++ bs.map (newCore c) := by
  intro bs
  induction bs with
  | nil => intro F _; simp [commitBs_nil]
  | cons q bs ih =>
    intro F hp
    rw [List.pairwise_cons] at hp
    rw [commitBs_cons, ih _ hp.2]
    have e1 : (F.commitOne c q.1 q.2.1 q.2.2).cores =
        F.cores.filter (fun P => !decide (P.iv.Sub q.2.1)) ++ [newCore c q] := rfl
    rw [e1, List.filter_append, List.filter_filter, List.append_assoc, List.map_cons]
    have e2 : [newCore c q].filter (fun Pc => bs.all fun q' => !decide (Pc.iv.Sub q'.2.1)) =
        [newCore c q] := by
      rw [List.filter_singleton]
      have : (bs.all fun q' => !decide ((newCore c q).iv.Sub q'.2.1)) = true := by
        rw [List.all_eq_true]
        intro q' hq'
        rw [Bool.not_eq_true', decide_eq_false_iff_not]
        exact hp.1 q' hq'
      rw [this]
      rfl
    rw [e2]
    have e3 : F.cores.filter (fun Pc => (bs.all fun q' => !decide (Pc.iv.Sub q'.2.1)) &&
        !decide (Pc.iv.Sub q.2.1)) =
        F.cores.filter (fun Pc => (q :: bs).all fun q' => !decide (Pc.iv.Sub q'.2.1)) := by
      apply List.filter_congr
      intro Pc _
      rw [List.all_cons, Bool.and_comm]
    rw [e3]
    rfl

end I1TStepAux
