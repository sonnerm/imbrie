import imbrie.RPDefs

/-! # All low pending records of an origin survive together until retirement

At a pending word the grade of the word can be much larger than the grade
of its seed. A condition on the whole origin, pulled back through the pass
and step, controls each such seed independently of the grade of the word.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX PX.PW PX.RP

namespace QATail.Seed

variable {L : ℕ} {K : Finset (Fin L)} {c m : ℕ} {P : Params} {Y : GState L}

def Clear (K : Finset (Fin L)) (m : ℕ) (Y : GState L) (q : Y.st.pend.idx) : Prop :=
  ∀ p, Y.orig p = Y.orig q → (Y.st.pend.entry p).grade < m →
    Disjoint K (Y.st.part.phys (Y.st.pend.entry p).base)

theorem Clear.self {q : Y.st.pend.idx} (h : Clear K m Y q)
    (low : (Y.st.pend.entry q).grade < m) :
    Disjoint K (Y.st.part.phys (Y.st.pend.entry q).base) :=
  h q rfl low

theorem Clear.old {q : Y.st.pend.idx}
    (h : Clear K m (gpassZ P Y) (.inl (.inl q))) : Clear K m Y q := by
  intro p eq hl
  apply h (.inl (.inl p)) _ hl
  exact congrArg Sum.inl eq

theorem Clear.word {w : _}
    (h : Clear K m (gpassZ P Y) (.inl (.inr (.inr (.inr w))))) :
    Clear K m Y w.seed := Clear.old h

def Retired (K : Finset (Fin L)) (m : ℕ) {Y : GState L} (g : GData Y) : Prop :=
  ∀ q, g.ret (Y.orig q) = true → (Y.st.pend.entry q).grade < m →
    Disjoint K (Y.st.part.phys (Y.st.pend.entry q).base)

theorem Retired.rel {g : GData Y} (hg : IsGated P g) (hr : Retired K m g) (q : g.Rel) :
    Clear K m Y q.1 := by
  intro p eq
  apply hr p
  rw [eq]
  exact (hg.rel q.1 q.2.2).1

theorem Retired.stay {g : GData Y} (hg : IsGated P g) (hr : Retired K m g) (q : g.Stay)
    (h : Clear K m g.out q) : Clear K m Y q.1 := by
  intro p eq low
  cases he : g.ret (Y.orig p) with
  | true => exact hr p he low
  | false =>
    have hu : g.asgQ p = none := by
      cases ha : g.asgQ p with
      | none => rfl
      | some t =>
        have hret := (hg.asg p t ha).1
        rw [he] at hret
        cases hret
    have hn : g.rel p = false := by
      cases ha : g.rel p with
      | false => rfl
      | true =>
        have hret := (hg.rel p ha).1
        rw [he] at hret
        cases hret
    let r : g.Stay := ⟨p, hu, hn⟩
    exact (h r (congrArg g.omap eq) low).mono_right
      (Partition.phys_subset_rebook Y.st.part g.part _)

end QATail.Seed
