import imbrie.QAEncoderBilling

/-! # Low pending seeds draw on the retirement birth

At a release, every smaller pending record of the same origin must
have been assigned. Its entire base is inside a new table cell.
Along a stay such records persist and keep their origin. This lets
the same birth payment follow even a short pending seed through an
arbitrarily long word.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset ImbrieModel PX PX.PW PX.RP

namespace QAEncoder.Fees
variable {L : ℕ} {f : Frame L} {p : Launch.Path} {k m : ℕ} {P : Params} {Y : GState L} {g : GData Y}

def Pending (f : Frame L) (k m : ℕ) (p : Launch.Path) (Y : GState L) (q : Y.st.pend.idx) : Prop :=
  ∀ a, Y.orig a = Y.orig q → (Y.st.pend.entry a).grade < m →
    ∀ x ∈ Y.st.part.phys (Y.st.pend.entry a).base, Born f p k x

theorem Pending.weaken {q : Y.st.pend.idx} {s n : ℕ}
    (h : Pending f k m p Y q) (hs : s ≤ k) (hn : n ≤ m) : Pending f s n p Y q := by
  intro a ha hl x hx
  obtain ⟨t,ht,hj,hh,hx⟩ := h a ha (hl.trans_le hn) x hx
  exact ⟨t,hs.trans ht,hj,hh,hx⟩

theorem Pending.down {q : Y.st.pend.idx} (h : Pending f k m p Y q) :
    Pending f k m (p ++ [0]) Y q := by
  intro a ha hl x hx
  obtain ⟨t,ht,hj,hh,hx⟩ := h a ha hl x hx
  exact ⟨t,ht,hj,hh.zero,hx⟩

theorem Pending.word {q : Y.st.pend.idx}
    (h : Pending f k m p (gpassZ P Y) (.inl (.inl q))) :
    Pending f k m p Y q := by
  intro a ha hl
  exact h (.inl (.inl a)) (congrArg Sum.inl ha) hl

theorem Pending.stay (hg : IsGated P g) (q : g.Stay)
    (h : Pending f k m p g.out q) : Pending f k m p Y q.1 := by
  have hr : g.ret (Y.orig q.1) = false := by
    by_contra! hn
    rcases hg.whole q.1 (Bool.eq_true_of_not_eq_false hn) with ha | ha
    · simp [q.2.1] at ha
    · exact Bool.false_ne_true (q.2.2.symm.trans ha)
  intro a ha hl x hx
  have hs : g.ret (Y.orig a) = false := ha.symm ▸ hr
  have hu : g.asgQ a = none := by
    cases he : g.asgQ a with
    | none => rfl
    | some t => exact (Bool.false_ne_true (hs.symm.trans (hg.asg a t he).1)).elim
  have hn : g.rel a = false := by
    cases he : g.rel a with
    | false => rfl
    | true => exact (Bool.false_ne_true (hs.symm.trans (hg.rel a he).1)).elim
  let r : g.Stay := ⟨a,hu,hn⟩
  exact h r (congrArg g.omap ha) hl x (Partition.phys_subset_rebook Y.st.part g.part _ hx)

def New (g : GData Y) (N : Finset (Fin L)) : Prop :=
  ∀ t, g.part.cell (g.tCell t) ⊆ N

theorem Pending.release (hg : IsGated P g) (hn : New g (f.N k))
    (q : g.Rel) (hj : k < f.j) (hh : Age.High f.τ p (k+1)) :
    Pending f k (P.b Y.st.k) p Y q.1 := by
  have hr := (hg.rel q.1 q.2.2).1
  intro a ha hl x hx
  rw [← ha] at hr
  rcases hg.whole a hr with hu | hu
  · obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp hu
    exact ⟨k,le_rfl,hj,hh,hn t (hg.strong.locQ a t ht hx)⟩
  · exact (hl.not_ge (hg.rel a hu).2.1).elim

theorem new_run (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L k : ℕ) :
    New (safeDataZ (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
      (F.runAt γ ω L k).1 (F.runAt γ ω L k).2) (QPBXEncF.newCells F γ ω L k) := by
  unfold safeDataZ QPBXEncF.newCells
  generalize (F.runAt γ ω L k).1 = Y
  generalize (F.runAt γ ω L k).2 = R
  split
  · intro t x hx
    exact mem_biUnion.mpr ⟨t,mem_univ _,hx⟩
  · intro t
    exact (show Empty from t).elim

end QAEncoder.Fees
