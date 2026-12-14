import imbrie.QAGaugeSee
import imbrie.QAGaugeG5

/-! # A positive atom keeps the support of its original promotion

Each surviving positive atom is passed through unchanged even when
its booking expands. At the reference sample its operator is supported
on the original interval I₀. For the second sample it suffices to prove
the same relative to the changed sites, only at short promotions.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW

namespace QAGauge

section Orig
variable {L : ℕ} {V : Finset (Fin L)} {Y : GState L}

def Original (V : Finset (Fin L)) (Y : GState L) : Prop :=
  ∀ j p s α I, (Y.st.atom j).kind = .pos p s α I → MFI.SupportedOn (I ∪ Vᶜ) (Y.st.atom j).op

def SplitNear (V : Finset (Fin L)) (par : I1FRun.Params) (U : I1WRun.WPar) (w : I1WRun.WSt L) : Prop :=
  let π := I1WTRun.compPrimT par U.P w.F w.gt w.Y.st
  ∀ i ∈ FC.short U.P w.Y.st π (I1JPass.IsLongF U.P w.Y.st),
    MFI.SupportedOn (w.Y.st.part.phys (w.Y.st.ord.entry i).book ∪ Vᶜ) (π.gd i)

theorem original_start (P : PX.Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder)
    (o : ℤ) (plus : Config L) : Original V (FC.fstartY P n μ ω o L plus) := by
  rintro (b | i) p s α I hk
  · change AtomKind.bare b = _ at hk
    cases hk
  · have he : (FC.fstartY P n μ ω o L plus).st.part.phys
        ((FC.fstartY P n μ ω o L plus).st.atom (.inr i)).book = I := by
      change AtomKind.pos _ (I1ZDefs.rlo _ i.1.2) _ (SB.buf _) = AtomKind.pos p s α I at hk
      injection hk with h1 h2 h3 h4
      exact (phys_single _).trans h4
    have ha := (QUSup.startS_fstartY_any P n μ ω o L plus).s.pos (.inr i) ⟨p,s,α,I,hk⟩
    exact ha.1.mono (he.subset.trans Finset.subset_union_left)

theorem Original.pass {par : I1FRun.Params} {U : I1WRun.WPar} {w : I1WRun.WSt L}
    (h : Original V w.Y) (hs : SplitNear V par U w) :
    Original V (FC.wPassC par U w) := by
  rintro (j | i) p s α I hk
  · exact h j p s α I hk
  · change AtomKind.pos _ _ _ _ = AtomKind.pos p s α I at hk
    injection hk with h1 h2 h3 h4
    subst I
    exact hs i.1 i.2

theorem Original.step (h : Original V Y) (g : GData Y) (cn : g.tIdx → Bool) :
    Original V (QUO2aRun.outR g cn) := by
  rintro (j | τ) p s α I hk
  · exact h j.1 p s α I hk
  · have he : ((QUO2aRun.outR g cn).st.atom (.inr τ)).kind = .table (g.tCore τ) (g.rho τ) := by
      change (QUO2aRun.outAtom g cn (.inr τ)).kind = _
      unfold QUO2aRun.outAtom
      dsimp only
      cases cn τ <;> rfl
    rw [he] at hk
    cases hk

end Orig

section Copies
variable {ρ : QPFRow.FormalRow} {V : Finset (Fin ρ.L)}

theorem original_run (R : QUO2aRun.Prov ρ.L) (cn : QUO2aRun.TabMode) (y : ρ.κ → ℝ) (k : ℕ)
    (hs : ∀ j < k, SplitNear V ρ.par' (QPFRow.W ρ y) (QPFRow.runG ρ R cn y j)) :
    Original V (QPFRow.runG ρ R cn y k).Y := by
  induction k with
  | zero => exact original_start _ _ _ _ _ _
  | succ k ih =>
    let a := QPFRow.runG ρ R cn y k
    let bs := I1OpRun.birthsAt ρ.hist k
    let Z := FC.wPassC ρ.par' (QPFRow.W ρ y) a
    have hp : Original V Z := (ih (fun j hj => hs j (Nat.lt_succ_of_lt hj))).pass (hs k (by omega))
    exact hp.step (QUO2aRun.stepDataT (QPFRow.W ρ y).P Z (QUP3.regAt (QPFRow.W ρ y) bs a) bs
      (fun i => R k (bs.get i) Z)) (fun τ => cn k (bs.get τ.1))

end Copies

section Visible
variable {L : ℕ} {Y Y' : GState L} {T : QPT2Cat.T2Par} {F : QPRun.RuleFam} {γ : ℝ}
  {e : CD.Key} {c : QPT2Cat.T2Class} {sp : ℕ → ℝ} {h : QPT2Cat.KRow}

theorem visible_original (E : I1RLDefs.LocIso (QUNear.UL L) Y Y')
    (hx : Original (affectedSites L h) Y) (hy : Original (affectedSites L h) Y')
    {j : Y.st.aIdx} (hj : j ∈ visiblePos (QRM12N.rowC T F γ sp L e c h) E)
    {p : ℕ} {s : Fin L} {α : ℝ} {I : Finset (Fin L)}
    (hk : (Y.st.atom j).kind = .pos p s α I) :
    ¬ Disjoint I (affectedSites L h) := by
  obtain ⟨_,_,hv⟩ := Finset.mem_filter.1 hj
  intro hd
  apply hv
  have ha : ∀ i ∈ I ∪ (affectedSites L h)ᶜ, QPT2Cat.lab h.z h.I Y.st.plus i = QPT2Cat.lab h.z' h.I Y.st.plus i := by
    intro i hi
    by_contra hne
    have hmem : i ∈ affectedSites L h := Finset.mem_filter.2 ⟨Finset.mem_univ _,affected hne⟩
    rcases Finset.mem_union.1 hi with hi | hi
    · exact Finset.disjoint_left.1 hd hi hmem
    · exact Finset.mem_compl.1 hi hmem
  have hk' : (Y'.st.atom (QUNear.eaU E j)).kind = .pos p s α I := by
    have he : I1ZDefs.eraseρ (Y'.st.atom (QUNear.eaU E j)).kind = I1ZDefs.eraseρ (Y.st.atom j).kind :=
      E.ea_kind ⟨j,Finset.subset_univ _⟩
    rw [hk] at he
    cases he' : (Y'.st.atom (QUNear.eaU E j)).kind <;> rw [he'] at he <;> simp [I1ZDefs.eraseρ] at he ⊢
    exact he
  have h1 := CrowdedRun.diagonal_reads (hx _ _ _ _ _ hk) _ _ ha
  have h2 := CrowdedRun.diagonal_reads (hy _ _ _ _ _ hk') _ _ ha
  exact (sub_eq_zero.2 (congrArg Complex.re h2)).trans (sub_eq_zero.2 (congrArg Complex.re h1)).symm

end Visible
end QAGauge
