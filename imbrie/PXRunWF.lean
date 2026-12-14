import imbrie.PXSkelRun
import imbrie.PXHist
import imbrie.PXHistFlags
import imbrie.PXNormJ9
import imbrie.PXInvStrong9

/-! # PX · the joint induction (T1 ⇄ T3): `WellFormed ∧ Hist` at every clock of a run

* `inter_wf`: one weak pass maps a well-formed state with history (graded finite, no pending)
  to a well-formed intermediate state (`InterWF`), from the frozen weak items.
* `strong_j8'`: (J8) for the output of a strong step: the table clause from (S1), (S3); the
  budget clause is a hypothesis here (it is proved at the next clock by `hist_budget`).
* `step_wf`: one clock (weak pass, strong step) maps `WellFormed ∧ Hist` to the parts of
  `WellFormed` other than (J8).budget and (J10), and `Hist`.
* `NRun.wellFormed'`: for a forced neutral run whose strong steps satisfy `FlagOk`;
  `Run.wellFormed'` for `Run`.

The induction consumes the per-pass items only through their statements (`weak_*`, `strong_*`,
`weak_hist`, `strong_hist`, `j10_succ`, `hist_budget`): nothing of `Weak.*` is unfolded here.

`Clears` (forced births) is used, and cannot be dropped with the present definitions: the frozen
weak items (`weak_j0`, `weak_j2`, `weak_j5`, `weak_j6'`, `weak_j9'`) take `X.NoPending` for the
input of the pass, and `pendW` carries an old pending record conjugated whole by `exp Â` (D4).
For that record (J2).pend (support in `I(B_q)`) and (J5).pend after the pass would need a clause
saying that the accepted shells do not reach out of `B_q` (or commute with `F_q`), which neither
`WellFormed` nor `Hist` has. Along an `NRun`, `NoPending (st (k+1))` is exactly `Clears (step k)`. -/

noncomputable section
open scoped Classical

namespace PX

open ImbrieModel

variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

/-- **One weak pass** gives a well-formed intermediate state. -/
theorem inter_wf (θ0 : ℝ) {X : State L} (hP : P.Valid) (hS : P.Small θ0) (hC : 0 ≤ P.Cinvt)
    (hω : AJGood.UnitBox ω) (hX : WellFormed P ω o X) (hH : Hist P ω o X)
    (hG : X.GradedFinite) (hQ : X.NoPending) : InterWF P ω o (Weak.out P X) where
  j0 := weak_j0 P ω o hP hω hX hG hQ
  j1 := weak_j1 P ω o hP hω hX hG hQ
  j2 := weak_j2 P ω o hP hω hX hG hQ
  j3ord := weak_j3ord P ω o hP hω hX hG hQ
  j3pos := weak_j3pos P ω o hP hω hX hG hQ
  j4ord := weak_j4ord P ω o hP hω hX hG hQ
  j4pos := weak_j4pos P ω o hP hω hX hG hQ
  j5 := weak_j5 P ω o hP hω hX hG hQ
  j6 := weak_j6' P ω o hP hω hX hG hQ θ0 hS hH hC
  j7 := weak_j7 P ω o hP hω hX hG hQ
  j8 := weak_j8 P ω o hP hω hX hG hQ
  j9 := weak_j9' P ω o hP hω hX hG hQ θ0 hS

/-- (J8).table for the output of a strong step: old tables are rebooked on the coarse cell
containing their cell (S1); new tables by (S3). -/
theorem strong_j8_table {I : Inter L} (s : StrongData I) (hs : IsStrong s) (h8 : J8 P I.st) :
    ∀ j K ρ, (s.out.atom j).kind = .table K ρ → ∃ c, (s.out.atom j).book = {c} ∧
      MFI.SupportedOn (s.out.part.cell c) (s.out.atom j).op ∧ K ⊆ s.out.part.cell c := by
  rintro (⟨j, hj⟩ | τ) K ρ h
  · obtain ⟨c, hc, hsupp, hK⟩ := h8.table j K ρ h
    obtain ⟨c', hc'⟩ := hs.coarsen c
    refine ⟨c', ?_, hsupp.mono hc', hK.trans hc'⟩
    show I.st.part.rebook s.part (I.st.atom j).book = {c'}
    rw [hc]
    exact I.st.part.rebook_eq_singleton (Finset.singleton_nonempty c)
      (by rw [Partition.phys_singleton]; exact hc')
  · change AtomKind.table _ _ = AtomKind.table K ρ at h
    cases h
    exact ⟨s.tCell τ, rfl, hs.supp τ, hs.core τ⟩

/-- **The parts of `WellFormed` that one clock produces directly**: every clause except
(J8).budget and (J10), which need the inventory at the new clock and come last. -/
structure WFpre (X : State L) : Prop where
  j0 : J0 ω o X
  j1 : J1 X
  j2 : J2 X
  j3 : J3 P X
  j4 : J4 P X
  j5 : J5 X
  j6 : J6 P X
  j7 : J7 P X
  j8t : ∀ j K ρ, (X.atom j).kind = .table K ρ → ∃ c, (X.atom j).book = {c} ∧
    MFI.SupportedOn (X.part.cell c) (X.atom j).op ∧ K ⊆ X.part.cell c
  j9 : J9 P ω o X

/-- **One clock**: weak pass, then a clearing strong step with `FlagOk`. -/
theorem step_wf (θ0 : ℝ) {X : State L} (hP : P.Valid) (hS : P.Small θ0) (hC : 0 ≤ P.Cinvt)
    (hω : AJGood.UnitBox ω) (hX : WellFormed P ω o X) (hH : Hist P ω o X)
    (hG : X.GradedFinite) (hQ : X.NoPending) (s : StrongData (Weak.out P X)) (hs : IsStrong s)
    (hc : s.Clears) (hf : FlagOk s) :
    WFpre P ω o s.out ∧ Hist P ω o s.out := by
  have hI := inter_wf P ω o θ0 hP hS hC hω hX hH hG hQ
  have hW : SeedShape P (Weak.out P X) :=
    weak_seedShape P X fun _ _ _ ht => (T2c' P hX.j2 hX.j3 ht).2
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact strong_j0 P ω o s hP hI hs hc
  · exact strong_j1' s hI.j1 hs hf
  · exact strong_j2 P ω o s hP hI hs hc
  · exact strong_j3' P ω o s hP hI hs hW
  · exact strong_j4 P ω o s hP hI hs hc
  · exact strong_j5 P ω o s hP hI hs hc
  · exact strong_j6 P ω o s hP hI hs hc
  · exact strong_j7 P ω o s hP hI hs hc
  · exact strong_j8_table P s hs hI.j8
  · exact strong_j9_neutral P ω o s hP hI hs
  · exact strong_hist P ω o s hs hI.j0 hI.j2 hI.j6 hI.j7 hI.j8 (weak_hist P ω o hX.j2 hH)

namespace NRun
variable {P ω o}

/-- **The joint induction**, strong form: `WellFormed ∧ Hist` at every clock `≤ n`. -/
theorem wellFormed_upTo (R : NRun P ω o L) (θ0 : ℝ) (K : Count.Consts) (hP : P.Valid)
    (ha0 : P.a 0 = 1) (hS : P.Small θ0) (hK : P.Compat K) (hω : AJGood.UnitBox ω) (hF : R.Forced)
    (hflag : ∀ k, FlagOk (R.step k)) (n : ℕ) :
    ∀ i ≤ n, WellFormed P ω o (R.st i) ∧ Hist P ω o (R.st i) := by
  have hC : 0 ≤ P.Cinvt := hK.cinvt_nonneg
  induction n with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [R.init]
    exact ⟨init_wellFormed P ω o hP ha0 hω L R.plus, init_hist P ω o L R.plus⟩
  | succ n ih =>
    intro i hi
    rcases Nat.lt_or_ge i (n + 1) with h | h
    · exact ih i (by omega)
    obtain rfl : i = n + 1 := by omega
    have hn := ih n le_rfl
    have hpre : WFpre P ω o (R.st (n + 1)) ∧ Hist P ω o (R.st (n + 1)) := by
      rw [R.next n]
      exact step_wf P ω o θ0 hP hS hC hω hn.1 hn.2 (R.gradedFinite n) (hF.noPending n)
        (R.step n) (R.strong n) (hF n) (hflag n)
    obtain ⟨w, hH'⟩ := hpre
    have h10 : J10 P (R.st (n + 1)) :=
      R.j10_succ K θ0 hP ha0 hS hK n (fun i hi => (ih i hi).1) (fun i hi => (ih i hi).2) w.j0
    refine ⟨⟨w.j0, w.j1, w.j2, w.j3, w.j4, w.j5, w.j6, w.j7, ⟨w.j8t, ?_⟩, w.j9, h10⟩, hH'⟩
    exact hist_budget P ω o θ0 hP hS hC hω w.j0 h10 hH'

/-- **`Run.wellFormed'` for a forced neutral run.** -/
theorem wellFormed' (R : NRun P ω o L) (θ0 : ℝ) (K : Count.Consts) (hP : P.Valid)
    (ha0 : P.a 0 = 1) (hS : P.Small θ0) (hK : P.Compat K) (hω : AJGood.UnitBox ω) (hF : R.Forced)
    (hflag : ∀ k, FlagOk (R.step k)) (k : ℕ) :
    WellFormed P ω o (R.st k) ∧ Hist P ω o (R.st k) :=
  R.wellFormed_upTo θ0 K hP ha0 hS hK hω hF hflag k k le_rfl

end NRun

variable {P ω o} in
/-- **T1 along a run** (`Run.wellFormed` with the flag clause): every state of a run whose strong
steps satisfy `FlagOk` is well formed and has a history. -/
theorem Run.wellFormed' {L : ℕ} (R : Run P ω o L) (θ0 : ℝ) (K : Count.Consts) (hP : P.Valid)
    (ha0 : P.a 0 = 1) (hS : P.Small θ0) (hK : P.Compat K) (hω : AJGood.UnitBox ω)
    (hflag : ∀ k, FlagOk (R.step k)) (k : ℕ) :
    WellFormed P ω o (R.st k) ∧ Hist P ω o (R.st k) :=
  R.toNRun.wellFormed' θ0 K hP ha0 hS hK hω R.toNRun_forced hflag k

end PX
