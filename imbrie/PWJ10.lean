import imbrie.PWStep
import imbrie.PWWeakPres
import imbrie.PWJ10Pass

/-! # PW · the inventory `J10G` along a gated run, one clock at a time (T3′)

`pending_inventory.md` §3, 6.1: (J10) alone is not carried across a gated step by an argument
at one clock (a release moves pending weight into the ordinary ledger), so the induction runs on
`J10G` = (J10) + (ord⁺) + (res⁺).

* `ginit_j10G` (proved): the initial state.
* `gweak_j10G` (**OPEN**, batch C-c): the pass, `J10G` at clock `k` ⇒ `J10GI` (constants
  `D_k = Dprev (k+1)`, floor `b_k`). Route: `gskel` (`PWCountLink`) and `GPass.out_le`
  (`PWCount`) with `D = Dprev k`, `θ = P.θc θ0`, `K' = K.crowd (c2 θ)`; then
  `Dnext K' (Dprev k) a′_k ≤ Dprev (k+1)` (`Count.Cinvt K' ≤ P.Cinvt`,
  `Params.Compat.cinvt_crowd`), as in `NRun.j10_succ` (PXSkelRun).
* `gstrong_j10G` (proved): the step, `J10GI` ⇒ `J10G` of the output. No weight is created; a
  released record moves from the pending words to the ordinary ledger (grade `≥ b > n_o` by (Of)
  at floor `b`); staying records keep weight, anchor, grade and origin grade (`origin'`); the
  registers are copied; the clock is `k + 1`, so `Dprev (k+1)` and the floor `a_{k+1} = b_k`. -/

set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators Classical

namespace PX.PW

open MBL ImbrieModel

variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

/-- **The initial state has `J10G`** (no pending record; `N^R = 0`). -/
theorem ginit_j10G (hP : P.Valid) (ha0 : P.a 0 = 1) (hω : AJGood.UnitBox ω) (L : ℕ)
    (plus : Config L) : J10G P (ginit P ω o L plus) := by
  have hwf := init_wellFormed P ω o hP ha0 hω L plus
  have : IsEmpty (ginit P ω o L plus).st.pend.idx := inferInstanceAs (IsEmpty Empty)
  refine ⟨hwf.j10, fun y p s t hs _ => ?_, fun y p _ => ?_⟩
  · have ht : t = ∅ := Finset.eq_empty_of_isEmpty t
    rw [ht, Finset.sum_empty, add_zero]
    exact hwf.j10.ord y p s hs
  · show (0 : ℝ) ≤ _
    exact pow_nonneg (Dprev_nonneg P _) p

/-- **C-c (OPEN) the pass carries the inventory** (`pending_inventory.md` 6.1, `gweak_j10G`). -/
theorem gweak_j10G (θ0 : ℝ) (K : Count.Consts) (hP : P.Valid) (hS : P.Small θ0)
    (hK : P.Compat K) {Y : GState L} (hX : WellFormed P ω o Y.st) (hH : GHist P ω o Y.st)
    (hpw : PendWF P Y) (hG : Y.st.GradedFinite) (hJ : J10G P Y) : J10GI P (gpass P Y) :=
  J10Pass.gweak_j10G P ω o θ0 K hP hS hK hX hH hpw hG hJ

/-- **The step carries the inventory** (proved). -/
theorem gstrong_j10G {Z : GState L} (g : GData Z) (hg : IsGated P g) (hJ : J10GI P Z)
    (hofl : OFloor Z (P.b Z.st.k)) (hlive : ∀ q, Z.geo.live (Z.orig q) = true) :
    J10G P g.out := by
  have hordw : ∀ (y : Fin L) (p : ℕ) (s : Finset (Z.st.ord.idx ⊕ g.Rel)) (t : Finset g.Stay),
      (∀ i ∈ s, (g.out.st.ord.entry i).anchor = y ∧ (g.out.st.ord.entry i).grade = p) →
      (∀ q ∈ t, (g.out.st.pend.entry q).anchor = y ∧ (g.out.st.pend.entry q).grade = p ∧
        (g.out.ori q).n < p) →
      ∑ i ∈ s, (g.out.st.ord.entry i).weight + ∑ q ∈ t, (g.out.st.pend.entry q).weight ≤
        P.Dprev g.out.st.k ^ p := by
    intro y p s t hs ht
    let e1 : g.Rel ↪ Z.st.pend.idx := ⟨fun r => r.1, Subtype.val_injective⟩
    let e2 : g.Stay ↪ Z.st.pend.idx := ⟨fun r => r.1, Subtype.val_injective⟩
    have hdisj : Disjoint (s.toRight.map e1) (t.map e2) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      obtain ⟨r, -, rfl⟩ := Finset.mem_map.1 h1
      obtain ⟨r', -, e⟩ := Finset.mem_map.1 h2
      have h3 : g.rel r'.1 = false := r'.2.2
      have h4 : g.rel r.1 = true := r.2.2
      have : r'.1 = r.1 := e
      rw [this] at h3
      rw [h3] at h4
      exact absurd h4 (by simp)
    have hsum : ∑ i ∈ s, (g.out.st.ord.entry i).weight + ∑ q ∈ t, (g.out.st.pend.entry q).weight =
        ∑ i ∈ s.toLeft, (Z.st.ord.entry i).weight +
          ∑ q ∈ s.toRight.map e1 ∪ t.map e2, (Z.st.pend.entry q).weight := by
      rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight, Finset.sum_union hdisj,
        Finset.sum_map, Finset.sum_map, add_assoc]
      rfl
    rw [hsum]
    refine hJ.ordw y p _ _ (fun i hi => hs _ (Finset.mem_toLeft.1 hi)) ?_
    intro q hq
    rcases Finset.mem_union.1 hq with h | h
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 h
      have h1 := hs _ (Finset.mem_toRight.1 hr)
      have h2 := hg.rel r.1 r.2.2
      refine ⟨h1.1, h1.2, ?_⟩
      have h3 : (Z.st.pend.entry r.1).grade = p := h1.2
      have := hofl (Z.orig r.1) (hlive r.1)
      exact lt_of_lt_of_le this (h3 ▸ h2.2.1)
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 h
      obtain ⟨h1, h2, h3⟩ := ht r hr
      refine ⟨h1, h2, ?_⟩
      have : (g.out.ori r).n = (Z.ori r.1).n := by
        show (g.geo'.origin (g.omap (Z.orig r.1))).n = _
        rw [hg.origin']; rfl
      show (Z.ori r.1).n < p
      rw [← this]; exact h3
  refine ⟨⟨fun y p s hs => ?_, hJ.Npos, hJ.Nres⟩, hordw, hJ.resHi⟩
  have := hordw y p s ∅ hs (fun q hq => absurd hq (Finset.notMem_empty q))
  rwa [Finset.sum_empty, add_zero] at this

/-- **T3′, one clock** (restated 2026-12-06): `J10G` at clock `n+1` of a gated run from the
invariants at clock `n` alone. -/
theorem GRun.j10G_succ {R : GRun P ω o L} (θ0 : ℝ) (K : Count.Consts) (hP : P.Valid)
    (hS : P.Small θ0) (hK : P.Compat K) (n : ℕ) (hX : WellFormed P ω o (R.st n).st)
    (hH : GHist P ω o (R.st n).st) (hpw : PendWF P (R.st n)) (hG : (R.st n).st.GradedFinite)
    (hJ : J10G P (R.st n)) : J10G P (R.st (n + 1)) := by
  rw [R.next n]
  exact gstrong_j10G P (R.step n) (R.gated n)
    (gweak_j10G P ω o θ0 K hP hS hK hX hH hpw hG hJ) (gweak_ofl P hP hpw.ofl)
    (gweak_live P hpw.o.live)

end PX.PW
