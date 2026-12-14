import imbrie.PWNormR
import imbrie.PXInvGF
import imbrie.PXNormJ9

/-! # PW · the weak pass W10′ preserves the invariants (frozen statements, `PW_workorder.md` §2)

Input: a well-formed state `X` with history, graded finite, **with any pending stock** (no
`NoPending`); for the pending clauses a `GState` `Y` with `Y.st = X`. Output: `wstate P X`, the
intermediate state of W10′, and `gpass P Y`.

The items mirror the PX items `weak_j*` (which assume `NoPending`); the proofs of those are the
model. Status per item in `PW_workorder.md` §2. `gweak_inter` assembles them into `InterWF` of
`(gpass P Y).inter` (proved here from the items). -/

set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset

namespace PX.PW

open MBL ImbrieModel

variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)


/-! ## Helpers -/

theorem meeting_phys (Pt : Partition L) (B : Finset (Fin Pt.n)) : Pt.meeting (Pt.phys B) = B := by
  ext c
  simp only [Partition.meeting, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy⟩
    rw [Finset.mem_inter] at hy
    have h1 := Pt.mem_phys.1 hy.2
    rwa [Pt.cellOf_eq hy.1] at h1
  · intro hc
    obtain ⟨y, hy⟩ := Pt.cell_nonempty c
    exact ⟨y, Finset.mem_inter.2 ⟨hy, Pt.cell_subset_phys hc hy⟩⟩

theorem rword_sBook {X : State L} (w : RWord P X) :
    Weak.sBook P X w.1.2.1.1 = Weak.base X w.1.2.1.1.1.1 := by
  obtain ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hw⟩⟩, hk⟩ := w
  cases κ <;> simp [OrdKind] at hk <;> rfl

theorem oword_kind {X : State L} (w : OWord P X) :
    w.1.2.1.1.1.2 ≠ .res ∧ w.1.2.1.1.1.2 ≠ .long := by
  obtain ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hw⟩⟩, hk⟩ := w
  cases κ <;> simp [OrdKind] at hk ⊢

section H
variable {X : State L} (hP : P.Valid) (hX : WellFormed P ω o X)
include hP hX

theorem base_card' (i : X.ord.idx) (hi : i ∈ Weak.sel P X) :
    (Weak.base X i).card ≤ 10 * P.s * (X.ord.entry i).grade := by
  have h1 := WeakA.layer_booking P ω o hP hX hi (hX.j2.ord i).2.2
  have h2 := WeakA.layer_booking P ω o hP hX hi h1.1
  have h3 := hX.j3.ord i
  unfold Weak.base
  have h4 : 10 * P.s * (X.ord.entry i).grade = 10 * (P.s * (X.ord.entry i).grade) := by ring
  rw [h4]
  generalize P.s * (X.ord.entry i).grade = N at *
  omega

theorem shellBook_card {m : ℕ} (w : Fin m → Weak.AccIx P X) :
    (univ.biUnion fun i => Weak.tBook X (w i).1.1 (w i).1.2).card ≤
      P.s * ∑ i, Weak.tGrade P X (w i).1.1 (w i).1.2 := by
  rw [Finset.mul_sum]
  exact Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun i _ => (WeakB.tBook_facts hP hX (w i)).2)

end H

/-- Per-grade finiteness makes every `resW` series summable (finite support), so the `∑'` in
`RawLedger.Good.resReg` and in `wstate.Nres` are finite sums, not the `0` of a divergent
series. -/
theorem resW_summable_of_pendGF {n : ℕ} {Q : PLedger L n}
    (h : ∀ p, Set.Finite {q | (Q.entry q).grade = p}) (y : Fin L) (p : ℕ) :
    Summable fun q => (Q.entry q).resW y p := by
  refine summable_of_hasFiniteSupport ((h p).subset ?_)
  intro q hq
  simp only [Function.mem_support, PRecord.resW, ne_eq, ite_eq_right_iff, not_forall] at hq
  obtain ⟨⟨_, h2⟩, _⟩ := hq
  exact h2

section T1W
variable {X : State L} (hP : P.Valid) (hω : AJGood.UnitBox ω) (hX : WellFormed P ω o X)
  (hG : X.GradedFinite)
include hP hω hX hG

/-- W-1 (J0) after W10′. -/
theorem gweak_j0 : J0 ω o (wstate P X) := by
  have hX0 := hX.j0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (⟨i, hi⟩ | w)
    · exact hX0.ord i
    · refine ⟨WeakA.wOp_herm P ω o hX0 w.1, ?_, WeakA.wWeight_pos P ω o hP hX0 w.1⟩
      change 1 ≤ (X.ord.entry w.1.2.1.1.1.1).grade + ∑ i, Weak.tGrade P X (w.1.2.1.2 i).1.1 (w.1.2.1.2 i).1.2
      have := (hX0.ord w.1.2.1.1.1.1).2.1
      omega
  · rintro (q | i | w | w)
    · exact hX0.pend q
    · refine ⟨WeakA.R_herm P ω o hX0 i.1, (hX0.ord i.1).2.1, WeakA.Rweight_pos P ω o hP hX0 i.1, ?_⟩
      exact WeakB.book_sub_base i.1
    · refine ⟨WeakA.wOp_herm P ω o hX0 w.1, ?_, WeakA.wWeight_pos P ω o hP hX0 w.1, subset_rfl⟩
      change 1 ≤ (X.ord.entry w.1.2.1.1.1.1).grade + ∑ i, Weak.tGrade P X (w.1.2.1.2 i).1.1 (w.1.2.1.2 i).1.2
      have := (hX0.ord w.1.2.1.1.1.1).2.1
      omega
    · obtain ⟨h1, h2, h3, -⟩ := hX0.pend w.seed
      refine ⟨?_, ?_, ?_, subset_rfl⟩
      · show star (QWord.op w) = QWord.op w
        unfold QWord.op
        rw [star_smul, Complex.star_def, Complex.conj_ofReal, WeakA.nest_herm P h1]
      · show 1 ≤ (X.pend.entry w.seed).grade + _
        omega
      · show 0 < (2 ^ w.1 / w.1.factorial : ℝ) * (X.pend.entry w.seed).weight * _
        have : 0 < ∏ i, Weak.tWeight P X (w.shells i).1.1 (w.shells i).1.2 :=
          Finset.prod_pos fun i _ => WeakA.tWeight_pos P ω o hP hX0 _ _
        have : (0 : ℝ) < 2 ^ w.1 / w.1.factorial := by positivity
        positivity
  · rintro (j | ⟨i, hi⟩)
    · exact hX0.atom_herm j
    · exact WeakA.pinch_herm (hX0.ord i).1
  · rintro (j | ⟨i, hi⟩) src h
    · exact hX0.bare j src h
    · change AtomKind.pos _ _ _ _ = AtomKind.bare src at h
      cases h
  · rintro (j | ⟨i, hi⟩) p x α I0 h
    · exact hX0.pos j p x α I0 h
    · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at h
      cases h
      exact ⟨(hX0.ord i).2.1, (hX0.ord i).2.2⟩

/-- W-2 (J1): the pass keeps partition, flags and gates. -/
theorem gweak_j1 : J1 (wstate P X) := ⟨hX.j1.gate, hX.j1.single⟩

/-- W-3 (J2) after W10′: ordinary records and pending records (support on `I(ext)`, anchor in the
booking, booking and extent consecutive), positive atoms. -/
theorem gweak_j2 : J2 (wstate P X) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | w)
    · exact hX.j2.ord i.1
    · have hn := WeakB.nest_supp P ω o hP hX w.1.1 w.1.2.1.2 (Weak.sBook P X w.1.2.1.1)
        (Weak.sOp P X w.1.2.1.1) (WeakB.sBook_booking hP hX _) (WeakB.sOp_supp hP hX _) w.1.2.2.2
      refine ⟨?_, ?_, hn.1⟩
      · exact WeakB.supp_smul _ hn.2
      · exact X.part.phys_mono Finset.subset_union_left (WeakB.sBook_anchor hX _)
  · rintro (q | i | w | w)
    · exact hX.j2.pend q
    · exact ⟨WeakB.R_supp hP hX i.2, (hX.j2.ord i.1).2.1, (hX.j2.ord i.1).2.2,
        WeakB.base_booking P ω o hP hX i.2⟩
    · have hn := WeakB.nest_supp P ω o hP hX w.1.1 w.1.2.1.2 (Weak.sBook P X w.1.2.1.1)
        (Weak.sOp P X w.1.2.1.1) (WeakB.sBook_booking hP hX _) (WeakB.sOp_supp hP hX _) w.1.2.2.2
      exact ⟨WeakB.supp_smul _ hn.2,
        X.part.phys_mono Finset.subset_union_left (WeakB.sBook_anchor hX _), hn.1, hn.1⟩
    · obtain ⟨h1, h2, -, h4⟩ := hX.j2.pend w.seed
      have hn := WeakB.nest_supp P ω o hP hX w.1 w.shells (X.pend.entry w.seed).base
        (X.pend.entry w.seed).op h4 h1 w.2.2.2
      exact ⟨WeakB.supp_smul _ hn.2,
        X.part.phys_mono ((hX.j0.pend w.seed).2.2.2.trans Finset.subset_union_left) h2, hn.1, hn.1⟩
  · rintro (j | ⟨i, hi⟩) p x α I0 hk
    · exact hX.j2.pos j p x α I0 hk
    · have hk' : (⟨Weak.gd X i, .pos (X.ord.entry i).grade (X.ord.entry i).anchor
          (X.ord.entry i).weight (X.part.phys (X.ord.entry i).book), (X.ord.entry i).book⟩ :
          Atom L X.part.n).kind = .pos p x α I0 := hk
      simp only [AtomKind.pos.injEq] at hk'
      obtain ⟨-, rfl, -, rfl⟩ := hk'
      have h2 := hX.j2.ord i
      refine ⟨CrowdedRun.diagonal_supported h2.1, h2.2.1, h2.2.2, h2.2.1, ?_⟩
      intro c hc
      obtain ⟨y, hy⟩ := X.part.cell_nonempty c
      exact ⟨y, Finset.mem_inter.2 ⟨hy, X.part.cell_subset_phys hc hy⟩⟩

/-- W-4 (J3) after W10′, **for every ordinary record** (under W10′ no ordinary word has a pending
seed) and for positive atoms. -/
theorem gweak_j3 : J3 P (wstate P X) := by
  refine ⟨?_, ?_⟩
  · rintro (i | w)
    · exact hX.j3.ord i.1
    · have hk := oword_kind P w
      have hs := WeakB.sBook_card hX w.1.2.1.1 hk.1 hk.2
      show (Weak.wBook P X w.1).card ≤ P.s * Weak.wGrade P X w.1
      unfold Weak.wBook Weak.wGrade
      calc _ ≤ (Weak.sBook P X w.1.2.1.1).card + (univ.biUnion fun i => Weak.tBook X (w.1.2.1.2 i).1.1
              (w.1.2.1.2 i).1.2).card := Finset.card_union_le _ _
        _ ≤ P.s * (X.ord.entry w.1.2.1.1.1.1).grade + P.s * ∑ i, Weak.tGrade P X (w.1.2.1.2 i).1.1
              (w.1.2.1.2 i).1.2 := Nat.add_le_add hs (shellBook_card P ω o hP hX _)
        _ = _ := by rw [mul_add]
  · rintro (j | ⟨i, hi⟩) p x α I0 h
    · exact hX.j3.pos j p x α I0 h
    · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at h
      cases h
      exact hX.j3.ord i

/-- W-5 (J4) with the next floor, ordinary records. -/
theorem gweak_j4ord : ∀ i, P.b X.k ≤ ((wstate P X).ord.entry i).grade := by
  have hfl : ∀ i : X.ord.idx, i ∉ Weak.sel P X → P.b X.k ≤ (X.ord.entry i).grade := by
    intro i hi
    rw [WeakA.mem_sel_iff P hG] at hi
    have h1 := hX.j4.ord i
    unfold Weak.selSet at hi
    simp only [Set.mem_ofPred_eq, not_and, not_lt] at hi
    exact hi h1
  have hsel : ∀ i : X.ord.idx, i ∈ Weak.sel P X → P.a X.k ≤ (X.ord.entry i).grade := fun i hi =>
    (WeakA.mem_selSet_of_mem_sel P hi).1
  rintro (⟨i, hi⟩ | ⟨⟨m, ⟨⟨s, f⟩, hm, hret⟩⟩, -⟩)
  · exact hfl i hi
  · change P.b X.k ≤ (X.ord.entry s.1.1).grade + ∑ i, Weak.tGrade P X (f i).1.1 (f i).1.2
    by_cases hs : s.1.1 ∈ Weak.sel P X
    · have h1 := hsel _ hs
      have h2 : Weak.tGrade P X (f ⟨0, hm⟩).1.1 (f ⟨0, hm⟩).1.2 ≤
          ∑ i, Weak.tGrade P X (f i).1.1 (f i).1.2 :=
        Finset.single_le_sum (f := fun i => Weak.tGrade P X (f i).1.1 (f i).1.2)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      have h3 : P.ashell X.k ≤ Weak.tGrade P X (f ⟨0, hm⟩).1.1 (f ⟨0, hm⟩).1.2 :=
        (Weak.ashell_le_reset' P X hP (hsel _ (WeakA.mem_short_sel P (WeakA.acc_short P _)))).trans
          (Weak.reset_le_tGrade P X _ _)
      have h4 := hP.a_step X.k
      unfold Params.b
      omega
    · have := hfl _ hs
      omega

/-- W-6 (J4) with the next floor, positive atoms. -/
theorem gweak_j4pos : ∀ j p x α I0, ((wstate P X).atom j).kind = .pos p x α I0 → p < P.b X.k := by
  rintro (j | ⟨i, hi⟩) p x α I0 h
  · exact (hX.j4.pos j p x α I0 h).trans (hP.a_mono (Nat.lt_succ_self X.k))
  · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at h
    cases h
    exact (WeakA.mem_selSet_of_mem_sel P (WeakA.mem_short_sel P hi)).2

/-- W-7 (J5) after W10′, including (P5) for every pending record: old ones unchanged, `R_g`,
`R`-words, `q`-words. -/
theorem gweak_j5 : J5 (wstate P X) := by
  refine ⟨?_, ?_⟩
  · rintro (j | j) src (i | w) hj hout
    · exact hX.j5.ord j src i.1 hj hout
    · have hj' : (X.atom j).kind = .bare src := hj
      have hout' : ¬ bareSites src ⊆ X.part.phys (Weak.wBook P X w.1) := hout
      have hs : ¬ bareSites src ⊆ X.part.phys (Weak.sBook P X w.1.2.1.1) := fun h =>
        hout' (h.trans (X.part.phys_mono Finset.subset_union_left))
      have hc := WeakB.nest_comm P ω o hP hX j src hj' w.1.2.1.2 (fun i h => hout'
        (h.trans (X.part.phys_mono (fun y hy => Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hy⟩))))) _
        (WeakB.sOp_comm hP hX w.1.2.1.1 j src hj' hs)
      exact hc.smul_right _
    · exact absurd hj (by intro h; cases h)
    · exact absurd hj (by intro h; cases h)
  · rintro (j | j) src (q | i | w | w) hj hout
    · exact hX.j5.pend j src q hj hout
    · exact WeakB.R_comm hP hX i.2 j src hj hout
    · have hj' : (X.atom j).kind = .bare src := hj
      have hout' : ¬ bareSites src ⊆ X.part.phys (Weak.wBook P X w.1) := hout
      have hs : ¬ bareSites src ⊆ X.part.phys (Weak.sBook P X w.1.2.1.1) := fun h =>
        hout' (h.trans (X.part.phys_mono Finset.subset_union_left))
      have hc := WeakB.nest_comm P ω o hP hX j src hj' w.1.2.1.2 (fun i h => hout'
        (h.trans (X.part.phys_mono (fun y hy => Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hy⟩))))) _
        (WeakB.sOp_comm hP hX w.1.2.1.1 j src hj' hs)
      exact hc.smul_right _
    · have hj' : (X.atom j).kind = .bare src := hj
      have hout' : ¬ bareSites src ⊆ X.part.phys (QWord.ext w) := hout
      have hs : ¬ bareSites src ⊆ X.part.phys (X.pend.entry w.seed).base := fun h =>
        hout' (h.trans (X.part.phys_mono Finset.subset_union_left))
      have hc := WeakB.nest_comm P ω o hP hX j src hj' w.shells (fun i h => hout'
        (h.trans (X.part.phys_mono (fun y hy => Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hy⟩))))) _
        (hX.j5.pend j src w.seed hj' hs)
      exact hc.smul_right _
    · exact absurd hj (by intro h; cases h)
    · exact absurd hj (by intro h; cases h)
    · exact absurd hj (by intro h; cases h)
    · exact absurd hj (by intro h; cases h)

/-- W-8 (J6) after W10′, including (P6) for every pending record. -/
theorem gweak_j6 (θ0 : ℝ) (hS : P.Small θ0) (hH : GHist P ω o X) (hC : 0 ≤ P.Cinvt) :
    J6 P (wstate P X) :=
  gweak_j6' P ω o hP hω hX hG θ0 hS hH hC

/-- W-9 (J7). -/
theorem gweak_j7 : J7 P (wstate P X) := by
  rintro (j | ⟨i, hi⟩) p x α I0 h
  · exact hX.j7 j p x α I0 h
  · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at h
    cases h
    have := WeakA.not_long_of_short P hi
    unfold Weak.IsLong Weak.IsLongPhys at this
    exact not_lt.1 fun h => this (Or.inl h)

/-- W-10 (J8). -/
theorem gweak_j8 : J8 P (wstate P X) := by
  constructor
  · rintro (j | ⟨i, hi⟩) K ρ h
    · exact hX.j8.table j K ρ h
    · change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at h
      cases h
  · intro c
    have hb := hX.j8.budget c
    change ∑ j ∈ Finset.univ.filter (fun j : X.aIdx ⊕ {i // i ∈ Weak.short P X} =>
      ((wstate P X).atom j).IsTable ∧ ((wstate P X).atom j).book = {c}),
      ((wstate P X).atom j).raw ≤ _
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    have h2 : ∑ j : {i // i ∈ Weak.short P X}, (if ((wstate P X).atom (Sum.inr j)).IsTable ∧
        ((wstate P X).atom (Sum.inr j)).book = {c} then
        ((wstate P X).atom (Sum.inr j)).raw else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hn : ¬ (((wstate P X).atom (Sum.inr j)).IsTable ∧
          ((wstate P X).atom (Sum.inr j)).book = {c}) := by
        rintro ⟨⟨K, ρ, h⟩, _⟩
        change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at h
        cases h
      simp only [hn, ite_false]
    rw [h2, add_zero]
    rw [← Finset.sum_filter] at *
    exact hb

omit hω hG in
/-- **The new identity of W-11**: the `q`-words of the old pending stock are absolutely summable
and sum to `e^Â (Σ_q F_q) e^{-Â} − Σ_q F_q`. Per seed `q` the fibre over `(m, ws)` is
`Σ_{m ≥ 1} ad_Â^m F_q / m!` (`adpow_eq`, `hasSum_K1`); the brackets not retained from `ext_q`
vanish (`nest_eq_zero`, support `(J2).pend`); norms are bounded by `‖F_q‖ 2^m/m! ∏ ‖Â_t‖`,
summable by `(J9).sum_pend` and the finiteness of the accepted shells. -/
theorem hasSum_qwords :
    (Summable fun w : QWord P X => ‖QWord.op w‖) ∧
    HasSum (fun w : QWord P X => QWord.op w)
      (NormJ9.cj (Weak.Ahat_tot P X) (∑' q, (X.pend.entry q).op) - ∑' q, (X.pend.entry q).op) := by
  set A := Weak.Ahat_tot P X
  let Ψ : X.pend.idx × NormJ9.KK P X → Op L := fun p =>
    if 1 ≤ p.2.1 then ((((1 : ℝ) / p.2.1.factorial : ℝ)) : ℂ) •
      Weak.nest P X (X.pend.entry p.1).op p.2.2 else 0
  have hb : ∀ p, ‖Ψ p‖ ≤ ‖(X.pend.entry p.1).op‖ * NormJ9.bfun P X p.2 := by
    intro p
    have h0 : 0 ≤ ‖(X.pend.entry p.1).op‖ * NormJ9.bfun P X p.2 :=
      mul_nonneg (norm_nonneg _) (NormJ9.bfun_nonneg _)
    simp only [Ψ]
    split_ifs with hm
    · have hn := NormJ6.norm_nest_le P p.2.1 p.2.2 (X.pend.entry p.1).op
      have hp : 0 ≤ ∏ i, ‖Weak.Ahat P X (p.2.2 i).1.1 (p.2.2 i).1.2‖ :=
        prod_nonneg fun _ _ => norm_nonneg _
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      unfold NormJ9.bfun
      calc (1 / (p.2.1.factorial : ℝ)) * ‖Weak.nest P X (X.pend.entry p.1).op p.2.2‖
          ≤ (1 / p.2.1.factorial) * (2 ^ p.2.1 *
              (∏ i, ‖Weak.Ahat P X (p.2.2 i).1.1 (p.2.2 i).1.2‖) * ‖(X.pend.entry p.1).op‖) := by
            gcongr
        _ = _ := by ring
    · simpa using h0
  have hsN : Summable fun p => ‖Ψ p‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb
      (Summable.mul_of_nonneg (f := fun q => ‖(X.pend.entry q).op‖) (g := NormJ9.bfun P X)
        hX.j9.sum_pend NormJ9.summable_bfun (fun _ => norm_nonneg _)
        (fun k => NormJ9.bfun_nonneg k))
  have hT : HasSum (fun q => (X.pend.entry q).op) (∑' q, (X.pend.entry q).op) :=
    (Summable.of_norm hX.j9.sum_pend).hasSum
  have hfib : ∀ q, HasSum (fun k => Ψ (q, k))
      (NormJ9.cj A (X.pend.entry q).op - (X.pend.entry q).op) := by
    intro q
    have hsum : Summable fun k => Ψ (q, k) := (Summable.of_norm hsN).prod_factor q
    have e : (fun k => Ψ (q, k)) = fun k : NormJ9.KK P X =>
        ((((fun m : ℕ => if 1 ≤ m then 1 / (m.factorial : ℝ) else 0) k.1 : ℝ)) : ℂ) •
          Weak.nest P X (X.pend.entry q).op k.2 := by
      funext k
      simp only [Ψ]
      split_ifs <;> simp
    rw [e] at hsum ⊢
    have hser : HasSum (fun m : ℕ => ((((fun m : ℕ => if 1 ≤ m then 1 / (m.factorial : ℝ)
        else 0) m : ℝ)) : ℂ) • (BoundedMBL.Interaction.ad (Weak.Ahat_tot P X) ^ m) (X.pend.entry q).op)
        (NormJ9.cj A (X.pend.entry q).op - (X.pend.entry q).op) :=
      NormJ9.hasSum_K1 (Weak.Ahat_tot P X) (X.pend.entry q).op
    exact NormJ9.hasSum_fibre (P := P) (X := X) (X.pend.entry q).op
      (fun m : ℕ => if 1 ≤ m then 1 / (m.factorial : ℝ) else 0) hsum hser
  have hΨ := (Summable.of_norm hsN).hasSum
  have e := (hΨ.prod_fiberwise hfib).unique ((NormJ9.hasSum_cj_map hT A).sub hT)
  rw [e] at hΨ
  let ιQ : QWord P X → X.pend.idx × NormJ9.KK P X := fun w => (w.seed, ⟨w.1, w.shells⟩)
  have hinj : Function.Injective ιQ := by
    rintro ⟨m, ⟨⟨q, ws⟩, hw⟩⟩ ⟨m', ⟨⟨q', ws'⟩, hw'⟩⟩ e
    simp only [ιQ, QWord.seed, QWord.shells, Prod.mk.injEq, Sigma.mk.inj_iff] at e
    obtain ⟨rfl, rfl, h⟩ := e
    cases eq_of_heq h
    rfl
  have hoff : ∀ x ∉ Set.range ιQ, Ψ x = 0 := by
    rintro ⟨q, ⟨m, ws⟩⟩ hx
    simp only [Ψ]
    split_ifs with hm
    · rw [NormJ9.nest_eq_zero P hP hX m ws (X.pend.entry q).base _ (hX.j2.pend q).1
        fun hR => hx ⟨⟨m, ⟨(q, ws), hm, hR⟩⟩, rfl⟩, smul_zero]
    · rfl
  have e2 : Ψ ∘ ιQ = fun w => QWord.op w := by
    funext w
    simp only [Function.comp, Ψ, ιQ, QWord.op, w.2.2.1, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · refine (hsN.comp_injective hinj).congr fun w => ?_
    show ‖(Ψ ∘ ιQ) w‖ = _
    rw [e2]
  · have h := (Function.Injective.hasSum_iff hinj hoff).mpr hΨ
    rwa [e2] at h

/-- **W-11 (J9′) after W10′**: `e^Â (D + Σ F_ord + Σ F_pend) e^{-Â} = D′ + Σ F_ord′ + Σ F_pend′`,
absolutely convergent, with the brackets of a pending seed that miss its extent omitted (zero by
(J2).pend). This is the item of BSO §13.2 that decides whether T1 survives. -/
theorem gweak_j9 : J9 P ω o (wstate P X) := by
  set A := Weak.Ahat_tot P X
  obtain ⟨hQs, hQ⟩ := hasSum_qwords P ω o hP hX
  have hWs := NormJ9.summable_words hX
  have hW := NormJ9.hasSum_words hP hX
  have hOs : Summable fun w : OWord P X => Weak.wOp P X w.1 :=
    (Summable.of_norm hWs).comp_injective Subtype.val_injective
  have hRs : Summable fun w : RWord P X => Weak.wOp P X w.1 :=
    (Summable.of_norm hWs).comp_injective Subtype.val_injective
  have hsplit : ∑' w : OWord P X, Weak.wOp P X w.1 + ∑' w : RWord P X, Weak.wOp P X w.1 =
      NormJ9.Gval P X :=
    (HasSum.add_compl (f := Weak.wOp P X) (s := {w | OrdKind w.2.1.1.1.2 = true})
      hOs.hasSum hRs.hasSum).unique hW
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (j | i)
    · exact hX.j9.diag j
    · exact WeakB.pinch_isDiag _
  · exact Summable.sum _ (hX.j9.sum_ord.comp_injective Subtype.val_injective)
      (hWs.comp_injective Subtype.val_injective)
  · exact Summable.sum _ hX.j9.sum_pend (Summable.sum _ Summable.of_finite
      (Summable.sum _ (hWs.comp_injective Subtype.val_injective) hQs))
  · have hwork : (wstate P X).work (boxHam P.γ ω o L) =
        (Weak.out P X).st.work (boxHam P.γ ω o L) := rfl
    have hD : (wstate P X).D = X.D + ∑ i ∈ Weak.short P X, Weak.gd X i := by
      rw [wstate_D]
      unfold State.D
      show ∑ j : X.aIdx ⊕ {i // i ∈ Weak.short P X}, ((Weak.interState P X).atom j).op = _
      rw [Fintype.sum_sum_type]
      congr 1
      exact Finset.sum_coe_sort (Weak.short P X) (Weak.gd X)
    have hF : HasSum (fun i => (X.ord.entry i).op)
        (∑ i ∈ Weak.sel P X, (X.ord.entry i).op + NormJ9.Tun P X) := by
      have e : (fun i => (X.ord.entry i).op) = fun i =>
          (if i ∈ Weak.sel P X then (X.ord.entry i).op else 0) +
          (if i ∉ Weak.sel P X then (X.ord.entry i).op else 0) := by
        funext i; by_cases h : i ∈ Weak.sel P X <;> simp [h]
      have h := (NormJ9.hasSum_fin (Weak.sel P X) (fun i => i ∈ Weak.sel P X) (fun i => Iff.rfl)
        (fun i => (X.ord.entry i).op)).add
        (NormJ9.hasSum_unsel (fun i => (X.ord.entry i).op) (NormJ9.hasSum_T hX))
      rw [← e] at h
      exact h
    have hord : HasSum (fun k => ((wstate P X).ord.entry k).op)
        (NormJ9.Tun P X + ∑' w : OWord P X, Weak.wOp P X w.1) :=
      HasSum.sum (NormJ9.hasSum_T hX) hOs.hasSum
    have hsel : HasSum (fun i : {i // i ∈ Weak.sel P X} => Weak.R P X i.1)
        (∑ i ∈ Weak.sel P X, Weak.R P X i) := by
      have h := hasSum_fintype (fun i : {i // i ∈ Weak.sel P X} => Weak.R P X i.1)
      rw [Finset.sum_coe_sort (Weak.sel P X) (Weak.R P X)] at h
      exact h
    have hpend : HasSum (fun q => ((wstate P X).pend.entry q).op)
        (∑' q, (X.pend.entry q).op + (∑ i ∈ Weak.sel P X, Weak.R P X i +
          (∑' w : RWord P X, Weak.wOp P X w.1 +
            (NormJ9.cj A (∑' q, (X.pend.entry q).op) - ∑' q, (X.pend.entry q).op)))) :=
      HasSum.sum (Summable.of_norm hX.j9.sum_pend).hasSum
        (HasSum.sum hsel (HasSum.sum hRs.hasSum hQ))
    have hseeds : ∑ i ∈ Weak.seeds P X, Weak.R P X i = ∑ i ∈ Weak.sel P X, Weak.R P X i := by
      unfold Weak.seeds
      rw [Finset.sum_filter_ne_zero]
    have hfa : NormJ9.cj A (X.D + (∑ i ∈ Weak.sel P X, (X.ord.entry i).op + NormJ9.Tun P X) + 0) =
        (X.D + ∑ i ∈ Weak.short P X, Weak.gd X i) + (NormJ9.Tun P X + NormJ9.Gval P X) +
          ∑ i ∈ Weak.seeds P X, Weak.R P X i :=
      NormJ9.final_algebra (NormJ9.Tun P X)
    rw [hwork, NormJ9.work_out, hX.j9.replay, hF.tsum_eq, hord.tsum_eq, hpend.tsum_eq, hD]
    rw [show X.D + (∑ i ∈ Weak.sel P X, (X.ord.entry i).op + NormJ9.Tun P X) +
        ∑' q, (X.pend.entry q).op = (X.D + (∑ i ∈ Weak.sel P X, (X.ord.entry i).op +
          NormJ9.Tun P X) + 0) + ∑' q, (X.pend.entry q).op by rw [add_zero],
      NormJ9.cj_add, hfa, hseeds, ← hsplit]
    abel

/-- Every accepted shell has grade `≥ 1` (`a′_k ≥ 1`). -/
theorem one_le_tGrade (x : Weak.AccIx P X) : 1 ≤ Weak.tGrade P X x.1.1 x.1.2 :=
  (hP.one_le_ashell X.k).trans ((Weak.ashell_le_reset' P X hP (WeakA.mem_selSet_of_mem_sel P
    (WeakA.mem_short_sel P (WeakA.acc_short P x))).1).trans (Weak.reset_le_tGrade P X _ _))

/-- **Per-grade finiteness of the pending stock after W10′** (from per-grade finiteness before
it and graded finiteness of the ordinary ledger). -/
theorem wstate_pendGF (hq : ∀ p, Set.Finite {q | (X.pend.entry q).grade = p}) (p : ℕ) :
    Set.Finite {q | ((wstate P X).pend.entry q).grade = p} := by
  have hle : Set.Finite {q | (X.pend.entry q).grade ≤ p} := by
    have : {q | (X.pend.entry q).grade ≤ p} ⊆ ⋃ n ∈ (Finset.range (p + 1) : Set ℕ),
        {q | (X.pend.entry q).grade = n} := by
      intro q hq'
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio]
      exact ⟨_, by simpa [Nat.lt_succ_iff] using hq', rfl⟩
    exact (Set.Finite.biUnion (Finset.range (p + 1)).finite_toSet fun n _ => hq n).subset this
  -- `R`-words: through the PX word index
  have hR : Set.Finite {w : RWord P X | Weak.wGrade P X w.1 = p} := by
    have h := Weak.gradedFinite_inter P X hG p
    have hf : Function.Injective (fun w : RWord P X =>
        (Sum.inr w.1 : (Weak.interState P X).ord.idx)) := fun a b e =>
      Subtype.ext (Sum.inr.inj e)
    exact (h.preimage hf.injOn).subset fun w hw => hw
  -- `q`-words: seed grade `≤ p`, length `≤ p`
  have hQ : Set.Finite {w : QWord P X | w.grade = p} := by
    have hm : ∀ m : ℕ, Set.Finite {x : {w : X.pend.idx × (Fin m → Weak.AccIx P X) //
        1 ≤ m ∧ WeakB.RetK (P := P) (X.pend.entry w.1).base w.2} |
          (X.pend.entry x.1.1).grade ≤ p} := by
      intro m
      have hf := hle.prod (Set.toFinite (Set.univ : Set (Fin m → Weak.AccIx P X)))
      refine (hf.preimage (f := fun x : {w : X.pend.idx × (Fin m → Weak.AccIx P X) //
        1 ≤ m ∧ WeakB.RetK (P := P) (X.pend.entry w.1).base w.2} => x.1)
          Subtype.val_injective.injOn).subset ?_
      intro x hx
      exact ⟨hx, Set.mem_univ _⟩
    have hsub : {w : QWord P X | w.grade = p} ⊆ ⋃ m ∈ (Finset.range (p + 1) : Set ℕ),
        (Sigma.mk m) '' {x : {w : X.pend.idx × (Fin m → Weak.AccIx P X) //
          1 ≤ m ∧ WeakB.RetK (P := P) (X.pend.entry w.1).base w.2} |
            (X.pend.entry x.1.1).grade ≤ p} := by
      rintro ⟨m, x⟩ hw
      simp only [Set.mem_ofPred_eq] at hw
      have hge : m ≤ ∑ i, Weak.tGrade P X (x.1.2 i).1.1 (x.1.2 i).1.2 :=
        calc m = ∑ _i : Fin m, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun i _ => one_le_tGrade P ω o hP hω hX hG (x.1.2 i)
      have hw' : (X.pend.entry x.1.1).grade +
          ∑ i : Fin m, Weak.tGrade P X (x.1.2 i).1.1 (x.1.2 i).1.2 = p := hw
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio]
      exact ⟨m, by omega, x, by show (X.pend.entry x.1.1).grade ≤ p; omega, rfl⟩
    exact (Set.Finite.biUnion (Finset.range (p + 1)).finite_toSet
      fun m _ => (hm m).image _).subset hsub
  have hall := (((hq p).image (fun q => (Sum.inl q : (wstate P X).pend.idx))).union
    ((Set.toFinite (Set.univ : Set {i // i ∈ Weak.sel P X})).image
      (fun i => (Sum.inr (Sum.inl i) : (wstate P X).pend.idx)))).union
    ((hR.image (fun w => (Sum.inr (Sum.inr (Sum.inl w)) : (wstate P X).pend.idx))).union
      (hQ.image (fun w => (Sum.inr (Sum.inr (Sum.inr w)) : (wstate P X).pend.idx))))
  refine hall.subset ?_
  rintro (q | i | w | w) h
  · exact Or.inl (Or.inl ⟨q, h, rfl⟩)
  · exact Or.inl (Or.inr ⟨i, Set.mem_univ _, rfl⟩)
  · exact Or.inr (Or.inl ⟨w, h, rfl⟩)
  · exact Or.inr (Or.inr ⟨w, h, rfl⟩)

/-- **W-12 (restated 2026-12-06) history after W10′**, with per-grade finiteness (`GHist`):
`N^R` of `wstate` counts every new pending record. -/
theorem gweak_hist (hH : GHist P ω o X) : GHist P ω o (wstate P X) := by
  obtain ⟨hq, hpos, R, hR⟩ := hH
  have hGF := wstate_pendGF P ω o hP hω hX hG hq
  refine ⟨hGF, ?_, ?_⟩
  · rintro (j | i) p x α I0 h
    · exact hpos j p x α I0 h
    · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at h
      cases h
      exact X.part.phys_interval (hX.j2.ord i.1).2.2
  · refine ⟨⟨R.ι, R.fin, R.kind, fun r => Sum.inl (R.owner r)⟩, ?_⟩
    refine ⟨hR.ownerTable, ?_, hR.bareLoc, hR.bareInjR, ?_, ?_, hR.posData, hR.resData, ?_, ?_⟩
    · rintro (j | i) K ρ h
      · have := hR.budget j K ρ h
        refine this.trans (le_of_eq ?_)
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Sum.inl_injective.eq_iff.symm
      · change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at h
        cases h
    · rintro (j | i) (j' | i') src h h'
      · rw [hR.bareInjA j j' src h h']
      · change AtomKind.pos _ _ _ _ = AtomKind.bare src at h'
        cases h'
      · change AtomKind.pos _ _ _ _ = AtomKind.bare src at h
        cases h
      · change AtomKind.pos _ _ _ _ = AtomKind.bare src at h
        cases h
    · rintro (j | i) r src h
      · exact hR.bareDisj j r src h
      · change AtomKind.pos _ _ _ _ = AtomKind.bare src at h
        cases h
    · intro y p
      have h1 := hR.posReg y p
      change ∑ j : X.aIdx ⊕ {i // i ∈ Weak.short P X}, _ + _ ≤
        X.Npos y p + ∑ i ∈ (Weak.short P X).filter
          (fun i => (X.ord.entry i).anchor = y ∧ (X.ord.entry i).grade = p), (X.ord.entry i).weight
      rw [Fintype.sum_sum_type]
      have e : ∑ i : {i // i ∈ Weak.short P X}, (Weak.promote X i.1).kind.posW y p =
          ∑ i ∈ (Weak.short P X).filter
          (fun i => (X.ord.entry i).anchor = y ∧ (X.ord.entry i).grade = p), (X.ord.entry i).weight := by
        rw [Finset.sum_filter, ← Finset.sum_coe_sort (Weak.short P X)]
        rfl
      change ∑ j : X.aIdx, (X.atom j).kind.posW y p +
        ∑ i : {i // i ∈ Weak.short P X}, (Weak.promote X i.1).kind.posW y p + _ ≤ _
      rw [e]
      linarith
    · intro y p
      have h1 := hR.resReg y p
      have hs := resW_summable_of_pendGF hGF y p
      have hs1 : Summable fun q : X.pend.idx => ((pendW' P X).entry (Sum.inl q)).resW y p :=
        hs.comp_injective Sum.inl_injective
      have hs2 : Summable fun n : NewIdx P X => ((pendW' P X).entry (Sum.inr n)).resW y p :=
        hs.comp_injective Sum.inr_injective
      change ∑ r, (R.kind r).resW y p + ∑' q : X.pend.idx ⊕ NewIdx P X,
        ((pendW' P X).entry q).resW y p ≤
          X.Nres y p + ∑' n : NewIdx P X, (newEntry P X n).resW y p
      rw [Summable.tsum_sum (f := fun q : X.pend.idx ⊕ NewIdx P X =>
        ((pendW' P X).entry q).resW y p) hs1 hs2]
      have e : ∑' q : X.pend.idx, ((pendW' P X).entry (Sum.inl q)).resW y p =
          ∑' q : X.pend.idx, (X.pend.entry q).resW y p := rfl
      have e' : ∑' n : NewIdx P X, ((pendW' P X).entry (Sum.inr n)).resW y p =
          ∑' n : NewIdx P X, (newEntry P X n).resW y p := rfl
      rw [e, e']
      linarith

/-- W-13 graded finiteness after W10′ (the ordinary ledger is a subfamily of `Weak.out`'s). -/
theorem gweak_gradedFinite : (wstate P X).GradedFinite := by
  intro p
  have h := Weak.gradedFinite_inter P X hG p
  let f : (wstate P X).ord.idx → (Weak.interState P X).ord.idx := fun
    | .inl i => .inl i
    | .inr w => .inr w.1
  have hf : Function.Injective f := by
    rintro (i | w) (j | v) e
    · cases e; rfl
    · cases e
    · cases e
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj e))
  refine (h.preimage hf.injOn).subset ?_
  rintro (i | w) hi
  · exact hi
  · exact hi

end T1W

section Pend
variable {Y : GState L} (hP : P.Valid) (hω : AJGood.UnitBox ω) (hX : WellFormed P ω o Y.st)
  (hG : Y.st.GradedFinite)
include hP hω hX hG

/-- W-14 **(P2)** after W10′ (origin part). New origins: `I_o = I(B_g)`. -/
theorem gweak_p2 (h2 : P2 Y) : P2 (gpass P Y) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (q | i | w | w)
    · exact h2.ival q
    · have hb := WeakB.base_booking P ω o hP hX i.2
      exact ⟨Y.st.part.phys_interval hb, Y.st.part.phys_nonempty hb.1⟩
    · have hb := WeakB.base_booking P ω o hP hX (rword_sel P Y.st w)
      exact ⟨Y.st.part.phys_interval hb, Y.st.part.phys_nonempty hb.1⟩
    · exact h2.ival w.seed
  · rintro (q | i | w | w)
    · exact h2.sub q
    · exact subset_rfl
    · show Y.st.part.phys (Weak.base Y.st w.1.2.1.1.1.1) ⊆ Y.st.part.phys (Weak.wBook P Y.st w.1)
      unfold Weak.wBook
      rw [rword_sBook P w]
      exact Y.st.part.phys_mono Finset.subset_union_left
    · exact (h2.sub w.seed).trans (Y.st.part.phys_mono Finset.subset_union_left)
  · rintro (q | i | w | w)
    · exact h2.anchor q
    · exact Y.st.part.phys_mono (WeakB.book_sub_base i.1) (hX.j2.ord i.1).2.1
    · show (Y.st.ord.entry w.1.2.1.1.1.1).anchor ∈ Y.st.part.phys (Weak.base Y.st w.1.2.1.1.1.1)
      rw [← rword_sBook P w]
      exact WeakB.sBook_anchor hX _
    · exact h2.anchor w.seed

/-- W-15 **(P3)** after W10′, reach form: each bracket adds at most `s p_t` cells (T2(c)). -/
theorem gweak_p3 (h3 : P3 P Y) : P3 P (gpass P Y) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (q | i | w | w)
    · exact h3.npos q
    · exact (hX.j0.ord i.1).2.1
    · exact (hX.j0.ord w.1.2.1.1.1.1).2.1
    · exact h3.npos w.seed
  · rintro (q | i | w | w)
    · exact h3.grade q
    · exact le_rfl
    · exact Nat.le_add_right _ _
    · exact (h3.grade w.seed).trans (Nat.le_add_right _ _)
  · rintro (q | i | w | w)
    · exact h3.reach q
    · show (Weak.base Y.st i.1 \ Y.st.part.meeting (Y.st.part.phys (Weak.base Y.st i.1))).card +
        P.s * (Y.st.ord.entry i.1).grade ≤ P.s * (Y.st.ord.entry i.1).grade
      rw [meeting_phys, Finset.sdiff_self, Finset.card_empty, zero_add]
    · show (Weak.wBook P Y.st w.1 \
          Y.st.part.meeting (Y.st.part.phys (Weak.base Y.st w.1.2.1.1.1.1))).card +
        P.s * (Y.st.ord.entry w.1.2.1.1.1.1).grade ≤ P.s * Weak.wGrade P Y.st w.1
      unfold Weak.wBook Weak.wGrade
      rw [rword_sBook P w, meeting_phys, mul_add]
      have h1 : ((Weak.base Y.st w.1.2.1.1.1.1 ∪ univ.biUnion fun i =>
          Weak.tBook Y.st (w.1.2.1.2 i).1.1 (w.1.2.1.2 i).1.2) \ Weak.base Y.st w.1.2.1.1.1.1).card ≤
          (univ.biUnion fun i => Weak.tBook Y.st (w.1.2.1.2 i).1.1 (w.1.2.1.2 i).1.2).card := by
        apply Finset.card_le_card
        intro c hc
        rw [Finset.mem_sdiff, Finset.mem_union] at hc
        rcases hc.1 with h | h
        · exact absurd h hc.2
        · exact h
      have h2 := shellBook_card P ω o hP hX w.1.2.1.2
      omega
    · have hr := h3.reach w.seed
      have h2 := shellBook_card P ω o hP hX w.shells
      show (((Y.st.pend.entry w.seed).base ∪ w.shellBook) \
          Y.st.part.meeting (Y.ori w.seed).I).card + P.s * (Y.ori w.seed).n ≤
        P.s * ((Y.st.pend.entry w.seed).grade + ∑ i, Weak.tGrade P Y.st (w.shells i).1.1 (w.shells i).1.2)
      have h1 : (((Y.st.pend.entry w.seed).base ∪ w.shellBook) \
          Y.st.part.meeting (Y.ori w.seed).I).card ≤
          ((Y.st.pend.entry w.seed).base \ Y.st.part.meeting (Y.ori w.seed).I).card +
            w.shellBook.card := by
        rw [Finset.union_sdiff_distrib]
        exact (Finset.card_union_le _ _).trans
          (Nat.add_le_add_left (Finset.card_le_card Finset.sdiff_subset) _)
      have h2' : w.shellBook.card ≤
          P.s * ∑ i, Weak.tGrade P Y.st (w.shells i).1.1 (w.shells i).1.2 := h2
      rw [mul_add]
      omega

/-- W-16 size of the new origins: `|Σ(I(B_g))| = |B_g| ≤ 10 s p_g` (`weak_base_card`). -/
theorem gweak_reg (hr : RegBound P Y) : RegBound P (gpass P Y) := by
  rintro (o' | i)
  · exact hr o'
  · show (Y.st.part.meeting (Y.st.part.phys (Weak.base Y.st i.1))).card ≤
      10 * P.s * (Y.st.ord.entry i.1).grade
    rw [meeting_phys]
    exact base_card' P ω o hP hX i.1 i.2

end Pend

/-- **(Of) after the pass**, floor `b_k`: old live origins have `n_o < a_k < b_k`; a new origin
has `n_o = p_g < b_k` (`g` selected). -/
theorem gweak_ofl {Y : GState L} (hP : P.Valid) (h : OFloor Y (P.a Y.st.k)) :
    OFloor (gpass P Y) (P.b Y.st.k) := by
  rintro (o' | i) hl
  · exact (h o' hl).trans (hP.a_mono (Nat.lt_succ_self _))
  · exact (WeakA.mem_selSet_of_mem_sel P i.2).2

/-- A nested commutator of `0` is `0`. -/
theorem nest_zero {X : State L} {m : ℕ} (w : Fin m → Weak.AccIx P X) : Weak.nest P X 0 w = 0 := by
  unfold Weak.nest
  generalize List.ofFn w = l
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.foldl_cons]
    have : comm (Weak.Ahat P X t.1.1 t.1.2) (0 : Op L) = 0 := by simp [comm]
    rw [this, ih]

/-- The seed of an `R`-word has a nonzero residual (`ValidSeed` asks `g ∈ seeds`). -/
theorem rword_R_ne {X : State L} (w : RWord P X) : Weak.R P X w.1.2.1.1.1.1 ≠ 0 := by
  obtain ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hw⟩⟩, hk⟩ := w
  cases κ <;> simp [OrdKind] at hk <;> simp only [Weak.ValidSeed] at hv
  · exact (Finset.mem_filter.1 hv.2).2
  · exact (Finset.mem_filter.1 hv.2).2

/-- **(Z) after the pass**: `R_g` of a zero origin is `0`; no `R`-word has a zero origin; a
`q`-word of a zero record is a nested commutator of `0`. -/
theorem gweak_zero {Y : GState L} (h : ZeroO Y) : ZeroO (gpass P Y) := by
  rintro (q | i | w | w) hz
  · exact h q hz
  · have : decide (Weak.R P Y.st i.1 ≠ 0) = false := hz
    simp only [decide_eq_false_iff_not, not_not] at this
    exact this
  · have : decide (Weak.R P Y.st w.1.2.1.1.1.1 ≠ 0) = false := hz
    simp only [decide_eq_false_iff_not, not_not] at this
    exact absurd this (rword_R_ne P w)
  · have h0 : (Y.st.pend.entry w.seed).op = 0 := h w.seed hz
    show QWord.op w = 0
    unfold QWord.op
    rw [h0, nest_zero, smul_zero]

/-- (O), live part, after the pass: new origins are live, old records keep their origin. -/
theorem gweak_live {Y : GState L} (h : ∀ q, Y.geo.live (Y.orig q) = true) :
    ∀ q, (gpass P Y).geo.live ((gpass P Y).orig q) = true := by
  rintro (q | i | w | w)
  · exact h q
  · rfl
  · rfl
  · exact h w.seed

/-- **One weak pass gives a well-formed intermediate state** (assembled from W-1…W-11). -/
theorem gweak_inter (θ0 : ℝ) {Y : GState L} (hP : P.Valid) (hS : P.Small θ0) (hC : 0 ≤ P.Cinvt)
    (hω : AJGood.UnitBox ω) (hX : WellFormed P ω o Y.st) (hH : GHist P ω o Y.st)
    (hG : Y.st.GradedFinite) : InterWF P ω o (gpass P Y).inter where
  j0 := gweak_j0 P ω o hP hω hX hG
  j1 := gweak_j1 P ω o hP hω hX hG
  j2 := gweak_j2 P ω o hP hω hX hG
  j3ord := fun i _ => (gweak_j3 P ω o hP hω hX hG).ord i
  j3pos := (gweak_j3 P ω o hP hω hX hG).pos
  j4ord := gweak_j4ord P ω o hP hω hX hG
  j4pos := gweak_j4pos P ω o hP hω hX hG
  j5 := gweak_j5 P ω o hP hω hX hG
  j6 := gweak_j6 P ω o hP hω hX hG θ0 hS hH hC
  j7 := gweak_j7 P ω o hP hω hX hG
  j8 := gweak_j8 P ω o hP hω hX hG
  j9 := gweak_j9 P ω o hP hω hX hG

end PX.PW
