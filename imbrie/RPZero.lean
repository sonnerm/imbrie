import imbrie.PXRunT3
import imbrie.RPStep
import imbrie.RPRun
import imbrie.RSRun
import imbrie.RSInv

/-! # RP · (ZN) in the weak pass: the laws of `gpassZ`, the rule's step on it, the run

Frozen statements (`RP_workorder.md` §4, batch Z and batch ST) and assemblies.

* Z-1 … Z-5: the laws of `gpassZ` (`PassLaws`) from the same hypotheses as the PW items
  `gweak_*`; the clauses that do not read the (ZN) words are proved here (graded finiteness, the
  floor (Of), liveness, (Z)).
* `birthOp_Z`: the birth matrix on `gpassZ P Y` equals that on `gpass P Y` (the (ZN) records are
  `0`).
* ST-1, ST-2: the rule's step on `gpassZ` is gated and keeps `RInv` (RS's G-, I-batches with
  the (ZN) records in the pending ledger).
* `runStW`, `ruleRunW`, **`runW_inv`**: the rule's run with the (ZN) pass from **any** start
  `(Y0, R0)` with `GInv` and `RInv`, assembled through `GRunW.inv` (which
  already starts at an arbitrary `st 0`). No `P.a 0 = 1`; the legal run after the prefix
  (`RPPrefix.ruleRunS_inv`) is its instance. -/

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset

namespace PX.RP

open MBL Matrix ImbrieModel PX.PW PX.RS

/-! ## Batch Z: the laws of `gpassZ` -/

section Laws
variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

section Y
variable {Y : GState L} (hP : P.Valid) (hω : AJGood.UnitBox ω) (hX : WellFormed P ω o Y.st)
  (hG : Y.st.GradedFinite)
include hP hω hX hG

/-- **Z-1** (J0)–(J9) of the intermediate state of the (ZN) pass (`gweak_inter` with the (ZN)
words in the pending ledger: they are `R`-words with a zero seed and the coefficient of their
kind; `ZWord.op_eq_zero` makes every operator clause trivial for them, the booking clauses are
those of `R`-words). -/
theorem gweakZ_inter' (θ0 : ℝ) (hS : P.Small θ0) (hC : 0 ≤ P.Cinvt) (hH : GHist P ω o Y.st) :
    InterWF P ω o (gpassZ P Y).inter := by
  have hI := gweak_inter P ω o θ0 hP hS hC hω hX hH hG
  have hX0 := hX.j0
  have hn : ∀ z : ZWord P Y.st, Y.st.part.IsBooking z.ext ∧
      MFI.SupportedOn (Y.st.part.phys z.ext) (Weak.nest P Y.st (Weak.R P Y.st z.seed) z.shells) :=
    fun z => WeakB.nest_supp P ω o hP hX z.1 z.shells (Weak.base Y.st z.seed)
      (Weak.R P Y.st z.seed) (WeakB.base_booking P ω o hP hX z.seed_sel)
      (WeakB.R_supp hP hX z.seed_sel) z.2.2.2
  have hwpos : ∀ z : ZWord P Y.st, 0 < z.weight := by
    intro z
    have h1 : 0 < ∏ i, Weak.tWeight P Y.st (z.shells i).1.1 (z.shells i).1.2 :=
      Finset.prod_pos fun i _ => WeakA.tWeight_pos P ω o hP hX0 _ _
    have h2 : (0 : ℝ) < 2 ^ z.1 / z.1.factorial := by positivity
    have h3 := WeakA.Rweight_pos P ω o hP hX0 z.seed
    unfold ZWord.weight
    positivity
  refine ⟨?_, ⟨hI.j1.gate, hI.j1.single⟩, ?_, (fun i _ => hI.j3ord i rfl),
    (fun j p x α I0 h => hI.j3pos j p x α I0 h),
    (fun i => hI.j4ord i), (fun j p x α I0 h => hI.j4pos j p x α I0 h), ?_, ?_,
    (fun j p x α I0 h => hI.j7 j p x α I0 h), ?_, ?_⟩
  · have h0 := hI.j0
    refine ⟨h0.ord, ?_, h0.atom_herm, h0.bare, h0.pos⟩
    rintro ((q | n) | z)
    · exact h0.pend (.inl q)
    · exact h0.pend (.inr n)
    · refine ⟨?_, ?_, hwpos z, subset_rfl⟩
      · change IsHermitian z.op
        rw [z.op_eq_zero]; exact isHermitian_zero
      · have := (hX0.ord z.seed).2.1
        change 1 ≤ (Y.st.ord.entry z.seed).grade + _
        omega
  · have h2 := hI.j2
    refine ⟨h2.ord, ?_, h2.pos⟩
    rintro ((q | n) | z)
    · exact h2.pend (.inl q)
    · exact h2.pend (.inr n)
    · obtain ⟨hb, -⟩ := hn z
      refine ⟨?_, ?_, hb, hb⟩
      · exact WeakB.supp_smul _ (hn z).2
      · exact Y.st.part.phys_mono Finset.subset_union_left
          (Y.st.part.phys_mono (WeakB.book_sub_base z.seed) (hX.j2.ord z.seed).2.1)
  · have h5 := hI.j5
    refine ⟨h5.ord, ?_⟩
    rintro j src ((q | n) | z) hj hout
    · exact h5.pend j src (.inl q) hj hout
    · exact h5.pend j src (.inr n) hj hout
    · change Commute _ z.op
      rw [z.op_eq_zero]; exact Commute.zero_right _
  · have h6 := hI.j6
    refine ⟨h6.ord, ?_, h6.pos, h6.table⟩
    rintro ((q | n) | z)
    · exact h6.pend (.inl q)
    · exact h6.pend (.inr n)
    · change ‖z.op‖ ≤ P.M z.weight z.grade
      rw [z.op_eq_zero, norm_zero]
      exact mul_nonneg (hwpos z).le (pow_nonneg (Params.Γ_nonneg hP) _)
  · exact ⟨fun j K ρ h => hI.j8.table j K ρ h, fun c => hI.j8.budget c⟩
  · have h9 := hI.j9
    have hz0 : (fun z : ZWord P Y.st => ‖(z.rec : PRecord L Y.st.part.n).op‖) = fun _ => 0 := by
      funext z; change ‖z.op‖ = 0; rw [z.op_eq_zero, norm_zero]
    have hzs : Summable fun z : ZWord P Y.st => (z.rec : PRecord L Y.st.part.n).op := by
      have : (fun z : ZWord P Y.st => (z.rec : PRecord L Y.st.part.n).op) = fun _ => 0 := by
        funext z; exact z.op_eq_zero
      rw [this]; exact summable_zero
    refine ⟨fun j => h9.diag j, h9.sum_ord, ?_, ?_⟩
    · refine Summable.sum (f := fun q : (pendW' P Y.st).idx ⊕ ZWord P Y.st =>
        ‖((pendWZ P Y.st).entry q).op‖) h9.sum_pend ?_
      change Summable fun z : ZWord P Y.st => ‖(z.rec : PRecord L Y.st.part.n).op‖
      rw [hz0]; exact summable_zero
    · have e1 := h9.replay
      have hs1 : Summable fun q : (pendW' P Y.st).idx => ((pendW' P Y.st).entry q).op :=
        Summable.of_norm h9.sum_pend
      change (wstate P Y.st).work (boxHam P.γ ω o L) = _ at e1
      change (wstate P Y.st).work (boxHam P.γ ω o L) =
        (wstate P Y.st).D + ∑' i, ((wstate P Y.st).ord.entry i).op +
          ∑' q : (pendW' P Y.st).idx ⊕ ZWord P Y.st, ((pendWZ P Y.st).entry q).op
      rw [Summable.tsum_sum (f := fun q : (pendW' P Y.st).idx ⊕ ZWord P Y.st =>
        ((pendWZ P Y.st).entry q).op) hs1 hzs]
      have ez : ∑' z : ZWord P Y.st, ((pendWZ P Y.st).entry (Sum.inr z)).op = 0 := by
        have : (fun z : ZWord P Y.st => ((pendWZ P Y.st).entry (Sum.inr z)).op) = fun _ => 0 := by
          funext z; exact z.op_eq_zero
        rw [this]; exact tsum_zero
      rw [ez, add_zero]
      exact e1

/-- **Z-2** the history after the (ZN) pass: per-grade finiteness of the pending ledger (the
(ZN) words of one grade are finitely many, as `R`-words: `wstate_pendGF`), and a raw ledger with
`N^R` raised by the (ZN) weights (`gweak_hist`). -/
theorem gweakZ_hist (hH : GHist P ω o Y.st) : GHist P ω o (gpassZ P Y).st := by
  obtain ⟨hGF, hpos, R, hR⟩ := gweak_hist P ω o hP hω hX hG hH
  have : Finite (ZSeed P Y.st) := Finite.of_injective
    (fun i : ZSeed P Y.st => (⟨i.1, i.2.1⟩ : {i // i ∈ Weak.sel P Y.st}))
    (fun a b e => Subtype.ext (by simpa using congrArg Subtype.val e))
  have hZ : ∀ p, Set.Finite {z : ZWord P Y.st | z.grade = p} := by
    intro p
    have hm : ∀ m : ℕ, Set.Finite (Set.univ : Set {w : ZSeed P Y.st × (Fin m → Weak.AccIx P Y.st) //
        1 ≤ m ∧ WeakB.RetK (P := P) (Weak.base Y.st w.1.1) w.2}) := fun m => Set.toFinite _
    have hsub : {z : ZWord P Y.st | z.grade = p} ⊆ ⋃ m ∈ (Finset.range (p + 1) : Set ℕ),
        (Sigma.mk m) '' Set.univ := by
      rintro ⟨m, x⟩ hw
      have hge : m ≤ ∑ i, Weak.tGrade P Y.st (x.1.2 i).1.1 (x.1.2 i).1.2 :=
        calc m = ∑ _i : Fin m, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun i _ => one_le_tGrade P ω o hP hω hX hG (x.1.2 i)
      have hw' : (Y.st.ord.entry x.1.1.1).grade +
          ∑ i : Fin m, Weak.tGrade P Y.st (x.1.2 i).1.1 (x.1.2 i).1.2 = p := hw
      simp only [Set.mem_iUnion, Set.mem_image, Finset.coe_range, Set.mem_Iio]
      exact ⟨m, by omega, x, Set.mem_univ _, rfl⟩
    exact (Set.Finite.biUnion (Finset.range (p + 1)).finite_toSet
      fun m _ => (hm m).image _).subset hsub
  have hGFZ : ∀ p, Set.Finite {q | ((gpassZ P Y).st.pend.entry q).grade = p} := by
    intro p
    refine (((hGF p).image (fun q => (Sum.inl q : (pendWZ P Y.st).idx))).union
      ((hZ p).image (fun z => (Sum.inr z : (pendWZ P Y.st).idx)))).subset ?_
    rintro (q | z) h
    · exact Or.inl ⟨q, h, rfl⟩
    · exact Or.inr ⟨z, h, rfl⟩
  refine ⟨hGFZ, hpos, ⟨⟨R.ι, R.fin, R.kind, R.owner⟩, ?_⟩⟩
  refine ⟨hR.ownerTable, hR.budget, hR.bareLoc, hR.bareInjR, hR.bareInjA, hR.bareDisj, hR.posData,
    hR.resData, hR.posReg, ?_⟩
  intro y p
  have h1 := hR.resReg y p
  have hs := resW_summable_of_pendGF hGFZ y p
  have hs1 : Summable fun q : (pendW' P Y.st).idx =>
      ((pendWZ P Y.st).entry (Sum.inl q)).resW y p := hs.comp_injective Sum.inl_injective
  have hs2 : Summable fun z : ZWord P Y.st => ((pendWZ P Y.st).entry (Sum.inr z)).resW y p :=
    hs.comp_injective Sum.inr_injective
  change ∑ r, (R.kind r).resW y p + ∑' q : (pendW' P Y.st).idx ⊕ ZWord P Y.st,
    ((pendWZ P Y.st).entry q).resW y p ≤
      (wstate P Y.st).Nres y p + ∑' z : ZWord P Y.st, z.rec.resW y p
  rw [Summable.tsum_sum (f := fun q : (pendW' P Y.st).idx ⊕ ZWord P Y.st =>
    ((pendWZ P Y.st).entry q).resW y p) hs1 hs2]
  have h1' : ∑ r, (R.kind r).resW y p + ∑' q : (pendW' P Y.st).idx,
      ((pendWZ P Y.st).entry (Sum.inl q)).resW y p ≤ (wstate P Y.st).Nres y p := h1
  have e' : ∑' z : ZWord P Y.st, ((pendWZ P Y.st).entry (Sum.inr z)).resW y p =
      ∑' z : ZWord P Y.st, z.rec.resW y p := rfl
  rw [e']
  linarith

/-- **Z-3** graded finiteness: the ordinary ledger is that of `gpass` (proved). -/
theorem gweakZ_gradedFinite : (gpassZ P Y).st.GradedFinite :=
  fun p => gweak_gradedFinite P ω o hP hω hX hG p

/-- **Z-4a** (P2) after the (ZN) pass (`gweak_p2`; a (ZN) word has the origin `o_g` and extent
`B_g ∪ ⋃ Σ_t ⊇ B_g`, as an `R`-word). -/
theorem gweakZ_p2 (h2 : P2 Y) : P2 (gpassZ P Y) := by
  have hg := gweak_p2 P ω o hP hω hX hG h2
  refine ⟨?_, ?_, ?_⟩
  · rintro ((q | n) | z)
    · exact hg.ival (.inl q)
    · exact hg.ival (.inr n)
    · have hb := WeakB.base_booking P ω o hP hX z.seed_sel
      exact ⟨Y.st.part.phys_interval hb, Y.st.part.phys_nonempty hb.1⟩
  · rintro ((q | n) | z)
    · exact hg.sub (.inl q)
    · exact hg.sub (.inr n)
    · exact Y.st.part.phys_mono Finset.subset_union_left
  · rintro ((q | n) | z)
    · exact hg.anchor (.inl q)
    · exact hg.anchor (.inr n)
    · exact Y.st.part.phys_mono (WeakB.book_sub_base z.seed) (hX.j2.ord z.seed).2.1

/-- **Z-4b** (P3) after the (ZN) pass (`gweak_p3`; the shells of a (ZN) word add at most
`s · Σ p_t` cells, `T2c`). -/
theorem gweakZ_p3 (h3 : P3 P Y) : P3 P (gpassZ P Y) := by
  have hg := gweak_p3 P ω o hP hω hX hG h3
  refine ⟨?_, ?_, ?_⟩
  · rintro ((q | n) | z)
    · exact hg.npos (.inl q)
    · exact hg.npos (.inr n)
    · exact (hX.j0.ord z.seed).2.1
  · rintro ((q | n) | z)
    · exact hg.grade (.inl q)
    · exact hg.grade (.inr n)
    · exact Nat.le_add_right _ _
  · rintro ((q | n) | z)
    · exact hg.reach (.inl q)
    · exact hg.reach (.inr n)
    · have h2 := shellBook_card P ω o hP hX z.shells
      show ((Weak.base Y.st z.seed ∪ univ.biUnion fun i => Weak.tBook Y.st (z.shells i).1.1 (z.shells i).1.2) \
          Y.st.part.meeting (Y.st.part.phys (Weak.base Y.st z.seed))).card +
        P.s * (Y.st.ord.entry z.seed).grade ≤ P.s * ((Y.st.ord.entry z.seed).grade + ∑ i, Weak.tGrade P Y.st (z.shells i).1.1 (z.shells i).1.2)
      rw [meeting_phys, mul_add]
      have h1 : ((Weak.base Y.st z.seed ∪ univ.biUnion fun i => Weak.tBook Y.st (z.shells i).1.1 (z.shells i).1.2) \ Weak.base Y.st z.seed).card ≤
          (univ.biUnion fun i => Weak.tBook Y.st (z.shells i).1.1 (z.shells i).1.2).card := by
        apply Finset.card_le_card
        intro c hc
        rw [Finset.mem_sdiff, Finset.mem_union] at hc
        rcases hc.1 with h | h
        · exact absurd h hc.2
        · exact h
      omega

/-- **Z-4c** `RegBound` after the (ZN) pass: the register is that of `gpass` (proved). -/
theorem gweakZ_reg (hr : RegBound P Y) : RegBound P (gpassZ P Y) :=
  gweak_reg P ω o hP hω hX hG hr

end Y

/-- **Z-4d** (Of) with the floor `b_k` after the (ZN) pass (the register is that of `gpass`;
proved). -/
theorem gweakZ_ofl {Y : GState L} (hP : P.Valid) (h : OFloor Y (P.a Y.st.k)) :
    OFloor (gpassZ P Y) (P.b Y.st.k) :=
  gweak_ofl P hP h

/-- **Z-4e** (O), live part (proved). -/
theorem gweakZ_live {Y : GState L} (h : ∀ q, Y.geo.live (Y.orig q) = true) :
    ∀ q, (gpassZ P Y).geo.live ((gpassZ P Y).orig q) = true := by
  rintro (q | z)
  · exact gweak_live P h q
  · rfl

/-- **Z-4f** (Z) after the (ZN) pass (proved): a (ZN) word is `0`. -/
theorem gweakZ_zero {Y : GState L} (h : ZeroO Y) : ZeroO (gpassZ P Y) := by
  rintro (q | z) hz
  · exact gweak_zero P h q hz
  · exact z.op_eq_zero

section Z5Aux

/-- A (ZN) word as an index of the skeleton's word sum. -/
def rpz_zmap {X : State L} (z : ZWord P X) :
    (X.ord.idx × Count.Pass.Kind) × (Σ m : ℕ, Fin m → Weak.AccIx P X) :=
  ((z.seed, if Weak.IsLong P X z.seed then .long else .res), ⟨z.1, z.shells⟩)

theorem rpz_zmap_injective (X : State L) : Function.Injective (rpz_zmap (P := P) (X := X)) := by
  rintro ⟨m, ⟨⟨⟨g, hg⟩, f⟩, h⟩⟩ ⟨m', ⟨⟨⟨g', hg'⟩, f'⟩, h'⟩⟩ he
  simp only [rpz_zmap, ZWord.seed, ZWord.shells, Prod.mk.injEq, Sigma.mk.inj_iff] at he
  obtain ⟨⟨h1, -⟩, rfl, h3⟩ := he
  have hf : f = f' := eq_of_heq h3
  subst hf
  subst h1
  rfl

theorem rpz_zweight_nonneg {Y : GState L} (hP : P.Valid) (hX : WellFormed P ω o Y.st)
    (z : ZWord P Y.st) : 0 ≤ z.weight := by
  have h1 : 0 < ∏ i, Weak.tWeight P Y.st (z.shells i).1.1 (z.shells i).1.2 :=
    Finset.prod_pos fun i _ => WeakA.tWeight_pos P ω o hP hX.j0 _ _
  have h2 : (0 : ℝ) < 2 ^ z.1 / z.1.factorial := by positivity
  have h3 := WeakA.Rweight_pos P ω o hP hX.j0 z.seed
  unfold ZWord.weight
  positivity

/-- All words of the (ZN) pass as indices of the skeleton's word sum. -/
def rpz_phi (X : State L) : (OWord P X ⊕ RWord P X) ⊕ ZWord P X →
    (X.ord.idx × Count.Pass.Kind) × (Σ m : ℕ, Fin m → Weak.AccIx P X)
  | .inl (.inl w) => wordMap P X w.1
  | .inl (.inr w) => wordMap P X w.1
  | .inr z => rpz_zmap P z

theorem rpz_phi_injective (X : State L) : Function.Injective (rpz_phi P X) := by
  have key : ∀ (w : Weak.Word P X) (z : ZWord P X), w.2.1.1.1.2 ≠ .res → w.2.1.1.1.2 ≠ .long →
      wordMap P X w ≠ rpz_zmap P z := by
    intro w z h1 h2 e
    have e1 : (kindOf w.2.1.1.1.2) = (if Weak.IsLong P X z.seed then .long else .res) :=
      congrArg (fun x => x.1.2) e
    by_cases hl : Weak.IsLong P X z.seed
    · rw [ite_p hl] at e1
      exact h2 (kindOf_injective (by simpa [kindOf] using e1))
    · rw [ite_n hl] at e1
      exact h1 (kindOf_injective (by simpa [kindOf] using e1))
  rintro (a | a) (b | b) hab
  · rcases a with a | a <;> rcases b with b | b
    · exact congrArg (fun w => Sum.inl (Sum.inl w)) (Subtype.ext (wordMap_injective P X hab))
    · exfalso
      have hab' := wordMap_injective P X hab
      have h1 := a.2
      have h2 := b.2
      rw [hab'] at h1
      exact h2 h1
    · exfalso
      have hab' := wordMap_injective P X hab
      have h1 := a.2
      have h2 := b.2
      rw [← hab'] at h2
      exact h1 h2
    · exact congrArg (fun w => Sum.inl (Sum.inr w)) (Subtype.ext (wordMap_injective P X hab))
  · exfalso
    rcases a with a | a
    · exact key a.1 b (oword_kind P a).1 (oword_kind P a).2 hab
    · have hab' : wordMap P X a.1 = rpz_zmap P b := hab
      have hg : a.1.2.1.1.1.1 = b.seed := congrArg (fun x => x.1.1) hab'
      exact rword_R_ne P a (hg ▸ b.seed_R)
  · exfalso
    rcases b with b | b
    · exact key b.1 a (oword_kind P b).1 (oword_kind P b).2 hab.symm
    · have hab' : wordMap P X b.1 = rpz_zmap P a := hab.symm
      have hg : b.1.2.1.1.1.1 = a.seed := congrArg (fun x => x.1.1) hab'
      exact rword_R_ne P b (hg ▸ a.seed_R)
  · exact congrArg Sum.inr (rpz_zmap_injective P X hab)

section Link
variable (K : Count.Consts) {Y : GState L} (hP : P.Valid) (hK : P.Compat K)
  (hX : WellFormed P ω o Y.st)

include hP hK hX in
theorem rpz_zword_term_le (y : Fin L) (p : ℕ) (z : ZWord P Y.st) :
    (if (Y.st.ord.entry z.seed).anchor = y ∧ z.grade = p then ENNReal.ofReal z.weight else 0) ≤
      wordTerm (skel P ω o K Y.st hP hK hX.j0 hX.j2 hX.j3 hX.j4) y p (rpz_zmap P z) := by
  split_ifs with hc
  · unfold wordTerm
    have hgr : (Y.st.ord.entry z.seed).grade +
        ∑ i, (skel P ω o K Y.st hP hK hX.j0 hX.j2 hX.j3 hX.j4).sgrade (z.shells i) = p := by
      rw [← hc.2]
      simp only [skel_sgrade]
      rfl
    have hret := z.2.2.2
    have hadm : (skel P ω o K Y.st hP hK hX.j0 hX.j2 hX.j3 hX.j4).AdmFrom
        (Weak.base Y.st z.seed) z.shells := by
      intro i
      obtain ⟨c, hc⟩ := hret i
      obtain ⟨hc1, hc2⟩ := mem_inter.1 hc
      refine ⟨c, hc1, ?_⟩
      rcases mem_union.1 hc2 with h | h
      · exact Or.inl h
      · obtain ⟨j, hj, hcj⟩ := mem_biUnion.1 h
        exact Or.inr ⟨j, (mem_filter.1 hj).2, hcj⟩
    have hs := WeakA.mem_selSet_of_mem_sel P z.seed_sel
    have e2 : ∏ i, (skel P ω o K Y.st hP hK hX.j0 hX.j2 hX.j3 hX.j4).sweight (z.shells i) =
        ∏ i, ENNReal.ofReal (Weak.tWeight P Y.st (z.shells i).1.1 (z.shells i).1.2) :=
      Finset.prod_congr rfl fun i _ => skel_sweight P ω o K hP hK hX.j0 hX.j2 hX.j3 hX.j4 (z.shells i)
    have h1 : (0 : ℝ) ≤ 2 ^ z.1 / (z.1.factorial : ℝ) := by positivity
    have hq := WeakA.Rweight_pos P ω o hP hX.j0 z.seed
    have hsw : (skel P ω o K Y.st hP hK hX.j0 hX.j2 hX.j3 hX.j4).seedWeight
        (rpz_zmap P z).1 = ENNReal.ofReal (Weak.Rweight P Y.st z.seed) := by
      by_cases hl : Weak.IsLong P Y.st z.seed
      · have e : (rpz_zmap P z).1 = (z.seed, .long) := by simp [rpz_zmap, hl]
        rw [e]
        simp only [Count.Pass.seedWeight]
        split_ifs with hc
        · show ENNReal.ofReal (Y.st.ord.entry z.seed).weight = _
          unfold Weak.Rweight; rw [ite_p hl]
        · exact absurd ⟨hs, decide_eq_true hl⟩ hc
      · have e : (rpz_zmap P z).1 = (z.seed, .res) := by simp [rpz_zmap, hl]
        rw [e]
        simp only [Count.Pass.seedWeight]
        split_ifs with hc
        · show _ = ENNReal.ofReal (Weak.Rweight P Y.st z.seed)
          unfold Weak.Rweight
          rw [ite_neg' hl]
          show ENNReal.ofReal (K.Cres * (1 + ((Y.st.ord.entry z.seed).grade : ℝ)) ^ 5) *
            ENNReal.ofReal (Y.st.ord.entry z.seed).weight = _
          rw [hK.2.2.2.1, ← ENNReal.ofReal_mul (by have := hP.Cres; positivity)]
        · exact absurd ⟨hs, decide_eq_false hl⟩ hc
    have hbk : (skel P ω o K Y.st hP hK hX.j0 hX.j2 hX.j3 hX.j4).seedBook (rpz_zmap P z).1 =
        Weak.base Y.st z.seed := by
      by_cases hl : Weak.IsLong P Y.st z.seed
      · have e : (rpz_zmap P z).1 = (z.seed, .long) := by simp [rpz_zmap, hl]
        rw [e]; rfl
      · have e : (rpz_zmap P z).1 = (z.seed, .res) := by simp [rpz_zmap, hl]
        rw [e]; rfl
    split_ifs with hc'
    swap
    · exact absurd ⟨z.2.2.1, by rw [hbk]; exact hadm, hc.1, hgr⟩ hc'
    refine le_of_eq ?_
    show ENNReal.ofReal z.weight = Count.Pass.cm z.1 *
      (skel P ω o K Y.st hP hK hX.j0 hX.j2 hX.j3 hX.j4).seedWeight (rpz_zmap P z).1 *
      ∏ i, (skel P ω o K Y.st hP hK hX.j0 hX.j2 hX.j3 hX.j4).sweight (z.shells i)
    rw [e2, hsw]
    unfold Count.Pass.cm ZWord.weight
    rw [ENNReal.ofReal_mul (mul_nonneg h1 hq.le), ENNReal.ofReal_mul h1,
      ENNReal.ofReal_prod_of_nonneg fun i _ => (WeakA.tWeight_pos P ω o hP hX.j0 _ _).le]
  · exact bot_le

include hP hK hX in
theorem rpz_gskel_ordw (hpw : PendWF P Y) (hG : Y.st.GradedFinite) (y : Fin L) (p : ℕ)
    (s : Finset (gpassZ P Y).st.ord.idx) (t : Finset (gpassZ P Y).st.pend.idx)
    (hs : ∀ i ∈ s, ((gpassZ P Y).st.ord.entry i).anchor = y ∧
      ((gpassZ P Y).st.ord.entry i).grade = p)
    (ht : ∀ q ∈ t, ((gpassZ P Y).st.pend.entry q).anchor = y ∧
      ((gpassZ P Y).st.pend.entry q).grade = p ∧ ((gpassZ P Y).ori q).n < p) :
    ENNReal.ofReal (∑ i ∈ s, ((gpassZ P Y).st.ord.entry i).weight +
        ∑ q ∈ t, ((gpassZ P Y).st.pend.entry q).weight) ≤
      (gskel P ω o K hP hK hX hpw).oldInv y p + (gskel P ω o K hP hK hX hpw).pwordInv y p +
        (gskel P ω o K hP hK hX hpw).wordInv y p + (gskel P ω o K hP hK hX hpw).qwordInv y p := by
  have hw : ∀ i, 0 ≤ (Y.st.ord.entry i).weight := fun i => (hX.j0.ord i).2.2.le
  have hw' : ∀ q, 0 ≤ (Y.st.pend.entry q).weight := fun q => (hX.j0.pend q).2.2.1.le
  have hww : ∀ w : Weak.Word P Y.st, 0 ≤ Weak.wWeight P Y.st w := by
    rintro ⟨m, ⟨⟨sd, f⟩, hm, hret⟩⟩
    unfold Weak.wWeight
    exact mul_nonneg (mul_nonneg (by positivity) (sWeight_nonneg P ω o hP hX.j0 _))
      (prod_nonneg fun i _ => (WeakA.tWeight_pos P ω o hP hX.j0 _ _).le)
  have hzw := rpz_zweight_nonneg P ω o hP hX (Y := Y)
  have key : ∀ (s : Finset ({i // i ∉ Weak.sel P Y.st} ⊕ OWord P Y.st))
      (t : Finset (Y.st.pend.idx ⊕ ({i // i ∈ Weak.sel P Y.st} ⊕ RWord P Y.st ⊕ QWord P Y.st)))
      (tz : Finset (ZWord P Y.st)),
      (∀ i ∈ s, ((ordW' P Y.st).entry i).anchor = y ∧ ((ordW' P Y.st).entry i).grade = p) →
      (∀ q ∈ t, ((pendW' P Y.st).entry q).anchor = y ∧ ((pendW' P Y.st).entry q).grade = p ∧
        ((gpass P Y).ori q).n < p) →
      (∀ z ∈ tz, (Y.st.ord.entry z.seed).anchor = y ∧ z.grade = p ∧
        (Y.st.ord.entry z.seed).grade < p) →
      ENNReal.ofReal (∑ i ∈ s, ((ordW' P Y.st).entry i).weight +
        (∑ q ∈ t, ((pendW' P Y.st).entry q).weight + ∑ z ∈ tz, z.weight)) ≤
      (gskel P ω o K hP hK hX hpw).oldInv y p + (gskel P ω o K hP hK hX hpw).pwordInv y p +
        (gskel P ω o K hP hK hX hpw).wordInv y p + (gskel P ω o K hP hK hX hpw).qwordInv y p := by
    intro s t tz hs ht htz
    have B1 : ENNReal.ofReal (∑ i ∈ s.toLeft, (Y.st.ord.entry i.1).weight) ≤
        (gskel P ω o K hP hK hX hpw).oldInv y p := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hw i.1]
      unfold Count.Pass.oldInv
      refine sum_inj_le Subtype.val Subtype.val_injective _ _ s.toLeft fun i hi => ?_
      have h1 := hs (Sum.inl i) (Finset.mem_toLeft.1 hi)
      have hb : P.b Y.st.k ≤ (Y.st.ord.entry i.1).grade := by
        by_contra hlt
        exact i.2 ((Weak.sel_eq P Y.st hG i.1).2 ⟨hX.j4.ord i.1, not_le.1 hlt⟩)
      have hc : (gskel P ω o K hP hK hX hpw).b ≤ (gskel P ω o K hP hK hX hpw).rgrade i.1 ∧
          (gskel P ω o K hP hK hX hpw).ranchor i.1 = y ∧
          (gskel P ω o K hP hK hX hpw).rgrade i.1 = p := ⟨hb, h1.1, h1.2⟩
      exact le_of_le_of_eq le_rfl (ite_p hc _ _).symm
    have B2 : ENNReal.ofReal (∑ q ∈ t.toLeft, (Y.st.pend.entry q).weight) ≤
        (gskel P ω o K hP hK hX hpw).pwordInv y p := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hw' i]
      unfold GPass.pwordInv
      refine sum_inj_le id Function.injective_id _ _ t.toLeft fun q hq => ?_
      have h1 := ht (Sum.inl q) (Finset.mem_toLeft.1 hq)
      have hc : (gskel P ω o K hP hK hX hpw).qanchor q = y ∧
          (gskel P ω o K hP hK hX hpw).qgrade q = p ∧ (gskel P ω o K hP hK hX hpw).qn q < p :=
        ⟨h1.1, h1.2.1, h1.2.2⟩
      exact le_of_le_of_eq le_rfl (ite_p hc _ _).symm
    have B3 : ENNReal.ofReal (∑ w ∈ s.toRight, Weak.wWeight P Y.st w.1 +
        (∑ w ∈ t.toRight.toRight.toLeft, Weak.wWeight P Y.st w.1 + ∑ z ∈ tz, z.weight)) ≤
        (gskel P ω o K hP hK hX hpw).wordInv y p := by
      rw [ENNReal.ofReal_add (sum_nonneg fun w _ => hww w.1)
          (add_nonneg (sum_nonneg fun w _ => hww w.1) (sum_nonneg fun z _ => hzw z)),
        ENNReal.ofReal_add (sum_nonneg fun w _ => hww w.1) (sum_nonneg fun z _ => hzw z),
        ENNReal.ofReal_sum_of_nonneg fun w _ => hww w.1,
        ENNReal.ofReal_sum_of_nonneg fun w _ => hww w.1,
        ENNReal.ofReal_sum_of_nonneg fun z _ => hzw z]
      have hds1 := Finset.sum_disjSum s.toRight t.toRight.toRight.toLeft
        (fun z => Sum.elim (fun w : OWord P Y.st => ENNReal.ofReal (Weak.wWeight P Y.st w.1))
          (fun w : RWord P Y.st => ENNReal.ofReal (Weak.wWeight P Y.st w.1)) z)
      have hds2 := Finset.sum_disjSum (s.toRight.disjSum t.toRight.toRight.toLeft) tz
        (fun z => Sum.elim (Sum.elim (fun w : OWord P Y.st => ENNReal.ofReal (Weak.wWeight P Y.st w.1))
          (fun w : RWord P Y.st => ENNReal.ofReal (Weak.wWeight P Y.st w.1)))
          (fun z : ZWord P Y.st => ENNReal.ofReal z.weight) z)
      simp only [Sum.elim_inl, Sum.elim_inr] at hds1 hds2
      rw [hds1] at hds2
      rw [← add_assoc, ← hds2]
      refine le_trans (sum_inj_le _ (rpz_phi_injective P Y.st) _
        (wordTerm (skel P ω o K Y.st hP hK hX.j0 hX.j2 hX.j3 hX.j4) y p) _ ?_)
        (le_of_eq (wordInv_eq_tsum (gskel P ω o K hP hK hX hpw).toPass y p).symm)
      intro z hz
      rcases z with (w | w) | w
      · have hmem : w ∈ s.toRight := by simpa using hz
        have h := hs (Sum.inr w) (Finset.mem_toRight.1 hmem)
        have hc : (Y.st.ord.entry w.1.2.1.1.1.1).anchor = y ∧ Weak.wGrade P Y.st w.1 = p := h
        have := word_term_le P ω o K hP hK hX.j0 hX.j2 hX.j3 hX.j4 hG y p w.1
        rw [ite_p hc] at this
        exact this
      · have hmem : Sum.inr (Sum.inr (Sum.inl w)) ∈ t := by simpa using hz
        have h := ht _ hmem
        have hc : (Y.st.ord.entry w.1.2.1.1.1.1).anchor = y ∧ Weak.wGrade P Y.st w.1 = p :=
          ⟨h.1, h.2.1⟩
        have := word_term_le P ω o K hP hK hX.j0 hX.j2 hX.j3 hX.j4 hG y p w.1
        rw [ite_p hc] at this
        exact this
      · have hmem : w ∈ tz := by simpa using hz
        have h := htz w hmem
        have hc : (Y.st.ord.entry w.seed).anchor = y ∧ w.grade = p := ⟨h.1, h.2.1⟩
        have := rpz_zword_term_le P ω o K hP hK hX y p w
        rw [ite_p hc] at this
        exact this
    have B4 : ENNReal.ofReal (∑ w ∈ t.toRight.toRight.toRight, w.weight) ≤
        (gskel P ω o K hP hK hX hpw).qwordInv y p := by
      rw [ENNReal.ofReal_sum_of_nonneg fun w _ => qweight_nonneg P ω o w hX hP,
        qwordInv_eq_tsum]
      refine sum_inj_le (qmap P) (qmap_injective P Y.st) _ _ _ fun w hw => ?_
      have hmem : Sum.inr (Sum.inr (Sum.inr w)) ∈ t := by simpa using hw
      have h := ht _ hmem
      have hc : (Y.st.pend.entry w.seed).anchor = y ∧ w.grade = p := ⟨h.1, h.2.1⟩
      have := qword_term_le P ω o K hP hK hX hpw y p w
      rw [ite_p hc] at this
      exact this
    have h1 : t.toRight.toLeft = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      have h := ht (Sum.inr (Sum.inl i)) (by simpa using hi)
      have h2 : (Y.st.ord.entry i.1).grade = p := h.2.1
      have h3 : (Y.st.ord.entry i.1).grade < p := h.2.2
      omega
    have hsum : ∑ i ∈ s, ((ordW' P Y.st).entry i).weight +
        (∑ q ∈ t, ((pendW' P Y.st).entry q).weight + ∑ z ∈ tz, z.weight) =
        (∑ i ∈ s.toLeft, (Y.st.ord.entry i.1).weight +
          ∑ q ∈ t.toLeft, (Y.st.pend.entry q).weight) +
        (∑ w ∈ s.toRight, Weak.wWeight P Y.st w.1 +
          (∑ w ∈ t.toRight.toRight.toLeft, Weak.wWeight P Y.st w.1 + ∑ z ∈ tz, z.weight)) +
        ∑ w ∈ t.toRight.toRight.toRight, w.weight := by
      rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight (s := s),
        Finset.sum_sum_eq_sum_toLeft_add_sum_toRight (s := t),
        Finset.sum_sum_eq_sum_toLeft_add_sum_toRight (s := t.toRight),
        Finset.sum_sum_eq_sum_toLeft_add_sum_toRight (s := t.toRight.toRight), h1,
        Finset.sum_empty]
      have e1 : ∑ x ∈ s.toLeft, ((ordW' P Y.st).entry (Sum.inl x)).weight =
        ∑ i ∈ s.toLeft, (Y.st.ord.entry i.1).weight := rfl
      have e2 : ∑ x ∈ s.toRight, ((ordW' P Y.st).entry (Sum.inr x)).weight =
        ∑ w ∈ s.toRight, Weak.wWeight P Y.st w.1 := rfl
      have e3 : ∑ x ∈ t.toLeft, ((pendW' P Y.st).entry (Sum.inl x)).weight =
        ∑ q ∈ t.toLeft, (Y.st.pend.entry q).weight := rfl
      have e4 : ∑ x ∈ t.toRight.toRight.toLeft,
          ((pendW' P Y.st).entry (Sum.inr (Sum.inr (Sum.inl x)))).weight =
        ∑ w ∈ t.toRight.toRight.toLeft, Weak.wWeight P Y.st w.1 := rfl
      have e5 : ∑ x ∈ t.toRight.toRight.toRight,
          ((pendW' P Y.st).entry (Sum.inr (Sum.inr (Sum.inr x)))).weight =
        ∑ w ∈ t.toRight.toRight.toRight, w.weight := rfl
      rw [e1, e2, e3, e4, e5]
      ring
    rw [hsum]
    have hA : ENNReal.ofReal (∑ i ∈ s.toLeft, (Y.st.ord.entry i.1).weight +
          ∑ q ∈ t.toLeft, (Y.st.pend.entry q).weight) ≤
        ENNReal.ofReal (∑ i ∈ s.toLeft, (Y.st.ord.entry i.1).weight) +
          ENNReal.ofReal (∑ q ∈ t.toLeft, (Y.st.pend.entry q).weight) := ENNReal.ofReal_add_le
    refine le_trans ENNReal.ofReal_add_le ?_
    refine le_trans (add_le_add ENNReal.ofReal_add_le le_rfl) ?_
    exact add_le_add (add_le_add (hA.trans (add_le_add B1 B2)) B3) B4
  have hsplit : ∀ t : Finset ((pendW' P Y.st).idx ⊕ ZWord P Y.st),
      ∑ q ∈ t, ((pendWZ P Y.st).entry q).weight =
      ∑ q ∈ t.toLeft, ((pendW' P Y.st).entry q).weight + ∑ z ∈ t.toRight, z.weight := fun t => by
    rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]; rfl
  have hk := key s t.toLeft t.toRight hs
    (fun q hq => ht (Sum.inl q) (Finset.mem_toLeft.1 hq))
    (fun z hz => ht (Sum.inr z) (Finset.mem_toRight.1 hz))
  exact le_of_eq_of_le (congrArg ENNReal.ofReal (congrArg (_ + ·) (hsplit t))) hk

include hP hK hX in
theorem rpz_gskel_Nres (hpw : PendWF P Y) (hG : Y.st.GradedFinite) (y : Fin L) (p : ℕ) :
    ENNReal.ofReal ((gpassZ P Y).st.Nres y p) ≤ ENNReal.ofReal (Y.st.Nres y p) +
      (gskel P ω o K hP hK hX hpw).resNew y p + (gskel P ω o K hP hK hX hpw).wordInv y p +
        (gskel P ω o K hP hK hX hpw).qwordInv y p := by
  have hww : ∀ w : Weak.Word P Y.st, 0 ≤ Weak.wWeight P Y.st w := by
    rintro ⟨m, ⟨⟨sd, f⟩, hm, hret⟩⟩
    unfold Weak.wWeight
    exact mul_nonneg (mul_nonneg (by positivity) (sWeight_nonneg P ω o hP hX.j0 _))
      (prod_nonneg fun i _ => (WeakA.tWeight_pos P ω o hP hX.j0 _ _).le)
  have hzw := rpz_zweight_nonneg P ω o hP hX (Y := Y)
  have hn : ∀ n : NewIdx P Y.st, 0 ≤ (newEntry P Y.st n).resW y p := by
    intro n
    unfold PRecord.resW
    split_ifs
    · rcases n with i | w | w
      · exact (WeakA.Rweight_pos P ω o hP hX.j0 i.1).le
      · exact hww w.1
      · exact qweight_nonneg P ω o w hX hP
    · exact le_rfl
  have hz : ∀ z : ZWord P Y.st, 0 ≤ z.rec.resW y p := by
    intro z
    unfold PRecord.resW
    split_ifs
    · exact hzw z
    · exact le_rfl
  have hN0 : 0 ≤ ∑' n : NewIdx P Y.st, (newEntry P Y.st n).resW y p :=
    tsum_nonneg hn
  show ENNReal.ofReal (Y.st.Nres y p + ∑' n : NewIdx P Y.st, (newEntry P Y.st n).resW y p +
    ∑' z : ZWord P Y.st, z.rec.resW y p) ≤ _
  refine le_trans ENNReal.ofReal_add_le ?_
  refine le_trans (add_le_add ENNReal.ofReal_add_le le_rfl) ?_
  refine le_trans (add_le_add (add_le_add le_rfl (ofReal_tsum_le_tsum_ofReal _ hn))
    (ofReal_tsum_le_tsum_ofReal _ hz)) ?_
  rw [Summable.tsum_sum (f := fun n : NewIdx P Y.st => ENNReal.ofReal ((newEntry P Y.st n).resW y p))
      ENNReal.summable ENNReal.summable]
  rw [Summable.tsum_sum (f := fun n : RWord P Y.st ⊕ QWord P Y.st =>
      ENNReal.ofReal ((newEntry P Y.st (Sum.inr n)).resW y p))
      ENNReal.summable ENNReal.summable]
  have T1 : ∑' i : {i // i ∈ Weak.sel P Y.st},
      ENNReal.ofReal ((newEntry P Y.st (Sum.inl i)).resW y p) ≤
      (gskel P ω o K hP hK hX hpw).resNew y p := by
    show _ ≤ (skel P ω o K Y.st hP hK hX.j0 hX.j2 hX.j3 hX.j4).resNew y p
    rw [skel_resNew]
    unfold Skel.resNew
    refine tsum_inj_le Subtype.val Subtype.val_injective _ _ fun i => ?_
    have hsel := (Weak.sel_eq P Y.st hG i.1).1 i.2
    show ENNReal.ofReal (if (Y.st.ord.entry i.1).anchor = y ∧ (Y.st.ord.entry i.1).grade = p
      then Weak.Rweight P Y.st i.1 else 0) ≤ _
    by_cases hc : (Y.st.ord.entry i.1).anchor = y ∧ (Y.st.ord.entry i.1).grade = p
    · rw [ite_p hc]
      exact le_of_le_of_eq le_rfl (ite_p ⟨hsel, hc⟩ _ _).symm
    · rw [ite_n hc, ENNReal.ofReal_zero]
      exact bot_le
  have T2 : ∑' w : RWord P Y.st ⊕ ZWord P Y.st,
      Sum.elim (fun w : RWord P Y.st => ENNReal.ofReal ((newEntry P Y.st (Sum.inr (Sum.inl w))).resW y p))
        (fun z : ZWord P Y.st => ENNReal.ofReal (z.rec.resW y p)) w ≤
      (gskel P ω o K hP hK hX hpw).wordInv y p := by
    refine le_trans (tsum_inj_le (fun w => rpz_phi P Y.st (Sum.elim (fun w => Sum.inl (Sum.inr w))
      Sum.inr w))
      (fun a b h => ?_) _
      (wordTerm (skel P ω o K Y.st hP hK hX.j0 hX.j2 hX.j3 hX.j4) y p) fun w => ?_)
      (le_of_eq (wordInv_eq_tsum (gskel P ω o K hP hK hX hpw).toPass y p).symm)
    · have := rpz_phi_injective P Y.st h
      rcases a with a | a <;> rcases b with b | b <;> simp at this
      · rw [this]
      · rw [this]
    · rcases w with w | w
      · have := word_term_le P ω o K hP hK hX.j0 hX.j2 hX.j3 hX.j4 hG y p w.1
        refine le_trans (le_of_eq ?_) this
        show ENNReal.ofReal (if (Y.st.ord.entry w.1.2.1.1.1.1).anchor = y ∧
          Weak.wGrade P Y.st w.1 = p then Weak.wWeight P Y.st w.1 else 0) = _
        by_cases hc : (Y.st.ord.entry w.1.2.1.1.1.1).anchor = y ∧ Weak.wGrade P Y.st w.1 = p
        · rw [ite_p hc, ite_p hc]
        · rw [ite_n hc, ite_n hc, ENNReal.ofReal_zero]
      · have := rpz_zword_term_le P ω o K hP hK hX y p w
        refine le_trans (le_of_eq ?_) this
        show ENNReal.ofReal (if (Y.st.ord.entry w.seed).anchor = y ∧ w.grade = p
          then w.weight else 0) = _
        by_cases hc : (Y.st.ord.entry w.seed).anchor = y ∧ w.grade = p
        · rw [ite_p hc, ite_p hc]
        · rw [ite_n hc, ite_n hc, ENNReal.ofReal_zero]
  have T3 : ∑' w : QWord P Y.st,
      ENNReal.ofReal ((newEntry P Y.st (Sum.inr (Sum.inr w))).resW y p) ≤
      (gskel P ω o K hP hK hX hpw).qwordInv y p := by
    rw [qwordInv_eq_tsum]
    refine tsum_inj_le (qmap P) (qmap_injective P Y.st) _ _ fun w => ?_
    have := qword_term_le P ω o K hP hK hX hpw y p w
    refine le_trans (le_of_eq ?_) this
    show ENNReal.ofReal (if (Y.st.pend.entry w.seed).anchor = y ∧ w.grade = p
      then w.weight else 0) = _
    by_cases hc : (Y.st.pend.entry w.seed).anchor = y ∧ w.grade = p
    · rw [ite_p hc, ite_p hc]
    · rw [ite_n hc, ite_n hc, ENNReal.ofReal_zero]
  rw [Summable.tsum_sum (f := fun w : RWord P Y.st ⊕ ZWord P Y.st =>
    Sum.elim (fun w : RWord P Y.st => ENNReal.ofReal ((newEntry P Y.st (Sum.inr (Sum.inl w))).resW y p))
        (fun z : ZWord P Y.st => ENNReal.ofReal (z.rec.resW y p)) w)
    ENNReal.summable ENNReal.summable] at T2
  simp only [Sum.elim_inl, Sum.elim_inr] at T2
  have e : ∀ A B C D E : ENNReal, A + (B + (C + D)) + E = A + B + (C + E) + D := by
    intros; ring
  rw [e]
  exact add_le_add (add_le_add (add_le_add le_rfl T1) T2) T3
end Link


theorem rpz_j10G (θ0 : ℝ) (K : Count.Consts)
    (hP : P.Valid) (hS : P.Small θ0) (hK : P.Compat K) {Y : GState L}
    (hX : WellFormed P ω o Y.st) (hH : GHist P ω o Y.st) (hpw : PendWF P Y)
    (hG : Y.st.GradedFinite) (hJ : J10G P Y) : J10GI P (gpassZ P Y) := by
  set K' := K.crowd (Count.c2 (P.θc θ0)) with hK'
  have hOk := Params.Compat.ok hP hK
  have hcinv : Count.Cinvt K' ≤ P.Cinvt := Params.Compat.cinvt_crowd hOk hS hK
  have h15 : (0 : ℝ) ≤ Count.Cinvt K' := by
    unfold Count.Cinvt; exact le_trans (by norm_num) (le_max_left _ _)
  have hC : 0 ≤ P.Cinvt := h15.trans hcinv
  set k := Y.st.k with hk
  have hD1 : 1 ≤ P.Dprev k := J10Pass.one_le_Dprev P hP hC k
  have hD0 : 0 ≤ P.Dprev k := zero_le_one.trans hD1
  have hDn0 : ∀ j, 0 ≤ P.Dprev j := fun j => Dprev_nonneg P j
  have hDδ : ENNReal.ofReal (P.Dprev k) * (gskel P ω o K hP hK hX hpw).δ ≤
      ENNReal.ofReal (P.θc θ0) := by
    show ENNReal.ofReal (P.Dprev k) *
      (if P.kc = ⊤ then 0 else ENNReal.ofReal P.δaux) ≤ ENNReal.ofReal (P.θc θ0)
    unfold Params.θc
    split_ifs with hkc
    · simp
    · rw [← ENNReal.ofReal_mul hD0]
      exact ENNReal.ofReal_le_ofReal (Params.Dprev_mul_δaux_le hP hS hC hkc k)
  have hab : (gskel P ω o K hP hK hX hpw).a ≤ (gskel P ω o K hP hK hX hpw).b := by
    show P.a k ≤ P.b k
    have := hP.a_mono (Nat.lt_succ_self k)
    exact this.le
  have ha : 1 ≤ (gskel P ω o K hP hK hX hpw).ashell := hP.one_le_ashell k
  have hDnext : Count.Dnext K' (P.Dprev k) (gskel P ω o K hP hK hX hpw).ashell ≤
      P.Dprev (k + 1) := by
    show P.Dprev k * Real.exp (Count.Cinvt K' * Real.log (Real.exp 1 * (P.ashell k : ℕ)) /
        (P.ashell k : ℕ)) ≤ P.Dprev k * Real.exp (P.Cinvt * Real.log (Real.exp 1 *
          (P.ashell k : ℕ)) / (P.ashell k : ℕ))
    have h1 : (1 : ℝ) ≤ P.ashell k := by exact_mod_cast hP.one_le_ashell k
    have h2 : 0 ≤ Real.log (Real.exp 1 * P.ashell k) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) h1)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hD0
    have : 0 ≤ Real.log (Real.exp 1 * P.ashell k) / P.ashell k := by positivity
    calc Count.Cinvt K' * Real.log (Real.exp 1 * P.ashell k) / P.ashell k
        = Count.Cinvt K' * (Real.log (Real.exp 1 * P.ashell k) / P.ashell k) := by ring
      _ ≤ P.Cinvt * (Real.log (Real.exp 1 * P.ashell k) / P.ashell k) :=
          mul_le_mul_of_nonneg_right hcinv this
      _ = _ := by ring
  have hDp : ∀ p : ℕ, Count.Dnext K' (P.Dprev k) (gskel P ω o K hP hK hX hpw).ashell ^ p ≤
      P.Dprev (k + 1) ^ p := fun p => by
    refine pow_le_pow_left₀ ?_ hDnext p
    show 0 ≤ P.Dprev k * Real.exp _
    positivity
  have hpow : ∀ p : ℕ, ENNReal.ofReal (P.Dprev k) ^ p = ENNReal.ofReal (P.Dprev k ^ p) :=
    fun p => (ENNReal.ofReal_pow hD0 p).symm
  have hC0 : ∀ p : ℕ, 0 ≤ P.Cres * (1 + (p : ℝ)) ^ 5 := fun p => by
    have := hP.Cres; positivity
  have hKC : K.Cres = P.Cres := hK.2.2.2.1
  have hout := fun y p => (gskel P ω o K hP hK hX hpw).out_le hOk ha hab hD1
    (Params.θc_nonneg hS) (Params.θc_lt_one hS) hDδ
    (fun y n => ENNReal.ofReal (Y.st.Nres y n)) (fun y n => ENNReal.ofReal (Y.st.Npos y n))
    (fun y n => gskel_hord P ω o K hP hK hX hpw hJ y n)
    (fun z j => by
      rw [hpow]
      exact (gskel_hpos P ω o K hP hK hX hpw hH z j).trans
        (ENNReal.ofReal_le_ofReal (hJ.j10.Npos z j)))
    (fun y n => gskel_hres P ω o K hP hK hX hpw hH y n)
    (fun y n => by
      rw [hpow, hKC, ← ENNReal.ofReal_mul (hC0 n)]
      exact ENNReal.ofReal_le_ofReal (hJ.j10.Nres y n))
    (fun y n hn => by rw [hpow]; exact ENNReal.ofReal_le_ofReal (hJ.resHi y n hn))
    (fun y n => by rw [hpow]; exact ENNReal.ofReal_le_ofReal (hJ.j10.Npos y n))
    y p
  have hnn : ∀ p : ℕ, 0 ≤ P.Dprev (k + 1) ^ p := fun p => pow_nonneg (hDn0 _) p
  refine ⟨fun y p s t hs ht => ?_, fun y p => ?_, fun y p => ?_, fun y p => ?_⟩
  · have h1 := rpz_gskel_ordw P ω o K hP hK hX hpw hG y p s t hs ht
    have h2 := (hout y p).1
    refine (ENNReal.ofReal_le_ofReal_iff (hnn p)).1 (h1.trans (h2.trans ?_))
    exact ENNReal.ofReal_le_ofReal (hDp p)
  · have h1 : ENNReal.ofReal ((gpassZ P Y).st.Npos y p) ≤ ENNReal.ofReal (Y.st.Npos y p) +
        (gskel P ω o K hP hK hX hpw).promoted y p := by
      rw [show (gskel P ω o K hP hK hX hpw).promoted = Skel.promoted P Y.st from
        skel_promoted P ω o K hP hK hX.j0 hX.j2 hX.j3 hX.j4]
      exact J10Pass.gskel_Npos_le P ω o hX.j0 hG y p
    have h2 := (hout y p).2.2.2
    refine (ENNReal.ofReal_le_ofReal_iff (hnn p)).1 (h1.trans (h2.trans ?_))
    exact ENNReal.ofReal_le_ofReal (hDp p)
  · have h1 := rpz_gskel_Nres P ω o K hP hK hX hpw hG y p
    have h2 := (hout y p).2.1
    have hr : ENNReal.ofReal (P.Cres * (1 + (p : ℝ)) ^ 5 * P.Dprev (k + 1) ^ p) =
        ENNReal.ofReal (K.Cres * (1 + (p : ℝ)) ^ 5) * ENNReal.ofReal (P.Dprev (k + 1) ^ p) := by
      rw [ENNReal.ofReal_mul (hC0 p), hKC]
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hC0 p) (hnn p))).1 ?_
    rw [hr]
    refine h1.trans (h2.trans ?_)
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hDp p))
  · intro hb
    have h1 := rpz_gskel_Nres P ω o K hP hK hX hpw hG y p
    have h2 := (hout y p).2.2.1 hb
    refine (ENNReal.ofReal_le_ofReal_iff (hnn p)).1 (h1.trans (h2.trans ?_))
    exact ENNReal.ofReal_le_ofReal (hDp p)

end Z5Aux

/-- **Z-5** the inventory of the intermediate state of the (ZN) pass (`gweak_j10G`): the count
of `pending_inventory.md` §3 already bounds the (ZN) words (`RP_log.md` §5: the seed weight
`R_g` of every selected `g` is counted, zero or not, and `Count.Pass.seedWeight` does not model
W9); the link `PWCountLink.gskel_ordw` must inject the (ZN) words at the index `(g, .res/.long)`
of `wordInv`, beside the `R`-words. -/
theorem gweakZ_j10G (θ0 : ℝ) (K : Count.Consts) (hP : P.Valid) (hS : P.Small θ0)
    (hK : P.Compat K) {Y : GState L} (hX : WellFormed P ω o Y.st) (hH : GHist P ω o Y.st)
    (hpw : PendWF P Y) (hG : Y.st.GradedFinite) (hJ : J10G P Y) : J10GI P (gpassZ P Y) := by
  exact rpz_j10G P ω o θ0 K hP hS hK hX hH hpw hG hJ

/-- **The (ZN) pass satisfies the laws** (assembled from Z-1 … Z-5). -/
theorem gpassZ_laws (θ0 : ℝ) (K : Count.Consts) (hP : P.Valid) (hS : P.Small θ0)
    (hK : P.Compat K) (hω : AJGood.UnitBox ω) : PassLaws P ω o (L := L) (gpassZ P) where
  clock := fun _ => rfl
  U := fun _ => rfl
  inter := fun _ h => gweakZ_inter' P ω o hP hω h.wf h.gf θ0 hS hK.cinvt_nonneg h.hist
  hist := fun _ h => gweakZ_hist P ω o hP hω h.wf h.gf h.hist
  gf := fun _ h => gweakZ_gradedFinite P ω o hP hω h.wf h.gf
  pend := fun _ h =>
    ⟨gweakZ_p2 P ω o hP hω h.wf h.gf h.pend.p2, gweakZ_p3 P ω o hP hω h.wf h.gf h.pend.p3,
      gweakZ_reg P ω o hP hω h.wf h.gf h.pend.reg, gweakZ_live P h.pend.o.live,
      gweakZ_ofl P hP h.pend.ofl, gweakZ_zero P h.pend.zero⟩
  j10 := fun _ h => gweakZ_j10G P ω o θ0 K hP hS hK h.wf h.hist h.pend h.gf h.j10g

end Laws

/-! ## The birth matrix does not see the (ZN) records -/

section Birth
variable {L : ℕ} (P : Params) (Y : GState L)

/-- **The birth matrix on the (ZN) pass is that on W10′** (the (ZN) records are `0`; proved). -/
theorem birthOp_Z (C B : PP.Iv) : birthOp P (gpassZ P Y) C B = birthOp P (gpass P Y) C B := by
  unfold birthOp
  congr 1
  let f : (pendWZ P Y.st).idx → Op L := fun q =>
    if AsgPend P (gpassZ P Y) C q then ((gpassZ P Y).st.pend.entry q).op else 0
  have hsupp : Function.support f ⊆ Set.range (Sum.inl : (pendW' P Y.st).idx → _) := by
    rintro (q | z) hq
    · exact ⟨q, rfl⟩
    · exfalso; apply hq
      show (if AsgPend P (gpassZ P Y) C (.inr z) then z.rec.op else 0) = 0
      rw [show z.rec.op = z.op from rfl, z.op_eq_zero, ite_self]
  have := Function.Injective.tsum_eq (f := f) Sum.inl_injective hsupp
  exact this.symm

end Birth

/-! ## Batch ST: the rule's step on the (ZN) pass

Helpers (batch `rpst`): the intermediate-state invariants of `gpassZ` restrict to those of
`gpass` along `Sum.inl` (the (ZN) records are `0`), `ruleDataG … gate (gpassZ P)` agrees with RS's
`ruleData` for the gate `rpstGate` (`regG`, the cells, `T`, `asgA`, `Atab`, `Ftab`), so that every
clause not about a pending record is RS's; the pending clauses are re-proved for all records of
`gpassZ`. -/

section STAux
variable {L : ℕ} {P : Params} {ω : Disorder} {o : ℤ} {Y : GState L}

theorem rpst_tsum_inl (f : (pendWZ P Y.st).idx → Op L)
    (hf : ∀ z : ZWord P Y.st, f (.inr z) = 0) :
    ∑' q, f q = ∑' q : (pendW' P Y.st).idx, f (.inl q) := by
  have hsupp : Function.support f ⊆ Set.range (Sum.inl : (pendW' P Y.st).idx → _) := by
    rintro (q | z) hq
    · exact ⟨q, rfl⟩
    · exact absurd (hf z) hq
  exact (Function.Injective.tsum_eq (f := f) Sum.inl_injective hsupp).symm

theorem rpst_j9 (hI : InterWF P ω o (gpassZ P Y).inter) : J9 P ω o (gpass P Y).inter.st :=
  { diag := hI.j9.diag
    sum_ord := hI.j9.sum_ord
    sum_pend := by
      have := hI.j9.sum_pend.comp_injective
        (Sum.inl_injective (α := (pendW' P Y.st).idx) (β := ZWord P Y.st))
      exact this
    replay := by
      have h := hI.j9.replay
      have e : ∑' q : (gpassZ P Y).inter.st.pend.idx, ((gpassZ P Y).inter.st.pend.entry q).op =
          ∑' q : (pendW' P Y.st).idx, ((gpass P Y).st.pend.entry q).op :=
        rpst_tsum_inl (fun q => ((gpassZ P Y).st.pend.entry q).op) (fun z => z.op_eq_zero)
      rw [e] at h
      exact h }

theorem rpst_interWF (hI : InterWF P ω o (gpassZ P Y).inter) : InterWF P ω o (gpass P Y).inter where
  j0 := ⟨hI.j0.ord, fun q => hI.j0.pend (.inl q), hI.j0.atom_herm, hI.j0.bare, hI.j0.pos⟩
  j1 := ⟨hI.j1.gate, hI.j1.single⟩
  j2 := ⟨hI.j2.ord, fun q => hI.j2.pend (.inl q), hI.j2.pos⟩
  j3ord := fun i _ => hI.j3ord i rfl
  j3pos := fun j p x α I0 h => hI.j3pos j p x α I0 h
  j4ord := fun i => hI.j4ord i
  j4pos := fun j p x α I0 h => hI.j4pos j p x α I0 h
  j5 := ⟨hI.j5.ord, fun j src q => hI.j5.pend j src (.inl q)⟩
  j6 := ⟨hI.j6.ord, fun q => hI.j6.pend (.inl q), hI.j6.pos, hI.j6.table⟩
  j7 := fun j p x α I0 h => hI.j7 j p x α I0 h
  j8 := ⟨hI.j8.table, hI.j8.budget⟩
  j9 := rpst_j9 hI

theorem rpst_pendInter (hp : PendInter P (gpassZ P Y)) : PendInter P (gpass P Y) where
  p2 := ⟨fun q => hp.p2.ival (.inl q), fun q => hp.p2.sub (.inl q), fun q => hp.p2.anchor (.inl q)⟩
  p3 := ⟨fun q => hp.p3.npos (.inl q), fun q => hp.p3.grade (.inl q),
    fun q => hp.p3.reach (.inl q)⟩
  reg := hp.reg
  live := fun q => hp.live (.inl q)
  ofl := hp.ofl
  zero := fun q => hp.zero (.inl q)

/-- The gate of the RS machinery that reproduces `gate (gpassZ P Y)`. -/
def rpstGate (P : Params) (gate : GateRule L) (Y : GState L) : GateRule L :=
  fun _ R' => gate (gpassZ P Y) R'

variable {par : PP.RegParams} (D : Diag L) (gate : GateRule L) {R : PP.Reg}

theorem rpst_rotG (C B : PP.Iv) : rotG P D (gpassZ P) Y C B = rot P D Y C B := by
  unfold rotG rot; rw [birthOp_Z]

theorem rpst_T : (ruleStrongG P par D gate (gpassZ P) Y R).T =
    (ruleStrong P par D (rpstGate P gate Y) Y R).T := by
  funext c'
  dsimp only [ruleStrongG, ruleStrong]
  simp only [rpst_rotG]
  by_cases hex : ∃ τ : TIdx P par (rpstGate P gate Y) Y R, tCell P par (rpstGate P gate Y) Y R τ = c'
  · have hex' : ∃ τ : TIdxG P par gate (gpassZ P) Y R, tCellG P par gate (gpassZ P) Y R τ = c' :=
      hex
    rw [dite_eq_left hex', dite_eq_left hex]
    rfl
  · have hex' : ¬ ∃ τ : TIdxG P par gate (gpassZ P) Y R, tCellG P par gate (gpassZ P) Y R τ = c' :=
      hex
    rw [dite_eq_right hex', dite_eq_right hex]

theorem rpst_asgA : (ruleStrongG P par D gate (gpassZ P) Y R).asgA =
    (ruleStrong P par D (rpstGate P gate Y) Y R).asgA := by
  funext j
  dsimp only [ruleStrongG, ruleStrong]
  by_cases hex : ∃ τ : TIdx P par (rpstGate P gate Y) Y R, AsgAtom (gpass P Y) (bB τ) j
  · have hex' : ∃ τ : TIdxG P par gate (gpassZ P) Y R, AsgAtom (gpassZ P Y) (bBG τ) j := hex
    rw [dite_eq_left hex', dite_eq_left hex]
    rfl
  · have hex' : ¬ ∃ τ : TIdxG P par gate (gpassZ P) Y R, AsgAtom (gpassZ P Y) (bBG τ) j := hex
    rw [dite_eq_right hex', dite_eq_right hex]
    rfl

theorem rpst_Tall : (ruleStrongG P par D gate (gpassZ P) Y R).Tall =
    (ruleStrong P par D (rpstGate P gate Y) Y R).Tall := by
  unfold StrongData.Tall
  rw [rpst_T]
  rfl

section STMain
variable (hS : Sched P par) (hI : InterWF P ω o (gpassZ P Y).inter)
  (hp : PendInter P (gpassZ P Y)) (hR : RInv par Y R)
include hS hI hp hR

theorem rpst_pend_unique (τ τ' : TIdxG P par gate (gpassZ P) Y R) (q : (gpassZ P Y).st.pend.idx)
    (h : AsgPend P (gpassZ P Y) (bCG τ) q) (h' : AsgPend P (gpassZ P Y) (bCG τ') q) : τ = τ' := by
  have hI' := rpst_interWF hI
  have hp' := rpst_pendInter hp
  obtain ⟨i, hi⟩ := (hp.p2.ival q).2
  have hCS : ∀ τ0 : TIdx P par (rpstGate P gate Y) Y R, (bC τ0).Sub (bS τ0) := fun τ0 =>
    sub_trans (rsG_sub (rpstGate P gate Y) hS hI' hp' hR τ0).1
      (rsG_sub (rpstGate P gate Y) hS hI' hp' hR τ0).2.1
  exact rsG_eq_of_mem (rpstGate P gate Y) hS hI' hp' hR τ τ' (clip_mono (hCS τ) (h.2.2 hi))
    (clip_mono (hCS τ') (h'.2.2 hi))

theorem rpst_asgQ_iff (q : (gpassZ P Y).st.pend.idx) (τ : TIdxG P par gate (gpassZ P) Y R) :
    (ruleStrongG P par D gate (gpassZ P) Y R).asgQ q = some τ ↔
      AsgPend P (gpassZ P Y) (bCG τ) q := by
  unfold ruleStrongG
  dsimp only
  constructor
  · intro h
    by_cases hex : ∃ τ : TIdxG P par gate (gpassZ P) Y R, AsgPend P (gpassZ P Y) (bCG τ) q
    · rw [dite_eq_left hex] at h
      have := Classical.choose_spec hex
      rwa [Option.some.inj h] at this
    · rw [dite_eq_right hex] at h
      exact absurd h (by simp)
  · intro h
    have hex : ∃ τ : TIdxG P par gate (gpassZ P) Y R, AsgPend P (gpassZ P Y) (bCG τ) q := ⟨τ, h⟩
    rw [dite_eq_left hex]
    exact congrArg some (rpst_pend_unique gate hS hI hp hR _ _ q (Classical.choose_spec hex) h)

theorem rpst_asgA_iff (j : (gpassZ P Y).st.aIdx) (τ : TIdxG P par gate (gpassZ P) Y R) :
    (ruleStrongG P par D gate (gpassZ P) Y R).asgA j = some τ ↔ AsgAtom (gpassZ P Y) (bBG τ) j := by
  have e := congrFun (rpst_asgA (D := D) (gate := gate) (R := R) (Y := Y) (P := P) (par := par)) j
  have h := rule_asgA_iff D (rpstGate P gate Y) hS (rpst_interWF hI) (rpst_pendInter hp) hR j τ
  exact ⟨fun h1 => h.1 (e.symm.trans h1), fun h2 => e.trans (h.2 h2)⟩

theorem rpst_Atab (τ : TIdxG P par gate (gpassZ P) Y R) :
    (ruleStrongG P par D gate (gpassZ P) Y R).Atab τ = birthOp P (gpass P Y) (bCG τ) (bBG τ) := by
  rw [← birthOp_Z]
  unfold StrongData.Atab birthOp
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((rpst_asgA_iff D gate hS hI hp hR j τ).1 h1) h2
    · exact absurd ((rpst_asgA_iff D gate hS hI hp hR j τ).2 h2) h1
    · rfl
  · refine tsum_congr fun q => ?_
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((rpst_asgQ_iff D gate hS hI hp hR q τ).1 h1) h2
    · exact absurd ((rpst_asgQ_iff D gate hS hI hp hR q τ).2 h2) h1
    · rfl

theorem rpst_Atab' (τ : TIdxG P par gate (gpassZ P) Y R) :
    (ruleStrongG P par D gate (gpassZ P) Y R).Atab τ =
      (ruleStrong P par D (rpstGate P gate Y) Y R).Atab τ :=
  (rpst_Atab D gate hS hI hp hR τ).trans
    (rule_Atab D (rpstGate P gate Y) hS (rpst_interWF hI) (rpst_pendInter hp) hR τ).symm

theorem rpst_Ftab (τ : TIdxG P par gate (gpassZ P) Y R) :
    (ruleStrongG P par D gate (gpassZ P) Y R).Ftab τ =
      (ruleStrong P par D (rpstGate P gate Y) Y R).Ftab τ := by
  unfold StrongData.Ftab
  rw [rpst_Tall, rpst_Atab' D gate hS hI hp hR τ]

/-- RS's H-7 (`asgPend_base`) for every pending record of `gpassZ`, the (ZN) records included. -/
theorem rpst_asgPend_base (τ : TIdxG P par gate (gpassZ P) Y R) (q : (gpassZ P Y).st.pend.idx)
    (h : AsgPend P (gpassZ P Y) (bCG τ) q) :
    (gpassZ P Y).st.part.phys ((gpassZ P Y).st.pend.entry q).base ⊆ clip L (bBG τ) := by
  have hI' := rpst_interWF hI
  have hp' := rpst_pendInter hp
  have hF := rsG_facts (rpstGate P gate Y) hS hI' hp' hR
  have hd := regInv_cells_disjoint hR.reg
  have hP : PCoh (gpassZ P Y).st R := ⟨hR.part.stored, hR.part.free⟩
  obtain ⟨hgr, -, hIC⟩ := h
  have hBk : PV.IsIval ((gpassZ P Y).st.pend.entry q).base := (hI.j2.pend q).2.2.2.2
  obtain ⟨y0, hy0⟩ := (hp.p2.ival q).2
  have hsubI := hp.p2.sub q
  have hcol := hF.collar _ (rsG_birth (rpstGate P gate Y) (show TIdx P par (rpstGate P gate Y) Y R from τ))
  have hcount : (((gpassZ P Y).st.pend.entry q).base \
      (gpassZ P Y).st.part.meeting ((gpassZ P Y).ori q).I).card < (cfg par Y.st.k).collar := by
    have hreach := hp.p3.reach q
    have hn := hp.p3.npos q
    have hs3 : P.s = 3 := hS.s
    have hb : P.b (gpassZ P Y).st.k = par.a (Y.st.k + 1) := hS.a (Y.st.k + 1)
    rw [hb] at hgr
    rw [hs3] at hreach
    have hcol3 : 3 * par.a (Y.st.k + 1) ≤ (cfg par Y.st.k).collar := by
      show 3 * par.a (Y.st.k + 1) ≤ ⌈par.K0 * (par.a Y.st.k : ℝ)⌉₊
      have hK0 := par.K0_ge
      have hr := par.hi_ratio Y.st.k
      have ha : (0 : ℝ) ≤ par.a Y.st.k := Nat.cast_nonneg _
      have hs : ((PP.sCells : ℕ) : ℝ) = 3 := by norm_num [PP.sCells]
      rw [hs] at hK0
      have h1 : ((3 * par.a (Y.st.k + 1) : ℕ) : ℝ) ≤ par.K0 * (par.a Y.st.k : ℝ) := by
        push_cast
        linarith [mul_le_mul_of_nonneg_right hK0 ha]
      exact_mod_cast h1.trans (Nat.le_ceil _)
    omega
  intro x hx
  rw [mem_clip]
  by_contra hxB
  have hxP : ¬ ((PP.preimage R.cells (bCG τ) (cfg par Y.st.k).collar).lo ≤ (x.val : ℤ) ∧
      (x.val : ℤ) ≤ (PP.preimage R.cells (bCG τ) (cfg par Y.st.k).collar).hi) :=
    fun h => hxB ⟨hcol.1.trans h.1, h.2.trans hcol.2⟩
  rcases not_and_or.1 hxP with h1 | h1
  · have := rsG_left hP hd _ hBk _ (bCG τ) hsubI hIC y0 hy0 _ x hx (not_le.1 h1)
    omega
  · have := rsG_right hP hd _ hBk _ (bCG τ) hsubI hIC y0 hy0 _ x hx (not_le.1 h1)
    omega

end STMain

theorem rpst_asg (q : (gpassZ P Y).st.pend.idx) (τ : (ruleDataG P par D gate (gpassZ P) Y R).tIdx)
    (h : (ruleDataG P par D gate (gpassZ P) Y R).asgQ q = some τ) :
    (ruleDataG P par D gate (gpassZ P) Y R).ret ((gpassZ P Y).orig q) = true ∧
      ((gpassZ P Y).st.pend.entry q).grade < P.b (gpassZ P Y).st.k := by
  dsimp only [ruleDataG, ruleStrongG, retG] at h ⊢
  have h' : (if h : ∃ τ : TIdxG P par gate (gpassZ P) Y R, AsgPend P (gpassZ P Y) (bCG τ) q then
      some (Classical.choose h) else none) = some τ := h
  by_cases hex : ∃ τ : TIdxG P par gate (gpassZ P) Y R, AsgPend P (gpassZ P Y) (bCG τ) q
  · have hs := Classical.choose_spec hex
    refine ⟨?_, hs.1⟩
    show decide _ = true
    exact decide_eq_true ⟨hs.2.1, _, hs.2.2⟩
  · rw [dite_eq_right hex] at h'
    exact absurd h' (by simp)

theorem rpst_rel (q : (gpassZ P Y).st.pend.idx)
    (h : (ruleDataG P par D gate (gpassZ P) Y R).rel q = true) :
    (ruleDataG P par D gate (gpassZ P) Y R).ret ((gpassZ P Y).orig q) = true ∧
      P.b (gpassZ P Y).st.k ≤ ((gpassZ P Y).st.pend.entry q).grade ∧
      (ruleDataG P par D gate (gpassZ P) Y R).asgQ q = none := by
  dsimp only [ruleDataG, ruleStrongG] at h ⊢
  have h' : (decide (P.b (gpassZ P Y).st.k ≤ ((gpassZ P Y).st.pend.entry q).grade) &&
      retG P par gate (gpassZ P) Y R ((gpassZ P Y).orig q)) = true := h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h'
  refine ⟨h'.2, h'.1, ?_⟩
  show (if h : ∃ τ : TIdxG P par gate (gpassZ P) Y R, AsgPend P (gpassZ P Y) (bCG τ) q then
      some (Classical.choose h) else none) = none
  rw [dite_eq_right]
  rintro ⟨τ, hτ⟩
  have := hτ.1
  omega

theorem rpst_whole (q : (gpassZ P Y).st.pend.idx)
    (h : (ruleDataG P par D gate (gpassZ P) Y R).ret ((gpassZ P Y).orig q) = true) :
    ((ruleDataG P par D gate (gpassZ P) Y R).asgQ q).isSome ∨
      (ruleDataG P par D gate (gpassZ P) Y R).rel q = true := by
  dsimp only [ruleDataG, ruleStrongG] at h ⊢
  have h' : decide ((gpassZ P Y).geo.live ((gpassZ P Y).orig q) = true ∧
      ∃ τ : TIdxG P par gate (gpassZ P) Y R,
        ((gpassZ P Y).geo.origin ((gpassZ P Y).orig q)).I ⊆ clip L (bCG τ)) = true := h
  rw [decide_eq_true_eq] at h'
  obtain ⟨hl, τ, hτ⟩ := h'
  by_cases hg : ((gpassZ P Y).st.pend.entry q).grade < P.b (gpassZ P Y).st.k
  · left
    have hex : ∃ τ : TIdxG P par gate (gpassZ P) Y R, AsgPend P (gpassZ P Y) (bCG τ) q :=
      ⟨τ, hg, hl, hτ⟩
    show (if h : ∃ τ : TIdxG P par gate (gpassZ P) Y R, AsgPend P (gpassZ P Y) (bCG τ) q then
      some (Classical.choose h) else none).isSome
    rw [dite_eq_left hex]
    rfl
  · right
    show (decide (P.b (gpassZ P Y).st.k ≤ ((gpassZ P Y).st.pend.entry q).grade) &&
      retG P par gate (gpassZ P) Y R ((gpassZ P Y).orig q)) = true
    rw [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, h⟩

theorem rpst_retLive (o' : (gpassZ P Y).geo.oIdx)
    (h : (ruleDataG P par D gate (gpassZ P) Y R).ret o' = true) : (gpassZ P Y).geo.live o' = true := by
  have h' : decide ((gpassZ P Y).geo.live o' = true ∧
      ∃ τ : TIdxG P par gate (gpassZ P) Y R, ((gpassZ P Y).geo.origin o').I ⊆ clip L (bCG τ)) = true := h
  rw [decide_eq_true_eq] at h'
  exact h'.1

theorem rpst_T_c (c' : Fin (ruleStrongG P par D gate (gpassZ P) Y R).part.n) :
    (ruleStrongG P par D gate (gpassZ P) Y R).T c' =
      (ruleStrong P par D (rpstGate P gate Y) Y R).T c' := by rw [rpst_T D gate]

section STMain2
variable (hS : Sched P par) (hI : InterWF P ω o (gpassZ P Y).inter)
  (hp : PendInter P (gpassZ P Y)) (hR : RInv par Y R)
include hS hI hp hR

theorem rpst_isGated : IsGated P (ruleDataG P par D gate (gpassZ P) Y R) := by
  have hI' := rpst_interWF hI
  have hp' := rpst_pendInter hp
  have hA : ∀ j, (ruleStrongG P par D gate (gpassZ P) Y R).asgA j =
      (ruleStrong P par D (rpstGate P gate Y) Y R).asgA j := fun j =>
    congrFun (rpst_asgA (D := D) (gate := gate) (R := R) (Y := Y) (P := P) (par := par)) j
  exact
  { strong :=
      { coarsen := rule_coarsen (rpstGate P gate Y) hS hI' hp' hR
        T_supp := fun c' => by
          show MFI.SupportedOn ((partG P par gate (gpassZ P) Y R).cell c')
            ((ruleStrongG P par D gate (gpassZ P) Y R).T c').val
          rw [rpst_T_c D gate c']
          exact rule_T_supp D (rpstGate P gate Y) hS hI' hp' hR c'
        T_one := fun c' _ h => by
          show (ruleStrongG P par D gate (gpassZ P) Y R).T c' = 1
          rw [rpst_T_c D gate c']
          exact rule_T_one D (rpstGate P gate Y) c' h
        herm := fun τ => by
          show ((ruleStrongG P par D gate (gpassZ P) Y R).Atab τ).IsHermitian
          rw [rpst_Atab' D gate hS hI hp hR τ]
          exact rule_herm D (rpstGate P gate Y) hS hI' hp' hR τ
        diag := fun τ => by
          show ((ruleStrongG P par D gate (gpassZ P) Y R).Ftab τ).IsDiag
          rw [rpst_Ftab D gate hS hI hp hR τ]
          exact rule_diag D (rpstGate P gate Y) hS hI' hp' hR τ
        supp := fun τ => by
          show MFI.SupportedOn ((partG P par gate (gpassZ P) Y R).cell (tCellG P par gate (gpassZ P) Y R τ))
            ((ruleStrongG P par D gate (gpassZ P) Y R).Ftab τ)
          rw [rpst_Ftab D gate hS hI hp hR τ]
          exact rule_supp D (rpstGate P gate Y) hS hI' hp' hR τ
        core := fun τ => rule_core (rpstGate P gate Y) hS hI' hp' hR τ
        comm := fun j h => by
          show Commute ((ruleStrongG P par D gate (gpassZ P) Y R).Tall : Op L) ((gpassZ P Y).st.atom j).op
          rw [rpst_Tall D gate]
          exact rule_comm D (rpstGate P gate Y) hS hI' hp' hR j ((hA j).symm.trans h)
        seedBase := fun i R' hR' => by simp [GState.inter] at hR'
        locA := fun j τ h => rule_locA D (rpstGate P gate Y) hS hI' hp' hR j τ ((hA j).symm.trans h)
        locQ := fun q τ h => by
          have e : (partG P par gate (gpassZ P) Y R).cell (tCellG P par gate (gpassZ P) Y R τ) =
              clip L (bS (show TIdx P par (rpstGate P gate Y) Y R from τ)) :=
            tCell_cell (rpstGate P gate Y) hS hI' hp' hR τ
          show (gpassZ P Y).st.part.phys ((gpassZ P Y).st.pend.entry q).base ⊆
            (partG P par gate (gpassZ P) Y R).cell (tCellG P par gate (gpassZ P) Y R τ)
          rw [e]
          exact (rpst_asgPend_base gate hS hI hp hR τ q ((rpst_asgQ_iff D gate hS hI hp hR q τ).1 h)).trans
            (clip_mono (rsG_sub (rpstGate P gate Y) hS hI' hp' hR τ).2.1) }
    flag := fun c' hc' => by
      obtain ⟨a, b, c⟩ := rule_flag D (rpstGate P gate Y) hS hI' hp' hR c' hc'
      refine ⟨a, ?_, c⟩
      show (ruleStrongG P par D gate (gpassZ P) Y R).T c' = 1
      rw [rpst_T_c D gate c']
      exact b
    asg := rpst_asg D gate
    rel := rpst_rel D gate
    whole := rpst_whole D gate
    retLive := rpst_retLive D gate
    retCell := fun o' h => rule_retCell D (rpstGate P gate Y) hS hI' hp' hR o' h
    onto := fun o' => ⟨o', rfl⟩
    origin' := fun _ => rfl
    live' := fun _ => rfl
    waits' := fun o' h1 h2 => rule_waits D (rpstGate P gate Y) hS hI' hp' hR o' h1 h2
    floor' := fun w => rule_floor D (rpstGate P gate Y) hS hI' hp' hR w }

end STMain2

section STMain3
variable (hS : Sched P par) (hI : InterWF P ω o (gpassZ P Y).inter)
  (hp : PendInter P (gpassZ P Y)) (hR : RInv par Y R)
include hS hI hp hR

theorem rpst_tcoh : TCoh (ruleDataG P par D gate (gpassZ P) Y R).out.st
    (regG P par gate (gpassZ P) Y R) := by
  have hI' := rpst_interWF hI
  have hp' := rpst_pendInter hp
  have hF := rule_facts (rpstGate P gate Y) hS hI' hR
  have hA : ∀ j, (ruleStrongG P par D gate (gpassZ P) Y R).asgA j =
      (ruleStrong P par D (rpstGate P gate Y) Y R).asgA j := fun j =>
    congrFun (rpst_asgA (D := D) (gate := gate) (R := R) (Y := Y) (P := P) (par := par)) j
  rintro (j | τ) K ρ hk
  · have hk' : ((gpass P Y).st.atom j.1).kind = .table K ρ := hk
    obtain ⟨Pc, hPc, hK, hKne, hsupp⟩ := gpass_tcoh hS hI' hp' hR j.1 K ρ hk'
    refine ⟨Pc, ?_, hK, hKne, hsupp⟩
    rcases gen_cores_old (cfg par Y.st.k) (oracle P (rpstGate P gate Y) Y R) R Pc hPc with h | ⟨e, he, hsub⟩
    · exact h
    · exfalso
      obtain ⟨n, rfl⟩ := rsI_mem_get he
      have hKB : K ⊆ clip L ((bs P par (rpstGate P gate Y) Y R).get n).2.1 := hK ▸ clip_mono hsub
      have hne : (clip L ((bs P par (rpstGate P gate Y) Y R).get n).2.1).Nonempty := hKne.mono hKB
      let τ : TIdx P par (rpstGate P gate Y) Y R := ⟨n, hne⟩
      have hAs : AsgAtom (gpass P Y) (bB τ) j.1 := by
        unfold AsgAtom
        rw [hk']
        show (K ∩ clip L ((bs P par (rpstGate P gate Y) Y R).get n).2.1).Nonempty
        rw [Finset.inter_eq_left.2 hKB]
        exact hKne
      have h1 := (rule_asgA_iff D (rpstGate P gate Y) hS hI' hp' hR j.1 τ).2 hAs
      have h2 : (ruleStrong P par D (rpstGate P gate Y) Y R).asgA j.1 = none := (hA j.1).symm.trans j.2
      rw [h1] at h2
      exact absurd h2 (by simp)
  · have hk' : AtomKind.table (clip L (bBG τ)) ((ruleStrongG P par D gate (gpassZ P) Y R).rho τ) =
        AtomKind.table K ρ := hk
    injection hk' with hK _
    subst hK
    have hmem : (bs P par (rpstGate P gate Y) Y R).get τ.1 ∈ bs P par (rpstGate P gate Y) Y R :=
      List.get_mem _ _
    refine ⟨_, hF.cores _ hmem, rfl, τ.2, ?_⟩
    have h := rule_supp D (rpstGate P gate Y) hS hI' hp' hR τ
    rw [tCell_cell (rpstGate P gate Y) hS hI' hp' hR τ] at h
    show MFI.SupportedOn _ ((ruleStrongG P par D gate (gpassZ P) Y R).Ftab τ)
    rw [rpst_Ftab D gate hS hI hp hR τ]
    exact h

/-- **The step on the (ZN) pass preserves the register invariant.** -/
theorem rpst_rinv : RInv par (ruleDataG P par D gate (gpassZ P) Y R).out
    (regG P par gate (gpassZ P) Y R) := by
  have hI' := rpst_interWF hI
  have hp' := rpst_pendInter hp
  refine ⟨(rule_facts (rpstGate P gate Y) hS hI' hR).wf, ?_, rpst_tcoh D gate hS hI hp hR, ?_, ?_⟩
  rotate_left
  · intro o' hl hnz
    exact rule_ocoh D (rpstGate P gate Y) hS hI' hp' hR o' hl hnz
  · intro w hw
    exact rule_wΛ (rpstGate P gate Y) hS hI' hp' hR w hw
  have hd : (regG P par gate (gpassZ P) Y R).cells.Pairwise (fun c c' => ¬ c.Meets c') :=
    regInv_cells_disjoint (rule_facts (rpstGate P gate Y) hS hI' hR).wf
  constructor
  · intro c hc
    rcases partOf_cases L _ hd c with h | h
    · exact h.2
    · exact absurd (h.1 ▸ hc : false = true) (by simp)
  · intro c hc
    rcases partOf_cases L _ hd c with h | h
    · exact absurd (h.1 ▸ hc : true = false) (by simp)
    · exact h.2

end STMain3

end STAux

/-! ### The frozen items -/

section ST
variable {L : ℕ} {P : Params} {par : PP.RegParams} {ω : Disorder} {o : ℤ} (D : Diag L)
  (gate : GateRule L) {Y : GState L} {R : PP.Reg}
variable (hS : Sched P par) (hI : InterWF P ω o (gpassZ P Y).inter)
  (hp : PendInter P (gpassZ P Y)) (hR : RInv par Y R)
include hS hI hp hR

/-- **ST-1** the rule's strong step on the (ZN) pass is gated (RS's `rule_isGated`: batches
G, P, T, B, H with the (ZN) records as further pending records of grade `> n_o`, assigned by
`AsgPend` with their origin `o_g`; their operators are `0`). -/
theorem rule_isGated_Z : IsGated P (ruleDataG P par D gate (gpassZ P) Y R) :=
  rpst_isGated D gate hS hI hp hR

/-- **ST-2** the rule's strong step on the (ZN) pass keeps the register invariant. -/
theorem rule_rinv_Z :
    RInv par (ruleDataG P par D gate (gpassZ P) Y R).out (regG P par gate (gpassZ P) Y R) :=
  rpst_rinv D gate hS hI hp hR

end ST

/-! ## The rule's run with the (ZN) pass -/

section Run
variable {L : ℕ} (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L)

def safeDataZ (Y : GState L) (R : PP.Reg) : GData (gpassZ P Y) :=
  if IsGated P (ruleDataG P par D gate (gpassZ P) Y R) then ruleDataG P par D gate (gpassZ P) Y R
  else fallback P (gpassZ P Y)

theorem safeZ_isGated (hmono : StrictMono P.a) (Y : GState L) (R : PP.Reg) :
    IsGated P (safeDataZ P par D gate Y R) := by
  unfold safeDataZ
  split_ifs with h
  · exact h
  · exact fallback_isGated P _ (hmono (Nat.lt_succ_self _))

theorem safeDataZ_eq (Y : GState L) (R : PP.Reg)
    (h : IsGated P (ruleDataG P par D gate (gpassZ P) Y R)) :
    safeDataZ P par D gate Y R = ruleDataG P par D gate (gpassZ P) Y R := by
  unfold safeDataZ
  simp only [h, ↓reduceIte]

/-! ### The run from any start -/

variable (Y0 : GState L) (R0 : PP.Reg)

/-- **States and registers of the rule's run with the (ZN) pass from the start `(Y0, R0)`**
(`j` = the number of steps done): the pass `gpassZ`, the rule's step if gated (else the
fallback), the register step. -/
def runStW : ℕ → GState L × PP.Reg
  | 0 => (Y0, R0)
  | j + 1 => ((safeDataZ P par D gate (runStW j).1 (runStW j).2).out,
      regG P par gate (gpassZ P) (runStW j).1 (runStW j).2)

/-- **The rule's run with the (ZN) pass from `(Y0, R0)`** as a run over `gpassZ`. -/
def ruleRunW (hmono : StrictMono P.a) : GRunW P L (gpassZ P) where
  st := fun j => (runStW P par D gate Y0 R0 j).1
  step := fun j => safeDataZ P par D gate (runStW P par D gate Y0 R0 j).1
    (runStW P par D gate Y0 R0 j).2
  next := fun _ => rfl
  gated := fun _ => safeZ_isGated P par D gate hmono _ _

/-- The clock advances by one per step (proved). -/
theorem runStW_clock (j : ℕ) : (runStW P par D gate Y0 R0 j).1.st.k = Y0.st.k + j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show (gpassZ P (runStW P par D gate Y0 R0 j).1).st.k + 1 = _
    rw [gpassZ_k, ih]; rfl

variable {P par Y0 R0}

/-- **Along the rule's (ZN) run from any start** (assembled from Z-*, ST-*, `GRunW.inv`): if the
start satisfies `GInv` and `RInv`, then at every step `GInv` and `RInv` hold, the rule's step is
gated, and it is the step taken (the fallback is never taken). No clock and no `P.a 0` enter:
the start is the only interface to what came before (the prefix: `RPPrefix.ruleRunS_inv`). -/
theorem runW_inv {ω : Disorder} {o : ℤ} (θ0 : ℝ) (K : Count.Consts) (hP : P.Valid)
    (hSm : P.Small θ0) (hK : P.Compat K) (hω : AJGood.UnitBox ω) (hS : Sched P par)
    (hG0 : GInv P ω o Y0) (hR0 : RInv par Y0 R0) (j : ℕ) :
    GInv P ω o (runStW P par D gate Y0 R0 j).1 ∧
    RInv par (runStW P par D gate Y0 R0 j).1 (runStW P par D gate Y0 R0 j).2 ∧
    IsGated P (ruleDataG P par D gate (gpassZ P) (runStW P par D gate Y0 R0 j).1
      (runStW P par D gate Y0 R0 j).2) ∧
    safeDataZ P par D gate (runStW P par D gate Y0 R0 j).1 (runStW P par D gate Y0 R0 j).2 =
      ruleDataG P par D gate (gpassZ P) (runStW P par D gate Y0 R0 j).1
        (runStW P par D gate Y0 R0 j).2 := by
  have hL := gpassZ_laws (L := L) P ω o θ0 K hP hSm hK hω
  have hG : ∀ j, GInv P ω o (runStW P par D gate Y0 R0 j).1 := fun j =>
    (ruleRunW P par D gate Y0 R0 hP.a_mono).inv θ0 hP hSm hK.cinvt_nonneg hω hL hG0 j
  have step : ∀ j, RInv par (runStW P par D gate Y0 R0 j).1 (runStW P par D gate Y0 R0 j).2 →
      IsGated P (ruleDataG P par D gate (gpassZ P) (runStW P par D gate Y0 R0 j).1
        (runStW P par D gate Y0 R0 j).2) ∧
      RInv par (ruleDataG P par D gate (gpassZ P) (runStW P par D gate Y0 R0 j).1
        (runStW P par D gate Y0 R0 j).2).out
        (regG P par gate (gpassZ P) (runStW P par D gate Y0 R0 j).1
          (runStW P par D gate Y0 R0 j).2) := by
    intro j hRj
    have hI := hL.inter _ (hG j)
    have hp := hL.pend _ (hG j)
    exact ⟨rule_isGated_Z D gate hS hI hp hRj, rule_rinv_Z D gate hS hI hp hRj⟩
  have hinv : ∀ j, RInv par (runStW P par D gate Y0 R0 j).1 (runStW P par D gate Y0 R0 j).2 := by
    intro j
    induction j with
    | zero => exact hR0
    | succ j ih =>
      obtain ⟨hg, hr⟩ := step j ih
      have e : safeDataZ P par D gate (runStW P par D gate Y0 R0 j).1
          (runStW P par D gate Y0 R0 j).2 =
          ruleDataG P par D gate (gpassZ P) (runStW P par D gate Y0 R0 j).1
            (runStW P par D gate Y0 R0 j).2 := safeDataZ_eq P par D gate _ _ hg
      show RInv par (safeDataZ P par D gate (runStW P par D gate Y0 R0 j).1
        (runStW P par D gate Y0 R0 j).2).out _
      rw [e]
      exact hr
  exact ⟨hG j, hinv j, (step j (hinv j)).1, safeDataZ_eq P par D gate _ _ (step j (hinv j)).1⟩

end Run

end PX.RP
