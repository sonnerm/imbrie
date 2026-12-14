import imbrie.PWCount
import imbrie.PWHist
import imbrie.PWWeakPres
import imbrie.PXSkelOut

/-! # PW · the link from a gated state to its count skeleton (the analogue of `PXSkel`)

* `gskel` (defined, no `sorry`): the `GPass` of the weak pass at a gated state `Y` — the PX
  skeleton `skel` of `Y.st`, plus its pending stock with grade, anchor, weight, extent
  (`base`) and origin grade. The pending fields are proved from `PendWF`: (J0).pend, (P3),
  (Of), and `|ext| ≤ |ext ∖ Σ(I_o)| + |Σ(I_o)| ≤ s(p − n_o) + 10 s n_o ≤ 10 s p` ((P3) reach,
  `RegBound`).
* Frozen (OPEN, batch C-b of `PW_workorder.md`): the dictionary.
  - `gskel_hord`: (ord⁺) of `J10G` is the skeleton's `recInv + pwordInv ≤ D^n`;
  - `gskel_hres`: the pending stock is below `N^R` (`GHist`'s `resReg`);
  - `gskel_hpos`: the positive atoms are below `N⁺`;
  - `gskel_ordw`: after the pass, ordinary records plus pending words of `gpass P Y` at `(y,p)`
    are dominated by `oldInv + pwordInv + wordInv + qwordInv` (ordinary and `R`-words inject
    into the skeleton's words; `q`-words into `qwordInv`, `RetK ⇒ AdmFrom`; old pending words
    are `pwordInv`; the `R_g` have grade `n_o` and are not words);
  - `gskel_Nres`: `N^R` after the pass is at most `N^R + resNew + wordInv + qwordInv`.
  (`N⁺` after the pass is PX's `inter_Npos`: `wstate` has the `Npos` of `Weak.interState`.) -/

noncomputable section
open scoped BigOperators Classical ENNReal
open Finset

namespace PX.PW

open ImbrieModel

variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

theorem ite_p {c : Prop} {inst : Decidable c} (h : c) {α : Sort*} (a b : α) :
    @ite α c inst a b = a := by simp [h]

theorem ite_n {c : Prop} {inst : Decidable c} (h : ¬ c) {α : Sort*} (a b : α) :
    @ite α c inst a b = b := by simp [h]

/-- Two `ℝ≥0∞`-series are below `B` if all their finite partial sums are, jointly. -/
theorem tsum_add_tsum_le {ι κ : Type*} (f : ι → ℝ≥0∞) (g : κ → ℝ≥0∞) (B : ℝ≥0∞)
    (h : ∀ (s : Finset ι) (t : Finset κ), ∑ i ∈ s, f i + ∑ k ∈ t, g k ≤ B) :
    ∑' i, f i + ∑' k, g k ≤ B := by
  have e : ∑' i, f i + ∑' k, g k = ∑' z : ι ⊕ κ, Sum.elim f g z :=
    (Summable.tsum_sum (f := Sum.elim f g) ENNReal.summable ENNReal.summable).symm
  rw [e, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun u => ?_
  rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
  exact h _ _

section Link
variable (K : Count.Consts) {Y : GState L} (hP : P.Valid) (hK : P.Compat K)
  (hX : WellFormed P ω o Y.st) (hpw : PendWF P Y)

include hpw in
/-- `|ext_q| ≤ 10 s p_q` from (P3) reach form and `RegBound`. -/
theorem ext_card_le (q : Y.st.pend.idx) :
    (Y.st.pend.entry q).base.card ≤ 10 * P.s * (Y.st.pend.entry q).grade := by
  have h1 := Finset.card_le_card_sdiff_add_card (s := (Y.st.pend.entry q).base)
    (t := Y.st.part.meeting (Y.ori q).I)
  have h2 := hpw.p3.reach q
  have h3 : (Y.st.part.meeting (Y.ori q).I).card ≤ 10 * P.s * (Y.ori q).n := hpw.reg (Y.orig q)
  have h4 : P.s * (Y.ori q).n ≤ P.s * (Y.st.pend.entry q).grade :=
    Nat.mul_le_mul_left _ (hpw.p3.grade q)
  have e1 : 10 * P.s * (Y.ori q).n = 10 * (P.s * (Y.ori q).n) := by ring
  have e2 : 10 * P.s * (Y.st.pend.entry q).grade = 10 * (P.s * (Y.st.pend.entry q).grade) := by
    ring
  rw [e1] at h3
  rw [e2]
  omega

include hP hK hX hpw in
/-- **The count skeleton of the weak pass at a gated state.** -/
def gskel : GPass (Fin L) K :=
  { skel P ω o K Y.st hP hK hX.j0 hX.j2 hX.j3 hX.j4 with
    Pend := Y.st.pend.idx
    qgrade := fun q => (Y.st.pend.entry q).grade
    qanchor := fun q => (Y.st.pend.entry q).anchor
    qweight := fun q => ENNReal.ofReal (Y.st.pend.entry q).weight
    qext := fun q => (Y.st.pend.entry q).base
    qn := fun q => (Y.ori q).n
    qgrade_pos := fun q => (hX.j0.pend q).2.1
    qn_le := fun q => hpw.p3.grade q
    qn_lt := fun q => hpw.ofl (Y.orig q) (hpw.o.live q)
    qext_card := fun q => by
      show (Y.st.pend.entry q).base.card ≤ 10 * K.s * (Y.st.pend.entry q).grade
      rw [hK.1]
      exact ext_card_le P hpw q }

/-- **C-b-1 (OPEN)**: (ord⁺) of `J10G` in skeleton form. -/
theorem gskel_hord (hJ : J10G P Y) (y : Fin L) (n : ℕ) :
    (gskel P ω o K hP hK hX hpw).recInv y n + (gskel P ω o K hP hK hX hpw).pwordInv y n ≤
      ENNReal.ofReal (P.Dprev Y.st.k) ^ n := by
  have hD := Dprev_nonneg P Y.st.k
  have hw : ∀ i, 0 ≤ (Y.st.ord.entry i).weight := fun i => (hX.j0.ord i).2.2.le
  have hw' : ∀ q, 0 ≤ (Y.st.pend.entry q).weight := fun q => (hX.j0.pend q).2.2.1.le
  show (gskel P ω o K hP hK hX hpw).recInv y n + (gskel P ω o K hP hK hX hpw).pwordInv y n ≤ _
  refine tsum_add_tsum_le _ _ _ fun (s : Finset Y.st.ord.idx) (t : Finset Y.st.pend.idx) => ?_
  have key : ENNReal.ofReal (∑ i ∈ s.filter fun i => (Y.st.ord.entry i).anchor = y ∧
        (Y.st.ord.entry i).grade = n, (Y.st.ord.entry i).weight) +
      ENNReal.ofReal (∑ q ∈ t.filter fun q => (Y.st.pend.entry q).anchor = y ∧
        (Y.st.pend.entry q).grade = n ∧ (Y.ori q).n < n, (Y.st.pend.entry q).weight) ≤
      ENNReal.ofReal (P.Dprev Y.st.k) ^ n := by
    rw [← ENNReal.ofReal_add (sum_nonneg fun i _ => hw i) (sum_nonneg fun i _ => hw' i),
      ← ENNReal.ofReal_pow hD]
    refine ENNReal.ofReal_le_ofReal (hJ.ordw y n _ _ ?_ ?_)
    · intro i hi; exact (mem_filter.1 hi).2
    · intro q hq; exact (mem_filter.1 hq).2
  refine le_trans (le_of_eq ?_) key
  congr 1
  · rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hw i, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hc : (Y.st.ord.entry i).anchor = y ∧ (Y.st.ord.entry i).grade = n
    · have hc' : (gskel P ω o K hP hK hX hpw).ranchor i = y ∧
          (gskel P ω o K hP hK hX hpw).rgrade i = n := hc
      rw [ite_p hc', ite_p hc]; rfl
    · have hc' : ¬ ((gskel P ω o K hP hK hX hpw).ranchor i = y ∧
          (gskel P ω o K hP hK hX hpw).rgrade i = n) := hc
      rw [ite_n hc', ite_n hc]
  · rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hw' i, sum_filter]
    refine sum_congr rfl fun q _ => ?_
    by_cases hc : (Y.st.pend.entry q).anchor = y ∧ (Y.st.pend.entry q).grade = n ∧
      (Y.ori q).n < n
    · have hc' : (gskel P ω o K hP hK hX hpw).qanchor q = y ∧
          (gskel P ω o K hP hK hX hpw).qgrade q = n ∧ (gskel P ω o K hP hK hX hpw).qn q < n := hc
      rw [ite_p hc', ite_p hc]; rfl
    · have hc' : ¬ ((gskel P ω o K hP hK hX hpw).qanchor q = y ∧
          (gskel P ω o K hP hK hX hpw).qgrade q = n ∧ (gskel P ω o K hP hK hX hpw).qn q < n) := hc
      rw [ite_n hc', ite_n hc]

/-- **C-b-2 (OPEN)**: the pending stock is below `N^R` (`GHist`'s raw ledger, `resReg`, raw
items nonnegative). -/
theorem gskel_hres (hH : GHist P ω o Y.st) (y : Fin L) (n : ℕ) :
    (gskel P ω o K hP hK hX hpw).pendInv y n ≤ ENNReal.ofReal (Y.st.Nres y n) := by
  obtain ⟨hq, -, R, hR⟩ := hH
  have hw : ∀ q, 0 ≤ (Y.st.pend.entry q).resW y n := fun q => by
    unfold PRecord.resW; split_ifs
    · exact (hX.j0.pend q).2.2.1.le
    · exact le_rfl
  have hsum : Summable fun q => (Y.st.pend.entry q).resW y n := resW_summable_of_pendGF hq y n
  have hraw : 0 ≤ ∑ r, (R.kind r).resW y n := by
    refine sum_nonneg fun r _ => ?_
    cases h : R.kind r with
    | res p' x α =>
      have := (hR.resData r p' x α h).2.1
      simp only [RawKind.resW]; split_ifs <;> linarith
    | _ => simp [RawKind.resW]
  have h1 : ∑' q, (Y.st.pend.entry q).resW y n ≤ Y.st.Nres y n := by
    have := hR.resReg y n; linarith
  have key : ∑' q, ENNReal.ofReal ((Y.st.pend.entry q).resW y n) ≤
      ENNReal.ofReal (Y.st.Nres y n) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hw hsum]
    exact ENNReal.ofReal_le_ofReal h1
  refine le_trans (le_of_eq ?_) key
  unfold GPass.pendInv
  refine tsum_congr fun q => ?_
  unfold PRecord.resW
  by_cases hc : (Y.st.pend.entry q).anchor = y ∧ (Y.st.pend.entry q).grade = n
  · have hc' : (gskel P ω o K hP hK hX hpw).qanchor q = y ∧
        (gskel P ω o K hP hK hX hpw).qgrade q = n := hc
    rw [ite_p hc', ite_p hc]; rfl
  · have hc' : ¬ ((gskel P ω o K hP hK hX hpw).qanchor q = y ∧
        (gskel P ω o K hP hK hX hpw).qgrade q = n) := hc
    rw [ite_n hc', ite_n hc]; simp

/-- **C-b-3 (OPEN)**: the positive atoms are below `N⁺` (PX `posInv_le_Npos` reads only the
atoms and the raw ledger; apply it to `Y.st.dropPend` with `GHist.dropPend`). -/
theorem gskel_hpos (hH : GHist P ω o Y.st) (z : Fin L) (j : ℕ) :
    (gskel P ω o K hP hK hX hpw).posInv z j ≤ ENNReal.ofReal (Y.st.Npos z j) := by
  have h := posInv_le_Npos P ω o (dropPend_j0 ω o hX.j0) (GHist.dropPend P ω o hX.j0 hH) z j
  show (skel P ω o K Y.st hP hK hX.j0 hX.j2 hX.j3 hX.j4).posInv z j ≤ _
  rw [skel_posInv]
  exact h

/-! ### The `q`-words in the skeleton -/

/-- The summand of `GPass.qwordInv`, on the product index. -/
def qterm {Site : Type} {K : Count.Consts} (G : GPass Site K) (y : Site) (p : ℕ)
    (z : G.Pend × (Σ m : ℕ, Fin m → G.Sh)) : ℝ≥0∞ :=
  if 1 ≤ z.2.1 ∧ G.toPass.AdmFrom (G.qext z.1) z.2.2 ∧ G.qanchor z.1 = y ∧
      G.qgrade z.1 + ∑ i, G.toPass.sgrade (z.2.2 i) = p
    then Count.Pass.cm z.2.1 * G.qweight z.1 * ∏ i, G.toPass.sweight (z.2.2 i) else 0

theorem qwordInv_eq_tsum {Site : Type} {K : Count.Consts} (G : GPass Site K) (y : Site) (p : ℕ) :
    G.qwordInv y p = ∑' z, qterm G y p z := by
  rw [ENNReal.tsum_prod']
  unfold GPass.qwordInv
  refine tsum_congr fun q => ?_
  rw [ENNReal.tsum_sigma']
  refine tsum_congr fun m => ?_
  rw [tsum_fintype]
  rfl

theorem tsum_inj_le {ι κ : Type*} (e : ι → κ) (he : Function.Injective e) (f : ι → ℝ≥0∞)
    (g : κ → ℝ≥0∞) (h : ∀ i, f i ≤ g (e i)) : ∑' i, f i ≤ ∑' k, g k :=
  (ENNReal.tsum_le_tsum h).trans (ENNReal.tsum_comp_le_tsum_of_injective he g)

theorem sum_inj_le {ι κ : Type*} (e : ι → κ) (he : Function.Injective e) (f : ι → ℝ≥0∞)
    (g : κ → ℝ≥0∞) (s : Finset ι) (h : ∀ i ∈ s, f i ≤ g (e i)) : ∑ i ∈ s, f i ≤ ∑' k, g k :=
  calc ∑ i ∈ s, f i ≤ ∑ i ∈ s, g (e i) := sum_le_sum h
    _ = ∑ k ∈ s.map ⟨e, he⟩, g k := (sum_map s ⟨e, he⟩ g).symm
    _ ≤ ∑' k, g k := ENNReal.sum_le_tsum _

/-- A `q`-word as an index of the skeleton's `q`-word sum. -/
def qmap {X : State L} (w : QWord P X) : X.pend.idx × (Σ m : ℕ, Fin m → Weak.AccIx P X) :=
  (w.seed, ⟨w.1, w.shells⟩)

theorem qmap_injective (X : State L) : Function.Injective (qmap (P := P) (X := X)) := by
  rintro ⟨m, ⟨⟨q, f⟩, h⟩⟩ ⟨m', ⟨⟨q', f'⟩, h'⟩⟩ he
  simp only [qmap, QWord.seed, QWord.shells, Prod.mk.injEq, Sigma.mk.inj_iff] at he
  obtain ⟨rfl, rfl, h3⟩ := he
  have hf : f = f' := eq_of_heq h3
  subst hf
  rfl

theorem qweight_nonneg (w : QWord P Y.st) (hX : WellFormed P ω o Y.st) (hP : P.Valid) :
    0 ≤ w.weight := by
  unfold QWord.weight
  exact mul_nonneg (mul_nonneg (by positivity) (hX.j0.pend w.seed).2.2.1.le)
    (prod_nonneg fun i _ => (WeakA.tWeight_pos P ω o hP hX.j0 _ _).le)

include hP hK hX hpw in
theorem qword_term_le (y : Fin L) (p : ℕ) (w : QWord P Y.st) :
    (if (Y.st.pend.entry w.seed).anchor = y ∧ w.grade = p then ENNReal.ofReal w.weight else 0) ≤
      qterm (gskel P ω o K hP hK hX hpw) y p (qmap P w) := by
  rcases w with ⟨m, ⟨⟨q, f⟩, hm, hret⟩⟩
  split_ifs with hc
  · unfold qterm
    have hgr : (Y.st.pend.entry q).grade +
        ∑ i, (skel P ω o K Y.st hP hK hX.j0 hX.j2 hX.j3 hX.j4).sgrade (f i) = p := by
      rw [← hc.2]
      simp only [skel_sgrade]
      rfl
    have hadm : (skel P ω o K Y.st hP hK hX.j0 hX.j2 hX.j3 hX.j4).AdmFrom
        (Y.st.pend.entry q).base f := by
      intro i
      obtain ⟨c, hc⟩ := hret i
      obtain ⟨hc1, hc2⟩ := mem_inter.1 hc
      refine ⟨c, hc1, ?_⟩
      rcases mem_union.1 hc2 with h | h
      · exact Or.inl h
      · obtain ⟨j, hj, hcj⟩ := mem_biUnion.1 h
        exact Or.inr ⟨j, (mem_filter.1 hj).2, hcj⟩
    split_ifs with hc'
    swap
    · exact absurd ⟨hm, hadm, hc.1, hgr⟩ hc'
    refine le_of_eq ?_
    have e2 : ∏ i, (skel P ω o K Y.st hP hK hX.j0 hX.j2 hX.j3 hX.j4).sweight (f i) =
        ∏ i, ENNReal.ofReal (Weak.tWeight P Y.st (f i).1.1 (f i).1.2) :=
      Finset.prod_congr rfl fun i _ => skel_sweight P ω o K hP hK hX.j0 hX.j2 hX.j3 hX.j4 (f i)
    have h1 : (0 : ℝ) ≤ 2 ^ m / (m.factorial : ℝ) := by positivity
    have hq := (hX.j0.pend q).2.2.1.le
    show _ = Count.Pass.cm m * ENNReal.ofReal (Y.st.pend.entry q).weight *
      ∏ i, (skel P ω o K Y.st hP hK hX.j0 hX.j2 hX.j3 hX.j4).sweight (f i)
    rw [e2]
    unfold Count.Pass.cm
    show ENNReal.ofReal ((2 ^ m / (m.factorial : ℝ)) * (Y.st.pend.entry q).weight *
      ∏ i, Weak.tWeight P Y.st (f i).1.1 (f i).1.2) = _
    rw [ENNReal.ofReal_mul (mul_nonneg h1 hq), ENNReal.ofReal_mul h1,
      ENNReal.ofReal_prod_of_nonneg fun i _ => (WeakA.tWeight_pos P ω o hP hX.j0 _ _).le]
  · exact bot_le

/-- **C-b-4**: after the pass, ordinary records plus pending words at `(y,p)`. -/
theorem gskel_ordw (hG : Y.st.GradedFinite) (y : Fin L) (p : ℕ)
    (s : Finset (gpass P Y).st.ord.idx) (t : Finset (gpass P Y).st.pend.idx)
    (hs : ∀ i ∈ s, ((gpass P Y).st.ord.entry i).anchor = y ∧ ((gpass P Y).st.ord.entry i).grade = p)
    (ht : ∀ q ∈ t, ((gpass P Y).st.pend.entry q).anchor = y ∧
      ((gpass P Y).st.pend.entry q).grade = p ∧ ((gpass P Y).ori q).n < p) :
    ENNReal.ofReal (∑ i ∈ s, ((gpass P Y).st.ord.entry i).weight +
        ∑ q ∈ t, ((gpass P Y).st.pend.entry q).weight) ≤
      (gskel P ω o K hP hK hX hpw).oldInv y p + (gskel P ω o K hP hK hX hpw).pwordInv y p +
        (gskel P ω o K hP hK hX hpw).wordInv y p + (gskel P ω o K hP hK hX hpw).qwordInv y p := by
  have hw : ∀ i, 0 ≤ (Y.st.ord.entry i).weight := fun i => (hX.j0.ord i).2.2.le
  have hw' : ∀ q, 0 ≤ (Y.st.pend.entry q).weight := fun q => (hX.j0.pend q).2.2.1.le
  have hww : ∀ w : Weak.Word P Y.st, 0 ≤ Weak.wWeight P Y.st w := by
    rintro ⟨m, ⟨⟨sd, f⟩, hm, hret⟩⟩
    unfold Weak.wWeight
    exact mul_nonneg (mul_nonneg (by positivity) (sWeight_nonneg P ω o hP hX.j0 _))
      (prod_nonneg fun i _ => (WeakA.tWeight_pos P ω o hP hX.j0 _ _).le)
  have key : ∀ (s : Finset ({i // i ∉ Weak.sel P Y.st} ⊕ OWord P Y.st))
      (t : Finset (Y.st.pend.idx ⊕ ({i // i ∈ Weak.sel P Y.st} ⊕ RWord P Y.st ⊕ QWord P Y.st))),
      (∀ i ∈ s, ((ordW' P Y.st).entry i).anchor = y ∧ ((ordW' P Y.st).entry i).grade = p) →
      (∀ q ∈ t, ((pendW' P Y.st).entry q).anchor = y ∧ ((pendW' P Y.st).entry q).grade = p ∧
        ((gpass P Y).ori q).n < p) →
      ENNReal.ofReal (∑ i ∈ s, ((ordW' P Y.st).entry i).weight +
        ∑ q ∈ t, ((pendW' P Y.st).entry q).weight) ≤
      (gskel P ω o K hP hK hX hpw).oldInv y p + (gskel P ω o K hP hK hX hpw).pwordInv y p +
        (gskel P ω o K hP hK hX hpw).wordInv y p + (gskel P ω o K hP hK hX hpw).qwordInv y p := by
    intro s t hs ht
    -- the three bounds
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
        ∑ w ∈ t.toRight.toRight.toLeft, Weak.wWeight P Y.st w.1) ≤
        (gskel P ω o K hP hK hX hpw).wordInv y p := by
      rw [ENNReal.ofReal_add (sum_nonneg fun w _ => hww w.1) (sum_nonneg fun w _ => hww w.1),
        ENNReal.ofReal_sum_of_nonneg fun w _ => hww w.1,
        ENNReal.ofReal_sum_of_nonneg fun w _ => hww w.1]
      have hds := Finset.sum_disjSum s.toRight t.toRight.toRight.toLeft
        (fun z => Sum.elim (fun w : OWord P Y.st => ENNReal.ofReal (Weak.wWeight P Y.st w.1))
          (fun w : RWord P Y.st => ENNReal.ofReal (Weak.wWeight P Y.st w.1)) z)
      simp only [Sum.elim_inl, Sum.elim_inr] at hds
      rw [← hds]
      have hinj : Function.Injective (fun z : OWord P Y.st ⊕ RWord P Y.st =>
          wordMap P Y.st (Sum.elim (fun w : OWord P Y.st => w.1) (fun w : RWord P Y.st => w.1) z)) := by
        intro a b hab
        have hab' := wordMap_injective P Y.st hab
        rcases a with a | a <;> rcases b with b | b
        · exact congrArg Sum.inl (Subtype.ext hab')
        · exfalso
          have h1 := a.2
          have h2 := b.2
          simp only [Sum.elim_inl, Sum.elim_inr] at hab'
          rw [hab'] at h1
          exact h2 h1
        · exfalso
          have h1 := a.2
          have h2 := b.2
          simp only [Sum.elim_inl, Sum.elim_inr] at hab'
          rw [← hab'] at h2
          exact h1 h2
        · exact congrArg Sum.inr (Subtype.ext hab')
      refine le_trans (sum_inj_le _ hinj _
        (wordTerm (skel P ω o K Y.st hP hK hX.j0 hX.j2 hX.j3 hX.j4) y p) _ ?_)
        (le_of_eq (wordInv_eq_tsum (gskel P ω o K hP hK hX hpw).toPass y p).symm)
      intro z hz
      rcases z with w | w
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
        ∑ q ∈ t, ((pendW' P Y.st).entry q).weight =
        (∑ i ∈ s.toLeft, (Y.st.ord.entry i.1).weight +
          ∑ q ∈ t.toLeft, (Y.st.pend.entry q).weight) +
        (∑ w ∈ s.toRight, Weak.wWeight P Y.st w.1 +
          ∑ w ∈ t.toRight.toRight.toLeft, Weak.wWeight P Y.st w.1) +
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
  exact key s t hs ht

theorem ofReal_tsum_le_tsum_ofReal {ι : Type*} (f : ι → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ENNReal.ofReal (∑' n, f n) ≤ ∑' n, ENNReal.ofReal (f n) := by
  by_cases hs : Summable f
  · exact le_of_eq (ENNReal.ofReal_tsum_of_nonneg hf hs)
  · rw [tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]
    exact bot_le

/-- **C-b-5**: `N^R` after the pass (every `R_g`, zero or not, is in `resNew`; `R`-words
are skeleton words of kind `res`/`long`; `q`-words are in `qwordInv`). -/
theorem gskel_Nres (hG : Y.st.GradedFinite) (hH : GHist P ω o Y.st) (y : Fin L) (p : ℕ) :
    ENNReal.ofReal ((gpass P Y).st.Nres y p) ≤ ENNReal.ofReal (Y.st.Nres y p) +
      (gskel P ω o K hP hK hX hpw).resNew y p + (gskel P ω o K hP hK hX hpw).wordInv y p +
        (gskel P ω o K hP hK hX hpw).qwordInv y p := by
  have _hH := hH
  have hww : ∀ w : Weak.Word P Y.st, 0 ≤ Weak.wWeight P Y.st w := by
    rintro ⟨m, ⟨⟨sd, f⟩, hm, hret⟩⟩
    unfold Weak.wWeight
    exact mul_nonneg (mul_nonneg (by positivity) (sWeight_nonneg P ω o hP hX.j0 _))
      (prod_nonneg fun i _ => (WeakA.tWeight_pos P ω o hP hX.j0 _ _).le)
  have hn : ∀ n : NewIdx P Y.st, 0 ≤ (newEntry P Y.st n).resW y p := by
    intro n
    unfold PRecord.resW
    split_ifs
    · rcases n with i | w | w
      · exact (WeakA.Rweight_pos P ω o hP hX.j0 i.1).le
      · exact hww w.1
      · exact qweight_nonneg P ω o w hX hP
    · exact le_rfl
  show ENNReal.ofReal (Y.st.Nres y p + ∑' n : NewIdx P Y.st, (newEntry P Y.st n).resW y p) ≤ _
  refine le_trans ENNReal.ofReal_add_le ?_
  refine le_trans (add_le_add le_rfl (ofReal_tsum_le_tsum_ofReal _ hn)) ?_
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
  have T2 : ∑' w : RWord P Y.st,
      ENNReal.ofReal ((newEntry P Y.st (Sum.inr (Sum.inl w))).resW y p) ≤
      (gskel P ω o K hP hK hX hpw).wordInv y p := by
    refine le_trans (tsum_inj_le (fun w : RWord P Y.st => wordMap P Y.st w.1)
      (fun a b h => Subtype.ext (wordMap_injective P Y.st h)) _
      (wordTerm (skel P ω o K Y.st hP hK hX.j0 hX.j2 hX.j3 hX.j4) y p) fun w => ?_)
      (le_of_eq (wordInv_eq_tsum (gskel P ω o K hP hK hX hpw).toPass y p).symm)
    have := word_term_le P ω o K hP hK hX.j0 hX.j2 hX.j3 hX.j4 hG y p w.1
    refine le_trans (le_of_eq ?_) this
    show ENNReal.ofReal (if (Y.st.ord.entry w.1.2.1.1.1.1).anchor = y ∧
      Weak.wGrade P Y.st w.1 = p then Weak.wWeight P Y.st w.1 else 0) = _
    by_cases hc : (Y.st.ord.entry w.1.2.1.1.1.1).anchor = y ∧ Weak.wGrade P Y.st w.1 = p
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
  calc ENNReal.ofReal (Y.st.Nres y p) + (_ + (_ + _)) ≤
      ENNReal.ofReal (Y.st.Nres y p) + ((gskel P ω o K hP hK hX hpw).resNew y p +
        ((gskel P ω o K hP hK hX hpw).wordInv y p + (gskel P ω o K hP hK hX hpw).qwordInv y p)) :=
        add_le_add le_rfl (add_le_add T1 (add_le_add T2 T3))
    _ = _ := by ring

end Link

end PX.PW
