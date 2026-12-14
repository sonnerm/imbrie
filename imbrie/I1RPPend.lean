import imbrie.I1RPWords
import imbrie.I1JIso
import imbrie.I1RLDefs
import imbrie.I1JPass
import imbrie.I1JRZ
import imbrie.I1RPSeeds

/-! # I1RPPend · the pending records and the origins of the pass inside `K` (stage P-2)

Round `i1c`, worker Z6. Log `I1RP_log.md` §P-2.

The pending ledger of `cpass P Y lng` is `(𝒬 ⊕ (sel ⊕ (RWord ⊕ QWord))) ⊕ ZWord` (`I1JPass.pendWZ`). It is
reorganised (`reorg`) as `𝒬 ⊕ ((sel ⊕ QWord) ⊕ PWD)`, the `R`-words and the (ZN) words being merged into the
words of the selected records with no vanishing test (`I1JRZ.rz`; the summand of a word depends on whether
`R_g = 0`, a value, but its metadata do not). A pending record lies in `K` iff (`psub_iff`): an old record lies in
`K`; a residual `R_g` has `x_g ∈ K` and `I(B_g) ⊆ K` nonempty (`QR`); a `q`-word has its seed and shells in `K`;
a word of `g` has `g` (`QR`) and its shells in `K`. With the equivalences of `I1RPSeeds`, `I1RPWords`:

* **`ePK`**: the pending records inside `K` of the two outputs correspond, with the same grade, anchor, weight,
  booking and extent as sites (`ePK_meta`);
* **`egK`**: the origins inside `K` correspond (old origins by the given relation, new origins `o_g` by `g ↦ g′`),
  with the same `(I_o, n_o, live)` (`egK_meta`), and the origin maps commute (`ePK_orig`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1RPPend

open PX PX.PW I1RLDefs I1RPSeeds I1RPWords I1JPass I1JRZ
open I1JIso (embRZ entry_embRZ orig_embRZ)

variable {L : ℕ}

/-! ## Reorganising the pending ledger -/

/-- Old records, residuals, `q`-words, words of the selected records. -/
abbrev Tot (P : Params) (X : State L) (lng : X.ord.idx → Prop) : Type :=
  X.pend.idx ⊕ ((I1QRZ.SelT P X ⊕ QWord P X lng) ⊕ PWD P X lng)

/-- **The pending ledger of the pass, reorganised.** -/
def reorg (P : Params) (X : State L) (lng : X.ord.idx → Prop) : (pendWZ P X lng).idx ≃ Tot P X lng :=
  (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _)
    ((I1QPass.reassoc _ _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (rz P X lng))))

theorem reorg_embRZ (P : Params) (X : State L) (lng : X.ord.idx → Prop) (x : RWord P X lng ⊕ ZWord P X lng) :
    reorg P X lng (embRZ P X lng x) = .inr (.inr (rz P X lng x)) := by
  rcases x with r | z <;> rfl

theorem reorg_symm_pwd (P : Params) (X : State L) (lng : X.ord.idx → Prop) (v : PWD P X lng) :
    (reorg P X lng).symm (.inr (.inr v)) = embRZ P X lng ((rz P X lng).symm v) := by
  rw [Equiv.symm_apply_eq, reorg_embRZ, Equiv.apply_symm_apply]

/-- **Which reorganised pending records lie in `K`.** -/
def qT (P : Params) (K : Finset (Fin L)) (Y : GState L) (lng : Y.st.ord.idx → Prop) :
    Tot P Y.st lng → Prop
  | .inl q => pSupp Y q ⊆ K ∧ (Y.ori q).I.Nonempty
  | .inr (.inl (.inl i)) => QR K (Y.st.ord.entry i.1).anchor (Y.st.part.phys (Weak.base Y.st i.1))
  | .inr (.inl (.inr w)) => pQ K Y w.2.1.1 ∧ ∀ i, pA P K Y lng (w.2.1.2 i)
  | .inr (.inr v) => QR K (Y.st.ord.entry v.2.1.1.1).anchor (Y.st.part.phys (Weak.base Y.st v.2.1.1.1)) ∧
      ∀ i, pA P K Y lng (v.2.1.2 i)

/-- The pending-record predicate of `LocIso`. -/
abbrev PIn (K : Finset (Fin L)) (Z : GState L) (x : Z.st.pend.idx) : Prop :=
  pSupp Z x ⊆ K ∧ (Z.ori x).I.Nonempty

/-- The metadata of a pending record, as sites. -/
def Mt (Z : GState L) (x : Z.st.pend.idx) : ℕ × Fin L × ℝ × Finset (Fin L) × Finset (Fin L) :=
  ((Z.st.pend.entry x).grade, (Z.st.pend.entry x).anchor, (Z.st.pend.entry x).weight,
    Z.st.part.phys (Z.st.pend.entry x).book, Z.st.part.phys (Z.st.pend.entry x).base)

section One
variable (P : Params) (K : Finset (Fin L)) (Y : GState L) (lng : Y.st.ord.idx → Prop)

theorem sub_word_iff (a : Fin L) (B : Finset (Fin Y.st.part.n)) {m : ℕ}
    (f : Fin m → Finset (Fin Y.st.part.n)) (I : Finset (Fin L)) :
    insert a (Y.st.part.phys (B ∪ Finset.univ.biUnion f) ∪ Y.st.part.phys (B ∪ Finset.univ.biUnion f) ∪ I) ⊆ K ↔
      (a ∈ K ∧ Y.st.part.phys B ⊆ K ∧ I ⊆ K) ∧ ∀ i, Y.st.part.phys (f i) ⊆ K := by
  rw [Finset.insert_subset_iff, Finset.union_subset_iff, Finset.union_subset_iff, Y.st.part.phys_union,
    Finset.union_subset_iff, I1RPCell.phys_biUnion, Finset.biUnion_subset]
  simp only [Finset.mem_univ, true_implies]
  tauto

theorem embRZ_in (x : RWord P Y.st lng ⊕ ZWord P Y.st lng) :
    PIn K (cpass P Y lng) (embRZ P Y.st lng x) ↔ qT P K Y lng (.inr (.inr (rz P Y.st lng x))) := by
  have he := entry_embRZ P Y.st lng x
  have ho := orig_embRZ P Y lng x
  show pSupp (cpass P Y lng) (embRZ P Y.st lng x) ⊆ K ∧
      ((passGeo P Y lng).origin (passOrigZ P Y lng (embRZ P Y.st lng x))).I.Nonempty ↔ _
  unfold pSupp
  show insert ((pendWZ P Y.st lng).entry (embRZ P Y.st lng x)).anchor
      (Y.st.part.phys ((pendWZ P Y.st lng).entry (embRZ P Y.st lng x)).book ∪
        Y.st.part.phys ((pendWZ P Y.st lng).entry (embRZ P Y.st lng x)).base ∪
        ((passGeo P Y lng).origin (passOrigZ P Y lng (embRZ P Y.st lng x))).I) ⊆ K ∧
      ((passGeo P Y lng).origin (passOrigZ P Y lng (embRZ P Y.st lng x))).I.Nonempty ↔ _
  rw [he, ho, rz_anchor, rz_book, rz_base]
  show insert (pa P Y.st lng (rz P Y.st lng x))
      (Y.st.part.phys (Weak.base Y.st (rz P Y.st lng x).2.1.1.1 ∪
          Finset.univ.biUnion fun i => tbX P Y.st lng ((rz P Y.st lng x).2.1.2 i)) ∪
        Y.st.part.phys (Weak.base Y.st (rz P Y.st lng x).2.1.1.1 ∪
          Finset.univ.biUnion fun i => tbX P Y.st lng ((rz P Y.st lng x).2.1.2 i)) ∪
        Y.st.part.phys (Weak.base Y.st (rz P Y.st lng x).2.1.1.1)) ⊆ K ∧
      (Y.st.part.phys (Weak.base Y.st (rz P Y.st lng x).2.1.1.1)).Nonempty ↔ _
  rw [sub_word_iff]
  show _ ↔ (_ ∧ _ ∧ _) ∧ _
  tauto

/-- **A pending record of the output lies in `K` iff its reorganised form does.** -/
theorem psub_iff (x : (pendWZ P Y.st lng).idx) :
    PIn K (cpass P Y lng) x ↔ qT P K Y lng (reorg P Y.st lng x) := by
  rcases x with (q | i | r | w) | z
  · exact Iff.rfl
  · show insert (Y.st.ord.entry i.1).anchor (Y.st.part.phys (Y.st.ord.entry i.1).book ∪
        Y.st.part.phys (Weak.base Y.st i.1) ∪ Y.st.part.phys (Weak.base Y.st i.1)) ⊆ K ∧
        (Y.st.part.phys (Weak.base Y.st i.1)).Nonempty ↔
      (Y.st.ord.entry i.1).anchor ∈ K ∧ Y.st.part.phys (Weak.base Y.st i.1) ⊆ K ∧
        (Y.st.part.phys (Weak.base Y.st i.1)).Nonempty
    have hbk := I1RPAcc.book_sub_base Y i.1
    rw [Finset.insert_subset_iff, Finset.union_subset_iff, Finset.union_subset_iff]
    constructor
    · rintro ⟨⟨h1, ⟨-, h2⟩, -⟩, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, ⟨hbk.trans h2, h2⟩, h2⟩, h3⟩
  · exact embRZ_in P K Y lng (.inl r)
  · show insert (Y.st.pend.entry w.2.1.1).anchor (Y.st.part.phys ((Y.st.pend.entry w.2.1.1).base ∪
        Finset.univ.biUnion fun i => tbX P Y.st lng (w.2.1.2 i)) ∪
        Y.st.part.phys ((Y.st.pend.entry w.2.1.1).base ∪
        Finset.univ.biUnion fun i => tbX P Y.st lng (w.2.1.2 i)) ∪ (Y.ori w.2.1.1).I) ⊆ K ∧
        (Y.ori w.2.1.1).I.Nonempty ↔ pQ K Y w.2.1.1 ∧ ∀ i, pA P K Y lng (w.2.1.2 i)
    rw [sub_word_iff]
    unfold pQ
    tauto
  · exact embRZ_in P K Y lng (.inr z)

theorem Mt_embRZ (x : RWord P Y.st lng ⊕ ZWord P Y.st lng) :
    Mt (cpass P Y lng) (embRZ P Y.st lng x) =
      (pg P Y.st lng (rz P Y.st lng x), pa P Y.st lng (rz P Y.st lng x), pw P Y.st lng (rz P Y.st lng x),
        Y.st.part.phys (pb P Y.st lng (rz P Y.st lng x)), Y.st.part.phys (pb P Y.st lng (rz P Y.st lng x))) := by
  unfold Mt
  show (((pendWZ P Y.st lng).entry (embRZ P Y.st lng x)).grade,
      ((pendWZ P Y.st lng).entry (embRZ P Y.st lng x)).anchor,
      ((pendWZ P Y.st lng).entry (embRZ P Y.st lng x)).weight,
      Y.st.part.phys ((pendWZ P Y.st lng).entry (embRZ P Y.st lng x)).book,
      Y.st.part.phys ((pendWZ P Y.st lng).entry (embRZ P Y.st lng x)).base) = _
  rw [entry_embRZ, rz_grade, rz_anchor, rz_weight, rz_book, rz_base]

end One

/-! ## The correspondence of pending records -/

section Two
variable {K K' : Finset (Fin L)} {Y Y' : GState L} {P P' : Params}
  {lng : Y.st.ord.idx → Prop} {lng' : Y'.st.ord.idx → Prop}
  (e : LocIso K' Y Y') (hm : I1QNat.SameMeta P P') (hf : I1RPAcc.SelFin P Y) (hf' : I1RPAcc.SelFin P' Y')
  (hL : I1RPAcc.LocLng e P K lng lng') (hb : I1RPShell.Book Y) (hb' : I1RPShell.Book Y')
  (hcl : I1RPShell.PosClos K K' Y) (hcl' : I1RPShell.PosClos K K' Y') (hKK : K ⊆ K')
  (hbb : ∀ q, (Y.st.pend.entry q).book ⊆ (Y.st.pend.entry q).base)
  (hbb' : ∀ q, (Y'.st.pend.entry q).book ⊆ (Y'.st.pend.entry q).base)

/-- The reorganised pending records inside `K`, carried summand by summand. -/
def eTot : {y : Tot P Y.st lng // qT P K Y lng y} ≃ {y : Tot P' Y'.st lng' // qT P' K Y' lng' y} :=
  I1RLStepAux.sumDom (p := qT P K Y lng) (p' := qT P' K Y' lng') (e.mono hKK).ep
    (I1RLStepAux.sumDom (p := fun y => qT P K Y lng (.inr y)) (p' := fun y => qT P' K Y' lng' (.inr y))
      (I1RLStepAux.sumDom (p := fun y => qT P K Y lng (.inr (.inl y)))
        (p' := fun y => qT P' K Y' lng' (.inr (.inl y)))
        (eSelP e hm hf hf' (QR K) (QR_sub K) hKK hb hb' hcl hcl')
        (eQK e hm hf hf' hL hb hb' hcl hcl' hKK hbb hbb'))
      (ePWK e hm hf hf' hL hb hb' hcl hcl' hKK))

/-- **The pending records inside `K` of the two outputs correspond.** -/
def ePK : PSub K (cpass P Y lng) ≃ PSub K (cpass P' Y' lng') :=
  (Equiv.subtypeEquiv (reorg P Y.st lng) (psub_iff P K Y lng)).trans
    ((eTot e hm hf hf' hL hb hb' hcl hcl' hKK hbb hbb').trans
      (Equiv.subtypeEquiv (reorg P' Y'.st lng') (psub_iff P' K Y' lng')).symm)

theorem ePK_val (q : PSub K (cpass P Y lng)) :
    (ePK e hm hf hf' hL hb hb' hcl hcl' hKK hbb hbb' q).1 = (reorg P' Y'.st lng').symm
      (eTot e hm hf hf' hL hb hb' hcl hcl' hKK hbb hbb' ⟨reorg P Y.st lng q.1,
        (psub_iff P K Y lng q.1).1 q.2⟩).1 := rfl

theorem eTot_meta (y : {y : Tot P Y.st lng // qT P K Y lng y}) :
    Mt (cpass P' Y' lng') ((reorg P' Y'.st lng').symm (eTot e hm hf hf' hL hb hb' hcl hcl' hKK hbb hbb' y).1) =
      Mt (cpass P Y lng) ((reorg P Y.st lng).symm y.1) := by
  obtain ⟨y, hy⟩ := y
  rcases y with q | (i | w) | v
  · have hL0 : (reorg P' Y'.st lng').symm
        (eTot e hm hf hf' hL hb hb' hcl hcl' hKK hbb hbb' ⟨.inl q, hy⟩).1 =
        .inl (.inl ((e.mono hKK).ep ⟨q, hy⟩).1) := rfl
    have hR0 : (reorg P Y.st lng).symm (.inl q) = .inl (.inl q) := rfl
    rw [hL0, hR0]
    exact Prod.ext ((e.mono hKK).ep_grade ⟨q, hy⟩) (Prod.ext ((e.mono hKK).ep_anchor ⟨q, hy⟩)
      (Prod.ext ((e.mono hKK).ep_weight ⟨q, hy⟩)
        (Prod.ext ((e.mono hKK).ep_book ⟨q, hy⟩) ((e.mono hKK).ep_base ⟨q, hy⟩))))
  · have hL0 : (reorg P' Y'.st lng').symm
        (eTot e hm hf hf' hL hb hb' hcl hcl' hKK hbb hbb' ⟨.inr (.inl (.inl i)), hy⟩).1 =
        .inl (.inr (.inl (eSelP e hm hf hf' (QR K) (QR_sub K) hKK hb hb' hcl hcl' ⟨i, hy⟩).1)) := rfl
    have hR0 : (reorg P Y.st lng).symm (.inr (.inl (.inl i))) = .inl (.inr (.inl i)) := rfl
    rw [hL0, hR0]
    obtain ⟨e1, e2, e3, e4, e5⟩ := eSelP_meta e hm hf hf' hL (QR K) (QR_sub K) hKK hb hb' hcl hcl' ⟨i, hy⟩
    exact Prod.ext e1 (Prod.ext e2 (Prod.ext e5 (Prod.ext e3 e4)))
  · have hL0 : (reorg P' Y'.st lng').symm
        (eTot e hm hf hf' hL hb hb' hcl hcl' hKK hbb hbb' ⟨.inr (.inl (.inr w)), hy⟩).1 =
        .inl (.inr (.inr (.inr (eQK e hm hf hf' hL hb hb' hcl hcl' hKK hbb hbb' ⟨w, hy⟩).1))) := rfl
    have hR0 : (reorg P Y.st lng).symm (.inr (.inl (.inr w))) = .inl (.inr (.inr (.inr w))) := rfl
    rw [hL0, hR0]
    obtain ⟨e1, e2, e3, e4⟩ := eQK_meta e hm hf hf' hL hb hb' hcl hcl' hKK hbb hbb' ⟨w, hy⟩
    exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 (Prod.ext e4 e4)))
  · have h1 : (eTot e hm hf hf' hL hb hb' hcl hcl' hKK hbb hbb' ⟨.inr (.inr v), hy⟩).1 =
        .inr (.inr (ePWK e hm hf hf' hL hb hb' hcl hcl' hKK ⟨v, hy⟩).1) := rfl
    rw [h1, reorg_symm_pwd, reorg_symm_pwd, Mt_embRZ, Mt_embRZ, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    obtain ⟨e1, e2, e3, e4⟩ := ePWK_meta e hm hf hf' hL hb hb' hcl hcl' hKK ⟨v, hy⟩
    rw [e1, e2, e3, e4]

/-- **Metadata of the pending records inside `K`.** -/
theorem ePK_meta (q : PSub K (cpass P Y lng)) :
    Mt (cpass P' Y' lng') (ePK e hm hf hf' hL hb hb' hcl hcl' hKK hbb hbb' q).1 = Mt (cpass P Y lng) q.1 := by
  rw [ePK_val]
  have h := eTot_meta e hm hf hf' hL hb hb' hcl hcl' hKK hbb hbb'
    ⟨reorg P Y.st lng q.1, (psub_iff P K Y lng q.1).1 q.2⟩
  exact h.trans (congrArg (Mt (cpass P Y lng)) (Equiv.symm_apply_apply (reorg P Y.st lng) q.1))

/-! ## Origins -/

/-- The new origins inside `K`. -/
abbrev QO (K : Finset (Fin L)) : Fin L → Finset (Fin L) → Prop := fun _ S => S ⊆ K ∧ S.Nonempty

theorem QO_sub (K : Finset (Fin L)) : ∀ a S, QO K a S → S ⊆ K := fun _ _ h => h.1

/-- **The origins inside `K` of the two outputs correspond.** -/
def egK : GSub K (cpass P Y lng) ≃ GSub K (cpass P' Y' lng') :=
  I1RLStepAux.sumDom (p := fun o => ((passGeo P Y lng).origin o).I ⊆ K ∧ ((passGeo P Y lng).origin o).I.Nonempty)
    (p' := fun o => ((passGeo P' Y' lng').origin o).I ⊆ K ∧ ((passGeo P' Y' lng').origin o).I.Nonempty)
    (e.mono hKK).eg (eSelP e hm hf hf' (QO K) (QO_sub K) hKK hb hb' hcl hcl')

theorem egK_meta (o : GSub K (cpass P Y lng)) :
    ((cpass P' Y' lng').geo.origin (egK e hm hf hf' hb hb' hcl hcl' hKK o).1).I =
        ((cpass P Y lng).geo.origin o.1).I ∧
      ((cpass P' Y' lng').geo.origin (egK e hm hf hf' hb hb' hcl hcl' hKK o).1).n =
        ((cpass P Y lng).geo.origin o.1).n ∧
      (cpass P' Y' lng').geo.live (egK e hm hf hf' hb hb' hcl hcl' hKK o).1 = (cpass P Y lng).geo.live o.1 := by
  obtain ⟨o, ho⟩ := o
  rcases o with o | i
  · exact ⟨(e.mono hKK).eg_I ⟨o, ho⟩, (e.mono hKK).eg_n ⟨o, ho⟩, (e.mono hKK).eg_live ⟨o, ho⟩⟩
  · have hg := oSupp_of_Q (QO K) (QO_sub K) hKK hb ⟨i, ho⟩
    have h1 := eSelP_fst e hm hf hf' (QO K) (QO_sub K) hKK hb hb' hcl hcl' ⟨i, ho⟩ hg
    refine ⟨?_, ?_, rfl⟩
    · show Y'.st.part.phys (Weak.base Y'.st (eSelP e hm hf hf' (QO K) (QO_sub K) hKK hb hb' hcl hcl'
          ⟨i, ho⟩).1.1) = Y.st.part.phys (Weak.base Y.st i.1)
      rw [h1]
      exact I1RPAcc.base_eq e hcl hcl' ⟨i.1, hg⟩ ho.1
    · show (Y'.st.ord.entry (eSelP e hm hf hf' (QO K) (QO_sub K) hKK hb hb' hcl hcl' ⟨i, ho⟩).1.1).grade =
        (Y.st.ord.entry i.1).grade
      rw [h1]
      exact e.eo_grade _

theorem egK_congr {o1 o2 : (cpass P Y lng).geo.oIdx} (h : o1 = o2)
    (h1 : ((cpass P Y lng).geo.origin o1).I ⊆ K ∧ ((cpass P Y lng).geo.origin o1).I.Nonempty)
    (h2 : ((cpass P Y lng).geo.origin o2).I ⊆ K ∧ ((cpass P Y lng).geo.origin o2).I.Nonempty) :
    (egK (lng' := lng') e hm hf hf' hb hb' hcl hcl' hKK ⟨o1, h1⟩).1 =
      (egK (lng' := lng') e hm hf hf' hb hb' hcl hcl' hKK ⟨o2, h2⟩).1 := by
  subst h; rfl

theorem eTot_orig (y : {y : Tot P Y.st lng // qT P K Y lng y})
    (h : ((passGeo P Y lng).origin (passOrigZ P Y lng ((reorg P Y.st lng).symm y.1))).I ⊆ K ∧
      ((passGeo P Y lng).origin (passOrigZ P Y lng ((reorg P Y.st lng).symm y.1))).I.Nonempty) :
    (egK e hm hf hf' hb hb' hcl hcl' hKK ⟨passOrigZ P Y lng ((reorg P Y.st lng).symm y.1), h⟩).1 =
      passOrigZ P' Y' lng' ((reorg P' Y'.st lng').symm (eTot e hm hf hf' hL hb hb' hcl hcl' hKK hbb hbb' y).1) := by
  obtain ⟨y, hy⟩ := y
  rcases y with q | (i | w) | v
  · exact congrArg Sum.inl (congrArg Subtype.val (e.ep_orig ⟨q, hy.1.trans hKK, hy.2⟩))
  · rfl
  · have hq : pQ K Y w.2.1.1 := hy.1
    exact congrArg Sum.inl (congrArg Subtype.val
      (e.ep_orig ⟨w.2.1.1, (pSupp_sub hbb hq).trans hKK, hq.2.2.2⟩))
  · have hp : passOrigZ P Y lng ((reorg P Y.st lng).symm (.inr (.inr v))) = .inr v.2.1.1 :=
      (congrArg (passOrigZ P Y lng) (reorg_symm_pwd P Y.st lng v)).trans
        ((orig_embRZ P Y lng _).trans
          (congrArg (fun x : PWD P Y.st lng => (Sum.inr x.2.1.1 : (passGeo P Y lng).oIdx))
            ((rz P Y.st lng).apply_symm_apply v)))
    have hR : passOrigZ P' Y' lng' ((reorg P' Y'.st lng').symm
        (eTot e hm hf hf' hL hb hb' hcl hcl' hKK hbb hbb' ⟨.inr (.inr v), hy⟩).1) =
        .inr (ePWK e hm hf hf' hL hb hb' hcl hcl' hKK ⟨v, hy⟩).1.2.1.1 :=
      (congrArg (passOrigZ P' Y' lng') (reorg_symm_pwd P' Y'.st lng' _)).trans
        ((orig_embRZ P' Y' lng' _).trans
          (congrArg (fun x : PWD P' Y'.st lng' => (Sum.inr x.2.1.1 : (passGeo P' Y' lng').oIdx))
            ((rz P' Y'.st lng').apply_symm_apply _)))
    have h2 : ((cpass P Y lng).geo.origin (.inr v.2.1.1)).I ⊆ K ∧
        ((cpass P Y lng).geo.origin (.inr v.2.1.1)).I.Nonempty := hy.1.2
    exact ((egK_congr e hm hf hf' hb hb' hcl hcl' hKK hp h h2).trans
      (congrArg Sum.inr ((Subtype.ext rfl).trans
        (ePWK_seed e hm hf hf' hL hb hb' hcl hcl' hKK ⟨v, hy⟩).symm))).trans hR.symm

/-- **The origin maps commute with the correspondences.** -/
theorem ePK_orig (q : PSub K (cpass P Y lng)) :
    egK e hm hf hf' hb hb' hcl hcl' hKK (PSub.orig q) =
      PSub.orig (ePK e hm hf hf' hL hb hb' hcl hcl' hKK hbb hbb' q) := by
  apply Subtype.ext
  have hq : q.1 = (reorg P Y.st lng).symm (reorg P Y.st lng q.1) := (Equiv.symm_apply_apply _ _).symm
  have hq' : ((cpass P Y lng).geo.origin (passOrigZ P Y lng ((reorg P Y.st lng).symm
      (reorg P Y.st lng q.1)))).I ⊆ K ∧ ((cpass P Y lng).geo.origin (passOrigZ P Y lng
      ((reorg P Y.st lng).symm (reorg P Y.st lng q.1)))).I.Nonempty := by
    rw [← hq]; exact (PSub.orig q).2
  have h := eTot_orig e hm hf hf' hL hb hb' hcl hcl' hKK hbb hbb'
    ⟨reorg P Y.st lng q.1, (psub_iff P K Y lng q.1).1 q.2⟩ hq'
  refine (egK_congr e hm hf hf' hb hb' hcl hcl' hKK (congrArg (passOrigZ P Y lng) hq) _ hq').trans ?_
  exact h

end Two

end I1RPPend
