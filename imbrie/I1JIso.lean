import imbrie.I1JRZ
import imbrie.I1QPass
import imbrie.I1QRel
import imbrie.I1QOver
import imbrie.I1JPass
import imbrie.I1JNat
import imbrie.I1QNat
import imbrie.I1QRZ

/-! # I1JIso · one pass `cpass` preserves "the same roster up to renaming"; (f3) needs no answers

Round `i1c`, worker Z4. Log `I1J_log.md` §J-2. A port of `I1QPass` (worker Z3) from the rule's pass
`RP.gpassZ` to the pass `I1JPass.cpass P Y lng` with an arbitrary refusal predicate.

* **`cpass_sameRoster`**: two states related by a renaming `e` (`I1QRel.RIso`), parameters with the
  same roster numbers (`I1QNat.SameMeta`), refusal predicates agreeing on the selected records along
  `e` (`I1JNat.LngAgree`), `P` valid and the pending records of the first state finitely many per
  grade (`I1QPass.PendGF`): the states after the pass are related (`I1QRel.SameRoster`).
* **`gpassF_sameRoster`**: for the pass with (f3), `LngAgree` holds along every renaming
  (`I1JNat.lngAgree_F`), so **no hypothesis on admission answers** remains.
* `pendGF_pass`: the pending records stay finitely many per grade (needed for `N^R`: finding N of
  `I1Q_log.md`, `I1QNoGF.pendGF_needed`).

The renaming after the pass is `I1QPass`'s: atoms `X.aIdx ⊕ short`, ordinary `{¬ sel} ⊕ OWord`,
origins `𝒪 ⊕ sel`, pending `(𝒬 ⊕ (sel ⊕ (RWord ⊕ QWord))) ⊕ ZWord` with `RWord` and `ZWord` renamed
together (`I1JRZ.eRZ`). -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical

namespace I1JIso

open PX I1QRel I1QOver I1JPass I1JNat I1JRZ
open I1QNat (SameMeta sel_iff base_eq ogr' oan' owt' obk')
open I1QRZ (SelT eSel)
open I1QPass (PendGF reassoc eNotSel)

variable {L : ℕ}

/-! ## Graded finiteness after the pass -/

/-- Every accepted shell has grade `≥ 1` (from `a′_k ≥ 1`; only `Valid` is used). -/
theorem one_le_tGrade {P : Params} (hP : P.Valid) (X : State L) (lng : X.ord.idx → Prop)
    (x : AccIx P X lng) : 1 ≤ Weak.tGrade P X x.1.1 x.1.2 :=
  (hP.one_le_ashell X.k).trans ((Weak.ashell_le_reset' P X hP
    (WeakA.mem_selSet_of_mem_sel P (mem_short_sel P X lng (acc_short P X lng x))).1).trans
    (Weak.reset_le_tGrade P X _ _))

/-- `R`-words and (ZN) words in the pending index of the pass. -/
def embRZ (P : Params) (X : State L) (lng : X.ord.idx → Prop) :
    RWord P X lng ⊕ ZWord P X lng → (pendWZ P X lng).idx
  | .inl r => .inl (.inr (.inr (.inl r)))
  | .inr z => .inr z

theorem entry_embRZ (P : Params) (X : State L) (lng : X.ord.idx → Prop)
    (x : RWord P X lng ⊕ ZWord P X lng) :
    (pendWZ P X lng).entry (embRZ P X lng x) = rzRec P X lng x := by
  rcases x with r | z <;> rfl

theorem finite_le_of_pendGF {X : State L} (hgf : PendGF X) (p : ℕ) :
    Set.Finite {q | (X.pend.entry q).grade ≤ p} := by
  have : {q | (X.pend.entry q).grade ≤ p} ⊆ ⋃ n ∈ (Finset.range (p + 1) : Set ℕ),
      {q | (X.pend.entry q).grade = n} := by
    intro q hq'
    simp only [Set.mem_iUnion, Finset.coe_range, Set.mem_Iio]
    exact ⟨_, Nat.lt_succ_of_le hq', rfl⟩
  exact (Set.Finite.biUnion (Finset.range (p + 1)).finite_toSet fun n _ => hgf n).subset this

/-- **Per-grade finiteness of the pending records after the pass.** -/
theorem pendGF_pass {P : Params} (hP : P.Valid) (X : State L) (lng : X.ord.idx → Prop)
    (hgf : PendGF X) : PendGF (wstateZ P X lng) := by
  intro p
  have hQ : Set.Finite {w : QWord P X lng | qGrade P X lng w = p} :=
    I1QWord.WordT.finite_grade (S := X.pend.idx) (A := AccIx P X lng)
      (K := fun q => (X.pend.entry q).base) (tb := tbX P X lng) (fun q => (X.pend.entry q).grade)
      (tgX P X lng) (fun x => one_le_tGrade hP X lng x) (finite_le_of_pendGF hgf) p
  have hRZ : Set.Finite {x : RWord P X lng ⊕ ZWord P X lng | (rzRec P X lng x).grade = p} := by
    have h := I1QWord.WordT.finite_grade (S := SelT P X) (A := AccIx P X lng)
      (K := fun i => Weak.base X i.1) (tb := tbX P X lng) (fun i => (X.ord.entry i.1).grade)
      (tgX P X lng) (fun x => one_le_tGrade hP X lng x) (fun _ => Set.toFinite _) p
    refine (h.preimage (rz P X lng).injective.injOn).subset ?_
    intro x hx
    have hx' : (rzRec P X lng x).grade = p := hx
    rw [rz_grade] at hx'
    exact hx'
  refine ((((hgf p).image (fun q => (Sum.inl (Sum.inl q) : (pendWZ P X lng).idx))).union
    ((Set.toFinite (Set.univ : Set (SelT P X))).image
      (fun i => (Sum.inl (Sum.inr (Sum.inl i)) : (pendWZ P X lng).idx)))).union
    ((hQ.image (fun w => (Sum.inl (Sum.inr (Sum.inr (Sum.inr w))) : (pendWZ P X lng).idx))).union
      (hRZ.image (embRZ P X lng)))).subset ?_
  rintro ((q | i | w | w) | z) h
  · exact Or.inl (Or.inl ⟨q, h, rfl⟩)
  · exact Or.inl (Or.inr ⟨i, Set.mem_univ _, rfl⟩)
  · exact Or.inr (Or.inr ⟨Sum.inl w, h, rfl⟩)
  · exact Or.inr (Or.inl ⟨w, h, rfl⟩)
  · exact Or.inr (Or.inr ⟨Sum.inr z, h, rfl⟩)

/-- The new pending records and the (ZN) words in the pending index. -/
def embN (P : Params) (X : State L) (lng : X.ord.idx → Prop) :
    NewIdx P X lng ⊕ ZWord P X lng → (pendWZ P X lng).idx :=
  Sum.map Sum.inr id

/-- **`N^R` after the pass as one series**, when that series converges. -/
theorem nres_split (P : Params) (X : State L) (lng : X.ord.idx → Prop) (y : Fin L) (p : ℕ)
    (hs : Summable fun x : NewIdx P X lng ⊕ ZWord P X lng =>
      ((pendWZ P X lng).entry (embN P X lng x)).resW y p) :
    (wstateZ P X lng).Nres y p = X.Nres y p +
      ∑' x : NewIdx P X lng ⊕ ZWord P X lng, ((pendWZ P X lng).entry (embN P X lng x)).resW y p := by
  rw [Summable.tsum_sum (f := fun x : NewIdx P X lng ⊕ ZWord P X lng =>
    ((pendWZ P X lng).entry (embN P X lng x)).resW y p) (hs.comp_injective Sum.inl_injective)
    (hs.comp_injective Sum.inr_injective)]
  show (X.Nres y p + ∑' n : NewIdx P X lng, (newEntry P X lng n).resW y p) +
    ∑' z : ZWord P X lng, (zRec P X lng z).resW y p = _
  rw [add_assoc]
  rfl

theorem summable_new {P : Params} (hP : P.Valid) (X : State L) (lng : X.ord.idx → Prop)
    (hgf : PendGF X) (y : Fin L) (p : ℕ) :
    Summable fun x : NewIdx P X lng ⊕ ZWord P X lng =>
      ((pendWZ P X lng).entry (embN P X lng x)).resW y p :=
  (PX.PW.resW_summable_of_pendGF (Q := pendWZ P X lng) (pendGF_pass hP X lng hgf) y p).comp_injective
    (Sum.map_injective.2 ⟨Sum.inr_injective, Function.injective_id⟩)

/-! ## The renaming after the pass -/

section Cross
variable {Pt : Partition L} {P P' : Params} {W W' : GOver L Pt}
  {lng : W.gs.st.ord.idx → Prop} {lng' : W'.gs.st.ord.idx → Prop}

/-- The state after the pass, on the same partition. -/
def passO (P : Params) (W : GOver L Pt) (lng : W.gs.st.ord.idx → Prop) : GOver L Pt :=
  GOver.of (cpass P W.gs lng)

/-- The short records (promoted atoms), renamed. -/
def eShort (e : RIsoO W W') (hm : SameMeta P P') (hL : LngAgree P e.eo lng lng') :
    {i // i ∈ short P W.gs.st lng} ≃ {i // i ∈ short P' W'.gs.st lng'} :=
  Equiv.subtypeEquiv e.eo fun i => (short_iff e hm hL i).symm

/-- **The new pending records and the (ZN) words, renamed.** -/
def eNew (e : RIsoO W W') (hm : SameMeta P P') (hL : LngAgree P e.eo lng lng') :
    (NewIdx P W.gs.st lng ⊕ ZWord P W.gs.st lng) ≃ (NewIdx P' W'.gs.st lng' ⊕ ZWord P' W'.gs.st lng') :=
  (reassoc _ _ _ _).trans ((Equiv.sumCongr (Equiv.sumCongr (eSel e hm) (eQ e hm hL))
    (eRZ e hm hL)).trans (reassoc _ _ _ _).symm)

/-- **The pending records after the pass, renamed.** -/
def ePend (e : RIsoO W W') (hm : SameMeta P P') (hL : LngAgree P e.eo lng lng') :
    (pendWZ P W.gs.st lng).idx ≃ (pendWZ P' W'.gs.st lng').idx :=
  (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr e.ep (eNew e hm hL)).trans
    (Equiv.sumAssoc _ _ _).symm)

section Meta
variable (e : RIsoO W W') (hm : SameMeta P P') (hL : LngAgree P e.eo lng lng')

private theorem ePend_embN_gen {α α' β β' γ γ' : Type}
    (e1 : α ≃ α') (e2 : (β ⊕ γ) ≃ (β' ⊕ γ')) (x : β ⊕ γ) :
    ((Equiv.sumAssoc α β γ).trans
      ((Equiv.sumCongr e1 e2).trans (Equiv.sumAssoc α' β' γ').symm))
      (Sum.map Sum.inr id x) =
    Sum.map Sum.inr id (e2 x) := by
  rcases x with n | z
  · change (Equiv.sumAssoc _ _ _).symm (Sum.inr (e2 (Sum.inl n))) = _
    cases e2 (Sum.inl n) <;> rfl
  · change (Equiv.sumAssoc _ _ _).symm (Sum.inr (e2 (Sum.inr z))) = _
    cases e2 (Sum.inr z) <;> rfl

private theorem eNew_rz_gen {β β' γ γ' δ δ' ε ε' : Type}
    (e2 : β ≃ β') (e3 : γ ≃ γ') (e4 : (δ ⊕ ε) ≃ (δ' ⊕ ε')) (x : δ ⊕ ε) :
    ((reassoc β δ γ ε).trans ((Equiv.sumCongr (Equiv.sumCongr e2 e3) e4).trans
      (reassoc β' δ' γ' ε').symm))
      (Sum.elim (fun r => Sum.inl (Sum.inr (Sum.inl r))) Sum.inr x) =
    Sum.elim (fun r => Sum.inl (Sum.inr (Sum.inl r))) Sum.inr (e4 x) := by
  rcases x with r | z
  · change (reassoc _ _ _ _).symm (Sum.inr (e4 (Sum.inl r))) = _
    cases e4 (Sum.inl r) <;> rfl
  · change (reassoc _ _ _ _).symm (Sum.inr (e4 (Sum.inr z))) = _
    cases e4 (Sum.inr z) <;> rfl

theorem ePend_embN (x : NewIdx P W.gs.st lng ⊕ ZWord P W.gs.st lng) :
    ePend e hm hL (embN P W.gs.st lng x) = embN P' W'.gs.st lng' (eNew e hm hL x) :=
  ePend_embN_gen e.ep (eNew e hm hL) x

theorem ePend_embRZ (x : RWord P W.gs.st lng ⊕ ZWord P W.gs.st lng) :
    ePend e hm hL (embRZ P W.gs.st lng x) = embRZ P' W'.gs.st lng' (eRZ e hm hL x) := by
  have h1 : embRZ P W.gs.st lng x =
      embN P W.gs.st lng (Sum.elim (fun r => Sum.inl (Sum.inr (Sum.inl r))) Sum.inr x) := by
    cases x <;> rfl
  rw [h1, ePend_embN]
  have h2 : eNew e hm hL (Sum.elim (fun r => Sum.inl (Sum.inr (Sum.inl r))) Sum.inr x) =
      Sum.elim (fun r => Sum.inl (Sum.inr (Sum.inl r))) Sum.inr (eRZ e hm hL x) :=
    eNew_rz_gen (eSel e hm) (eQ e hm hL) (eRZ e hm hL) x
  rw [h2]
  cases eRZ e hm hL x <;> rfl

/-- **The metadata of every pending record after the pass are carried.** -/
theorem ePend_meta (x : (pendWZ P W.gs.st lng).idx) :
    ((pendWZ P' W'.gs.st lng').entry (ePend e hm hL x)).grade =
        ((pendWZ P W.gs.st lng).entry x).grade ∧
      ((pendWZ P' W'.gs.st lng').entry (ePend e hm hL x)).anchor =
        ((pendWZ P W.gs.st lng).entry x).anchor ∧
      ((pendWZ P' W'.gs.st lng').entry (ePend e hm hL x)).weight =
        ((pendWZ P W.gs.st lng).entry x).weight ∧
      ((pendWZ P' W'.gs.st lng').entry (ePend e hm hL x)).book =
        ((pendWZ P W.gs.st lng).entry x).book ∧
      ((pendWZ P' W'.gs.st lng').entry (ePend e hm hL x)).base =
        ((pendWZ P W.gs.st lng).entry x).base := by
  rcases x with (q | i | r | w) | z
  · exact ⟨e.pgr q, e.pan q, e.pwt q, e.pbk q, e.pbs q⟩
  · exact ⟨e.ogr i.1, e.oan i.1, Rweight_eq e hm hL i.1 i.2, e.obk i.1, base_eq e i.1⟩
  · have h : ePend e hm hL (Sum.inl (Sum.inr (Sum.inr (Sum.inl r)))) =
        embRZ P' W'.gs.st lng' (eRZ e hm hL (Sum.inl r)) := ePend_embRZ e hm hL (Sum.inl r)
    rw [h, entry_embRZ]
    exact ⟨eRZ_grade e hm hL _, eRZ_anchor e hm hL _, eRZ_weight e hm hL _, eRZ_book e hm hL _,
      eRZ_base e hm hL _⟩
  · exact ⟨eQ_grade e hm hL w, eQ_anchor e hm hL w, eQ_weight e hm hL w, eQ_ext e hm hL w,
      eQ_ext e hm hL w⟩
  · have h : ePend e hm hL (Sum.inr z) = embRZ P' W'.gs.st lng' (eRZ e hm hL (Sum.inr z)) :=
      ePend_embRZ e hm hL (Sum.inr z)
    rw [h, entry_embRZ]
    exact ⟨eRZ_grade e hm hL _, eRZ_anchor e hm hL _, eRZ_weight e hm hL _, eRZ_book e hm hL _,
      eRZ_base e hm hL _⟩

theorem orig_embRZ (P : Params) (Y : PW.GState L) (lng : Y.st.ord.idx → Prop)
    (x : RWord P Y.st lng ⊕ ZWord P Y.st lng) :
    passOrigZ P Y lng (embRZ P Y.st lng x) = Sum.inr (rz P Y.st lng x).2.1.1 := by
  rcases x with r | z <;> rfl

/-- **The origin map after the pass is carried.** -/
theorem ePend_orig (x : (pendWZ P W.gs.st lng).idx) :
    passOrigZ P' W'.gs lng' (ePend e hm hL x) =
      Equiv.sumCongr e.eg (eSel e hm) (passOrigZ P W.gs lng x) := by
  rcases x with (q | i | r | w) | z
  · show Sum.inl (W'.gs.orig (e.ep q)) = Sum.inl (e.eg (W.gs.orig q))
    rw [e.orig]
  · rfl
  · have h : ePend e hm hL (Sum.inl (Sum.inr (Sum.inr (Sum.inl r)))) =
        embRZ P' W'.gs.st lng' (eRZ e hm hL (Sum.inl r)) := ePend_embRZ e hm hL (Sum.inl r)
    rw [h, orig_embRZ P' W'.gs lng', eRZ_seed]
    rfl
  · show Sum.inl (W'.gs.orig (e.ep w.2.1.1)) = Sum.inl (e.eg (W.gs.orig w.2.1.1))
    rw [e.orig]
  · have h : ePend e hm hL (Sum.inr z) = embRZ P' W'.gs.st lng' (eRZ e hm hL (Sum.inr z)) :=
      ePend_embRZ e hm hL (Sum.inr z)
    rw [h, orig_embRZ P' W'.gs lng', eRZ_seed]
    rfl

end Meta

/-- **`N⁺` after the pass is carried.** -/
theorem npos_eq (e : RIsoO W W') (hm : SameMeta P P') (hL : LngAgree P e.eo lng lng') :
    Npos P' W'.gs.st lng' = Npos P W.gs.st lng := by
  funext y p
  show W'.gs.st.Npos y p + ∑ i ∈ (short P' W'.gs.st lng').filter
      (fun i => (W'.gs.st.ord.entry i).anchor = y ∧ (W'.gs.st.ord.entry i).grade = p),
      (W'.gs.st.ord.entry i).weight =
    W.gs.st.Npos y p + ∑ i ∈ (short P W.gs.st lng).filter
      (fun i => (W.gs.st.ord.entry i).anchor = y ∧ (W.gs.st.ord.entry i).grade = p),
      (W.gs.st.ord.entry i).weight
  rw [e.Npos]
  congr 1
  symm
  refine Finset.sum_equiv e.eo (fun i => ?_) (fun i _ => (e.owt i).symm)
  rw [Finset.mem_filter, Finset.mem_filter, short_iff e hm hL i, e.oan, e.ogr]

/-- **`N^R` after the pass is carried** (given that the series of the first state converge). -/
theorem nres_eq (e : RIsoO W W') (hm : SameMeta P P') (hL : LngAgree P e.eo lng lng')
    (hs : ∀ y p, Summable fun x : NewIdx P W.gs.st lng ⊕ ZWord P W.gs.st lng =>
      ((pendWZ P W.gs.st lng).entry (embN P W.gs.st lng x)).resW y p) :
    (wstateZ P' W'.gs.st lng').Nres = (wstateZ P W.gs.st lng).Nres := by
  funext y p
  have hf : ∀ x, ((pendWZ P' W'.gs.st lng').entry (embN P' W'.gs.st lng' (eNew e hm hL x))).resW y p =
      ((pendWZ P W.gs.st lng).entry (embN P W.gs.st lng x)).resW y p := by
    intro x
    rw [← ePend_embN e hm hL x]
    obtain ⟨h1, h2, h3, -, -⟩ := ePend_meta e hm hL (embN P W.gs.st lng x)
    unfold PRecord.resW
    rw [h1, h2, h3]
  have hs' : Summable fun x : NewIdx P' W'.gs.st lng' ⊕ ZWord P' W'.gs.st lng' =>
      ((pendWZ P' W'.gs.st lng').entry (embN P' W'.gs.st lng' x)).resW y p := by
    rw [← (eNew e hm hL).summable_iff]
    exact (hs y p).congr fun x => (hf x).symm
  rw [nres_split P' W'.gs.st lng' y p hs', nres_split P W.gs.st lng y p (hs y p),
    ← (eNew e hm hL).tsum_eq]
  rw [e.Nres]
  congr 1
  exact tsum_congr hf

/-- **The renaming after the pass** (field by field). -/
def passIsoO (e : RIsoO W W') (hm : SameMeta P P') (hL : LngAgree P e.eo lng lng')
    (hs : ∀ y p, Summable fun x : NewIdx P W.gs.st lng ⊕ ZWord P W.gs.st lng =>
      ((pendWZ P W.gs.st lng).entry (embN P W.gs.st lng x)).resW y p) :
    RIsoO (passO P W lng) (passO P' W' lng') where
  ea := Equiv.sumCongr e.ea (eShort e hm hL)
  eo := Equiv.sumCongr (eNotSel e hm) (eOW e hm hL)
  ep := ePend e hm hL
  eg := Equiv.sumCongr e.eg (eSel e hm)
  k := e.k
  isPart := e.isPart
  plus := e.plus
  akind := by
    rintro (j | i)
    · exact e.akind j
    · show I1ZDefs.eraseρ (Weak.promote W'.gs.st (e.eo i.1)).kind =
        I1ZDefs.eraseρ (Weak.promote W.gs.st i.1).kind
      simp only [Weak.promote, I1ZDefs.eraseρ, ogr' e, oan' e, owt' e, obk' e]
  abook := by
    rintro (j | i)
    · exact e.abook j
    · exact e.obk i.1
  ogr := by
    rintro (i | w)
    · exact e.ogr i.1
    · exact eOW_grade e hm hL w
  oan := by
    rintro (i | w)
    · exact e.oan i.1
    · exact eOW_anchor e hm hL w
  owt := by
    rintro (i | w)
    · exact e.owt i.1
    · exact eOW_weight e hm hL w
  obk := by
    rintro (i | w)
    · exact e.obk i.1
    · exact eOW_book e hm hL w
  pgr q := (ePend_meta e hm hL q).1
  pan q := (ePend_meta e hm hL q).2.1
  pwt q := (ePend_meta e hm hL q).2.2.1
  pbk q := (ePend_meta e hm hL q).2.2.2.1
  pbs q := (ePend_meta e hm hL q).2.2.2.2
  Npos := npos_eq e hm hL
  Nres := nres_eq e hm hL hs
  gI := by
    rintro (r | i)
    · exact e.gI r
    · show Pt.phys (Weak.base W'.gs.st (e.eo i.1)) = Pt.phys (Weak.base W.gs.st i.1)
      rw [base_eq e i.1]
  gn := by
    rintro (r | i)
    · exact e.gn r
    · exact e.ogr i.1
  glive := by
    rintro (r | i)
    · exact e.glive r
    · rfl
  orig q := ePend_orig e hm hL q

end Cross

/-! ## The headlines -/

/-- **One pass with a refusal predicate preserves the relation**: related states, the same roster
numbers, refusal predicates agreeing on the selected records along the renaming, `P` valid, the
pending records of the first state finitely many per grade. -/
theorem cpass_sameRoster {P P' : Params} {Y Y' : PW.GState L} (e : RIso Y Y') (hm : SameMeta P P')
    {lng : Y.st.ord.idx → Prop} {lng' : Y'.st.ord.idx → Prop} (hL : LngAgree P e.eo lng lng')
    (hP : P.Valid) (hgf : PendGF Y.st) :
    SameRoster (cpass P Y lng) (cpass P' Y' lng') := by
  obtain ⟨W', rfl, x, hx⟩ := RIso.exists_over e
  have hx' : x.eo = e.eo := eq_of_heq hx
  have hL' : LngAgree P x.eo lng lng' := by
    rw [hx']
    exact hL
  exact ⟨(passIsoO x hm hL' fun y p => summable_new hP Y.st lng hgf y p).toRIso⟩

/-- **J-2, one pass. The (ZN) pass with (f3) preserves the relation with no hypothesis on
admission answers.** -/
theorem gpassF_sameRoster {P P' : Params} {Y Y' : PW.GState L} (e : RIso Y Y') (hm : SameMeta P P')
    (hP : P.Valid) (hgf : PendGF Y.st) : SameRoster (gpassF P Y) (gpassF P' Y') :=
  cpass_sameRoster e hm (lngAgree_F e hm) hP hgf

/-- The pending records stay finitely many per grade through the pass with (f3). -/
theorem pendGF_gpassF {P : Params} (hP : P.Valid) (Y : PW.GState L) (hgf : PendGF Y.st) :
    PendGF (gpassF P Y).st :=
  pendGF_pass hP Y.st (IsLongF P Y.st) hgf

end I1JIso
