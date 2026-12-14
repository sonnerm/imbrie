import imbrie.I1RPSeeds
import imbrie.I1RPWordT
import imbrie.I1RPAcc
import imbrie.I1JPass
import imbrie.I1JRZ

/-! # I1RPWords · the words of the pass inside `K` (stage P-2)

Round `i1c`, worker Z6. Log `I1RP_log.md` §P-2.

The three word families of `cpass` (`I1JPass`): ordinary words (`OWord`, seeds `W`, `g^d`, `g^off`), words of the
selected records with no vanishing test (`I1JRZ.PWD`: the `R`-words and the (ZN) words together, `I1JRZ.rz`) and
words of old pending records (`QWord`). A word lies in `K` iff its seed and all its shells do
(`word_sub_iff`); local words correspond through `I1RPWordT.locCongr` with the seed equivalences of `I1RPSeeds`
and the shell equivalence `I1RPAcc.eAccK`:

* **`eOWK`** (ordinary records `.inr w` of the output inside `K`), with grade, anchor, weight, booking
  (`eOWK_meta`);
* **`ePWK`** (words of selected records whose pending record lies in `K`), with grade, anchor, weight, extent and
  seed (`ePWK_meta`, `ePWK_seed`);
* **`eQK`** (words of old pending records inside `K`), with grade, anchor, weight and extent (`eQK_meta`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1RPWords

open PX PX.PW I1RPAcc I1RPSeeds I1RPWordT I1JPass I1JRZ

variable {L : ℕ}

/-- **A word lies in `K` iff its seed and all its shells do.** -/
theorem word_sub_iff (Pt : Partition L) (K : Finset (Fin L)) (a : Fin L) (B : Finset (Fin Pt.n)) {m : ℕ}
    (f : Fin m → Finset (Fin Pt.n)) :
    insert a (Pt.phys (B ∪ Finset.univ.biUnion f)) ⊆ K ↔ (a ∈ K ∧ Pt.phys B ⊆ K) ∧ ∀ i, Pt.phys (f i) ⊆ K := by
  rw [Finset.insert_subset_iff, Pt.phys_union, Finset.union_subset_iff, I1RPCell.phys_biUnion, Finset.biUnion_subset]
  simp only [Finset.mem_univ, true_implies]
  tauto

/-- The local shell predicate. -/
abbrev pA (P : Params) (K : Finset (Fin L)) (Y : GState L) (lng : Y.st.ord.idx → Prop)
    (a : AccIx P Y.st lng) : Prop :=
  Y.st.part.phys (tbX P Y.st lng a) ⊆ K

/-- The seed predicate of the residuals and of the words of selected records. -/
abbrev QR (K : Finset (Fin L)) : Fin L → Finset (Fin L) → Prop := fun a S => a ∈ K ∧ S ⊆ K ∧ S.Nonempty

theorem QR_sub (K : Finset (Fin L)) : ∀ a S, QR K a S → S ⊆ K := fun _ _ h => h.2.1

section Setting
variable {K K' : Finset (Fin L)} {Y Y' : GState L} {P P' : Params}
  {lng : Y.st.ord.idx → Prop} {lng' : Y'.st.ord.idx → Prop}

/-! ## Ordinary words -/

theorem oword_in (P : Params) (K : Finset (Fin L)) (Y : GState L) (lng : Y.st.ord.idx → Prop)
    (w : OWord P Y.st lng) :
    I1RLDefs.oSupp (cpass P Y lng) (.inr w) ⊆ K ↔
      pOS P K Y lng (oSub P Y.st lng w).2.1.1 ∧ ∀ i, pA P K Y lng ((oSub P Y.st lng w).2.1.2 i) :=
  word_sub_iff Y.st.part K _ _ _

variable (e : I1RLDefs.LocIso K' Y Y') (hm : I1QNat.SameMeta P P') (hf : SelFin P Y) (hf' : SelFin P' Y')
  (hL : LocLng e P K lng lng') (hb : I1RPShell.Book Y) (hb' : I1RPShell.Book Y')
  (hcl : I1RPShell.PosClos K K' Y) (hcl' : I1RPShell.PosClos K K' Y') (hKK : K ⊆ K')

/-- The local words of the ordinary seeds, carried. -/
def eOWv : {v : I1QWord.WordT (OSeed P Y.st lng) (AccIx P Y.st lng) (fun s => sBook P Y.st lng s.1) (tbX P Y.st lng) //
      pOS P K Y lng v.2.1.1 ∧ ∀ i, pA P K Y lng (v.2.1.2 i)} ≃
    {v : I1QWord.WordT (OSeed P' Y'.st lng') (AccIx P' Y'.st lng')
        (fun s => sBook P' Y'.st lng' s.1) (tbX P' Y'.st lng') //
      pOS P' K Y' lng' v.2.1.1 ∧ ∀ i, pA P' K Y' lng' (v.2.1.2 i)} :=
  locCongr (Pt := Y.st.part) (Pt' := Y'.st.part) (eOSK e hm hf hf' hL hKK)
    (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK)
    (fun s => (eOSK_meta e hm hf hf' hL hKK s).2.2.2)
    (fun a => (eAccK_data e hm hf hf' hL hb hb' hcl hcl' hKK a).2.2)

/-- **The ordinary words inside `K` correspond.** -/
def eOWK : {w : OWord P Y.st lng // I1RLDefs.oSupp (cpass P Y lng) (.inr w) ⊆ K} ≃
    {w' : OWord P' Y'.st lng' // I1RLDefs.oSupp (cpass P' Y' lng') (.inr w') ⊆ K} :=
  (Equiv.subtypeEquiv (oSub P Y.st lng) (oword_in P K Y lng)).trans
    ((eOWv e hm hf hf' hL hb hb' hcl hcl' hKK).trans
      (Equiv.subtypeEquiv (oSub P' Y'.st lng') (oword_in P' K Y' lng')).symm)

theorem eOWK_oSub (w : {w : OWord P Y.st lng // I1RLDefs.oSupp (cpass P Y lng) (.inr w) ⊆ K}) :
    oSub P' Y'.st lng' (eOWK e hm hf hf' hL hb hb' hcl hcl' hKK w).1 =
      (eOWv e hm hf hf' hL hb hb' hcl hcl' hKK ⟨oSub P Y.st lng w.1, (oword_in P K Y lng w.1).1 w.2⟩).1 := by
  unfold eOWK
  simp only [Equiv.trans_apply]
  rw [Equiv.subtypeEquiv_symm]
  simp only [Equiv.subtypeEquiv_apply, Equiv.apply_symm_apply]

/-- **Metadata of the ordinary words inside `K`.** -/
theorem eOWK_meta (w : {w : OWord P Y.st lng // I1RLDefs.oSupp (cpass P Y lng) (.inr w) ⊆ K}) :
    wGrade P' Y'.st lng' (eOWK e hm hf hf' hL hb hb' hcl hcl' hKK w).1.1 = wGrade P Y.st lng w.1.1 ∧
      (Y'.st.ord.entry (eOWK e hm hf hf' hL hb hb' hcl hcl' hKK w).1.1.2.1.1.1.1).anchor =
        (Y.st.ord.entry w.1.1.2.1.1.1.1).anchor ∧
      wWeight P' Y'.st lng' (eOWK e hm hf hf' hL hb hb' hcl hcl' hKK w).1.1 = wWeight P Y.st lng w.1.1 ∧
      Y'.st.part.phys (wBook P' Y'.st lng' (eOWK e hm hf hf' hL hb hb' hcl hcl' hKK w).1.1) =
        Y.st.part.phys (wBook P Y.st lng w.1.1) := by
  let v : {v : I1QWord.WordT (OSeed P Y.st lng) (AccIx P Y.st lng)
        (fun s => sBook P Y.st lng s.1) (tbX P Y.st lng) //
      pOS P K Y lng v.2.1.1 ∧ ∀ i, pA P K Y lng (v.2.1.2 i)} :=
    ⟨oSub P Y.st lng w.1, (oword_in P K Y lng w.1).1 w.2⟩
  have h : oSub P' Y'.st lng' (eOWK e hm hf hf' hL hb hb' hcl hcl' hKK w).1 =
      (eOWv e hm hf hf' hL hb hb' hcl hcl' hKK v).1 := eOWK_oSub e hm hf hf' hL hb hb' hcl hcl' hKK w
  have hK := fun s => (eOSK_meta e hm hf hf' hL hKK s).2.2.2
  have hT := fun a => (eAccK_data e hm hf hf' hL hb hb' hcl hcl' hKK a).2.2
  have hg : wGrade P' Y'.st lng' (eOWK e hm hf hf' hL hb hb' hcl hcl' hKK w).1.1 =
      I1QWord.WordT.grade (fun s : OSeed P' Y'.st lng' => (Y'.st.ord.entry s.1.1.1).grade) (tgX P' Y'.st lng')
        (oSub P' Y'.st lng' (eOWK e hm hf hf' hL hb hb' hcl hcl' hKK w).1) := rfl
  have hw : wWeight P' Y'.st lng' (eOWK e hm hf hf' hL hb hb' hcl hcl' hKK w).1.1 =
      I1QWord.WordT.weight (fun s : OSeed P' Y'.st lng' => sWeight P' Y'.st lng' s.1) (twX P' Y'.st lng')
        (oSub P' Y'.st lng' (eOWK e hm hf hf' hL hb hb' hcl hcl' hKK w).1) := rfl
  have hbk : wBook P' Y'.st lng' (eOWK e hm hf hf' hL hb hb' hcl hcl' hKK w).1.1 =
      I1QWord.WordT.book (oSub P' Y'.st lng' (eOWK e hm hf hf' hL hb hb' hcl hcl' hKK w).1) := rfl
  have ha : (Y'.st.ord.entry (eOWK e hm hf hf' hL hb hb' hcl hcl' hKK w).1.1.2.1.1.1.1).anchor =
      (Y'.st.ord.entry (oSub P' Y'.st lng' (eOWK e hm hf hf' hL hb hb' hcl hcl' hKK w).1).2.1.1.1.1.1).anchor :=
    rfl
  rw [hg, hw, hbk, ha, h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact locCongr_grade (Pt := Y.st.part) (Pt' := Y'.st.part)
      (Kf := fun s : OSeed P Y.st lng => sBook P Y.st lng s.1)
      (Kf' := fun s : OSeed P' Y'.st lng' => sBook P' Y'.st lng' s.1)
      (tb := tbX P Y.st lng) (tb' := tbX P' Y'.st lng')
      (eOSK e hm hf hf' hL hKK) (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK) hK hT
      (sg := fun s : OSeed P Y.st lng => (Y.st.ord.entry s.1.1.1).grade)
      (sg' := fun s : OSeed P' Y'.st lng' => (Y'.st.ord.entry s.1.1.1).grade)
      (tg := tgX P Y.st lng) (tg' := tgX P' Y'.st lng')
      (fun s => (eOSK_meta e hm hf hf' hL hKK s).1)
      (fun a => (eAccK_data e hm hf hf' hL hb hb' hcl hcl' hKK a).1) v
  · exact (eOSK_meta e hm hf hf' hL hKK ⟨v.1.2.1.1, v.2.1⟩).2.1
  · exact locCongr_weight (Pt := Y.st.part) (Pt' := Y'.st.part)
      (Kf := fun s : OSeed P Y.st lng => sBook P Y.st lng s.1)
      (Kf' := fun s : OSeed P' Y'.st lng' => sBook P' Y'.st lng' s.1)
      (tb := tbX P Y.st lng) (tb' := tbX P' Y'.st lng')
      (eOSK e hm hf hf' hL hKK) (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK) hK hT
      (sw := fun s : OSeed P Y.st lng => sWeight P Y.st lng s.1)
      (sw' := fun s : OSeed P' Y'.st lng' => sWeight P' Y'.st lng' s.1)
      (tw := twX P Y.st lng) (tw' := twX P' Y'.st lng')
      (fun s => (eOSK_meta e hm hf hf' hL hKK s).2.2.1)
      (fun a => (eAccK_data e hm hf hf' hL hb hb' hcl hcl' hKK a).2.1) v
  · exact locCongr_book (Pt := Y.st.part) (Pt' := Y'.st.part)
      (Kf := fun s : OSeed P Y.st lng => sBook P Y.st lng s.1)
      (Kf' := fun s : OSeed P' Y'.st lng' => sBook P' Y'.st lng' s.1)
      (tb := tbX P Y.st lng) (tb' := tbX P' Y'.st lng')
      (eOSK e hm hf hf' hL hKK) (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK) hK hT v

/-! ## Words of the selected records -/

/-- The local words of the selected records (seed predicate `QR`), carried. -/
def ePWK : {v : PWD P Y.st lng // QR K (Y.st.ord.entry v.2.1.1.1).anchor (Y.st.part.phys (Weak.base Y.st v.2.1.1.1)) ∧
      ∀ i, pA P K Y lng (v.2.1.2 i)} ≃
    {v : PWD P' Y'.st lng' // QR K (Y'.st.ord.entry v.2.1.1.1).anchor
      (Y'.st.part.phys (Weak.base Y'.st v.2.1.1.1)) ∧ ∀ i, pA P' K Y' lng' (v.2.1.2 i)} :=
  locCongr (Pt := Y.st.part) (Pt' := Y'.st.part)
    (pS := fun i : I1QRZ.SelT P Y.st => QR K (Y.st.ord.entry i.1).anchor (Y.st.part.phys (Weak.base Y.st i.1)))
    (pS' := fun i : I1QRZ.SelT P' Y'.st => QR K (Y'.st.ord.entry i.1).anchor (Y'.st.part.phys (Weak.base Y'.st i.1)))
    (eSelP e hm hf hf' (QR K) (QR_sub K) hKK hb hb' hcl hcl')
    (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK)
    (fun i => (eSelP_meta e hm hf hf' hL (QR K) (QR_sub K) hKK hb hb' hcl hcl' i).2.2.2.1)
    (fun a => (eAccK_data e hm hf hf' hL hb hb' hcl hcl' hKK a).2.2)

theorem ePWK_seed (v : {v : PWD P Y.st lng // QR K (Y.st.ord.entry v.2.1.1.1).anchor
      (Y.st.part.phys (Weak.base Y.st v.2.1.1.1)) ∧ ∀ i, pA P K Y lng (v.2.1.2 i)}) :
    (ePWK e hm hf hf' hL hb hb' hcl hcl' hKK v).1.2.1.1 =
      (eSelP e hm hf hf' (QR K) (QR_sub K) hKK hb hb' hcl hcl' ⟨v.1.2.1.1, v.2.1⟩).1 := rfl

/-- **Metadata of the words of the selected records inside `K`.** -/
theorem ePWK_meta (v : {v : PWD P Y.st lng // QR K (Y.st.ord.entry v.2.1.1.1).anchor
      (Y.st.part.phys (Weak.base Y.st v.2.1.1.1)) ∧ ∀ i, pA P K Y lng (v.2.1.2 i)}) :
    pg P' Y'.st lng' (ePWK e hm hf hf' hL hb hb' hcl hcl' hKK v).1 = pg P Y.st lng v.1 ∧
      pa P' Y'.st lng' (ePWK e hm hf hf' hL hb hb' hcl hcl' hKK v).1 = pa P Y.st lng v.1 ∧
      pw P' Y'.st lng' (ePWK e hm hf hf' hL hb hb' hcl hcl' hKK v).1 = pw P Y.st lng v.1 ∧
      Y'.st.part.phys (pb P' Y'.st lng' (ePWK e hm hf hf' hL hb hb' hcl hcl' hKK v).1) =
        Y.st.part.phys (pb P Y.st lng v.1) := by
  have hK := fun i => (eSelP_meta e hm hf hf' hL (QR K) (QR_sub K) hKK hb hb' hcl hcl' i).2.2.2.1
  have hT := fun a => (eAccK_data e hm hf hf' hL hb hb' hcl hcl' hKK a).2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact locCongr_grade (Pt := Y.st.part) (Pt' := Y'.st.part)
      (Kf := fun i : I1QRZ.SelT P Y.st => Weak.base Y.st i.1)
      (Kf' := fun i : I1QRZ.SelT P' Y'.st => Weak.base Y'.st i.1)
      (tb := tbX P Y.st lng) (tb' := tbX P' Y'.st lng')
      (eSelP e hm hf hf' (QR K) (QR_sub K) hKK hb hb' hcl hcl') (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK) hK hT
      (sg := fun i : I1QRZ.SelT P Y.st => (Y.st.ord.entry i.1).grade)
      (sg' := fun i : I1QRZ.SelT P' Y'.st => (Y'.st.ord.entry i.1).grade)
      (tg := tgX P Y.st lng) (tg' := tgX P' Y'.st lng')
      (fun i => (eSelP_meta e hm hf hf' hL (QR K) (QR_sub K) hKK hb hb' hcl hcl' i).1)
      (fun a => (eAccK_data e hm hf hf' hL hb hb' hcl hcl' hKK a).1) v
  · exact (eSelP_meta e hm hf hf' hL (QR K) (QR_sub K) hKK hb hb' hcl hcl' ⟨v.1.2.1.1, v.2.1⟩).2.1
  · exact locCongr_weight (Pt := Y.st.part) (Pt' := Y'.st.part)
      (Kf := fun i : I1QRZ.SelT P Y.st => Weak.base Y.st i.1)
      (Kf' := fun i : I1QRZ.SelT P' Y'.st => Weak.base Y'.st i.1)
      (tb := tbX P Y.st lng) (tb' := tbX P' Y'.st lng')
      (eSelP e hm hf hf' (QR K) (QR_sub K) hKK hb hb' hcl hcl') (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK) hK hT
      (sw := fun i : I1QRZ.SelT P Y.st => Rweight P Y.st lng i.1)
      (sw' := fun i : I1QRZ.SelT P' Y'.st => Rweight P' Y'.st lng' i.1)
      (tw := twX P Y.st lng) (tw' := twX P' Y'.st lng')
      (fun i => (eSelP_meta e hm hf hf' hL (QR K) (QR_sub K) hKK hb hb' hcl hcl' i).2.2.2.2)
      (fun a => (eAccK_data e hm hf hf' hL hb hb' hcl hcl' hKK a).2.1) v
  · exact locCongr_book (Pt := Y.st.part) (Pt' := Y'.st.part)
      (Kf := fun i : I1QRZ.SelT P Y.st => Weak.base Y.st i.1)
      (Kf' := fun i : I1QRZ.SelT P' Y'.st => Weak.base Y'.st i.1)
      (tb := tbX P Y.st lng) (tb' := tbX P' Y'.st lng')
      (eSelP e hm hf hf' (QR K) (QR_sub K) hKK hb hb' hcl hcl') (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK) hK hT v

/-! ## Words of old pending records -/

/-- **The `q`-words inside `K` correspond.** -/
def eQK (hbb : ∀ q, (Y.st.pend.entry q).book ⊆ (Y.st.pend.entry q).base)
    (hbb' : ∀ q, (Y'.st.pend.entry q).book ⊆ (Y'.st.pend.entry q).base) :
    {w : QWord P Y.st lng // pQ K Y w.2.1.1 ∧ ∀ i, pA P K Y lng (w.2.1.2 i)} ≃
      {w : QWord P' Y'.st lng' // pQ K Y' w.2.1.1 ∧ ∀ i, pA P' K Y' lng' (w.2.1.2 i)} :=
  locCongr (Pt := Y.st.part) (Pt' := Y'.st.part) (Kf := fun q => (Y.st.pend.entry q).base)
    (Kf' := fun q => (Y'.st.pend.entry q).base) (tb := tbX P Y.st lng) (tb' := tbX P' Y'.st lng')
    (ePQ e hKK hbb hbb') (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK)
    (fun q => (ePQ_meta e hKK hbb hbb' q).2.2.2)
    (fun a => (eAccK_data e hm hf hf' hL hb hb' hcl hcl' hKK a).2.2)

/-- **Metadata of the `q`-words inside `K`.** -/
theorem eQK_meta (hbb : ∀ q, (Y.st.pend.entry q).book ⊆ (Y.st.pend.entry q).base)
    (hbb' : ∀ q, (Y'.st.pend.entry q).book ⊆ (Y'.st.pend.entry q).base)
    (w : {w : QWord P Y.st lng // pQ K Y w.2.1.1 ∧ ∀ i, pA P K Y lng (w.2.1.2 i)}) :
    qGrade P' Y'.st lng' (eQK e hm hf hf' hL hb hb' hcl hcl' hKK hbb hbb' w).1 = qGrade P Y.st lng w.1 ∧
      (Y'.st.pend.entry (eQK e hm hf hf' hL hb hb' hcl hcl' hKK hbb hbb' w).1.2.1.1).anchor =
        (Y.st.pend.entry w.1.2.1.1).anchor ∧
      qWeight P' Y'.st lng' (eQK e hm hf hf' hL hb hb' hcl hcl' hKK hbb hbb' w).1 = qWeight P Y.st lng w.1 ∧
      Y'.st.part.phys (qExt P' Y'.st lng' (eQK e hm hf hf' hL hb hb' hcl hcl' hKK hbb hbb' w).1) =
        Y.st.part.phys (qExt P Y.st lng w.1) := by
  have hK := fun q => (ePQ_meta e hKK hbb hbb' q).2.2.2
  have hT := fun a => (eAccK_data e hm hf hf' hL hb hb' hcl hcl' hKK a).2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact locCongr_grade (Pt := Y.st.part) (Pt' := Y'.st.part) (Kf := fun q => (Y.st.pend.entry q).base)
      (Kf' := fun q => (Y'.st.pend.entry q).base) (tb := tbX P Y.st lng) (tb' := tbX P' Y'.st lng')
      (ePQ e hKK hbb hbb') (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK) hK hT
      (sg := fun q => (Y.st.pend.entry q).grade) (sg' := fun q => (Y'.st.pend.entry q).grade)
      (tg := tgX P Y.st lng) (tg' := tgX P' Y'.st lng')
      (fun q => (ePQ_meta e hKK hbb hbb' q).1)
      (fun a => (eAccK_data e hm hf hf' hL hb hb' hcl hcl' hKK a).1) w
  · exact (ePQ_meta e hKK hbb hbb' ⟨w.1.2.1.1, w.2.1⟩).2.1
  · exact locCongr_weight (Pt := Y.st.part) (Pt' := Y'.st.part) (Kf := fun q => (Y.st.pend.entry q).base)
      (Kf' := fun q => (Y'.st.pend.entry q).base) (tb := tbX P Y.st lng) (tb' := tbX P' Y'.st lng')
      (ePQ e hKK hbb hbb') (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK) hK hT
      (sw := fun q => (Y.st.pend.entry q).weight) (sw' := fun q => (Y'.st.pend.entry q).weight)
      (tw := twX P Y.st lng) (tw' := twX P' Y'.st lng')
      (fun q => (ePQ_meta e hKK hbb hbb' q).2.2.1)
      (fun a => (eAccK_data e hm hf hf' hL hb hb' hcl hcl' hKK a).2.1) w
  · exact locCongr_book (Pt := Y.st.part) (Pt' := Y'.st.part) (Kf := fun q => (Y.st.pend.entry q).base)
      (Kf' := fun q => (Y'.st.pend.entry q).base) (tb := tbX P Y.st lng) (tb' := tbX P' Y'.st lng')
      (ePQ e hKK hbb hbb') (eAccK e hm hf hf' hL hb hb' hcl hcl' hKK) hK hT w

end Setting

end I1RPWords
