import imbrie.I1RPAcc
import imbrie.I1RLDefs
import imbrie.I1JPass

/-! # I1RPSeeds · the seeds of the words of the pass, inside `K` (stage P-2)

Round `i1c`, worker Z6. Log `I1RP_log.md` §P-2.

Under the hypotheses of `I1RPAcc` (two states with the same names inside `K′`, `K ⊆ K′`, `PosClos K K′`, `Book`,
`SelFin`, `SameMeta`, refusal answers agreeing on the selected principals inside `K`):

* `eOSK`: **ordinary seeds** (an unselected record `W`, `g^d` or `g^off` of a short `g`) whose record has its
  anchor and booking in `K` correspond (`eOSK_meta`: grade, anchor, seed weight, booking as sites);
* `eSelP Q`: **selected records** with `Q (anchor) (I(B_g))` (`Q` forcing `I(B_g) ⊆ K`) correspond (`eSelP_meta`:
  grade, anchor, residual weight, base as sites); used for the residuals `R_g`, the seeds of `R`-words and (ZN)
  words, and the new origins `o_g`;
* `ePQ`: **old pending records** with anchor, extent and origin interval in `K` (seeds of `q`-words) correspond
  (`ePQ_meta`; with `Σ_q ⊆ B_q`, hypothesis `hbb`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1RPSeeds

open PX PX.PW I1RLDefs I1RPAcc I1JPass

variable {L : ℕ}

/-! ## Ordinary seeds -/

theorem sBook_ord (P : Params) (X : State L) (lng : X.ord.idx → Prop) (s : Seed P X lng)
    (h : PW.OrdKind s.1.2 = true) : sBook P X lng s = (X.ord.entry s.1.1).book := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ with
  | unsel => rfl
  | diag => rfl
  | off => rfl
  | res => exact absurd h (by simp [PW.OrdKind])
  | long => exact absurd h (by simp [PW.OrdKind])

/-- An ordinary seed inside `K`: the anchor and the booking of its record lie in `K`. -/
def pOS (P : Params) (K : Finset (Fin L)) (Y : GState L) (lng : Y.st.ord.idx → Prop)
    (s : I1JRZ.OSeed P Y.st lng) : Prop :=
  (Y.st.ord.entry s.1.1.1).anchor ∈ K ∧ Y.st.part.phys (sBook P Y.st lng s.1) ⊆ K

/-- Ordinary seeds inside `K`, with their record lifted to `OSub K′`. -/
abbrev TOS (P : Params) (K K' : Finset (Fin L)) (Y : GState L) (lng : Y.st.ord.idx → Prop) : Type :=
  {x : OSub K' Y × Weak.SeedKind // PW.OrdKind x.2 = true ∧ (Y.st.ord.entry x.1.1).anchor ∈ K ∧
    Y.st.part.phys (Y.st.ord.entry x.1.1).book ⊆ K ∧ ValidSeed P Y.st lng (x.1.1, x.2)}

section Setting
variable {K K' : Finset (Fin L)} {Y Y' : GState L} {P P' : Params}
  {lng : Y.st.ord.idx → Prop} {lng' : Y'.st.ord.idx → Prop}

def liftOS (P : Params) (lng : Y.st.ord.idx → Prop) (hKK : K ⊆ K') :
    {s : I1JRZ.OSeed P Y.st lng // pOS P K Y lng s} ≃ TOS P K K' Y lng where
  toFun s :=
    have hb : Y.st.part.phys (Y.st.ord.entry s.1.1.1.1).book ⊆ K := by
      rw [← sBook_ord P Y.st lng s.1.1 s.1.2]; exact s.2.2
    ⟨(⟨s.1.1.1.1, (Finset.insert_subset s.2.1 hb).trans hKK⟩, s.1.1.1.2), s.1.2, s.2.1, hb, s.1.1.2⟩
  invFun x := ⟨⟨⟨(x.1.1.1, x.1.2), x.2.2.2.2⟩, x.2.1⟩, x.2.2.1, by
    rw [sBook_ord P Y.st lng ⟨(x.1.1.1, x.1.2), x.2.2.2.2⟩ x.2.1]; exact x.2.2.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem validOS_iff (e : LocIso K' Y Y') (hm : I1QNat.SameMeta P P') (hf : SelFin P Y) (hf' : SelFin P' Y')
    (hL : LocLng e P K lng lng') (g : OSub K' Y) (κ : Weak.SeedKind) (hk : PW.OrdKind κ = true)
    (hg : Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K) :
    ValidSeed P' Y'.st lng' ((e.eo g).1, κ) ↔ ValidSeed P Y.st lng (g.1, κ) := by
  cases κ with
  | unsel => exact not_congr (sel_iff e hm hf hf' g)
  | diag => exact short_iff e hm hf hf' hL g hg
  | off => exact short_iff e hm hf hf' hL g hg
  | res => exact absurd hk (by simp [PW.OrdKind])
  | long => exact absurd hk (by simp [PW.OrdKind])

variable (e : LocIso K' Y Y') (hm : I1QNat.SameMeta P P') (hf : SelFin P Y) (hf' : SelFin P' Y')

def eTOS (hL : LocLng e P K lng lng') : TOS P K K' Y lng ≃ TOS P' K K' Y' lng' :=
  Equiv.subtypeEquiv (Equiv.prodCongr e.eo (Equiv.refl _)) fun x => by
    show _ ↔ PW.OrdKind x.2 = true ∧ (Y'.st.ord.entry (e.eo x.1).1).anchor ∈ K ∧
      Y'.st.part.phys (Y'.st.ord.entry (e.eo x.1).1).book ⊆ K ∧ ValidSeed P' Y'.st lng' ((e.eo x.1).1, x.2)
    rw [e.eo_anchor, e.eo_book]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, (validOS_iff e hm hf hf' hL x.1 x.2 h1 h3).2 h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, (validOS_iff e hm hf hf' hL x.1 x.2 h1 h3).1 h4⟩

/-- **Ordinary seeds inside `K` correspond.** -/
def eOSK (hL : LocLng e P K lng lng') (hKK : K ⊆ K') :
    {s : I1JRZ.OSeed P Y.st lng // pOS P K Y lng s} ≃ {s' : I1JRZ.OSeed P' Y'.st lng' // pOS P' K Y' lng' s'} :=
  (liftOS P lng hKK).trans ((eTOS e hm hf hf' hL).trans (liftOS P' lng' hKK).symm)

theorem oSupp_of_pOS (hKK : K ⊆ K') (s : {s : I1JRZ.OSeed P Y.st lng // pOS P K Y lng s}) :
    oSupp Y s.1.1.1.1 ⊆ K' :=
  (Finset.insert_subset s.2.1 (by rw [← sBook_ord P Y.st lng s.1.1 s.1.2]; exact s.2.2)).trans hKK

theorem eOSK_fst (hL : LocLng e P K lng lng') (hKK : K ⊆ K')
    (s : {s : I1JRZ.OSeed P Y.st lng // pOS P K Y lng s}) (hg : oSupp Y s.1.1.1.1 ⊆ K') :
    (eOSK e hm hf hf' hL hKK s).1.1.1 = ((e.eo ⟨s.1.1.1.1, hg⟩).1, s.1.1.1.2) := rfl

theorem sWeight_eq_of {X X' : State L} {Q Q' : Params} {l : X.ord.idx → Prop} {l' : X'.ord.idx → Prop}
    (s : Seed Q X l) (s' : Seed Q' X' l') (hk : s'.1.2 = s.1.2) (ho : PW.OrdKind s.1.2 = true)
    (hw : (X'.ord.entry s'.1.1).weight = (X.ord.entry s.1.1).weight) :
    sWeight Q' X' l' s' = sWeight Q X l s := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  obtain ⟨⟨i', κ'⟩, hv'⟩ := s'
  simp only at hk ho hw
  subst hk
  cases κ' with
  | unsel => exact hw
  | diag => exact hw
  | off => exact congrArg (2 * ·) hw
  | res => exact absurd ho (by simp [PW.OrdKind])
  | long => exact absurd ho (by simp [PW.OrdKind])

theorem eOSK_meta (hL : LocLng e P K lng lng') (hKK : K ⊆ K')
    (s : {s : I1JRZ.OSeed P Y.st lng // pOS P K Y lng s}) :
    (Y'.st.ord.entry (eOSK e hm hf hf' hL hKK s).1.1.1.1).grade = (Y.st.ord.entry s.1.1.1.1).grade ∧
      (Y'.st.ord.entry (eOSK e hm hf hf' hL hKK s).1.1.1.1).anchor = (Y.st.ord.entry s.1.1.1.1).anchor ∧
      sWeight P' Y'.st lng' (eOSK e hm hf hf' hL hKK s).1.1 = sWeight P Y.st lng s.1.1 ∧
      Y'.st.part.phys (sBook P' Y'.st lng' (eOSK e hm hf hf' hL hKK s).1.1) =
        Y.st.part.phys (sBook P Y.st lng s.1.1) := by
  have hg := oSupp_of_pOS hKK s
  have h0 := eOSK_fst e hm hf hf' hL hKK s hg
  have h1 : (eOSK e hm hf hf' hL hKK s).1.1.1.1 = (e.eo ⟨s.1.1.1.1, hg⟩).1 := congrArg Prod.fst h0
  have h2 : (eOSK e hm hf hf' hL hKK s).1.1.1.2 = s.1.1.1.2 := congrArg Prod.snd h0
  have hk : PW.OrdKind s.1.1.1.2 = true := s.1.2
  have hk' : PW.OrdKind (eOSK e hm hf hf' hL hKK s).1.1.1.2 = true := (eOSK e hm hf hf' hL hKK s).1.2
  refine ⟨by rw [h1]; exact e.eo_grade ⟨s.1.1.1.1, hg⟩, by rw [h1]; exact e.eo_anchor ⟨s.1.1.1.1, hg⟩,
    sWeight_eq_of _ _ h2 hk (by rw [h1]; exact e.eo_weight ⟨s.1.1.1.1, hg⟩), ?_⟩
  rw [sBook_ord P' Y'.st lng' _ hk', sBook_ord P Y.st lng _ hk, h1]
  exact e.eo_book ⟨s.1.1.1.1, hg⟩

/-! ## Selected records -/

/-- **Selected records with `Q (anchor) (I(B_g))` correspond** (`Q` forces `I(B_g) ⊆ K`). -/
def eSelP (Q : Fin L → Finset (Fin L) → Prop) (hQ : ∀ a S, Q a S → S ⊆ K) (hKK : K ⊆ K')
    (hb : I1RPShell.Book Y) (hb' : I1RPShell.Book Y') (hcl : I1RPShell.PosClos K K' Y)
    (hcl' : I1RPShell.PosClos K K' Y') :
    {i : I1QRZ.SelT P Y.st // Q (Y.st.ord.entry i.1).anchor (Y.st.part.phys (Weak.base Y.st i.1))} ≃
      {i' : I1QRZ.SelT P' Y'.st // Q (Y'.st.ord.entry i'.1).anchor (Y'.st.part.phys (Weak.base Y'.st i'.1))} where
  toFun i :=
    have hg : oSupp Y i.1.1 ⊆ K' := (oSupp_sub_of_book hb ((book_sub_base Y i.1.1).trans
      (hQ _ _ i.2))).trans hKK
    ⟨⟨(e.eo ⟨i.1.1, hg⟩).1, (sel_iff e hm hf hf' ⟨i.1.1, hg⟩).2 i.1.2⟩, by
      rw [e.eo_anchor, base_eq e hcl hcl' ⟨i.1.1, hg⟩ (hQ _ _ i.2)]; exact i.2⟩
  invFun i' :=
    have hg : oSupp Y' i'.1.1 ⊆ K' := (oSupp_sub_of_book hb' ((book_sub_base Y' i'.1.1).trans
      (hQ _ _ i'.2))).trans hKK
    ⟨⟨(e.symm.eo ⟨i'.1.1, hg⟩).1, by
      have h := (sel_iff e hm hf hf' (e.symm.eo ⟨i'.1.1, hg⟩)).1
      rw [show e.eo (e.symm.eo ⟨i'.1.1, hg⟩) = ⟨i'.1.1, hg⟩ from Equiv.apply_symm_apply e.eo _] at h
      exact h i'.1.2⟩, by
      have hb2 := base_eq e.symm hcl' hcl ⟨i'.1.1, hg⟩ (hQ _ _ i'.2)
      rw [e.symm.eo_anchor, hb2]; exact i'.2⟩
  left_inv i := by
    apply Subtype.ext; apply Subtype.ext
    show (e.symm.eo ⟨(e.eo _).1, _⟩).1 = i.1.1
    simp only [Subtype.coe_eta]
    exact congrArg Subtype.val (Equiv.symm_apply_apply e.eo _)
  right_inv i' := by
    apply Subtype.ext; apply Subtype.ext
    show (e.eo ⟨(e.symm.eo _).1, _⟩).1 = i'.1.1
    simp only [Subtype.coe_eta]
    exact congrArg Subtype.val (Equiv.apply_symm_apply e.eo _)

theorem oSupp_of_Q (Q : Fin L → Finset (Fin L) → Prop) (hQ : ∀ a S, Q a S → S ⊆ K) (hKK : K ⊆ K')
    (hb : I1RPShell.Book Y)
    (i : {i : I1QRZ.SelT P Y.st // Q (Y.st.ord.entry i.1).anchor (Y.st.part.phys (Weak.base Y.st i.1))}) :
    oSupp Y i.1.1 ⊆ K' :=
  (oSupp_sub_of_book hb ((book_sub_base Y i.1.1).trans (hQ _ _ i.2))).trans hKK

theorem eSelP_fst (Q : Fin L → Finset (Fin L) → Prop) (hQ : ∀ a S, Q a S → S ⊆ K) (hKK : K ⊆ K')
    (hb : I1RPShell.Book Y) (hb' : I1RPShell.Book Y') (hcl : I1RPShell.PosClos K K' Y)
    (hcl' : I1RPShell.PosClos K K' Y')
    (i : {i : I1QRZ.SelT P Y.st // Q (Y.st.ord.entry i.1).anchor (Y.st.part.phys (Weak.base Y.st i.1))})
    (hg : oSupp Y i.1.1 ⊆ K') :
    (eSelP e hm hf hf' Q hQ hKK hb hb' hcl hcl' i).1.1 = (e.eo ⟨i.1.1, hg⟩).1 := rfl

theorem eSelP_meta (hL : LocLng e P K lng lng') (Q : Fin L → Finset (Fin L) → Prop) (hQ : ∀ a S, Q a S → S ⊆ K)
    (hKK : K ⊆ K') (hb : I1RPShell.Book Y) (hb' : I1RPShell.Book Y') (hcl : I1RPShell.PosClos K K' Y)
    (hcl' : I1RPShell.PosClos K K' Y')
    (i : {i : I1QRZ.SelT P Y.st // Q (Y.st.ord.entry i.1).anchor (Y.st.part.phys (Weak.base Y.st i.1))}) :
    (Y'.st.ord.entry (eSelP e hm hf hf' Q hQ hKK hb hb' hcl hcl' i).1.1).grade = (Y.st.ord.entry i.1.1).grade ∧
      (Y'.st.ord.entry (eSelP e hm hf hf' Q hQ hKK hb hb' hcl hcl' i).1.1).anchor =
        (Y.st.ord.entry i.1.1).anchor ∧
      Y'.st.part.phys (Y'.st.ord.entry (eSelP e hm hf hf' Q hQ hKK hb hb' hcl hcl' i).1.1).book =
        Y.st.part.phys (Y.st.ord.entry i.1.1).book ∧
      Y'.st.part.phys (Weak.base Y'.st (eSelP e hm hf hf' Q hQ hKK hb hb' hcl hcl' i).1.1) =
        Y.st.part.phys (Weak.base Y.st i.1.1) ∧
      Rweight P' Y'.st lng' (eSelP e hm hf hf' Q hQ hKK hb hb' hcl hcl' i).1.1 = Rweight P Y.st lng i.1.1 := by
  have hg := oSupp_of_Q Q hQ hKK hb i
  rw [eSelP_fst e hm hf hf' Q hQ hKK hb hb' hcl hcl' i hg]
  have hbase : Y.st.part.phys (Weak.base Y.st i.1.1) ⊆ K := hQ _ _ i.2
  exact ⟨e.eo_grade ⟨i.1.1, hg⟩, e.eo_anchor _, e.eo_book _, base_eq e hcl hcl' ⟨i.1.1, hg⟩ hbase,
    Rweight_eq e hm hL ⟨i.1.1, hg⟩ i.1.2 ((book_sub_base Y i.1.1).trans hbase)⟩

end Setting

/-! ## Old pending records -/

/-- An old pending record inside `K` (a `q`-word seed): anchor, extent and origin interval in `K`. -/
def pQ (K : Finset (Fin L)) (Y : GState L) (q : Y.st.pend.idx) : Prop :=
  (Y.st.pend.entry q).anchor ∈ K ∧ Y.st.part.phys (Y.st.pend.entry q).base ⊆ K ∧ (Y.ori q).I ⊆ K ∧
    (Y.ori q).I.Nonempty

section Pend
variable {K K' : Finset (Fin L)} {Y Y' : GState L}

theorem pSupp_sub (hbb : ∀ q, (Y.st.pend.entry q).book ⊆ (Y.st.pend.entry q).base) {q : Y.st.pend.idx}
    (h : pQ K Y q) : pSupp Y q ⊆ K := by
  unfold pSupp
  rw [Finset.insert_subset_iff]
  exact ⟨h.1, Finset.union_subset (Finset.union_subset ((Y.st.part.phys_mono (hbb q)).trans h.2.1) h.2.1)
    h.2.2.1⟩

/-- **Old pending records inside `K` correspond.** -/
def ePQ (e : LocIso K' Y Y') (hKK : K ⊆ K')
    (hbb : ∀ q, (Y.st.pend.entry q).book ⊆ (Y.st.pend.entry q).base)
    (hbb' : ∀ q, (Y'.st.pend.entry q).book ⊆ (Y'.st.pend.entry q).base) :
    {q : Y.st.pend.idx // pQ K Y q} ≃ {q' : Y'.st.pend.idx // pQ K Y' q'} where
  toFun q := ⟨(e.ep ⟨q.1, (pSupp_sub hbb q.2).trans hKK, q.2.2.2.2⟩).1, by
    unfold pQ
    rw [e.ep_anchor, e.ep_base, e.ori_ep]; exact q.2⟩
  invFun q' := ⟨(e.ep.symm ⟨q'.1, (pSupp_sub hbb' q'.2).trans hKK, q'.2.2.2.2⟩).1, by
    have h1 := e.symm.ep_anchor ⟨q'.1, (pSupp_sub hbb' q'.2).trans hKK, q'.2.2.2.2⟩
    have h2 := e.symm.ep_base ⟨q'.1, (pSupp_sub hbb' q'.2).trans hKK, q'.2.2.2.2⟩
    have h3 := e.symm.ori_ep ⟨q'.1, (pSupp_sub hbb' q'.2).trans hKK, q'.2.2.2.2⟩
    unfold pQ
    rw [show (e.ep.symm ⟨q'.1, (pSupp_sub hbb' q'.2).trans hKK, q'.2.2.2.2⟩) =
      e.symm.ep ⟨q'.1, (pSupp_sub hbb' q'.2).trans hKK, q'.2.2.2.2⟩ from rfl, h1, h2, h3]
    exact q'.2⟩
  left_inv q := by
    apply Subtype.ext
    show (e.ep.symm ⟨(e.ep _).1, _⟩).1 = q.1
    simp only [Subtype.coe_eta]
    exact congrArg Subtype.val (Equiv.symm_apply_apply e.ep _)
  right_inv q' := by
    apply Subtype.ext
    show (e.ep ⟨(e.ep.symm _).1, _⟩).1 = q'.1
    simp only [Subtype.coe_eta]
    exact congrArg Subtype.val (Equiv.apply_symm_apply e.ep _)

theorem ePQ_val (e : LocIso K' Y Y') (hKK : K ⊆ K')
    (hbb : ∀ q, (Y.st.pend.entry q).book ⊆ (Y.st.pend.entry q).base)
    (hbb' : ∀ q, (Y'.st.pend.entry q).book ⊆ (Y'.st.pend.entry q).base) (q : {q : Y.st.pend.idx // pQ K Y q}) :
    ∃ p : PSub K' Y, p.1 = q.1 ∧ (ePQ e hKK hbb hbb' q).1 = (e.ep p).1 :=
  ⟨⟨q.1, (pSupp_sub hbb q.2).trans hKK, q.2.2.2.2⟩, rfl, rfl⟩

theorem ePQ_meta (e : LocIso K' Y Y') (hKK : K ⊆ K')
    (hbb : ∀ q, (Y.st.pend.entry q).book ⊆ (Y.st.pend.entry q).base)
    (hbb' : ∀ q, (Y'.st.pend.entry q).book ⊆ (Y'.st.pend.entry q).base) (q : {q : Y.st.pend.idx // pQ K Y q}) :
    (Y'.st.pend.entry (ePQ e hKK hbb hbb' q).1).grade = (Y.st.pend.entry q.1).grade ∧
      (Y'.st.pend.entry (ePQ e hKK hbb hbb' q).1).anchor = (Y.st.pend.entry q.1).anchor ∧
      (Y'.st.pend.entry (ePQ e hKK hbb hbb' q).1).weight = (Y.st.pend.entry q.1).weight ∧
      Y'.st.part.phys (Y'.st.pend.entry (ePQ e hKK hbb hbb' q).1).base =
        Y.st.part.phys (Y.st.pend.entry q.1).base := by
  obtain ⟨p, hp, h1⟩ := ePQ_val e hKK hbb hbb' q
  rw [h1, ← hp]
  exact ⟨e.ep_grade p, e.ep_anchor p, e.ep_weight p, e.ep_base p⟩

end Pend

end I1RPSeeds
