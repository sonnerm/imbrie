import imbrie.FCPass
import imbrie.I1RPPass
import imbrie.I1RLDefs
import imbrie.I1QNat
import imbrie.I1RPAcc
import imbrie.I1JPass

/-! # QRLEPassN · the rule's correspondence `passIsoC`, retyped on `cpassC` at the rule's primitives -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRLE.PassN

open ImbrieModel PX PX.PW I1RLDefs I1QNat I1RPAcc I1RPPass I1JPass

variable {L : ℕ}

/-- The pass at the rule's primitives. -/
abbrev CP (P : Params) (Y : GState L) (lng : Y.st.ord.idx → Prop) : GState L :=
  FC.cpassC P Y (I1WPass.rulePrim P Y.st) lng

section Eqs
variable (P : Params) (Y : GState L) (lng : Y.st.ord.idx → Prop)

theorem orig_eq (x : (CP P Y lng).st.pend.idx) : (CP P Y lng).orig x = (cpass P Y lng).orig x := by
  rcases x with ((q | i | w | w) | z) <;> rfl

theorem pend_entry_eq (x : (CP P Y lng).st.pend.idx) :
    (CP P Y lng).st.pend.entry x = (cpass P Y lng).st.pend.entry x := by
  rcases x with ((q | i | w | w) | z) <;> rfl

theorem pSupp_eq (x : (CP P Y lng).st.pend.idx) : pSupp (CP P Y lng) x = pSupp (cpass P Y lng) x := by
  unfold pSupp
  rw [pend_entry_eq]
  have : (CP P Y lng).ori x = (cpass P Y lng).ori x := by
    unfold GState.ori; rw [orig_eq]; rfl
  rw [this]
  rfl

theorem ori_eq (x : (CP P Y lng).st.pend.idx) : (CP P Y lng).ori x = (cpass P Y lng).ori x := by
  unfold GState.ori; rw [orig_eq]; rfl

theorem aSupp_eq (x : (CP P Y lng).st.aIdx) : aSupp (CP P Y lng) x = aSupp (cpass P Y lng) x := by
  rcases x with j | i <;> rfl

theorem oSupp_eq (x : (CP P Y lng).st.ord.idx) : oSupp (CP P Y lng) x = oSupp (cpass P Y lng) x := by
  rcases x with i | w <;> rfl

theorem atom_eq (x : (CP P Y lng).st.aIdx) : (CP P Y lng).st.atom x = (cpass P Y lng).st.atom x := by
  rcases x with j | i <;> rfl

theorem ord_entry_eq (x : (CP P Y lng).st.ord.idx) :
    (CP P Y lng).st.ord.entry x = (cpass P Y lng).st.ord.entry x := by
  rcases x with i | w <;> rfl

/-- Pending records inside `K` of the two spellings of the pass. -/
def psubC (K : Finset (Fin L)) : PSub K (CP P Y lng) ≃ PSub K (cpass P Y lng) :=
  Equiv.subtypeEquiv (Equiv.refl _) fun q => by
    show pSupp (CP P Y lng) q ⊆ K ∧ ((CP P Y lng).ori q).I.Nonempty ↔
      pSupp (cpass P Y lng) q ⊆ K ∧ ((cpass P Y lng).ori q).I.Nonempty
    rw [pSupp_eq, ori_eq]

def asubC (K : Finset (Fin L)) : ASub K (CP P Y lng) ≃ ASub K (cpass P Y lng) :=
  Equiv.subtypeEquiv (Equiv.refl _) fun q => by
    show aSupp (CP P Y lng) q ⊆ K ↔ aSupp (cpass P Y lng) q ⊆ K
    rw [aSupp_eq]

def osubC (K : Finset (Fin L)) : OSub K (CP P Y lng) ≃ OSub K (cpass P Y lng) :=
  Equiv.subtypeEquiv (Equiv.refl _) fun q => by
    show oSupp (CP P Y lng) q ⊆ K ↔ oSupp (cpass P Y lng) q ⊆ K
    rw [oSupp_eq]

end Eqs

section Iso
variable {K K' : Finset (Fin L)} {Y Y' : GState L} {P P' : Params}
  {lng : Y.st.ord.idx → Prop} {lng' : Y'.st.ord.idx → Prop}
variable (e : LocIso K' Y Y') (hm : SameMeta P P') (hKK : K ⊆ K') (hY : NearOK P K K' Y)
  (hY' : NearOK P' K K' Y') (hL : LocLng e P K lng lng')

/-- **`I1RPPass.passIsoC` on `cpassC` at the rule's primitives.** -/
def passIsoR : LocIso K (CP P Y lng) (CP P' Y' lng') where
  k_eq := e.k_eq
  cells := (passIsoC e hm hKK hY hY' hL).cells
  plus := fun i hi => e.plus i (hKK hi)
  ea := (asubC P Y lng K).trans ((passIsoC e hm hKK hY hY' hL).ea.trans (asubC P' Y' lng' K).symm)
  ea_kind := fun j => by
    rw [atom_eq, atom_eq]
    exact (passIsoC e hm hKK hY hY' hL).ea_kind (asubC P Y lng K j)
  ea_book := fun j => by
    rw [atom_eq, atom_eq]
    exact (passIsoC e hm hKK hY hY' hL).ea_book (asubC P Y lng K j)
  eo := (osubC P Y lng K).trans ((passIsoC e hm hKK hY hY' hL).eo.trans (osubC P' Y' lng' K).symm)
  eo_grade := fun i => by
    rw [ord_entry_eq, ord_entry_eq]
    exact (passIsoC e hm hKK hY hY' hL).eo_grade (osubC P Y lng K i)
  eo_anchor := fun i => by
    rw [ord_entry_eq, ord_entry_eq]
    exact (passIsoC e hm hKK hY hY' hL).eo_anchor (osubC P Y lng K i)
  eo_weight := fun i => by
    rw [ord_entry_eq, ord_entry_eq]
    exact (passIsoC e hm hKK hY hY' hL).eo_weight (osubC P Y lng K i)
  eo_book := fun i => by
    rw [ord_entry_eq, ord_entry_eq]
    exact (passIsoC e hm hKK hY hY' hL).eo_book (osubC P Y lng K i)
  ep := (psubC P Y lng K).trans ((passIsoC e hm hKK hY hY' hL).ep.trans (psubC P' Y' lng' K).symm)
  ep_grade := fun q => by
    rw [pend_entry_eq, pend_entry_eq]
    exact (passIsoC e hm hKK hY hY' hL).ep_grade (psubC P Y lng K q)
  ep_anchor := fun q => by
    rw [pend_entry_eq, pend_entry_eq]
    exact (passIsoC e hm hKK hY hY' hL).ep_anchor (psubC P Y lng K q)
  ep_weight := fun q => by
    rw [pend_entry_eq, pend_entry_eq]
    exact (passIsoC e hm hKK hY hY' hL).ep_weight (psubC P Y lng K q)
  ep_book := fun q => by
    rw [pend_entry_eq, pend_entry_eq]
    exact (passIsoC e hm hKK hY hY' hL).ep_book (psubC P Y lng K q)
  ep_base := fun q => by
    rw [pend_entry_eq, pend_entry_eq]
    exact (passIsoC e hm hKK hY hY' hL).ep_base (psubC P Y lng K q)
  eg := (passIsoC e hm hKK hY hY' hL).eg
  eg_I := (passIsoC e hm hKK hY hY' hL).eg_I
  eg_n := (passIsoC e hm hKK hY hY' hL).eg_n
  eg_live := (passIsoC e hm hKK hY hY' hL).eg_live
  ep_orig := fun q => by
    apply Subtype.ext
    have h := congrArg Subtype.val ((passIsoC e hm hKK hY hY' hL).ep_orig (psubC P Y lng K q))
    have hq : (PSub.orig q : GSub K (CP P Y lng)) = PSub.orig (psubC P Y lng K q) :=
      Subtype.ext (orig_eq P Y lng q.1)
    exact (congrArg (fun o => ((passIsoC e hm hKK hY hY' hL).eg o).1) hq).trans
      (h.trans (orig_eq P' Y' lng' _).symm)

end Iso

end QRLE.PassN
