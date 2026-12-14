import imbrie.QRLEPassV
import imbrie.QRLEPassN
import imbrie.I1RLDefs
import imbrie.I1QNat
import imbrie.I1RPAcc
import imbrie.I1RPPend
import imbrie.I1RPPass
import imbrie.QULocNF

/-! # QRLEPass · `QRLE.locPass`: the completed pass with (f3) at primitives agreeing in the sense of `PrimAgree`

`cpassC π ≅ cpassC rulePrim ≅ cpassC rulePrim' ≅ cpassC π'` (`QULocPass.passIso` twice, the middle one
`QRLE.PassN.passIsoR`, `passIsoC` retyped on `cpassC`); the values are read through the primitive-free normal
forms of `QULocNF` and compared by `QRLE.PassV` (`PassW`: shells, `Aĝ`, residual from `PrimAgree`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRLE

open ImbrieModel PX PX.PW I1RLDefs I1QNat I1RPAcc I1RPPend I1RPPass QULocNF

open PassN PassV

variable {L : ℕ}

theorem sameMeta_of' {P P' : PX.Params} (h : { P' with rq := P.rq } = P) : I1QNat.SameMeta P P' :=
  ⟨(by have := congrArg (fun p : PX.Params => p.s) h; exact this), (by have := congrArg (fun p : PX.Params => p.a) h; exact this), (by have := congrArg (fun p : PX.Params => p.Cph) h; exact this),
    (by have := congrArg (fun p : PX.Params => p.Ksh) h; exact this), (by have := congrArg (fun p : PX.Params => p.Cres) h; exact this), (by have := congrArg (fun p : PX.Params => p.β) h; exact this),
    (by have := congrArg (fun p : PX.Params => p.kc) h; exact this), (by have := congrArg (fun p : PX.Params => p.δaux) h; exact this)⟩

section Core
variable {K K' Zn Zn' : Finset (Fin L)} {Y Y' : GState L} {P P' : Params}
  {lng : Y.st.ord.idx → Prop} {lng' : Y'.st.ord.idx → Prop}
variable (e : LocIso K' Y Y') (hm : SameMeta P P') (hKK : K ⊆ K') (hY : NearOK P K K' Y)
  (hY' : NearOK P' K K' Y') (hL : LocLng e P K lng lng') (h : QUZ.C.ValInZ P P' K e Zn Zn')
  (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st) (hπ : PrimAgree e K π π')
include h hπ

theorem atom_val (y1 : (CP P Y lng).st.aIdx) (hy : aSupp (CP P Y lng) y1 ⊆ K) :
    aOpN P' Y'.st lng' π' (atomE P' Y' lng' (I1WPass.rulePrim P' Y'.st)
      ((passIsoR e hm hKK hY hY' hL).ea ⟨y1, hy⟩).1) =
    aOpN P Y.st lng π (atomE P Y lng (I1WPass.rulePrim P Y.st) y1) := by
  rcases y1 with j | i
  · exact h.val.atom ⟨j, hy.trans hKK⟩
  · have hg : oSupp Y i.1 ⊆ K' := ((aSupp_prom P Y lng i).1 hy).trans hKK
    have hbk : Y.st.part.phys (Y.st.ord.entry i.1).book ⊆ K := Finset.subset_union_left.trans hy
    exact (hπ ⟨i.1, hg⟩ hbk).1

theorem ord_val (y1 : (CP P Y lng).st.ord.idx) (hy : oSupp (CP P Y lng) y1 ⊆ K) :
    oOpN P' Y'.st lng' π' (ordE P' Y' lng' (I1WPass.rulePrim P' Y'.st)
      ((passIsoR e hm hKK hY hY' hL).eo ⟨y1, hy⟩).1) =
    oOpN P Y.st lng π (ordE P Y lng (I1WPass.rulePrim P Y.st) y1) := by
  rcases y1 with i | w
  · exact h.val.ord ⟨i.1, hy.trans hKK⟩
  · exact ow_val e hm hY.selFin hY'.selFin hL hY.book hY'.book hY.clos hY'.clos hKK h π π' hπ ⟨w, hy⟩

end Core

theorem pendE_eq (P : Params) (Y : GState L) (lng : Y.st.ord.idx → Prop) (x : (CP P Y lng).st.pend.idx) :
    pendE P Y lng (I1WPass.rulePrim P Y.st) x = totN P Y.st lng (reorg P Y.st lng x) := by
  rcases x with ((q | i | w | w) | z)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

section Core2
variable {K K' Zn Zn' : Finset (Fin L)} {Y Y' : GState L} {P P' : Params}
  {lng : Y.st.ord.idx → Prop} {lng' : Y'.st.ord.idx → Prop}
variable (e : LocIso K' Y Y') (hm : SameMeta P P') (hKK : K ⊆ K') (hY : NearOK P K K' Y)
  (hY' : NearOK P' K K' Y') (hL : LocLng e P K lng lng') (h : QUZ.C.ValInZ P P' K e Zn Zn')
  (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st) (hπ : PrimAgree e K π π')
include h hπ

theorem pend_val (y1 : (CP P Y lng).st.pend.idx) (hy : pSupp (CP P Y lng) y1 ⊆ K ∧ ((CP P Y lng).ori y1).I.Nonempty) :
    pOpN P' Y'.st lng' π' (pendE P' Y' lng' (I1WPass.rulePrim P' Y'.st)
      ((passIsoR e hm hKK hY hY' hL).ep ⟨y1, hy⟩).1) =
    pOpN P Y.st lng π (pendE P Y lng (I1WPass.rulePrim P Y.st) y1) := by
  have hq : PIn K (I1JPass.cpass P Y lng) y1 := (psubC P Y lng K ⟨y1, hy⟩).2
  have h1 := tot_val e hm hY.selFin hY'.selFin hL hY.book hY'.book hY.clos hY'.clos hKK h π π' hπ
    hY.bb hY'.bb ⟨reorg P Y.st lng y1, (psub_iff P K Y lng y1).1 hq⟩
  rw [pendE_eq, pendE_eq]
  have h2 : ((passIsoR e hm hKK hY hY' hL).ep ⟨y1, hy⟩).1 =
      (ePK e hm hY.selFin hY'.selFin hL hY.book hY'.book hY.clos hY'.clos hKK hY.bb hY'.bb ⟨y1, hq⟩).1 := rfl
  rw [h2, ePK_val, Equiv.apply_symm_apply]
  exact h1

end Core2

/-- **PASS (FROZEN statement proved).** -/
theorem locPass : LocPassStmt := by
  intro L P P' Km K Zn Zn' Y Y' hKm hP hval hn hn' e hv π π' hπ
  have hm := sameMeta_of' hP
  have h := hval.valIn e hv
  have hL := locLng_F e hm hn.book hn'.book hn.clos hn'.clos
  let rp := I1WPass.rulePrim P Y.st
  let rp' := I1WPass.rulePrim P' Y'.st
  let T := passIsoR e hm hKm hn hn' hL
  refine ⟨(QULocPass.passIso P Y (I1JPass.IsLongF P Y.st) π rp Km).trans
    (T.trans (QULocPass.passIso P' Y' (I1JPass.IsLongF P' Y'.st) rp' π' Km)), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x
    show ((FC.cpassC P' Y' π' (I1JPass.IsLongF P' Y'.st)).st.atom
        (QULocPass.eaE P' Y' (I1JPass.IsLongF P' Y'.st) rp' π' Km
          (T.ea (QULocPass.eaE P Y (I1JPass.IsLongF P Y.st) π rp Km x))).1).op =
      ((FC.cpassC P Y π (I1JPass.IsLongF P Y.st)).st.atom x.1).op
    rw [op_atomE, op_atomE, QULocPass.eaE_spec,
      ← QULocPass.eaE_spec P Y (I1JPass.IsLongF P Y.st) π rp Km x]
    exact atom_val e hm hKm hn hn' hL h π π' hπ _ _
  · intro x
    show ((FC.cpassC P' Y' π' (I1JPass.IsLongF P' Y'.st)).st.ord.entry
        (QULocPass.eoE P' Y' (I1JPass.IsLongF P' Y'.st) rp' π' Km
          (T.eo (QULocPass.eoE P Y (I1JPass.IsLongF P Y.st) π rp Km x))).1).op =
      ((FC.cpassC P Y π (I1JPass.IsLongF P Y.st)).st.ord.entry x.1).op
    rw [op_ordE, op_ordE, QULocPass.eoE_spec,
      ← QULocPass.eoE_spec P Y (I1JPass.IsLongF P Y.st) π rp Km x]
    exact ord_val e hm hKm hn hn' hL h π π' hπ _ _
  · intro x
    show ((FC.cpassC P' Y' π' (I1JPass.IsLongF P' Y'.st)).st.pend.entry
        (QULocPass.epE P' Y' (I1JPass.IsLongF P' Y'.st) rp' π' Km
          (T.ep (QULocPass.epE P Y (I1JPass.IsLongF P Y.st) π rp Km x))).1).op =
      ((FC.cpassC P Y π (I1JPass.IsLongF P Y.st)).st.pend.entry x.1).op
    rw [op_pendE, op_pendE, QULocPass.epE_spec,
      ← QULocPass.epE_spec P Y (I1JPass.IsLongF P Y.st) π rp Km x]
    exact pend_val e hm hKm hn hn' hL h π π' hπ _ _

end QRLE
