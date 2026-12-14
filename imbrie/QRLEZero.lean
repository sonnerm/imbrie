import imbrie.QRLE

/-! # QRLEZero · `LocZeroStmt`: the filter `zeroBad` is box-local -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRLE

variable {L : ℕ}

theorem locZero : LocZeroStmt := by
  intro L P P' bs hP j K Z Z' h
  obtain ⟨e, hv⟩ := h.1
  have hb : P'.b = P.b := by
    have h := congrArg (fun Q : PX.Params => Q.b) hP
    exact h
  let e' : I1RLDefs.LocIso K (QPFRowRing.zeroBad P (bs j) Z) (QPFRowRing.zeroBad P' (bs j) Z') :=
    { k_eq := e.k_eq, cells := e.cells, plus := e.plus, ea := e.ea, ea_kind := e.ea_kind,
      ea_book := e.ea_book, eo := e.eo, eo_grade := e.eo_grade, eo_anchor := e.eo_anchor,
      eo_weight := e.eo_weight, eo_book := e.eo_book, ep := e.ep, ep_grade := e.ep_grade,
      ep_anchor := e.ep_anchor, ep_weight := e.ep_weight, ep_book := e.ep_book, ep_base := e.ep_base,
      eg := e.eg, eg_I := e.eg_I, eg_n := e.eg_n, eg_live := e.eg_live, ep_orig := e.ep_orig }
  refine ⟨⟨e', ?_⟩, h.2⟩
  refine ⟨hv.atom, hv.ord, fun q => ?_⟩
  have hq : QPFRowPend.Bad P' Z' (bs j) (e.ep q).1 ↔ QPFRowPend.Bad P Z (bs j) q.1 := by
    unfold QPFRowPend.Bad
    rw [e.ep_grade q, e.k_eq, hb, e.ep_base q, e.ori_ep q, e.live_ep q]
  show (if QPFRowPend.Bad P' Z' (bs j) (e.ep q).1 then 0 else (Z'.st.pend.entry (e.ep q).1).op) =
    (if QPFRowPend.Bad P Z (bs j) q.1 then 0 else (Z.st.pend.entry q.1).op)
  simp only [hq, hv.pend q]
