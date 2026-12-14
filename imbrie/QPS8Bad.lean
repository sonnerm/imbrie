import imbrie.QUO2aRun
import imbrie.QPFRowPend
import imbrie.QPFRowRing
import imbrie.QPMR
import imbrie.I1ZDefs

/-! # QPS8Bad · S8: `Bad` is a roster property; `zeroBad` keeps a presentation

Round of 2026-12-08. Log: `QP_S8_log.md`. New file; no existing file edited.

* `bad_riso`: along a renaming `Z ≅ Z'` (same roster up to renaming), a pending record `q` of `Z` is BAD for the
  tested births `bs` iff its image is (the test reads grade, base, partition, origin liveness and support, all
  roster data). The parameter enters only through `P.b`.
* `Pres.zeroBad`: a presentation of a family of states gives a presentation of the family of states with every
  BAD record zeroed (the same renamings; the BAD test is constant on the piece, so each pending entry is either
  the old measurable entry or `0`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW QUO2aRun
  QPFRowPend QPFRowRing QPMR I1ZDefs

namespace QPS8

variable {L : ℕ}

/-- The physical support of the base of a pending name is carried by a renaming. -/
theorem reindex_phys {R R' : I1ZDefs.Roster L} (ea : R.aIdx ≃ R'.aIdx) (eo : R.oIdx ≃ R'.oIdx)
    (ep : R.pIdx ≃ R'.pIdx) (eg : R.gIdx ≃ R'.gIdx) (h : I1QRel.reindex R ea eo ep eg = R')
    (q : R.pIdx) :
    R'.part.phys (R'.pmeta (ep q)).2.2.2.2 = R.part.phys (R.pmeta q).2.2.2.2 := by
  rcases R with ⟨k, part, isPart, plus, A, akind, abook, O, ometa, Q, pmeta, Npos, Nres, G, gmeta,
    orig⟩
  rcases R' with ⟨k', part', isPart', plus', A', akind', abook', O', ometa', Q', pmeta', Npos', Nres',
    G', gmeta', orig'⟩
  dsimp only at ea eo ep eg q ⊢
  simp only [I1QRel.reindex, I1ZDefs.Roster.mk.injEq] at h
  obtain ⟨rfl, rfl, -, rfl, -, -, -, -, -, -, h11, -⟩ := h
  simp only [heq_eq_eq] at h11
  rw [← h11]
  simp

/-- **`Bad` is a roster property**: along a renaming `Z ≅ Z'`, with parameters agreeing on `b`. -/
theorem bad_riso {P P' : PX.Params} (hb : P'.b = P.b) {Z Z' : GState L} (e : I1QRel.RIso Z Z')
    (bs : List Trip) (q : Z.st.pend.idx) : Bad P' Z' bs (e.ep q) ↔ Bad P Z bs q := by
  have hph : Z'.st.part.phys (Z'.st.pend.entry (e.ep q)).base = Z.st.part.phys (Z.st.pend.entry q).base :=
    reindex_phys (R := rosterView Z) (R' := rosterView Z') e.ea e.eo e.ep e.eg e.view q
  obtain ⟨hg, -, -⟩ := e.pend_meta q
  obtain ⟨-, hI, -, hl⟩ := e.orig_meta q
  unfold Bad
  rw [hg, hph, e.k_eq, hb]
  have hI' : (Z'.ori (e.ep q)).I = (Z.ori q).I := hI
  rw [hI']
  have hl' : Z'.geo.live (Z'.orig (e.ep q)) = Z.geo.live (Z.orig q) := hl
  rw [hl']

/-- `zeroBad` reads the parameters only through `P.b`. -/
theorem zeroBad_congr_b {P P' : PX.Params} (hb : P'.b = P.b) (bs : List Trip) (Z : GState L) :
    zeroBad P' bs Z = zeroBad P bs Z := by
  unfold zeroBad
  congr 1
  funext q
  unfold Bad
  rw [hb]

/-- The renaming into the zeroed state (the roster is unchanged by `setPend`). -/
def isoSetPend {Z Z' : GState L} (e : I1QRel.RIso Z Z') (A : Z'.st.pend.idx → Op L) :
    I1QRel.RIso Z (setPend Z' A) :=
  ⟨e.ea, e.eo, e.ep, e.eg, e.view⟩

variable {Ω : Type} [MeasurableSpace Ω]

/-- **`zeroBad` keeps a presentation**: the BAD test is constant on a piece (it reads roster data only). -/
def presZeroBad {T : Set Ω} {Z : Ω → GState L} (p : Pres T Z) (P : PX.Params) (bs : List Trip) :
    Pres T fun x => zeroBad P bs (Z x) where
  Y₀ := p.Y₀
  cO := p.cO
  cP := p.cP
  e x := isoSetPend (p.e x) _
  atom j := p.atom j
  rho j := p.rho j
  ord i := p.ord i
  pend q := by
    by_cases hq : Bad P p.Y₀ bs q
    · have : (fun x : T => (((zeroBad P bs (Z x)).st.pend.entry
          ((isoSetPend (p.e x) _).ep q)).op) : T → Op L) = fun _ => 0 := by
        funext x
        show (if Bad P (Z x) bs ((p.e x).ep q) then (0 : Op L) else _) = 0
        simp only [(bad_riso rfl (p.e x) bs q).2 hq, ↓reduceIte]
      exact Eq.subst (motive := fun f => QUGaugeBorel.EMeas f) this.symm fun _ _ => measurable_const
    · have : (fun x : T => (((zeroBad P bs (Z x)).st.pend.entry
          ((isoSetPend (p.e x) _).ep q)).op) : T → Op L) =
          fun x : T => ((Z x).st.pend.entry ((p.e x).ep q)).op := by
        funext x
        show (if Bad P (Z x) bs ((p.e x).ep q) then (0 : Op L) else _) = _
        have hn : ¬ Bad P (Z x) bs ((p.e x).ep q) := fun h => hq ((bad_riso rfl (p.e x) bs q).1 h)
        simp only [hn, ↓reduceIte]
        rfl
      exact Eq.subst (motive := fun f => QUGaugeBorel.EMeas f) this.symm (p.pend q)
  gate c := p.gate c
  U := p.U

end QPS8
