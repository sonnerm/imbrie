import imbrie.QAGaugeWindowPV

/-! # The bare buffer and the localized shell reconstruction

A carried bare term is always booked on precisely the cells
meeting its actual sites, even when rotations and table modes
are chosen by arbitrary providers.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW

namespace QAGauge

variable {L : ℕ} {Y : GState L}

def Tight (Y : GState L) : Prop :=
  ∀ j s, (Y.st.atom j).kind = .bare s → (Y.st.atom j).book = Y.st.part.meeting (bareSites s)

theorem Tight.start (P : Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool)
    (ω : Disorder) (o : ℤ) (plus : Config L) :
    Tight (FC.fstartY P n μ ω o L plus) := by
  rintro (b|i) s hs
  · change AtomKind.bare b = AtomKind.bare s at hs
    cases hs
    rfl
  · change AtomKind.pos _ _ _ _ = _ at hs
    cases hs

theorem Tight.pass (h : Tight Y) (P : Params) (π : I1WPass.Prim Y.st)
    (lng : Y.st.ord.idx → Prop) : Tight (FC.cpassC P Y π lng) := by
  rintro (b|i) s hs
  · exact h _ _ hs
  · change AtomKind.pos _ _ _ _ = _ at hs
    cases hs

theorem Tight.step (h : Tight Y) (g : GData Y) (cn : g.tIdx → Bool)
    (hr : Y.st.part.Refines g.part) : Tight (QUO2aRun.outR g cn) := by
  rintro (b|τ) s hs
  · change Y.st.part.rebook g.part (Y.st.atom b.1).book = g.part.meeting (bareSites s)
    rw [h b.1 s hs,rebook_meeting hr]
  · rw [table_kind] at hs
    cases hs

theorem ref_herm (hh : I1WHerm.HermSt Y.st) (i : Y.st.ord.idx) :
    (localRef Y i).IsHermitian := by
  unfold localRef refOn Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl (fun j _ => hh.atom j)

end QAGauge
