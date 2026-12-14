import imbrie.QRCSP
import imbrie.QRD4S
import imbrie.QRCLPComp
import imbrie.QPCyl
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QXFinal3

/-! # QFTyIOp · `QRD4S.OpInWg` at `F3g` from the narrowed collar strip `CollarStripPtD` and the witness tests

QA workflow, Type I input (`QRSM.TypeISrcg`), worker W6-op.  Log: `imbrie/QF_TYI_Op_log.md`.  New file; nothing
existing is edited.

The leaf `QRD4S.OpInWg Crec P` is the completed-run operator clause `QUSur.OpInLoc` at the SAMPLE of every row
witness `RowWit …`, at every clock `t < j + 1`, at `F3g Crec P qStar`.

Route (the Type I residuals `SampleInDr`, `OpInWOff` of `QRD4W` are bypassed, not assumed):

* `sample_mem_Dr`: the sample of a row witness lies in `QPRLT1.Dr` (unit blocks and hard mask are the witness's own,
  as in `QCCert.mem_window_of`) as soon as the local run's birth tests hold there; hence `PtD`
  (`QRCSP.ptD_of_dr`).  No principal and no `rowBase''` row is involved;
* `WitTestsg Crec P`: these tests at every witness sample (the `tests` input of `QCCert.mem_window_of`);
* `opInLoc_at_ptDg`: `QRCSP.opInLoc_at_ptD` with its clock-0 branch (the only place that read `hQ`, a principal's
  `lo e + 1 ≤ hi e`) supplied as a hypothesis;
* **`opInWg_of_ptD`**: `OpInWg` from `CollarStripPtD` (every `γ` in range), `WitTestsg` and, only for the degenerate
  keys `¬ (lo e + 1 ≤ hi e)` (which a bare `RowWit` does not exclude), the named clock-0 clause `Clock0Degg`.
  The joint clock induction is `QRCLP.joint_local` with `QRCLP.compPrimFlipS` (proved).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX.RS QPCyl QPRun QPT1Def

namespace QFTyIOp
open QPT1Price QPRLT1 QXFinal3

/-! ## 1. The sample of a row witness lies in `Dr` once the tests hold -/

section Gen
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **The sample of a row witness lies in `Dr`** (`QPRLT1.Dr`) if the local run passes the birth tests there: the unit
blocks and the hard mask are the witness's (`QCCert.mem_window_of`, without the principal clause). -/
theorem sample_mem_Dr {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool}
    {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    (ht : BirthTestsIn F par' γ L (ofBox e (QPT2Moment.sample (coords e) ω)) (maskL e r) (decH r.1) e) :
    QPT2Moment.sample (coords e) ω ∈ QPRLT1.Dr F par' γ L e r := by
  obtain ⟨hu, -, hμ, -, -, -, hm⟩ := hW
  have hbe := blockEq_ofBox e ω
  refine ⟨fun y hy => ?_, fun y hy => ?_, ht⟩
  · obtain ⟨e1, e2, e3⟩ := hbe y hy
    have hU := unitBox_blockUnit hu y
    exact ⟨e1 ▸ hU.1, e2 ▸ hU.2.1, e3 ▸ hU.2.2⟩
  · obtain ⟨-, e2, -⟩ := hbe y (resBox_subset_box e hy)
    rw [← e2, ← hm]
    have hμ' : PX.SB.mask (F.n γ) ω = μ := hμ
    simp only [maskQ, Finset.mem_filter, hy, true_and, ← hμ', PX.SB.mask, Birth.Stage.hardMask,
      decide_eq_true_eq]

/-- **The sample of a row witness satisfies `PtD`** of the narrowed strip, from the birth tests at the sample. -/
theorem sample_ptD {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool}
    {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    (ht : BirthTestsIn F par' γ L (ofBox e (QPT2Moment.sample (coords e) ω)) (maskL e r) (decH r.1) e) :
    QRCSP.PtD F par' γ L e r (QPT2Moment.sample (coords e) ω) :=
  QRCSP.ptD_of_dr (sample_mem_Dr hW ht)

end Gen

/-! ## 2. The leaves of this file -/

section Defs
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **`WitTestsg`: the birth tests of the local run at every row-witness sample** (the `tests` input of
`QCCert.mem_window_of`, at `F3g`, positive volume).  An OUTPUT of the T1 chain (`QPRLVGate.tests_of` of the gate)
which `OpInWg` feeds: circular as a whole statement, see the log. -/
def WitTestsg (P : DisorderLaw) : Prop :=
  ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L →
      BirthTestsIn (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L
        (ofBox e (QPT2Moment.sample (coords e) ω)) (maskL e r) (decH r.1) e

/-- **`Clock0Degg`: clock 0 of the local completed run at a row witness whose key is degenerate** (`¬ lo e + 1 ≤ hi e`;
`QUSwCover0.cover0_of` needs `lo e + 1 ≤ hi e`, which holds at every witness of a row with a principal,
`QUSw.hQ_of_rowBase''`, but is not part of `RowWit`). -/
def Clock0Degg (P : DisorderLaw) : Prop :=
  ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L →
      ¬ (CD.lo e + 1 ≤ CD.hi e) →
      QUSur.OpInLoc (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
        ((F3g Crec P QUConst.qStar).D L) (QPT2Moment.sample (coords e) ω) 0

end Defs

/-! ## 3. One clock at a point with `PtD` (clock 0 supplied) -/

section Clock
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable (P : DisorderLaw) (q : QXFinal3.Par) (par' : I1FRun.Params) {γ : ℝ}

/-- **Stage 6 at one clock at a point with `PtD`** (`QRCSP.opInLoc_at_ptD`), with clock 0 an input instead of
`hQ : lo e + 1 ≤ hi e`: the zone form for tested births, EdgeReads and the narrowed strip for collar births. -/
theorem opInLoc_at_ptDg (hγ : (F3g Crec P q).InRange γ) (hs : QRCSP.CollarStripPtD Crec P q par' γ) {L : ℕ}
    (hL0 : 0 < L) {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) {y : coords e → ℝ}
    (hy : QRCSP.PtD (F3g Crec P q) par' γ L e r y)
    (hc0 : QUSur.OpInLoc (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y 0) {t : ℕ}
    (ht : t ≤ jOf (F3g Crec P q).par e)
    (he : QRCLP.EdgeReadsAt (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) :
    QUSur.OpInLoc (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t := by
  have hJ : jOf (F3g Crec P q).par e = j := QUSur.jOf_wit (QUDRFin.legal_F3g P q hγ) hW
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · exact hc0
  have hz := QRM12ZL.opInLoc_zone_tests P q hγ hW hL0 (cp := 833) (r0 := 0) le_rfl (by norm_num)
    (by norm_num) hy.2.2 (k := t) (by omega)
  intro τ i hi hnt
  by_cases hb : (I1WRun.boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆
      resBox e
  · refine hz.2 τ ?_ i hi
    have := QUFinP.hSm_Bg (Crec := Crec) P q γ (cp := 833) (r0 := 0) (by norm_num) (by norm_num) L e j
      (ofBox e y) t (I1VCompose.tS τ) hb
    rw [hJ] at *
    exact this
  · have h1 := (he i hnt).mono
      (Finset.subset_union_right (s₁ := clip L (I1VCompose.tS τ) ∪ QUFinP.KmBg Crec P q 833 0 L e j t))
    have hfar := QRCov.supp_of_compl h1 (hs L e r ω H μ j hW y hy t ht ht1 τ i hb hi hnt)
    exact QRCov.supp_of_compl (hz.1 τ i hi) hfar

/-- **The joint clock induction at one point with `PtD`**: `LocRunHyp` and EdgeReads at every clock `≤ jOf`, from
`CompPrimFlipS`, the narrowed strip and clock 0 (`QRCSP.locRunHyp_ptD` keeps only the first conjunct). -/
theorem joint_ptDg (hγ : (F3g Crec P q).InRange γ) (hP : QRCLP.CompPrimFlipS)
    (hs : QRCSP.CollarStripPtD Crec P q par' γ) {L : ℕ} (hL0 : 0 < L) {e : CD.Key} {r : RowKey}
    {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) {y : coords e → ℝ}
    (hy : QRCSP.PtD (F3g Crec P q) par' γ L e r y)
    (hc0 : QUSur.OpInLoc (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y 0) :
    QUGCdRun.LocRunHyp (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y ∧
      ∀ t ≤ jOf (F3g Crec P q).par e,
        QRCLP.EdgeReadsAt (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t :=
  QRCLP.joint_local (QUDRFin.legal_F3g P q hγ) (QUSur.hCA_F3g (Crec := Crec) P q γ) hP hW
    ((F3g Crec P q).D L) y fun _ ht he => opInLoc_at_ptDg P q par' hγ hs hL0 hW hy hc0 ht.le he

end Clock

/-! ## 4. The leaf `OpInWg` -/

section Top
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`QRD4S.OpInWg Crec P` from the narrowed strip, the witness tests and the degenerate clock 0.** -/
theorem opInWg_of_ptD {P : DisorderLaw}
    (hs : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QRCSP.CollarStripPtD Crec P QUConst.qStar QUConst.qStar.par1 γ)
    (ht : WitTestsg Crec P) (h0 : Clock0Degg Crec P) : QRD4S.OpInWg Crec P := by
  intro γ hγ L e r ω H μ j hW hL0 t htj
  have hy := sample_ptD hW (ht γ hγ L e r ω H μ j hW hL0)
  have hJ : jOf (F3g Crec P QUConst.qStar).par e = j :=
    QUSur.jOf_wit (QUDRFin.legal_F3g P QUConst.qStar hγ) hW
  have hc0 : QUSur.OpInLoc (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
      ((F3g Crec P QUConst.qStar).D L) (QPT2Moment.sample (coords e) ω) 0 := by
    by_cases hQ : CD.lo e + 1 ≤ CD.hi e
    · have hC : QUSw.Chain0 (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e ω μ H :=
        QRCol0.chain0_of _ QUConst.qStar.par1 γ L e ω μ H (by show 2 ≤ QPConstEx.aT 1; decide)
          (QRCC0.a12_F3g P QUConst.qStar γ ω)
      exact QRCC0.opInLoc0_F3g_of_chain P QUConst.qStar hγ hW hQ hC ((F3g Crec P QUConst.qStar).D L) _
    · exact h0 γ hγ L e r ω H μ j hW hL0 hQ
  exact opInLoc_at_ptDg P QUConst.qStar QUConst.qStar.par1 hγ (hs γ hγ) hL0 hW hy hc0 (by omega)
    ((joint_ptDg P QUConst.qStar QUConst.qStar.par1 hγ QRCLP.compPrimFlipS (hs γ hγ) hL0 hW hy hc0).2 t
      (by omega))

end Top

end QFTyIOp
