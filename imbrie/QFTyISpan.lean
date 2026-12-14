import imbrie.QFTyISpanGen
import imbrie.QPRLKey
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QRS5Asm
import imbrie.QRS5PRow
import imbrie.QUGCbStmt
import imbrie.QUGCeZone

/-! # QFTyISpan · `span0` of `QRS5S.PairIn` at `F3g` (and `F3`)

Type I input, task W3-span. Log `imbrie/QF_TYI_Span_log.md`. New file.

`QRS5S.PairIn.span0`: `AtomSpan` of the atoms of the rule's own local run at every clock `j ≤ jOf`, in cells
of the final partition, at width `3 a_{j+1}`.

Route (not `QUGCeJ4.H2Rest4` as a hypothesis): `H2Rest4` is PROVED along the run (`QFTyISpanGen.h2Inv_wRunC`:
start, completed pass, strong step), then `QUGCeSpan.atomJ_of_H2` + `atomSpan_of` with the coarsening of
`QUGCeRoster.refines_final`, at the register facts `QRS5P.rowReg` of a witnessed row.

* `span0_of_rowReg`: generic (any `RuleFam` with `FC.LegalRunHyp`, `s ≤ 3`, `a_k ≥ 1`, nondecreasing `a`);
* **`span0_F3g`** (the task's headline);
* `example`: `span0_F3g` fills the argument `hspan` of `QRS5Asm.pairIn_F3g`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QFTyISpan

open QPRun QPT1Price QPRLT1 QPRLK
open QUGCbStmt QUGCeZone

variable {L : ℕ}

/-- **`span0` at the register facts of a row, generic.** -/
theorem span0_of_rowReg {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}
    {y : coords e → ℝ} {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    (hs3 : (F.Pr γ (ofBox e y)).s ≤ 3) (ha1 : ∀ k, 1 ≤ (F.Pr γ (ofBox e y)).a k)
    (hmono : ∀ k, (F.Pr γ (ofBox e y)).a k ≤ (F.Pr γ (ofBox e y)).a (k + 1))
    (RR : QRS5P.RowReg F par' γ L e r y) :
    ∀ j ≤ jOf F.par e,
      AtomSpan (partF F par' γ L e r y) (runLD F par' γ L e r (F.D L) y j).Y
        (3 * aR F γ e y (j + 1)) :=
  QFTyISpanGen.atomSpan_runLD_of_reg hs3 ha1 hmono RR.hL RR.valid RR.start RR.hA RR.hfd RR.hck
    (QPExt.posLt_fstartY hL (ofBox e y) (maskL e r) (ofBox e y) 0 (F.plus L))

/-- **`span0` at every point of `Dr''` of a witnessed row, generic.** -/
theorem span0_row {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    (hs3 : ∀ ω, (F.Pr γ ω).s ≤ 3) (ha1 : ∀ ω k, 1 ≤ (F.Pr γ ω).a k)
    (hmono : ∀ ω k, (F.Pr γ ω).a k ≤ (F.Pr γ ω).a (k + 1))
    {n : ℕ} {r : RowKey''} (hne : (rowBase'' F par' γ L e n r).Nonempty) {y : coords e → ℝ}
    (hy : y ∈ Dr'' F par' γ L e n r) :
    ∀ j ≤ jOf F.par e,
      AtomSpan (partF F par' γ L e r.1 y) (runLD F par' γ L e r.1 (F.D L) y j).Y
        (3 * aR F γ e y (j + 1)) :=
  span0_of_rowReg hL (hs3 _) (ha1 _) (hmono _) (QRS5P.rowReg hL hne hy)

/-- **`span0` at `F3g`** (the field `hspan` of `QRS5Asm.pairIn_F3g`). -/
theorem span0_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : QXFinal3.Par)
    {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} (hγ : (QXFinal3.F3g Crec P q).InRange γ) {n : ℕ}
    {r : RowKey''} (hne : (rowBase'' (QXFinal3.F3g Crec P q) par' γ L e n r).Nonempty)
    {y : coords e → ℝ} (hy : y ∈ Dr'' (QXFinal3.F3g Crec P q) par' γ L e n r) :
    ∀ j ≤ jOf (QXFinal3.F3g Crec P q).par e,
      AtomSpan (partF (QXFinal3.F3g Crec P q) par' γ L e r.1 y)
        (runLD (QXFinal3.F3g Crec P q) par' γ L e r.1 ((QXFinal3.F3g Crec P q).D L) y j).Y
        (3 * aR (QXFinal3.F3g Crec P q) γ e y (j + 1)) :=
  span0_row (QUDRFin.legal_F3g P q hγ)
    (fun ω => le_of_eq (rfl : ((QXFinal3.F3g Crec P q).Pr γ ω).s = 3))
    (fun _ k => QPConstEx.aT_pos k)
    (fun _ k => by
      show QPConstEx.aT k ≤ QPConstEx.aT (k + 1)
      have h := (QPConstEx.aT_ratio_nat k).1
      omega)
    hne hy

/-- **Consumer check**: `span0_F3g` fills the argument `hspan` of `QRS5Asm.pairIn_F3g`. -/
example {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : QXFinal3.Par)
    {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (h3 : QRS5W5.AsgTstStmt (QXFinal3.F3g Crec P q) par' γ L e) {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' (QXFinal3.F3g Crec P q) par' γ L e n r).Nonempty) {y : coords e → ℝ}
    (hy : y ∈ Dr'' (QXFinal3.F3g Crec P q) par' γ L e n r) :
    QRS5S.PairIn (QXFinal3.F3g Crec P q) par' γ L e r.1 y :=
  QRS5Asm.pairIn_F3g P q hγ h3 hne hy (span0_F3g P q hγ hne hy)

end QFTyISpan
