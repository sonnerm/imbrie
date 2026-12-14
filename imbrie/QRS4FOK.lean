import imbrie.I1RPPass
import imbrie.QPRLKey
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QRS4F
import imbrie.QRS5PRow
import imbrie.QUNearDef

/-! # QRS4FOK · W4: `OKRow` (the run invariants of the two all-frozen runs), at `F3` and `F3g`

Log: `imbrie/QR_S4F_log.md` (section W4). The run invariants read names only (`NearOK`: `SelFin`, `Book`, `BB`,
`PosClos` at the whole volume which is void; nonempty origin intervals), so they hold along ANY provider run
(`QRS5P.provMR`, `prov_selFin`, `prov_book`, `prov_bb`, from the register data `QRS5P.RowReg` of the sample).
The proof is therefore generic in the provider `pv`. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open ImbrieModel QPT1Def QPT1Price QPRLT1 QPRLK QPRun I1RPPass QUNear

namespace QRS4F

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **The run invariants of ONE provider run** of a row at a sample `y` with register data. -/
theorem okRun_of_reg {L : ℕ} {e : CD.Key} {r : RowKey} {y : coords e → ℝ}
    (RR : QRS5P.RowReg F par' γ L e r y) (R : QUO2aRun.Prov L) (cn : QUO2aRun.TabMode) {j : ℕ}
    (hj : j ≤ jOf F.par e) :
    NearOK (WT F par' γ (ofBox e y)).P (UL L) (UL L) (QUO2aRun.runR F par' γ L e r R cn y j).Y ∧
    (∀ q, ((QUO2aRun.runR F par' γ L e r R cn y j).Y.ori q).I.Nonempty) ∧
    (∀ q, ((PX.FC.wPassC par' (WT F par' γ (ofBox e y)) (QUO2aRun.runR F par' γ L e r R cn y j)).ori q).I.Nonempty) := by
  have hM := QRS5P.provMR RR R cn j hj
  refine ⟨QUNear.nearOK_univ (QRS5P.prov_selFin RR R cn j hj) (QRS5P.prov_book RR R cn j hj)
    (QRS5P.prov_bb R cn j), fun q => (hM.roster.p2.ival q).2, fun q => (hM.rosterZ.p2.ival q).2⟩

/-- **`OK` of the pair from the register data at both samples.** -/
theorem psiTwo_ok {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} {x y : coords e → ℝ}
    (pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → QUO2aRun.Prov L)
    (RX : QRS5P.RowReg F par' γ L e r.1 x) (RY : QRS5P.RowReg F par' γ L e r.1 y) :
    (psiTwo F par' γ pv L e n r x y).OK (jOf F.par e) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · exact (okRun_of_reg RX _ _ hj.le).1
  · exact (okRun_of_reg RY _ _ hj.le).1
  · exact (okRun_of_reg RX _ _ hj.le).2.1
  · exact (okRun_of_reg RY _ _ hj.le).2.1
  · exact (okRun_of_reg RX _ _ hj.le).2.2
  · exact (okRun_of_reg RY _ _ hj.le).2.2

/-- **W4 at `F3 P qStar` (any provider, in particular `pvA`).** -/
theorem okRow_F3 {P : DisorderLaw} {γ : ℝ} (hγ : (QXFinal3.F3 P QUConst.qStar).InRange γ)
    (pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → QUO2aRun.Prov L) :
    OKRow (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ pv := by
  intro L e n r hne _ x hx y hy
  exact psiTwo_ok pv (QRS5P.rowReg (QUDRFin.legal_F3 P QUConst.qStar hγ) hne hx)
    (QRS5P.rowReg (QUDRFin.legal_F3 P QUConst.qStar hγ) hne hy)

/-- **W4 at `F3g Crec P qStar`.** -/
theorem okRow_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ)
    (pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → QUO2aRun.Prov L) :
    OKRow (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ pv := by
  intro L e n r hne _ x hx y hy
  exact psiTwo_ok pv (QRS5P.rowReg (QUDRFin.legal_F3g P QUConst.qStar hγ) hne hx)
    (QRS5P.rowReg (QUDRFin.legal_F3g P QUConst.qStar hγ) hne hy)

/-- **W4 at `pvA`, `F3`.** -/
theorem okRow_F3_pvA {P : DisorderLaw} {γ : ℝ} (hγ : (QXFinal3.F3 P QUConst.qStar).InRange γ) :
    OKRow (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ
      (QUO2b.pvA (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ) :=
  okRow_F3 hγ _

end QRS4F
