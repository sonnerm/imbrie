import imbrie.QAEncoderProtectedConstants
import imbrie.QAEncoderProtectedDomains
import imbrie.QAEncoderProtectedFreeChoice
import imbrie.QAEncoderProtectedInter
import imbrie.QAEncoderProtectedTests
import imbrie.QAEncoderProtectedTransfer
import imbrie.QALocalPinch

/-! # The sites charged at a clock lie inside its inventory window -/


set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX.RS

namespace QAProtected

namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''}
  {x y : QPT1Price.coords e → ℝ} {j : ℕ}

theorem stock_window (hs : QFTyIR3.StripNeedC Crec P)
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ)
    (hr : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (hx : x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    (hj : j < QPT1Price.jOf (QPRun.RuleFam.par (QXFinal3.F3g Crec P QUConst.qStar)) e)
    {ν : I1OpStep.TIx L ((QARoster.pair (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e (Prod.fst r) x y).bs j)}
    (hν : ν ∈ contactBirths
      (QARoster.pair (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e (Prod.fst r) x y) j
      (Local.need (QUGCbStmt.chg (L := L) (Prod.fst r))
        (QPT1Price.jOf (QPRun.RuleFam.par (QXFinal3.F3g Crec P QUConst.qStar)) e)
        (Local.windows Crec P L e) j))
    {q : ((QARoster.pair (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e (Prod.fst r) x y).zA j).st.pend.idx}
    (hq : q ∈ QFEcFrz.stockC
      (QARoster.pair (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e (Prod.fst r) x y).W.P
      ((QARoster.pair (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e (Prod.fst r) x y).zA j)
      ((QARoster.pair (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e (Prod.fst r) x y).reg j)
      ((QARoster.pair (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e (Prod.fst r) x y).bs j)
      ((QARoster.pair (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e (Prod.fst r) x y).tA j) ν) :
    I1RLDefs.pSupp ((QARoster.pair (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e (Prod.fst r) x y).zA j) q ⊆
      Local.windows Crec P L e j := by
  have hreg := Local.region (y := y) hs hγ hr hx
  have ht := tested_contact (τ := ν) hγ hr hx hreg hj (Finset.mem_filter.mp hν).2
  have hb := stock_inside
    (T := QARoster.pair (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e (Prod.fst r) x y)
    (inside_here hs hγ hr hx hj)
    (QAExcess.pair_finite (QUDRFin.legal_F3g P QUConst.qStar hγ) x y j) hq
  have hw : clip L (I1VCompose.tS ν) ⊆ Local.windows Crec P L e j := by
    rw [Local.window_step hj]
    exact QUFinP.hSm_Bg (Crec := Crec) P QUConst.qStar γ (cp := 833) (r0 := 0)
      (by decide) (by decide) L e
      (QPT1Price.jOf (QPRun.RuleFam.par (QXFinal3.F3g Crec P QUConst.qStar)) e)
      (QPRLT1.ofBox e x) j _ ht.2.2
  have hI := inter_here hγ hr x j
  exact (QULr.pSupp_sub_of_g4
    (Z := (QARoster.pair (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e (Prod.fst r) x y).zA j)
    (q := q) ((hreg.guard j hj).BS _ (List.get_mem _ ν.1)) hI.1 hI.2 hb).trans hw

section General

variable (T : QUNv.TwoRun L) (j : ℕ)

/-- A pair needs no global correspondence between phases at distinct
promotions. At a single birth one phase must align all the assigned terms. -/
def Ordinary (V : Finset (Fin L)) (d : ℝ) (φ : Fin L → ℝ)
    (E : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y) : Prop :=
  ∀ i : QAExcess.Short T.W.P (T.rA j).Y, I1RLDefs.oSupp (T.rA j).Y i.1 ⊆ V →
    let a := (T.rA j).Y.st.ord.entry i.1
    let b := (T.rB j).Y.st.ord.entry (QUNear.eoU E i.1)
    ∃ p : QPGauge.Phase (Config L), ‖QPGauge.cj p.U b.op - a.op‖ ≤ fee d φ a.grade a.anchor a.weight

variable {T} {N : ℕ} (ok : T.OK N) (hj : j < N)

def Pending (U H : Finset (Fin L)) (m : ℕ) (d : ℝ) (φ : Fin L → ℝ)
    (E : I1RLDefs.LocIso (QUNear.UL L) (T.zA j) (T.zB j)) (Ψ : QAExcess.Frames T) : Prop :=
  ∀ ν ∈ contactBirths T j U, MFI.SupportedOn H ((Ψ j ν).U : Op L) ∧
    ∀ q ∈ QFEcFrz.stockC T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) ν,
    let a := (T.zA j).st.pend.entry q
    let b := (T.zB j).st.pend.entry (QUNear.epU E (ok.nePA j hj) (ok.nePB j hj) q)
    m ≤ a.grade → ‖QPGauge.cj (Ψ j ν).U b.op - a.op‖ ≤ fee d φ a.grade a.anchor a.weight

end General

variable {φ : Fin L → ℝ} {i : ℕ}

theorem ordinary_price (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ)
    (hr : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (hx : x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    (hy : y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    (hi : i ≤ j)
    (hj : j < QPT1Price.jOf (QPRun.RuleFam.par (QXFinal3.F3g Crec P QUConst.qStar)) e)
    {E : I1RLDefs.LocIso (QUNear.UL L)
      ((QARoster.pair (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e (Prod.fst r) x y).rA j).Y
      ((QARoster.pair (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e (Prod.fst r) x y).rB j).Y}
    (h : Ordinary
      (QARoster.pair (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e (Prod.fst r) x y)
      j (Local.windows Crec P L e j) (QPConstEx.epsOf γ ^ 5) φ E) :
    SplitBound
      (QARoster.pair (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e (Prod.fst r) x y)
      j (Local.windows Crec P L e j) E
      (before
        (QARoster.pair (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e (Prod.fst r) x y)
        (QPConstEx.epsOf γ ^ 5) φ i
        (QPT1Price.jOf (QPRun.RuleFam.par (QXFinal3.F3g Crec P QUConst.qStar)) e)
        (Local.windows Crec P L e) j) := by
  intro u hu
  have hs : I1RLDefs.oSupp
      ((QARoster.pair (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e (Prod.fst r) x y).rA j).Y u.1 ⊆
      Local.windows Crec P L e j :=
    Finset.insert_subset (hu (((QAExcess.ok_of_domain hγ hr hx hy).okA j hj).book.anchor u.1)) hu
  have hg := (threshold_le i).trans ((grades_here (x := x) (y := y) (L := L)
    (e := e) (r := r) hγ).ordinary j hi u.1)
  refine ⟨Local.pinchA (y := y) hγ hr hx hj _ hu,
    Local.pinchB (x := x) hγ hr hy hj _ ((QUNv.eoU_book E u.1).symm ▸ hu),?_⟩
  rw [before,ite_eq_left hj,price,ite_eq_left ⟨hs,hg⟩]
  exact h u hs

theorem pending_price (hs : QFTyIR3.StripNeedC Crec P)
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ)
    (hr : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (hx : x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    (hj : j < QPT1Price.jOf (QPRun.RuleFam.par (QXFinal3.F3g Crec P QUConst.qStar)) e)
    (ok : (QARoster.pair (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e (Prod.fst r) x y).OK
      (QPT1Price.jOf (QPRun.RuleFam.par (QXFinal3.F3g Crec P QUConst.qStar)) e))
    {E : I1RLDefs.LocIso (QUNear.UL L)
      ((QARoster.pair (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e (Prod.fst r) x y).zA j)
      ((QARoster.pair (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e (Prod.fst r) x y).zB j)}
    {Ψ : QAExcess.Frames
      (QARoster.pair (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e (Prod.fst r) x y)}
    {H : Finset (Fin L)} {B : ℝ} (hp : Profile φ B)
    (h : Pending j ok hj
      (Local.need (QUGCbStmt.chg (L := L) (Prod.fst r))
        (QPT1Price.jOf (QPRun.RuleFam.par (QXFinal3.F3g Crec P QUConst.qStar)) e)
        (Local.windows Crec P L e) j)
      H (threshold i) (QPConstEx.epsOf γ ^ 5) φ E Ψ) :
    Upper j ok hj (threshold i) H
      (Local.need (QUGCbStmt.chg (L := L) (Prod.fst r))
        (QPT1Price.jOf (QPRun.RuleFam.par (QXFinal3.F3g Crec P QUConst.qStar)) e)
        (Local.windows Crec P L e) j)
      E Ψ
      (price (QPConstEx.epsOf γ ^ 5) φ i (Local.windows Crec P L e j)
        ((QARoster.pair (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e (Prod.fst r) x y).zA j)) := by
  intro ν hν
  refine ⟨(h ν hν).1,fun q hq => ⟨price_nn (actual_decay hγ).unit hp _,fun hg => ?_⟩⟩
  have hw := stock_window (y := y) hs hγ hr hx hj hν hq
  rw [price,ite_eq_left ⟨hw,hg⟩]
  exact (h ν hν).2 q hq hg

end Prices
end QAProtected
