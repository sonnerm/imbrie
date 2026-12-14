import imbrie.QFTyIAsg
import imbrie.QFTyISpan
import imbrie.QFTyIRoot
import imbrie.QFTyIRootInert
import imbrie.QPRLKey
import imbrie.QPT1Price
import imbrie.QUGCbStmt
import imbrie.QUO2aRun
import imbrie.SLPolar

/-! # QFTyIAudit1S5 · lead audit, round 1: the S5 root at `F3g Crec P qStar` with no open input

QA workflow, Type I input, lead (audit of workers W2, W3, W4). Log: `imbrie/QF_TYI_log_r1.md`. New file.

* `pairIn_F3g_closed`: `QRS5S.PairIn` at every point of `Dr''` of a witnessed row, at `F3g Crec P qStar`, any `par'`:
  the field `asg` through `QRS5Asm.pairIn_F3g` with A3 = `QFTyIAsg.asgTstStmt_F3g` (W2), the field `span0` =
  `QFTyISpan.span0_F3g` (W3). No hypothesis beyond the range of `γ`, `rowBase''` nonempty and `y ∈ Dr''`.
* `hres_D8_F3g_closed`: the conclusion of the frozen `QRS5Asm.hres_D8_F3g` (the D8 root: `ProvIn` of the own
  provider and of the ring-frozen provider at every pair `x, dil S u x` of `D`), with its three inputs `hpair`,
  `hown`, `hfrz` discharged (`hown`, `hfrz` by `QFTyIRoot.hres_D8_F3g_ofPair`, W4; `hpair` above). The remaining
  binders `hD`, `S`, `T`, `hTT` are the consumer's choices (`hTT`: `T` contains the tested births of `D`).
* `example`s: the closed root fills the argument `hres` of W4's port `QFTyIRootInert.ringInertHP_F3g` at
  `Rx = ownAt`, `cn = fun _ _ => false` (the shape of `hres` in `QRS4C.coreRowRad_F3_S4`, which exists at `F3` only).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset
open ImbrieModel

namespace QFTyIAudit1S5

open QUO2aRun QPT1Price QPRLK
open QUGCbStmt ImbrieModel.SLPolar

/-- **`PairIn` at `F3g Crec P qStar`, closed** (A3 by `QFTyIAsg.asgTstStmt_F3g`, `span0` by `QFTyISpan.span0_F3g`). -/
theorem pairIn_F3g_closed {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (par' : I1FRun.Params)
    {γ : ℝ} (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key} {n : ℕ}
    {r : RowKey''} (hne : (rowBase'' (QXFinal3.F3g Crec P QUConst.qStar) par' γ L e n r).Nonempty)
    {y : coords e → ℝ} (hy : y ∈ Dr'' (QXFinal3.F3g Crec P QUConst.qStar) par' γ L e n r) :
    QRS5S.PairIn (QXFinal3.F3g Crec P QUConst.qStar) par' γ L e r.1 y :=
  QRS5Asm.pairIn_F3g P QUConst.qStar hγ (QFTyIAsg.asgTstStmt_F3g P par' hγ L e) hne hy
    (QFTyISpan.span0_F3g P QUConst.qStar hγ hne hy)

/-- **The D8 root at `F3g Crec P qStar`, closed**: the conclusion of `QRS5Asm.hres_D8_F3g` with `hpair`, `hown`,
`hfrz` discharged. -/
theorem hres_D8_F3g_closed {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)
    {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' (QXFinal3.F3g Crec P QUConst.qStar) par' γ L e n r).Nonempty)
    {D : Set (coords e → ℝ)} (hD : D ⊆ Dr'' (QXFinal3.F3g Crec P QUConst.qStar) par' γ L e n r)
    (S : Finset (coords e)) (T : Bix → Prop)
    (hTT : ∀ y ∈ D, ∀ j q', Tested (QXFinal3.F3g Crec P QUConst.qStar) γ L e r.1 y j q' → T (j, q')) :
    ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      QRS5Z.ProvIn (QXFinal3.F3g Crec P QUConst.qStar) par' γ L e r.1 (dil S u x)
          (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e (dil S u x)) (fun _ _ => false) ∧
        QRS5Z.ProvIn (QXFinal3.F3g Crec P QUConst.qStar) par' γ L e r.1 (dil S u x)
          (QPD8b.ringFrz (QXFinal3.F3g Crec P QUConst.qStar) par' γ L e r.1 T
            (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) x (dil S u x))
          (fun _ _ => false) :=
  QFTyIRoot.hres_D8_F3g_ofPair P QUConst.qStar hγ hne hD S T hTT
    (fun _ hy => pairIn_F3g_closed P par' hγ hne (hD hy))

/-- **Consumer check**: the closed root is the argument `hres` of W4's port `QFTyIRootInert.ringInertHP_F3g` at
`Rx = ownAt`, `cn = fun _ _ => false` (the frozen root's provider and mode). -/
example {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) {par' : I1FRun.Params} {γ : ℝ} {L : ℕ}
    {e : CD.Key} (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' (QXFinal3.F3g Crec P QUConst.qStar) par' γ L e n r).Nonempty) (T : Bix → Prop)
    (D : Set (coords e → ℝ)) (hD : D ⊆ Dr'' (QXFinal3.F3g Crec P QUConst.qStar) par' γ L e n r)
    (S : Finset (coords e)) (m₁ : (coords e → ℝ) → ℕ)
    (hTT : ∀ y ∈ D, ∀ j q', Tested (QXFinal3.F3g Crec P QUConst.qStar) γ L e r.1 y j q' → T (j, q')) :
    QPD8b.RingInertHP (QXFinal3.F3g Crec P QUConst.qStar) par' γ L e r.1 T D S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) m₁ :=
  QFTyIRootInert.ringInertHP_F3g P QUConst.qStar hγ hne T D hD S _ _ m₁ hTT
    (fun _ _ => ⟨_, QRS5.ownProv_local _ _, fun _ _ _ _ => rfl⟩)
    (hres_D8_F3g_closed P hγ hne hD S T hTT)

/-- **Consumer check**: the frozen `QRS5Asm.hres_D8_F3g` with its three inputs supplied gives the same conclusion
(so `hres_D8_F3g_closed` is its conclusion, not a variant). -/
example {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) {par' : I1FRun.Params} {γ : ℝ} {L : ℕ}
    {e : CD.Key} (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' (QXFinal3.F3g Crec P QUConst.qStar) par' γ L e n r).Nonempty)
    {D : Set (coords e → ℝ)} (hD : D ⊆ Dr'' (QXFinal3.F3g Crec P QUConst.qStar) par' γ L e n r)
    (S : Finset (coords e)) (T : Bix → Prop)
    (hTT : ∀ y ∈ D, ∀ j q', Tested (QXFinal3.F3g Crec P QUConst.qStar) γ L e r.1 y j q' → T (j, q'))
    (hown : ∀ y ∈ D, QRS5V.ProvRG (QXFinal3.F3g Crec P QUConst.qStar) par' γ L e r.1 y
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e y))
    (hfrz : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      QRS5V.ProvRG (QXFinal3.F3g Crec P QUConst.qStar) par' γ L e r.1 (dil S u x)
        (QPD8b.ringFrz (QXFinal3.F3g Crec P QUConst.qStar) par' γ L e r.1 T
          (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) x (dil S u x))) :
    QRS5Asm.hres_D8_F3g P QUConst.qStar hγ hne hD S T hTT
        (fun _ hy => pairIn_F3g_closed P par' hγ hne (hD hy)) hown hfrz =
      hres_D8_F3g_closed P hγ hne hD S T hTT :=
  rfl

end QFTyIAudit1S5
