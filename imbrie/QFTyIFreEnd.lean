import imbrie.QFTyIR3b
import imbrie.QPFRowGenSens
import imbrie.QPRLKey
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QRRASpine
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QXFinal3

/-! # QFTyIFreEnd · F2: `hend` of `QRS4F.freeRowRad_S4F` from P6 (`QUO2a.EndStmt`) and from `QRRA.endStmt_routeA_F3g`

Log: `imbrie/QF_TYI_Fre_log.md`. New file; nothing existing is edited.

`hend_of_endStmt`: the radial-pair form `hend` of `freeRowRad_S4F` on `D ⊆ Dr''`, with `S = {kOf e d hd}`,
from `QUO2a.EndStmt` at `routeA` (`routeB F γ pvA`) with `Mf b y c := Mf₀ L e n r b y c` (the radial pair is
line-connected, `QCPair.rel_dil`).
`hend_of_collar`: the same from `QRD7.CollarOpIng` and `RelModGC` (`QRRA.endStmt_routeA_F3g`), with `Mf₀ = MfAC θ`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QFTyIFreEnd

open ImbrieModel QPRun QPT1Price QPRLK QUO2aRun QUO2a QXFinal3 QPFRowGen

/-- **F2 core**: `hend` of `freeRowRad_S4F` (any rule family `F`, `pv := QUO2b.pvA`) on any `D ⊆ Dr''` of a row
with `rowBase''` nonempty and `jOf ≠ 0`, from P6 (`EndStmt`) at `routeA`. -/
theorem hend_of_endStmt {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {r : RowKey''} (hne : (rowBase'' F par' γ L e n r).Nonempty) (h0 : jOf F.par e ≠ 0)
    {Mf₀ : QUO2a.EndFam} (hE : QUO2a.EndStmt F par' γ (QUO2b.routeA F par' γ) Mf₀)
    {d : Fin L} (hd : ((d : ℕ) : ℤ) ∈ CD.box e) {D : Set (coords e → ℝ)}
    (hD : D ⊆ Dr'' F par' γ L e n r) :
    ∀ x ∈ D, ∀ u : ℝ, 0 < u → SLPolar.dil {QUT1Zero.kOf e d hd} u x ∈ D →
      ∀ b ∈ Ix F (routeB F γ (QUO2b.pvA F par' γ)) L e r,
      dist (piRt F par' γ (routeB F γ (QUO2b.pvA F par' γ)) L e n r x
            (SLPolar.dil {QUT1Zero.kOf e d hd} u x) b)
          (piRt F par' γ (routeB F γ (QUO2b.pvA F par' γ)) L e n r x x b) ≤
        (∑ c ∈ ({QUT1Zero.kOf e d hd} : Finset (coords e)),
          Mf₀ L e n r b (SLPolar.dil {QUT1Zero.kOf e d hd} u x) c * |x c|) * |u - 1| := by
  intro x hx u hu hux b hb
  have hrel : QPDRA2.Rel (QPDRA.Ar (F.n γ).τ0 e r.1) {QUT1Zero.kOf e d hd} x
      (SLPolar.dil {QUT1Zero.kOf e d hd} u x) :=
    QCPair.rel_dil (D := D) _ (fun z hz => QPRLK.Dr''_sub F par' γ L e n r (hD hz)) hx hu hux
  have h := hE L e n r hne h0 {QUT1Zero.kOf e d hd} x (hD hx) _ (hD hux) hrel b hb
  refine h.trans (le_of_eq ?_)
  unfold QPDRA2.rho
  rw [Finset.sum_singleton, Finset.sum_singleton]
  have hk : SLPolar.dil {QUT1Zero.kOf e d hd} u x (QUT1Zero.kOf e d hd) = u * x (QUT1Zero.kOf e d hd) := by
    simp [SLPolar.dil]
  rw [hk, show x (QUT1Zero.kOf e d hd) - u * x (QUT1Zero.kOf e d hd) =
    -((u - 1) * x (QUT1Zero.kOf e d hd)) by ring, abs_neg, abs_mul]
  ring

/-- **F2 at `F3g`, from QRRASpine**: `hend` of `freeRowRad_S4F` at `F3g Crec P qStar` on any `D ⊆ Dr''`, from
`QRD7.CollarOpIng` and the relative modulus `RelModGC` of the repaired gauge run (`QRRA.endStmt_routeA_F3g`),
with `Mf := QRRA.MfAC θ`. -/
theorem hend_of_collar {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
    (hγ : (F3g Crec P QUConst.qStar).InRange γ) (hcol : (QRD7.CollarOpIng Crec) P QUConst.qStar
      QUConst.qStar.par1 γ)
    (θ : (L : ℕ) → CD.Key → ℕ → RowKey'' → Bix → (e : CD.Key) → coords e → ℝ)
    (hrel : QPFRow.AtRows (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ fun L e n r => ∀ S,
      QRRA.RelModGC (QPFRow.rowI (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
        (relP (QPFRow.rowI (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) S) S (θ L e n r · e))
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (h0 : jOf (F3g Crec P QUConst.qStar).par e ≠ 0)
    {d : Fin L} (hd : ((d : ℕ) : ℤ) ∈ CD.box e) {D : Set (coords e → ℝ)}
    (hD : D ⊆ Dr'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) :
    ∀ x ∈ D, ∀ u : ℝ, 0 < u → SLPolar.dil {QUT1Zero.kOf e d hd} u x ∈ D →
      ∀ b ∈ Ix (F3g Crec P QUConst.qStar)
          (routeB (F3g Crec P QUConst.qStar) γ
            (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)) L e r,
      dist (piRt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
            (routeB (F3g Crec P QUConst.qStar) γ
              (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)) L e n r x
            (SLPolar.dil {QUT1Zero.kOf e d hd} u x) b)
          (piRt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
            (routeB (F3g Crec P QUConst.qStar) γ
              (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)) L e n r x x b) ≤
        (∑ c ∈ ({QUT1Zero.kOf e d hd} : Finset (coords e)),
          QRRA.MfAC θ L e n r b (SLPolar.dil {QUT1Zero.kOf e d hd} u x) c * |x c|) * |u - 1| :=
  hend_of_endStmt hne h0 (QRRA.endStmt_routeA_F3g P QUConst.qStar QUConst.qStar.par1 hγ hcol θ hrel) hd hD

end QFTyIFreEnd
