import imbrie.QFTyIR3b
import imbrie.QPRLKey
import imbrie.QPT1Price
import imbrie.QRS4F
import imbrie.QRS4FTop
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QXFinal3

/-! # QFTyIFre · the free-row disjunct of `QFTyITop.RadDLeaf` from the S4F leaves (typeI round 3, worker F)

Log: `imbrie/QF_TYI_Fre_log.md`. New file; nothing existing is edited.

* **F1 `freeDisjunct_of_leaves`**: the LEFT disjunct (`FreeRowRad`) of the body of `QFTyITop.RadDLeaf Crec P` at a
  canonical later-clock row, from `QRS4F.freeRowRad_S4F` at `F := F3g Crec P qStar`, `par' := qStar.par1`,
  `pv := QUO2b.pvA`, `D := DStar`, `Fx := Fr''`; `ext` is discharged by `QFTyIR3b.extFree_of_extC` (`hext`)
  with `hD := QCDom.dStar_sub`. Every other input of `freeRowRad_S4F` stays a named hypothesis.
* **F2 `hend_of_endStmt`** (scoping bridge): `hend` of `freeRowRad_S4F` on `DStar` (`S := {kOf e d hd}`) from
  `QUO2a.EndStmt` at `routeA`, with `Mf := fun b y c => Mf₀ L e n r b y c`; and `hend_of_collar` from
  `QRRA.endStmt_routeA_F3g` (inputs `QRD7.CollarOpIng` and `RelModGC`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QFTyIFre

open ImbrieModel QPT1Price QPRLK QUO2aRun QUO2a QXFinal3 QRS4F

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **F1.** The left disjunct of the body of `QFTyITop.RadDLeaf Crec P` at one canonical later-clock row, from the
S4F leaves (`hS`, the site `d`, `Jf Mf Nf`, `hJ0 hprod hgy hgx hpair hsens hend hclos`) and `QFTyIR3b.ExtC`. -/
theorem freeDisjunct_of_leaves {P : DisorderLaw} {γ : ℝ}
    (hγ : (F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hr : (QPD4.rowBaseC'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (_h0 : jOf (F3g Crec P QUConst.qStar).par e ≠ 0) (hext : QFTyIR3b.ExtC Crec P)
    (hS : ExcStepLemma) {d : Fin L} (hd : ((d : ℕ) : ℤ) ∈ CD.box e) (ha : |QUPreAe.aOf r.1 d| = 2) {βf : ℝ}
    (Jf : Bix → (coords e → ℝ) → ℝ) (Mf : Bix → (coords e → ℝ) → coords e → ℝ) (Nf : Bix → coords e → ℝ)
    (hJ0 : ∀ b ∈ Ix (F3g Crec P QUConst.qStar)
        (routeB (F3g Crec P QUConst.qStar) γ
          (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)) L e r,
      ∀ y ∈ QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r, 0 ≤ Jf b y)
    (hprod : ∀ b ∈ Ix (F3g Crec P QUConst.qStar)
        (routeB (F3g Crec P QUConst.qStar) γ
          (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)) L e r,
      ∀ y ∈ QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ c ∈ ({QUT1Zero.kOf e d hd} : Finset (coords e)), Jf b y * Mf b y c ≤ Nf b c)
    (hgy : ∀ x ∈ QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r, ∀ u : ℝ, 0 < u →
      SLPolar.dil {QUT1Zero.kOf e d hd} u x ∈
        QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r →
      QUT1Ref.Fe (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
          (SLPolar.dil {QUT1Zero.kOf e d hd} u x) =
        PhiRt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
          (routeB (F3g Crec P QUConst.qStar) γ
            (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)) L e r
          (SLPolar.dil {QUT1Zero.kOf e d hd} u x)
          (piRt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
            (routeB (F3g Crec P QUConst.qStar) γ
              (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)) L e n r x
            (SLPolar.dil {QUT1Zero.kOf e d hd} u x)))
    (hgx : ∀ x ∈ QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      QUT1Ref.Fe (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 x =
        PhiRt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
          (routeB (F3g Crec P QUConst.qStar) γ
            (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)) L e r x
          (piRt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
            (routeB (F3g Crec P QUConst.qStar) γ
              (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)) L e n r x x))
    (hpair : ∀ x ∈ QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r, ∀ u : ℝ, 0 < u →
      SLPolar.dil {QUT1Zero.kOf e d hd} u x ∈
        QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r →
      PhiRt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
          (routeB (F3g Crec P QUConst.qStar) γ
            (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)) L e r
          (SLPolar.dil {QUT1Zero.kOf e d hd} u x)
          (piRt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
            (routeB (F3g Crec P QUConst.qStar) γ
              (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)) L e n r x x) =
        QUP4.Psi (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
          (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ) L e n r x
          (SLPolar.dil {QUT1Zero.kOf e d hd} u x) ∧
      ExcIn (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
        (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ) L e n r d (QUT1Zero.kOf e d hd) βf x
        (SLPolar.dil {QUT1Zero.kOf e d hd} u x))
    (hsens : ∀ x ∈ QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r, ∀ u : ℝ, 0 < u →
      SLPolar.dil {QUT1Zero.kOf e d hd} u x ∈
        QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r →
      |PhiRt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
          (routeB (F3g Crec P QUConst.qStar) γ
            (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)) L e r
          (SLPolar.dil {QUT1Zero.kOf e d hd} u x)
          (piRt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
            (routeB (F3g Crec P QUConst.qStar) γ
              (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)) L e n r x
            (SLPolar.dil {QUT1Zero.kOf e d hd} u x)) -
        PhiRt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
          (routeB (F3g Crec P QUConst.qStar) γ
            (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)) L e r
          (SLPolar.dil {QUT1Zero.kOf e d hd} u x)
          (piRt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
            (routeB (F3g Crec P QUConst.qStar) γ
              (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)) L e n r x x)| ≤
        ∑ b ∈ Ix (F3g Crec P QUConst.qStar)
            (routeB (F3g Crec P QUConst.qStar) γ
              (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)) L e r,
          Jf b (SLPolar.dil {QUT1Zero.kOf e d hd} u x) *
          dist (piRt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
              (routeB (F3g Crec P QUConst.qStar) γ
                (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)) L e n r x
              (SLPolar.dil {QUT1Zero.kOf e d hd} u x) b)
            (piRt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
              (routeB (F3g Crec P QUConst.qStar) γ
                (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)) L e n r x x b))
    (hend : ∀ x ∈ QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r, ∀ u : ℝ, 0 < u →
      SLPolar.dil {QUT1Zero.kOf e d hd} u x ∈
        QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r →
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
          Mf b (SLPolar.dil {QUT1Zero.kOf e d hd} u x) c * |x c|) * |u - 1|)
    (hclos : βf + ∑ b ∈ Ix (F3g Crec P QUConst.qStar)
        (routeB (F3g Crec P QUConst.qStar) γ
          (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)) L e r,
      Nf b (QUT1Zero.kOf e d hd) ≤ 2 / 5) :
    Nonempty (QCPair.FreeRowRad e
      (QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
      (Fr'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)) :=
  ⟨freeRowRad_S4F (pv := QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ) hS hd ha
    (Fr'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    (QFTyIR3b.extFree_of_extC hext hγ hr (QCDom.dStar_sub _ _ _ _ _ _ _))
    Jf Mf Nf hJ0 hprod hgy hgx hpair hsens hend hclos⟩

end QFTyIFre
