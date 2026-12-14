import imbrie.QPDRL
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QUDRFin
import imbrie.QUDRExt

/-! # QUJetExt · `QPDRL.ExtLateStmt` at `F3`: reduction to the admissibility of the local history

Round QA (against upstream), goal 12 (`dr`), later clocks, prefix `QUJet`. Log: `QU_JET_log.md`.

`QPDRL.ExtLateStmt F par' γ` (M3 at the later clocks): at every witnessed new row of a later clock, on
`Dr''`, the row function `Fr''` is the principal-free formula `Fe`. Upstream's route
(`DR_workorder_late.md` P2): `QUDRExt.ext_of_localAdm` (`Fr''_eq_Fe` from `AtomSupp` of the local
state, `AtomSupp` from GF's joint induction along the local run) needs `QUDRExt.LocalAdm` at every
point of `Dr''`: the three start clauses of the local start (the canonical start at the FREE mask
`maskL e r`) and `AdmC` of the key's history `decH r.1` for the local run.

* `extLate_F3_of_localAdm`: `ExtLateStmt (F3 P q) q.par1 γ` from `LocalAdm` on `Dr''` at the later
  clocks (`LegalRunHyp` at `F3` is `QUDRFin.legal_F3`).
* `localAdm_of_hardCollar`: where the collar site `lo e` is hard in the local sample
  (`τ₀ ≤ |Γ_{lo e}|`), `AdmC` alone gives `LocalAdm` (the local mask is then the sample's own mask,
  `QUDRExt.mask_iff_collar`, and GF's start lemmas apply).
* **`extLate_F3_of_adm`**: `ExtLateStmt (F3 P q) q.par1 γ` from two smaller statements:
  `AdmLate` (`AdmC` of `decH r.1` for the local run at every point of `Dr''`) and `StartSoftCollar`
  (the three start clauses at the free mask, asked ONLY at the points of `Dr''` with a soft collar).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT1Def QPT1Price QPRLT1 QPRLK
  PX.FC PX.GF

namespace QUJetExt

section Stmts
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)

/-- **`AdmC` of the key's history for the local run**, at every point of `Dr''` of every witnessed new
row of a later clock (the locality statement of `QUDRExt.LocalAdm.adm`). -/
def AdmLate : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    ∀ x ∈ Dr'' F par' γ L e n r,
      AdmC par' (WT F par' γ (ofBox e x)) (F.D L) (ofBox e x) 0
        (fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r.1) (ofBox e x) 0 L (F.plus L))
        I1Geom.reg0 (decH r.1.1)

/-- **The start clauses of the local start at the free mask, at the soft-collar points of `Dr''`**
(`τ₀ > |Γ_{lo e}|`; elsewhere they are GF's start lemmas). -/
def StartSoftCollar : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    ∀ x ∈ Dr'' F par' γ L e n r, |transverse (ofBox e x) (CD.lo e)| < (F.n γ).τ0 →
      StartM (F.Pr γ (ofBox e x))
          (fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r.1) (ofBox e x) 0 L (F.plus L))
          I1Geom.reg0 ∧
        StartS (fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r.1) (ofBox e x) 0 L (F.plus L)) ∧
        I1TAdmRun.StartH
          (fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r.1) (ofBox e x) 0 L (F.plus L))
          I1Geom.reg0

end Stmts

/-- Where the collar is hard, `AdmC` alone gives `LocalAdm`. -/
theorem localAdm_of_hardCollar {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {L : ℕ}
    {e : CD.Key} {r : RowKey} {x : coords e → ℝ} (hx : x ∈ Dr F par' γ L e r)
    (hτ : (F.n γ).τ0 ≤ 1) (hc : (F.n γ).τ0 ≤ |transverse (ofBox e x) (CD.lo e)|)
    (hA : AdmC par' (WT F par' γ (ofBox e x)) (F.D L) (ofBox e x) 0
      (fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L))
      I1Geom.reg0 (decH r.1)) :
    QUDRExt.LocalAdm F par' γ L e r x :=
  QUDRExt.localAdm_of_canon hL hx ⟨(QUDRExt.mask_iff_collar hx hτ).2 hc, hA⟩

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

/-- **`ExtLateStmt` at `F3` from `LocalAdm` on `Dr''`** at the later clocks. -/
theorem extLate_F3_of_localAdm (hγ : (QXFinal3.F3 P q).InRange γ)
    (h : ∀ L e n (r : RowKey''), (rowBase'' (QXFinal3.F3 P q) q.par1 γ L e n r).Nonempty →
      jOf (QXFinal3.F3 P q).par e ≠ 0 →
      ∀ x ∈ Dr'' (QXFinal3.F3 P q) q.par1 γ L e n r,
        QUDRExt.LocalAdm (QXFinal3.F3 P q) q.par1 γ L e r.1 x) :
    QPDRL.ExtLateStmt (QXFinal3.F3 P q) q.par1 γ :=
  fun L e n r hne h0 => QUDRExt.ext_of_localAdm (QUDRFin.legal_F3 P q hγ) hne (h L e n r hne h0)

/-- **`ExtLateStmt` at `F3` from `AdmLate` and `StartSoftCollar`.** -/
theorem extLate_F3_of_adm (hγ : (QXFinal3.F3 P q).InRange γ)
    (hA : AdmLate (QXFinal3.F3 P q) q.par1 γ)
    (hS : StartSoftCollar (QXFinal3.F3 P q) q.par1 γ) :
    QPDRL.ExtLateStmt (QXFinal3.F3 P q) q.par1 γ := by
  refine extLate_F3_of_localAdm hγ fun L e n r hne h0 x hx => ?_
  have hτ : ((QXFinal3.F3 P q).n γ).τ0 ≤ 1 := (QPConstEx.τT_le _).trans (by norm_num)
  by_cases hc : ((QXFinal3.F3 P q).n γ).τ0 ≤ |transverse (ofBox e x) (CD.lo e)|
  · exact localAdm_of_hardCollar (QUDRFin.legal_F3 P q hγ) hx.1 hτ hc (hA L e n r hne h0 x hx)
  · push Not at hc
    obtain ⟨h1, h2, h3⟩ := hS L e n r hne h0 x hx hc
    exact ⟨h1, h2, h3, hA L e n r hne h0 x hx⟩

end F3

end QUJetExt
