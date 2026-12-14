import imbrie.QULiFam
import imbrie.QLRun
import imbrie.QPT1Def
import imbrie.QPRLT1
import imbrie.QXFinal3

/-! # QULiF3 · `iv`, `mid` (and the local clocks) at `F3` (worker QULi)

Round of 2026-12-07 20:00, item 3, row `QULi`. Log: `QU_LI_log.md`.

At `F3 P q`, `q.par1`, a coupling `γ` in range (`QXFinal.legal_X` gives `LegalRunHyp`), and any box
families with `FamOK` (QULd's `KT`, `KmT` at `pF c_p`: `famOK_QULd`; QULk's: the same fields):

* `ivmid_F3`, **`iv_F3`**, **`mid_F3`**, `l_F3`: on positive volume, the clauses `iv` (every clock
  `≤ j + 1`), `mid` and the local clock (every clock `< j + 1`) of every row witness, from the witness's
  clocks `w`, the local step `LocStepR` and the windows `RqT1`;
* `t1RunsPos_F3` (QULd's families), `t1RunsPos_F3_fam` (any families). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULi

open ImbrieModel PX QLRun QPT1Def QPRLT1 QXFinal3

/-- **`T1RunsPos` at `F3`, any families with `FamOK`**, from the witness's clocks, the local step and the
windows. -/
theorem t1RunsPos_F3_fam (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ)
    {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)} (hK : FamOK (F3 P q) K Km)
    (hw : ∀ L e r ω H μ j, RowWit (F3 P q) q.par1 γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
      QULb.CClockFR q.par1 (WT (F3 P q) q.par1 γ ω) ((F3 P q).D L) ω 0
        (FC.fstartY ((F3 P q).Pr γ ω) ((F3 P q).n γ) μ ω 0 L ((F3 P q).plus L)) H (K L e j) (Km L e j) k)
    (hl : LocStepR (F3 P q) q.par1 γ K Km) (hrq : RqT1 (F3 P q) q.par1 γ K Km) :
    T1RunsPos (F3 P q) q.par1 γ K Km :=
  t1RunsPos_of (QXFinal.legal_X P.densityBound hγ) hK hw hl hrq

/-- **`T1RunsPos` at `F3` and QULd's families** (`KT r0 (pF c_p) …`, `KmT …`; every `r0`, `c_p`). -/
theorem t1RunsPos_F3 (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) (r0 cp : ℕ)
    (hw : ∀ L e r ω H μ j, RowWit (F3 P q) q.par1 γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
      QULb.CClockFR q.par1 (WT (F3 P q) q.par1 γ ω) ((F3 P q).D L) ω 0
        (FC.fstartY ((F3 P q).Pr γ ω) ((F3 P q).n γ) μ ω 0 L ((F3 P q).plus L)) H
        (QULd.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) L e j)
        (QULd.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) L e j) k)
    (hl : LocStepR (F3 P q) q.par1 γ (QULd.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par))
      (QULd.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par)))
    (hrq : RqT1 (F3 P q) q.par1 γ (QULd.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par))
      (QULd.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par))) :
    T1RunsPos (F3 P q) q.par1 γ (QULd.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par))
      (QULd.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par)) :=
  t1RunsPos_F3_fam P q hγ (famOK_QULd _ r0 _) hw hl hrq

/-- **`iv` at `F3`** (QULd's families, positive volume, every clock `≤ j + 1`, clock `0` included). -/
theorem iv_F3 (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) (r0 cp : ℕ)
    (hw : ∀ L e r ω H μ j, RowWit (F3 P q) q.par1 γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
      QULb.CClockFR q.par1 (WT (F3 P q) q.par1 γ ω) ((F3 P q).D L) ω 0
        (FC.fstartY ((F3 P q).Pr γ ω) ((F3 P q).n γ) μ ω 0 L ((F3 P q).plus L)) H
        (QULd.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) L e j)
        (QULd.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) L e j) k)
    (hl : LocStepR (F3 P q) q.par1 γ (QULd.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par))
      (QULd.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par)))
    (hrq : RqT1 (F3 P q) q.par1 γ (QULd.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par))
      (QULd.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par))) :
    ∀ L e r ω H μ j, RowWit (F3 P q) q.par1 γ L e r ω H μ j → 0 < L → ∀ k ≤ j + 1,
      LocEq (QULd.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) L e j k)
        (LR.fRun ((F3 P q).Pr γ ω) ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) μ ω 0 ((F3 P q).plus L) H k)
        (LR.fRun ((F3 P q).Pr γ (QPLR.wL e ω)) ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) (maskL e r)
          (QPLR.wL e ω) 0 ((F3 P q).plus L) (decH r.1) k) :=
  (t1RunsPos_F3 P q hγ r0 cp hw hl hrq).iv

/-- **`mid` at `F3`** (QULd's families, positive volume, every clock `< j + 1`). -/
theorem mid_F3 (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) (r0 cp : ℕ)
    (hw : ∀ L e r ω H μ j, RowWit (F3 P q) q.par1 γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
      QULb.CClockFR q.par1 (WT (F3 P q) q.par1 γ ω) ((F3 P q).D L) ω 0
        (FC.fstartY ((F3 P q).Pr γ ω) ((F3 P q).n γ) μ ω 0 L ((F3 P q).plus L)) H
        (QULd.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) L e j)
        (QULd.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) L e j) k)
    (hl : LocStepR (F3 P q) q.par1 γ (QULd.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par))
      (QULd.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par)))
    (hrq : RqT1 (F3 P q) q.par1 γ (QULd.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par))
      (QULd.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par))) :
    ∀ L e r ω H μ j, RowWit (F3 P q) q.par1 γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
      LocEq (QULd.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) L e j k)
        (I1JPass.gpassF ((F3 P q).Pr γ ω)
          (LR.fRun ((F3 P q).Pr γ ω) ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) μ ω 0 ((F3 P q).plus L) H k))
        (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω))
          (LR.fRun ((F3 P q).Pr γ (QPLR.wL e ω)) ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) (maskL e r)
            (QPLR.wL e ω) 0 ((F3 P q).plus L) (decH r.1) k)) :=
  (t1RunsPos_F3 P q hγ r0 cp hw hl hrq).mid

end QULi
