import imbrie.QUZjRecD
import imbrie.QUZxF3
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QLRun
import imbrie.QPConstExGeom
import imbrie.QXFinal3

/-! # QUZjRowIn · QUZx's `RowIn` at `F3` with `recD` discharged (block `QUZj`, item 1 delivered to QUZx)

Log `imbrie/QU_ZJ_log.md` §1. `QUZx.rowIn_F3B` left `agree` and `recD`; `recD` is `recD_loc_F3_348` at the
witness sample and the rule `F.D L`. **`rowIn_F3B'`**: `RowIn` at `F3` (gdB families, `833 ≤ c_p`) from
`agree` on `KgB` alone. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUZi

open MBL ImbrieModel PX QPT1Price QPRLT1 QLRun QPConstEx QXFinal3

variable {L : ℕ}

/-- **QUZx's `RowIn` at `F3` with only `agree` left** (`recD` = Lemma N, `Dq k = 348 aT(k+1)`). -/
theorem rowIn_F3B' (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp) {e : CD.Key} {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit (F3 P q) par' γ L e r ω H μ j) {N : ℕ}
    (hN : N ≤ j + 1)
    (hagree : ∀ k < N, LocEq (QUFinP.KgB P q cp r0 L e j k)
      (I1JPass.gpassF ((F3 P q).Pr γ ω) (LR.fRun ((F3 P q).Pr γ ω) ((F3 P q).D L) (F3 P q).par
        ((F3 P q).n γ) μ ω 0 ((F3 P q).plus L) H k))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (LR.fRun ((F3 P q).Pr γ (QPLR.wL e ω)) ((F3 P q).D L)
        (F3 P q).par ((F3 P q).n γ) (maskL e r) (QPLR.wL e ω) 0 ((F3 P q).plus L) (decH r.1) k))) :
    QUZx.RowIn (F3 P q) par' γ L e r ω H μ j (QUFinP.KB P q cp r0 L e j) (QUFinP.KmB P q cp r0 L e j)
      (QUFinP.KgB P q cp r0 L e j) (QUFinP.KgB P q cp r0 L e j) (fun k => 617 * aT (k + 1))
      (fun k => 348 * aT (k + 1)) (fun k => 833 * aT (k + 1)) N :=
  QUZx.rowIn_F3B P q hL hγ hcp hW hN (fun _ => le_rfl) hagree
    (fun k hk => recD_loc_F3_348 P q hL hW ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) (by omega))

end QUZi

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QUZi
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX QPT1Price QPRLT1 QLRun QPConstEx QXFinal3
variable {L : ℕ}

theorem rowIn_F3B'g (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp) {e : CD.Key} {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) {N : ℕ}
    (hN : N ≤ j + 1)
    (hagree : ∀ k < N, LocEq (QUFinP.KgBg Crec P q cp r0 L e j k)
      (I1JPass.gpassF ((F3g Crec P q).Pr γ ω) (LR.fRun ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).D L) (F3g Crec P q).par
        ((F3g Crec P q).n γ) μ ω 0 ((F3g Crec P q).plus L) H k))
      (I1JPass.gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω)) (LR.fRun ((F3g Crec P q).Pr γ (QPLR.wL e ω)) ((F3g Crec P q).D L)
        (F3g Crec P q).par ((F3g Crec P q).n γ) (maskL e r) (QPLR.wL e ω) 0 ((F3g Crec P q).plus L) (decH r.1) k))) :
    QUZx.RowIn (F3g Crec P q) par' γ L e r ω H μ j (QUFinP.KBg Crec P q cp r0 L e j) (QUFinP.KmBg Crec P q cp r0 L e j)
      (QUFinP.KgBg Crec P q cp r0 L e j) (QUFinP.KgBg Crec P q cp r0 L e j) (fun k => 617 * aT (k + 1))
      (fun k => 348 * aT (k + 1)) (fun k => 833 * aT (k + 1)) N :=
  QUZx.rowIn_F3Bg P q hL hγ hcp hW hN (fun _ => le_rfl) hagree
    (fun k hk => recD_loc_F3_348g P q hL hW ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) (by omega))

end QUZi
