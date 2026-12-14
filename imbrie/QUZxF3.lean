import imbrie.QUZxRun
import imbrie.QUZiBox
import imbrie.QULrDiam
import imbrie.QLRun
import imbrie.QPConstExGeom
import imbrie.QXFinal3
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QUZxF3 · the per-row inputs `RowIn` at `F3`: what is left is E2's agreement and the record diameter

Block `QUZx` of D2; log `imbrie/QU_ZX_log.md`.

**`rowIn_F3B`**: at `F3`, QULk's families at gate depth `gdB` (`QUFinP.KB`, `KmB`, `KgB`, agreement box
`A = KgB`), `c_p ≥ 833`: every field of `QUZx.RowIn` is discharged by existing lemmas (`QUZi.famZ_F3`,
QULk's nesting, `QULq.gateMargin_F3B`, the reach of atoms `QULr.reachAtom_B`, the atom diameter
`QULp.allDiam_complL`) EXCEPT two, which stay hypotheses:

* `hagree`: the agreement of the witness's and the local formal runs after the pass on `KgB k` (E2 item 5,
  QULh's `LocIn.agree`; produced by the joint induction, not written);
* `hrec`: the selected-record diameter `Dq k ≤ 348 aT (k+1)` of the local run at the witness sample (Lemma N
  figure, open everywhere: `QU_ZI_log.md` open item 4). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUZx

open MBL ImbrieModel PX PX.PW PX.FH PX.RS PX.RP QLRun
open QPConstEx QXFinal3 QPRun QPT1Price QPRLT1

variable {L : ℕ}

/-- **`RowIn` at `F3`, QULk's families at `gdB`**, from E2's agreement and the record diameter only. -/
theorem rowIn_F3B (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp) {e : CD.Key} {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit (F3 P q) par' γ L e r ω H μ j) {N : ℕ}
    (hN : N ≤ j + 1) {Dq : ℕ → ℕ} (hDq : ∀ k, Dq k ≤ 348 * aT (k + 1))
    (hagree : ∀ k < N, LocEq (QUFinP.KgB P q cp r0 L e j k)
      (I1JPass.gpassF ((F3 P q).Pr γ ω) (LR.fRun ((F3 P q).Pr γ ω) ((F3 P q).D L) (F3 P q).par
        ((F3 P q).n γ) μ ω 0 ((F3 P q).plus L) H k))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (LR.fRun ((F3 P q).Pr γ (QPLR.wL e ω)) ((F3 P q).D L)
        (F3 P q).par ((F3 P q).n γ) (maskL e r) (QPLR.wL e ω) 0 ((F3 P q).plus L) (decH r.1) k)))
    (hrec : ∀ k < N, ∀ i ∈ Weak.sel ((F3 P q).Pr γ (QPLR.wL e ω))
        (QUGCbStmt.runLD (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) k).Y.st,
      ∀ a ∈ (QUGCbStmt.runLD (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) k).Y.st.part.phys
        ((QUGCbStmt.runLD (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) k).Y.st.ord.entry
          i).book,
      ∀ b ∈ (QUGCbStmt.runLD (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) k).Y.st.part.phys
        ((QUGCbStmt.runLD (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) k).Y.st.ord.entry
          i).book,
      b.val ≤ a.val + Dq k) :
    RowIn (F3 P q) par' γ L e r ω H μ j (QUFinP.KB P q cp r0 L e j) (QUFinP.KmB P q cp r0 L e j)
      (QUFinP.KgB P q cp r0 L e j) (QUFinP.KgB P q cp r0 L e j) (fun k => 617 * aT (k + 1)) Dq
      (fun k => 833 * aT (k + 1)) N where
  fam := QUZi.famZ_F3 P q QULq.gdB hcp L e j hDq
  hN := hN
  kmg := QULk.KmT_sub_KgT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L e j
  kg1 := QULk.KgT_succ_sub r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L e j
  kgm := QULq.gateMargin_F3B P q γ r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) L e j
  agree := hagree
  reach := fun k hk => QULr.reachAtom_B P q hγ (by omega) hW (by omega)
  diam := fun k hk => QULp.allDiam_complL P q hL hW (by omega)
  recD := hrec

end QUZx

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QUZx
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.FH PX.RS PX.RP QLRun
open QPConstEx QXFinal3 QPRun QPT1Price QPRLT1
variable {L : ℕ}

theorem rowIn_F3Bg (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp) {e : CD.Key} {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) {N : ℕ}
    (hN : N ≤ j + 1) {Dq : ℕ → ℕ} (hDq : ∀ k, Dq k ≤ 348 * aT (k + 1))
    (hagree : ∀ k < N, LocEq (QUFinP.KgBg Crec P q cp r0 L e j k)
      (I1JPass.gpassF ((F3g Crec P q).Pr γ ω) (LR.fRun ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).D L) (F3g Crec P q).par
        ((F3g Crec P q).n γ) μ ω 0 ((F3g Crec P q).plus L) H k))
      (I1JPass.gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω)) (LR.fRun ((F3g Crec P q).Pr γ (QPLR.wL e ω)) ((F3g Crec P q).D L)
        (F3g Crec P q).par ((F3g Crec P q).n γ) (maskL e r) (QPLR.wL e ω) 0 ((F3g Crec P q).plus L) (decH r.1) k)))
    (hrec : ∀ k < N, ∀ i ∈ Weak.sel ((F3g Crec P q).Pr γ (QPLR.wL e ω))
        (QUGCbStmt.runLD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) k).Y.st,
      ∀ a ∈ (QUGCbStmt.runLD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) k).Y.st.part.phys
        ((QUGCbStmt.runLD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) k).Y.st.ord.entry
          i).book,
      ∀ b ∈ (QUGCbStmt.runLD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) k).Y.st.part.phys
        ((QUGCbStmt.runLD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) k).Y.st.ord.entry
          i).book,
      b.val ≤ a.val + Dq k) :
    RowIn (F3g Crec P q) par' γ L e r ω H μ j (QUFinP.KBg Crec P q cp r0 L e j) (QUFinP.KmBg Crec P q cp r0 L e j)
      (QUFinP.KgBg Crec P q cp r0 L e j) (QUFinP.KgBg Crec P q cp r0 L e j) (fun k => 617 * aT (k + 1)) Dq
      (fun k => 833 * aT (k + 1)) N where
  fam := (QUZi.famZ_F3g (Crec := Crec)) P q QULq.gdB hcp L e j hDq
  hN := hN
  kmg := QULk.KmT_sub_KgT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L e j
  kg1 := QULk.KgT_succ_sub r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L e j
  kgm := (QULq.gateMargin_F3Bg (Crec := Crec)) P q γ r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) L e j
  agree := hagree
  reach := fun k hk => QULr.reachAtom_Bg P q hγ (by omega) hW (by omega)
  diam := fun k hk => QULp.allDiam_complLg P q hL hW (by omega)
  recD := hrec

end QUZx
