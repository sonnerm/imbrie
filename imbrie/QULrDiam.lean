import imbrie.QULrAsg
import imbrie.QUFinPKB
import imbrie.I1JPass
import imbrie.QPConstExGeom
import imbrie.QXFinal3
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QULrDiam · post-pass atom diameters on the LOCAL formal state, and the reach of atoms (worker QULr)

Round of 2026-12-07 (after UPDATE 22:25); log `QU_LR_log.md`.

After the pass of clock `k` the atoms of the local formal state are the atoms before the pass (same
partition, same bookings) and the promoted short selected records (grade `< b_k = a_{k+2}`, `I⁰` the physical
booking, an interval of `≤ C_ph p` sites). LR's metadata invariant after the pass (`LR.minv_gpassF'`, grade
bound `b`), QULk's `KindInv` (carried by any pass, `QULk.kindInv_cpass`) and the cells of the local register
(`≤ max 1 ⌊216 a_{k+1}⌋` sites, QULp's `cellCard_reg`, `cellLen_loc`) give, through QULk's `allDiam_of`:

* **`allDiam_postL`**: every atom of the local formal state AFTER the pass of clock `k ≤ j + 1` has diameter
  `≤ ⌈183 a_{k+2}⌉ + 2 · max 1 ⌊216 a_{k+1}⌋ ≤ 762 a_{k+1}` at `F3` (`LegalRunHyp` and the row witness only;
  no admissibility, no support hypothesis); `allDiam_postC`: the same on the local completed state after the
  pass (same roster);
* **`reachAtom_B`**: the reach of the atoms of `Km k` in `Kg k` at QULk's families with gate depth `gdB` for
  every `c_p ≥ 762` (margin `dKm − dKg = c_p a_{k+1}`, QULk's `reachMargin`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULr

open MBL ImbrieModel PX PX.PW PX.FH PX.RS PX.RP I1JPass
open QPConstEx QXFinal3 QPRun QPT1Def QPT1Price QPRLT1

/-! ## 1. Numbers -/

/-- `183 a_{k+2} + 2 · max 1 (216 a_{k+1}) ≤ 762 a_{k+1}` (`a_{k+2} = ⌊9 a_{k+1}/5⌋`). -/
theorem post_num (k : ℕ) : 183 * aT (k + 2) + 2 * max 1 (216 * aT (k + 1)) ≤ 762 * aT (k + 1) := by
  have h1 := aT_succ_succ k
  have h2 := aT_pos (k + 1)
  rw [max_eq_right (by omega)]
  omega

/-- The guard length bound of the tag of history clock `k` at `F3`: `⌊216 a_{k+1}⌋ = 216 a_{k+1}`. -/
theorem gl_F3 (P : DisorderLaw) (q : Par) (k : ℕ) :
    (FPar.ofReg (F3 P q).par).gl ((FPar.ofReg (F3 P q).par).a k) = 216 * aT (k + 1) := by
  show ⌊(216 : ℝ) * ((aT (k + 1) : ℕ) : ℝ)⌋₊ = 216 * aT (k + 1)
  rw [show (216 : ℝ) * ((aT (k + 1) : ℕ) : ℝ) = ((216 * aT (k + 1) : ℕ) : ℝ) by push_cast; ring]
  exact Nat.floor_natCast _

/-! ## 2. The local formal state after the pass -/

section F3
variable (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
  {Kc : Count.Consts} {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
  {μ : ℤ → Bool} {j : ℕ}

/-- **Every atom of the local FORMAL state AFTER the pass of clock `k ≤ j + 1` has diameter at most
`762 a_{k+1}`**, at `F3`, from `LegalRunHyp` and the row witness only (LR's `MInv` after the pass with grade
bound `b = a_{k+2}`, QULk's `KindInv`, the cells of the local register). -/
theorem allDiam_postL
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) {k : ℕ} (hk : k ≤ j + 1) :
    QLPass.AllDiam (762 * aT (k + 1))
      (gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (LR.fRun ((F3 P q).Pr γ (QPLR.wL e ω)) ((F3 P q).D L)
        (F3 P q).par ((F3 P q).n γ) (maskL e r) (QPLR.wL e ω) 0 ((F3 P q).plus L) (decH r.1) k)) := by
  have hp := QULk.lrParHyp_F3 P q γ hL (QPLR.wL e ω)
  obtain ⟨hM, hpart, hkk⟩ := QULh.minv_runL hL hW k hk
  set Y := LR.fRun ((F3 P q).Pr γ (QPLR.wL e ω)) ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) (maskL e r)
    (QPLR.wL e ω) 0 ((F3 P q).plus L) (decH r.1) k
  have hV : ((F3 P q).Pr γ (QPLR.wL e ω)).Valid :=
    PX.SJ.withRq_valid (F3 P q).bp ((F3 P q).P γ) (QPLR.wL e ω) 0 hL.valid
  have hM' : LR.MInv ((F3 P q).Pr γ (QPLR.wL e ω)) (((F3 P q).Pr γ (QPLR.wL e ω)).a Y.st.k) Y := by
    rw [hkk]
    exact hM
  have hG := (LR.minv_gpassF' hV hM').1
  have hK : QULk.KindInv (max 1 ((FPar.ofReg (F3 P q).par).gl ((FPar.ofReg (F3 P q).par).a k)))
      (gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) Y) :=
    QULk.kindInv_cpass _ Y _ (QULp.kind_runL hp hL hW k hk)
  have hcell : ∀ c, ((gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) Y).st.part.cell c).card ≤
      max 1 ((FPar.ofReg (F3 P q).par).gl ((FPar.ofReg (F3 P q).par).a k)) := by
    show ∀ c, (Y.st.part.cell c).card ≤ _
    rw [hpart]
    exact QULp.cellCard_reg _ (QULh.cells_loc hW hk) (QULp.cellLen_loc hW hp.amono k)
  have hb : ((F3 P q).Pr γ (QPLR.wL e ω)).b Y.st.k = aT (k + 2) := by
    rw [hkk]
    show aT (1 + k + 1) = aT (k + 2)
    rw [show 1 + k + 1 = k + 2 by omega]
  have hceil : ⌈((F3 P q).Pr γ (QPLR.wL e ω)).Cph *
      ((((F3 P q).Pr γ (QPLR.wL e ω)).b Y.st.k : ℕ) : ℝ)⌉₊ = 183 * aT (k + 2) := by
    rw [hb]
    show ⌈(183 : ℝ) * ((aT (k + 2) : ℕ) : ℝ)⌉₊ = 183 * aT (k + 2)
    rw [show (183 : ℝ) * ((aT (k + 2) : ℕ) : ℝ) = ((183 * aT (k + 2) : ℕ) : ℝ) by push_cast; ring]
    exact Nat.ceil_natCast _
  have hC : 1 ≤ ⌈((F3 P q).Pr γ (QPLR.wL e ω)).Cph *
      ((((F3 P q).Pr γ (QPLR.wL e ω)).b Y.st.k : ℕ) : ℝ)⌉₊ := by
    rw [hceil]
    have := aT_pos (k + 2)
    omega
  have h1 := QULk.allDiam_of hG hK hcell le_rfl hC
  refine QULk.allDiam_mono h1 ?_
  rw [hceil, gl_F3 P q k]
  exact post_num k

/-- **Every atom of the local COMPLETED state after the pass of clock `k ≤ j + 1` has diameter at most
`762 a_{k+1}`** (the same roster as the formal state after the pass, QULh's `sameRoster_loc`). -/
theorem allDiam_postC
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) {k : ℕ} (hk : k ≤ j + 1) :
    QLPass.AllDiam (762 * aT (k + 1))
      (FC.wPassC par' (WT (F3 P q) par' γ (QPLR.wL e ω))
        (runT (F3 P q) par' γ L (QPLR.wL e ω) (maskL e r) (decH r.1) k)) := by
  obtain ⟨e'⟩ := (QULh.sameRoster_loc (par' := par') (e := e) (r := r) (ω := ω) hL k).2
  exact QULk.allDiam_of_rIso e' (allDiam_postL P q hL hW hk)

/-- **The reach of ATOMS of `Km k` in `Kg k` on the local formal state after the pass of clock `k ≤ j`**, at
QULk's families with QULq's gate depth `gdB` (`QUFinP.KmB`, `KgB`), every `c_p ≥ 762`, every `r0`, every row
witness (any `L`), every coupling of the range. -/
theorem reachAtom_B (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 762 ≤ cp)
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) {k : ℕ} (hk : k < j + 1) :
    ReachAtom (QUFinP.KmB P q cp r0 L e j k) (QUFinP.KgB P q cp r0 L e j k)
      (gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (LR.fRun ((F3 P q).Pr γ (QPLR.wL e ω)) ((F3 P q).D L)
        (F3 P q).par ((F3 P q).n γ) (maskL e r) (QPLR.wL e ω) 0 ((F3 P q).plus L) (decH r.1) k)) :=
  ReachAtom.of_diam (QULk.reachMargin r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L e j k)
    (QULk.allDiam_mono (allDiam_postL P q (QXFinal.legal_X P.densityBound hγ) hW (by omega))
      (Nat.mul_le_mul_right _ hcp))

end F3

end QULr

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QULr
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.FH PX.RS PX.RP I1JPass
open QPConstEx QXFinal3 QPRun QPT1Def QPT1Price QPRLT1

theorem gl_F3g (P : DisorderLaw) (q : Par) (k : ℕ) :
    (FPar.ofReg (F3g Crec P q).par).gl ((FPar.ofReg (F3g Crec P q).par).a k) = 216 * aT (k + 1) := by
  show ⌊(216 : ℝ) * ((aT (k + 1) : ℕ) : ℝ)⌋₊ = 216 * aT (k + 1)
  rw [show (216 : ℝ) * ((aT (k + 1) : ℕ) : ℝ) = ((216 * aT (k + 1) : ℕ) : ℝ) by push_cast; ring]
  exact Nat.floor_natCast _

end QULr
namespace QULr
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.FH PX.RS PX.RP I1JPass
open QPConstEx QXFinal3 QPRun QPT1Def QPT1Price QPRLT1
variable (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
  {Kc : Count.Consts} {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
  {μ : ℤ → Bool} {j : ℕ}

theorem allDiam_postLg
    (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) {k : ℕ} (hk : k ≤ j + 1) :
    QLPass.AllDiam (762 * aT (k + 1))
      (gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω)) (LR.fRun ((F3g Crec P q).Pr γ (QPLR.wL e ω)) ((F3g Crec P q).D L)
        (F3g Crec P q).par ((F3g Crec P q).n γ) (maskL e r) (QPLR.wL e ω) 0 ((F3g Crec P q).plus L) (decH r.1) k)) := by
  have hp := QULk.lrParHyp_F3g P q γ hL (QPLR.wL e ω)
  obtain ⟨hM, hpart, hkk⟩ := QULh.minv_runL hL hW k hk
  set Y := LR.fRun ((F3g Crec P q).Pr γ (QPLR.wL e ω)) ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ) (maskL e r)
    (QPLR.wL e ω) 0 ((F3g Crec P q).plus L) (decH r.1) k
  have hV : ((F3g Crec P q).Pr γ (QPLR.wL e ω)).Valid :=
    PX.SJ.withRq_valid (F3g Crec P q).bp ((F3g Crec P q).P γ) (QPLR.wL e ω) 0 hL.valid
  have hM' : LR.MInv ((F3g Crec P q).Pr γ (QPLR.wL e ω)) (((F3g Crec P q).Pr γ (QPLR.wL e ω)).a Y.st.k) Y := by
    rw [hkk]
    exact hM
  have hG := (LR.minv_gpassF' hV hM').1
  have hK : QULk.KindInv (max 1 ((FPar.ofReg (F3g Crec P q).par).gl ((FPar.ofReg (F3g Crec P q).par).a k)))
      (gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω)) Y) :=
    QULk.kindInv_cpass _ Y _ (QULp.kind_runL hp hL hW k hk)
  have hcell : ∀ c, ((gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω)) Y).st.part.cell c).card ≤
      max 1 ((FPar.ofReg (F3g Crec P q).par).gl ((FPar.ofReg (F3g Crec P q).par).a k)) := by
    show ∀ c, (Y.st.part.cell c).card ≤ _
    rw [hpart]
    exact QULp.cellCard_reg _ (QULh.cells_loc hW hk) (QULp.cellLen_loc hW hp.amono k)
  have hb : ((F3g Crec P q).Pr γ (QPLR.wL e ω)).b Y.st.k = aT (k + 2) := by
    rw [hkk]
    show aT (1 + k + 1) = aT (k + 2)
    rw [show 1 + k + 1 = k + 2 by omega]
  have hceil : ⌈((F3g Crec P q).Pr γ (QPLR.wL e ω)).Cph *
      ((((F3g Crec P q).Pr γ (QPLR.wL e ω)).b Y.st.k : ℕ) : ℝ)⌉₊ = 183 * aT (k + 2) := by
    rw [hb]
    show ⌈(183 : ℝ) * ((aT (k + 2) : ℕ) : ℝ)⌉₊ = 183 * aT (k + 2)
    rw [show (183 : ℝ) * ((aT (k + 2) : ℕ) : ℝ) = ((183 * aT (k + 2) : ℕ) : ℝ) by push_cast; ring]
    exact Nat.ceil_natCast _
  have hC : 1 ≤ ⌈((F3g Crec P q).Pr γ (QPLR.wL e ω)).Cph *
      ((((F3g Crec P q).Pr γ (QPLR.wL e ω)).b Y.st.k : ℕ) : ℝ)⌉₊ := by
    rw [hceil]
    have := aT_pos (k + 2)
    omega
  have h1 := QULk.allDiam_of hG hK hcell le_rfl hC
  refine QULk.allDiam_mono h1 ?_
  rw [hceil, (gl_F3g (Crec := Crec)) P q k]
  exact post_num k

theorem reachAtom_Bg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 762 ≤ cp)
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) {k : ℕ} (hk : k < j + 1) :
    ReachAtom (QUFinP.KmBg Crec P q cp r0 L e j k) (QUFinP.KgBg Crec P q cp r0 L e j k)
      (gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω)) (LR.fRun ((F3g Crec P q).Pr γ (QPLR.wL e ω)) ((F3g Crec P q).D L)
        (F3g Crec P q).par ((F3g Crec P q).n γ) (maskL e r) (QPLR.wL e ω) 0 ((F3g Crec P q).plus L) (decH r.1) k)) :=
  ReachAtom.of_diam (QULk.reachMargin r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L e j k)
    (QULk.allDiam_mono (allDiam_postLg P q (QXFinal.legal_X P.densityBound hγ) hW (by omega))
      (Nat.mul_le_mul_right _ hcp))

end QULr
