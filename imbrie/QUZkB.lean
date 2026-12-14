import imbrie.QUZjRowIn
import imbrie.QUZkGen
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QLRun
import imbrie.QUZfDefs
import imbrie.QPConstExGeom
import imbrie.QXFinal3

/-! # QUZkB · the joint induction at QULq's gate depth `gdB`, no residual; QUZx's `RowIn` and E1 at every
point of `Dr` with no `agree` input

Log `imbrie/QU_ZK_log.md` §2. At `gdB` (QULq: `gdA + 186 a_{k+1}` from clock `1` on) the agreement box is
QULk's own `Kg` (`QUFinP.KgB`): the windows at `(KgB k, KB k)` are QULq's `rqT1s_Kg_F3B` (clock `0` by depth,
`QUFinP.deepKgB0`), the wide margin is `QULq.wide_F3B`, and the atom reach of `KmB k` in `KgB k` is the pass
increment `c_p a_{k+1} ≥ 762 a_{k+1}`. So the induction closes for `833 ≤ c_p ≤ 4000`.

* **`ivmidZ_F3B`**: `iv`, `mid`, `LClockZ`, the agreement on `KgB k` and `ZC` along the local run, at a row
  witness on positive volume, `γ` in range; no hypothesis beyond these;
* **`rowIn_F3B_wit`**: QUZx's `RowIn` at `F3`/`gdB` with every field discharged (`agree` from
  `ivmidZ_F3B`, `recD` from QUZj's Lemma N);
* **`zc_run_dom_F3B`**: E1 (`ZC (KB k)` along the local run at every point `x ∈ Dr`, `ZC (KmB k)` after
  every pass) with no `agree` input;
* gdA vs gdB: `kgB_sub_kgA` (`KgB k ⊆ KgA k`, every clock), so an agreement on `KgA` gives one on `KgB`
  (`agreeB_of_agreeA`); the reverse inclusion fails as soon as the two boxes differ (`KgB (k+1)` is
  `186 a_{k+2}` sites deeper on each side). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZi

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP PX.FH I1WRun QPRun QPT1Price
  QPRLT1 QLRun QUZ QPConstEx QXFinal3

variable {L : ℕ}

section B
variable (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}
  {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **`KgB k ⊆ KgA k`** at every clock (`dKg` at `gdA` is at most `dKg` at `gdB`). -/
theorem kgB_sub_kgA {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) (L : ℕ) (e : CD.Key) (j k : ℕ) :
    QUFinP.KgB P q cp r0 L e j k ⊆ KgA P q cp r0 L e j k := by
  apply QULd.inner_anti
  rcases k with _ | k
  · exact le_rfl
  · have e1 : QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA (k + 1) =
        12358 * QULk.ST k + 12571 * aT (k + 1) + 3 := QULk.dKg_succ_A hcp' hr0 k
    have e2 : QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB (k + 1) =
        12358 * QULk.ST k + 12571 * aT (k + 1) + 3 + 186 * aT (k + 2) := QULq.dKg_succ_B hcp' hr0 k
    rw [e1, e2]
    omega

/-- **An agreement on `KgA` gives the agreement on `KgB`** (`LocEq` is antitone in the box). -/
theorem agreeB_of_agreeA {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) {k : ℕ} {Y Y' : GState L}
    (h : LocEq (KgA P q cp r0 L e j k) Y Y') : LocEq (QUFinP.KgB P q cp r0 L e j k) Y Y' :=
  QPLR.locEq_mono h (kgB_sub_kgA P q hcp' hr0 L e j k)

/-- **The windows at `(KgB k, KB k)` at every clock `k < j + 1`**, every `par'` (QUFinP's `rqB` without
`par' = q.par1`). -/
theorem rqKgB (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (hL0 : 0 < L) (k : ℕ) (hk : k < j + 1) :
    QULi.RqAt ((F3 P q).Pr γ ω) ((F3 P q).Pr γ (QPLR.wL e ω)) (QUFinP.KgB P q cp r0 L e j k)
      (QUFinP.KB P q cp r0 L e j k) (QULi.fW (F3 P q) γ L ω μ H k) (QULi.fL (F3 P q) γ L e r ω k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · exact QULi.rqAt_of_winBox ω (QULi.winBoxAt_zero
      (QULi.book_wit (QXFinal.legal_X P.densityBound hγ) hW)
      (QUFinP.deepKgB0 (P := P) (q := q) (cp := cp) (r0 := r0) (γ := γ) L e j))
  · exact QULq.rqT1s_Kg_F3B P q hγ hcp' hr0 L e r ω H μ j hW hL0 k hk hk1

/-- **Item 5 at `gdB` with no residual**: at a row witness of `F3` on positive volume, `833 ≤ c_p ≤ 4000`,
`r0 ≤ 481`, `γ` in range: `iv` (`KB`), `mid` (`KmB`), the local zone clocks, the agreement after the pass on
`KgB k` (E2 item 5, QUZx's `RowIn.agree`), and `ZC (KB k)` along the local completed run. -/
theorem ivmidZ_F3B (hγ : (F3 P q).InRange γ) (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (hL0 : 0 < L)
    {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) :
    (∀ k ≤ j + 1, LocEq (QUFinP.KB P q cp r0 L e j k) (QULi.fW (F3 P q) γ L ω μ H k)
      (QULi.fL (F3 P q) γ L e r ω k)) ∧
    (∀ k < j + 1, LocEq (QUFinP.KmB P q cp r0 L e j k)
      (I1JPass.gpassF ((F3 P q).Pr γ ω) (QULi.fW (F3 P q) γ L ω μ H k))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (QULi.fL (F3 P q) γ L e r ω k))) ∧
    (∀ k < j + 1, LClockZ (F3 P q) par' γ L e r ω (QUFinP.KB P q cp r0 L e j) (QUFinP.KmB P q cp r0 L e j)
      (QUFinP.KB P q cp r0 L e j) (QUFinP.KB P q cp r0 L e j) (QUFinP.KmB P q cp r0 L e j)
      (QUFinP.KmB P q cp r0 L e j) k) ∧
    (∀ k < j + 1, LocEq (QUFinP.KgB P q cp r0 L e j k)
      (I1JPass.gpassF ((F3 P q).Pr γ ω) (QULi.fW (F3 P q) γ L ω μ H k))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (QULi.fL (F3 P q) γ L e r ω k))) ∧
    (∀ k ≤ j + 1, ZC (QUFinP.KB P q cp r0 L e j k)
      (QUGCbStmt.runLD (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) k)) :=
  ivmidZ_g P q QULq.gdB (QXFinal.legal_X P.densityBound hγ) hW hL0 hcp (QULq.gd_le_gdB P q γ)
    (QUFinP.hSm_B P q γ hcp' hr0 L e j (QPLR.wL e ω)) (QUFinP.KgB P q cp r0 L e j)
    (fun k => QULk.wideMargin r0 _ _ QULq.gdB L e j (QULq.wide_F3B hcp' hr0 k))
    (fun k x hx y h1 h2 => by
      have hp : 762 * aT (k + 1) ≤ QULd.pF cp k := Nat.mul_le_mul_right _ (by omega)
      exact QULk.reachMargin r0 _ _ _ L e j k x hx y (by omega) (by omega))
    (fun k hk => rqKgB P q hγ hcp' hr0 hW hL0 k hk)

/-- **QUZx's `RowIn` at `F3`/`gdB` with every field discharged** (`agree` from `ivmidZ_F3B`). -/
theorem rowIn_F3B_wit (hγ : (F3 P q).InRange γ) (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (hL0 : 0 < L)
    {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) :
    QUZx.RowIn (F3 P q) par' γ L e r ω H μ j (QUFinP.KB P q cp r0 L e j) (QUFinP.KmB P q cp r0 L e j)
      (QUFinP.KgB P q cp r0 L e j) (QUFinP.KgB P q cp r0 L e j) (fun k => 617 * aT (k + 1))
      (fun k => 348 * aT (k + 1)) (fun k => 833 * aT (k + 1)) (j + 1) :=
  rowIn_F3B' P q (QXFinal.legal_X P.densityBound hγ) hγ hcp hW le_rfl
    (fun k hk => (ivmidZ_F3B P q hγ hW hL0 hcp hcp' hr0).2.2.2.1 k hk)

/-- **E1 at every point of `Dr` at `F3`/`gdB`, with no `agree` input** (QUZx's `zc_run_dom` fed by
`rowIn_F3B_wit`): `ZC (KB k)` along the local run at `x` (rule `F.D L`) at every clock `k ≤ j + 1` and
`ZC (KmB k)` after every pass `k < j + 1`. -/
theorem zc_run_dom_F3B (hγ : (F3 P q).InRange γ) (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (hL0 : 0 < L)
    {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) {x : coords e → ℝ}
    (hx : x ∈ Dr (F3 P q) par' γ L e r) :
    (∀ k ≤ j + 1, ZC (QUFinP.KB P q cp r0 L e j k)
      (QUGCbStmt.runLD (F3 P q) par' γ L e r ((F3 P q).D L) x k)) ∧
      (∀ k < j + 1, ZC (QUFinP.KmB P q cp r0 L e j k)
        ⟨QUGCdStmt.passD (F3 P q) par' γ L e r ((F3 P q).D L) x k,
          (QUGCbStmt.runLD (F3 P q) par' γ L e r ((F3 P q).D L) x k).F,
          (QUGCbStmt.runLD (F3 P q) par' γ L e r ((F3 P q).D L) x k).gt⟩) :=
  QUZx.zc_run_dom (QXFinal.legal_X P.densityBound hγ) hW (I1HistAdm.ofReg_mono _) hL0
    (rowIn_F3B_wit P q hγ hW hL0 hcp hcp' hr0) hx

end B

end QUZi

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QUZi
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP PX.FH I1WRun QPRun QPT1Price
  QPRLT1 QLRun QUZ QPConstEx QXFinal3
variable {L : ℕ}
variable (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}
  {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

theorem rqKgBg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) (hL0 : 0 < L) (k : ℕ) (hk : k < j + 1) :
    QULi.RqAt ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).Pr γ (QPLR.wL e ω)) (QUFinP.KgBg Crec P q cp r0 L e j k)
      (QUFinP.KBg Crec P q cp r0 L e j k) (QULi.fW (F3g Crec P q) γ L ω μ H k) (QULi.fL (F3g Crec P q) γ L e r ω k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · exact QULi.rqAt_of_winBox ω (QULi.winBoxAt_zero
      (QULi.book_wit (QXFinal.legal_X P.densityBound hγ) hW)
      (QUFinP.deepKgB0g (Crec := Crec) (P := P) (q := q) (cp := cp) (r0 := r0) (γ := γ) L e j))
  · exact QULq.rqT1s_Kg_F3Bg P q hγ hcp' hr0 L e r ω H μ j hW hL0 k hk hk1

theorem ivmidZ_F3Bg (hγ : (F3g Crec P q).InRange γ) (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) (hL0 : 0 < L)
    {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) :
    (∀ k ≤ j + 1, LocEq (QUFinP.KBg Crec P q cp r0 L e j k) (QULi.fW (F3g Crec P q) γ L ω μ H k)
      (QULi.fL (F3g Crec P q) γ L e r ω k)) ∧
    (∀ k < j + 1, LocEq (QUFinP.KmBg Crec P q cp r0 L e j k)
      (I1JPass.gpassF ((F3g Crec P q).Pr γ ω) (QULi.fW (F3g Crec P q) γ L ω μ H k))
      (I1JPass.gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω)) (QULi.fL (F3g Crec P q) γ L e r ω k))) ∧
    (∀ k < j + 1, LClockZ (F3g Crec P q) par' γ L e r ω (QUFinP.KBg Crec P q cp r0 L e j) (QUFinP.KmBg Crec P q cp r0 L e j)
      (QUFinP.KBg Crec P q cp r0 L e j) (QUFinP.KBg Crec P q cp r0 L e j) (QUFinP.KmBg Crec P q cp r0 L e j)
      (QUFinP.KmBg Crec P q cp r0 L e j) k) ∧
    (∀ k < j + 1, LocEq (QUFinP.KgBg Crec P q cp r0 L e j k)
      (I1JPass.gpassF ((F3g Crec P q).Pr γ ω) (QULi.fW (F3g Crec P q) γ L ω μ H k))
      (I1JPass.gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω)) (QULi.fL (F3g Crec P q) γ L e r ω k))) ∧
    (∀ k ≤ j + 1, ZC (QUFinP.KBg Crec P q cp r0 L e j k)
      (QUGCbStmt.runLD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) k)) :=
  ivmidZ_gg P q QULq.gdB (QXFinal.legal_X P.densityBound hγ) hW hL0 hcp (QULq.gd_le_gdBg (Crec := Crec) P q γ)
    (QUFinP.hSm_Bg (Crec := Crec) P q γ hcp' hr0 L e j (QPLR.wL e ω)) (QUFinP.KgBg Crec P q cp r0 L e j)
    (fun k => QULk.wideMargin r0 _ _ QULq.gdB L e j (QULq.wide_F3B hcp' hr0 k))
    (fun k x hx y h1 h2 => by
      have hp : 762 * aT (k + 1) ≤ QULd.pF cp k := Nat.mul_le_mul_right _ (by omega)
      exact QULk.reachMargin r0 _ _ _ L e j k x hx y (by omega) (by omega))
    (fun k hk => rqKgBg P q hγ hcp' hr0 hW hL0 k hk)

theorem rowIn_F3B_witg (hγ : (F3g Crec P q).InRange γ) (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) (hL0 : 0 < L)
    {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) :
    QUZx.RowIn (F3g Crec P q) par' γ L e r ω H μ j (QUFinP.KBg Crec P q cp r0 L e j) (QUFinP.KmBg Crec P q cp r0 L e j)
      (QUFinP.KgBg Crec P q cp r0 L e j) (QUFinP.KgBg Crec P q cp r0 L e j) (fun k => 617 * aT (k + 1))
      (fun k => 348 * aT (k + 1)) (fun k => 833 * aT (k + 1)) (j + 1) :=
  rowIn_F3B'g P q (QXFinal.legal_X P.densityBound hγ) hγ hcp hW le_rfl
    (fun k hk => (ivmidZ_F3Bg P q hγ hW hL0 hcp hcp' hr0).2.2.2.1 k hk)

theorem zc_run_dom_F3Bg (hγ : (F3g Crec P q).InRange γ) (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) (hL0 : 0 < L)
    {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) {x : coords e → ℝ}
    (hx : x ∈ Dr (F3g Crec P q) par' γ L e r) :
    (∀ k ≤ j + 1, ZC (QUFinP.KBg Crec P q cp r0 L e j k)
      (QUGCbStmt.runLD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k)) ∧
      (∀ k < j + 1, ZC (QUFinP.KmBg Crec P q cp r0 L e j k)
        ⟨QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k,
          (QUGCbStmt.runLD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k).F,
          (QUGCbStmt.runLD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k).gt⟩) :=
  QUZx.zc_run_dom (QXFinal.legal_X P.densityBound hγ) hW (I1HistAdm.ofReg_mono _) hL0
    (rowIn_F3B_witg P q hγ hW hL0 hcp hcp' hr0) hx

end QUZi
