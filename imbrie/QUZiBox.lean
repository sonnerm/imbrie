import imbrie.QUZiLoc
import imbrie.QULkBox
import imbrie.QULdF3
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPConstExGeom
import imbrie.QXFinal3

/-! # QUZiBox · E1 at QULk's families: `Km ⊆ Kg`, the pass budget, `FamZ` (block `QUZi` of D2)

Plan `imbrie/QU_PLAN_COLLAR.md` §4 E1, §1 V5; QUZp1's per-stage budget (log `QU_ZP1_log.md` §0); log
`imbrie/QU_ZI_log.md`.

* `km_sub_kg`: `KmT k ⊆ KgT k` for QULk's families (what `QUZ.gateOne_loc` needs at `V = Km k`): by the
  definition of the depths (`dKm = dKg + p`), any `p`;
* `reach_KT`: the `R`-neighbourhood of `KmT k` lies in `KT k` when `dK k + R ≤ dKm k` (the per-stage pass
  budget of QUZp1, gate slack included);
* `famZ_QULk`: QUZi's `FamZ` at QULk's families from the per-stage budget; `famZ_QULk_p`: the same when
  `R k ≤ p k` (no gate slack used);
* `famZ_F3`: at `F3` (`p = pF cp`, `gk = gk parT`, cells `cellB`), atoms `617 a_{k+1}`, selected records
  `Dr k ≤ 348 a_{k+1}` (hypothesis: the plan's Lemma N figure), `cp ≥ 833`: `FamZ` with `R k = 833 a_{k+1}`.
  For `617 ≤ cp < 833` the budget needs the gate slack (`reach_KT`; QUZp1's numbers, not formalised). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZi

open MBL ImbrieModel PX PX.PW PX.RS PX.RP
open QPRun QPT1Def

variable {L : ℕ}

section Fam
variable (r0 : ℕ) (p g gd : ℕ → ℕ) (L : ℕ) (e : CD.Key) (j : ℕ)

/-- **Item 2, first half: `Km k ⊆ Kg k` for QULk's families** (any `r0`, `p`, `g`, `gd`). -/
theorem km_sub_kg (k : ℕ) : QULk.KmT r0 p g gd L e j k ⊆ QULk.KgT r0 p g gd L e j k :=
  QULk.KmT_sub_KgT r0 p g gd L e j k

/-- **The pass budget at QULk's families**: if `dK k + R ≤ dKm k`, every site within `R` of `KmT k` lies
in `KT k`. -/
theorem reach_KT {k R : ℕ} (hb : QULk.dK r0 p g gd k + R ≤ QULk.dKm r0 p g gd k) :
    ∀ y ∈ QULk.KmT r0 p g gd L e j k, ∀ z : Fin L, z.val ≤ y.val + R → y.val ≤ z.val + R →
      z ∈ QULk.KT r0 p g gd L e j k := fun y hy z h1 h2 =>
  QULd.pass_inner (resBox e) (QULk.dK r0 p g gd k) R y (QULd.inner_anti hb hy) z h1 h2

/-- **`FamZ` at QULk's families** from the per-stage budget `dK k + R k ≤ dKm k` and the two overhang
inequalities. -/
theorem famZ_QULk {Dk C Dr R : ℕ → ℕ} (hR1 : ∀ k, Dk k + C k ≤ R k) (hR2 : ∀ k, Dr k + 1 + C k ≤ R k)
    (hb : ∀ k, QULk.dK r0 p g gd k + R k ≤ QULk.dKm r0 p g gd k) :
    FamZ (QULk.KT r0 p g gd L e j) (QULk.KmT r0 p g gd L e j) Dk C Dr g R :=
  ⟨hR1, hR2, fun k => reach_KT r0 p g gd L e j (hb k), QULk.KT_succ_sub_KmT r0 p g gd L e j,
    QULk.margin r0 p g gd L e j⟩

/-- **`FamZ` at QULk's families when the pass increment `p k` alone covers the overhang.** -/
theorem famZ_QULk_p {Dk C Dr R : ℕ → ℕ} (hR1 : ∀ k, Dk k + C k ≤ R k)
    (hR2 : ∀ k, Dr k + 1 + C k ≤ R k) (hp : ∀ k, R k ≤ p k) :
    FamZ (QULk.KT r0 p g gd L e j) (QULk.KmT r0 p g gd L e j) Dk C Dr g R :=
  famZ_QULk r0 p g gd L e j hR1 hR2 fun k => by
    have := QULk.dK_le_dKg r0 p g gd k
    unfold QULk.dKm
    have := hp k
    omega

end Fam

section F3
open QPConstEx QXFinal3

/-- **`FamZ` at `F3` and QULk's families** (any gate depth `gd`, `r0`), pass increment `pF cp` with
`833 ≤ cp`: atoms of diameter `617 a_{k+1}` (`QULp.allDiam_complL`), cells `cellB` (`≤ 216 a_{k+1}`),
selected records `Dr k ≤ 348 a_{k+1}`, overhang `R k = 833 a_{k+1}`. -/
theorem famZ_F3 (P : DisorderLaw) (q : Par) {cp r0 : ℕ} (gd : ℕ → ℕ) (hcp : 833 ≤ cp) (L : ℕ)
    (e : CD.Key) (j : ℕ) {Dr : ℕ → ℕ} (hDr : ∀ k, Dr k ≤ 348 * aT (k + 1)) :
    FamZ (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gd L e j)
      (QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gd L e j)
      (fun k => 617 * aT (k + 1)) (cellB (F3 P q)) Dr (QUGSep.gk (F3 P q).par)
      (fun k => 833 * aT (k + 1)) := by
  have hC : ∀ k, cellB (F3 P q) k ≤ 216 * aT (k + 1) := fun k =>
    (cellB_le (F3 P q) k).trans (le_of_eq (QULd.gk_parT k))
  have ha : ∀ k, 1 ≤ aT (k + 1) := fun k => aT_pos (k + 1)
  refine famZ_QULk_p r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gd L e j (fun k => ?_) (fun k => ?_)
    (fun k => ?_)
  · have := hC k
    omega
  · have := hC k
    have := hDr k
    have := ha k
    omega
  · unfold QULd.pF
    exact Nat.mul_le_mul_right _ hcp

end F3

end QUZi

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QUZi
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.RS PX.RP
open QPRun QPT1Def
variable {L : ℕ}
open QPConstEx QXFinal3

theorem famZ_F3g (P : DisorderLaw) (q : Par) {cp r0 : ℕ} (gd : ℕ → ℕ) (hcp : 833 ≤ cp) (L : ℕ)
    (e : CD.Key) (j : ℕ) {Dr : ℕ → ℕ} (hDr : ∀ k, Dr k ≤ 348 * aT (k + 1)) :
    FamZ (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gd L e j)
      (QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gd L e j)
      (fun k => 617 * aT (k + 1)) (cellB (F3g Crec P q)) Dr (QUGSep.gk (F3g Crec P q).par)
      (fun k => 833 * aT (k + 1)) := by
  have hC : ∀ k, cellB (F3g Crec P q) k ≤ 216 * aT (k + 1) := fun k =>
    (cellB_le (F3g Crec P q) k).trans (le_of_eq (QULd.gk_parT k))
  have ha : ∀ k, 1 ≤ aT (k + 1) := fun k => aT_pos (k + 1)
  refine famZ_QULk_p r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gd L e j (fun k => ?_) (fun k => ?_)
    (fun k => ?_)
  · have := hC k
    omega
  · have := hC k
    have := hDr k
    have := ha k
    omega
  · unfold QULd.pF
    exact Nat.mul_le_mul_right _ hcp

end QUZi
