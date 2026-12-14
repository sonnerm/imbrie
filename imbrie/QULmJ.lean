import imbrie.QULmFin
import imbrie.QULjF3
import imbrie.QPRun
import imbrie.QXFinal3
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QULmJ · QULj's results against the positive-volume structures (worker QULm)

Round of 2026-12-07 20:00 (extra worker), item 3. Log: `QU_LM_log.md` §0 M1, §3. Imports `QULjF3`
(QULj's file, built in the library at 20:37; it may still change).

* **The first drafts are refuted at `F3`** (QULj's ghost birth at `L = 1`, `QULj.not_bvol_pos_F3`):
  `not_gateRestp_F3`, `not_gateRestDp_F3`, `not_t1LocWRp_F3`, **`not_remaining3LSRp`**,
  **`not_remaining3LDRp`**. The final structures `Remaining3LSRc`, `Remaining3LDRc` (and the `g` forms)
  do not contain `bvol`.
* **`PrinRestDpC` at `F3` from QULj's proved fields**: `diam0` (`QULj.diam0_F3`, `D0 ≥ 40`), `selFin`
  (`QULj.selFin_F3`); only `ctxC` stays (`prinRestDpC_F3`). QULj's `QULjBox.ctxBox` (not built at 20:50)
  is `ctxC` up to unfolding `boxG`, `ctxG`; it would close it. Hence `t1_of_DRj`: QUFinR's Type I field
  from `T1RunsDRp` and `ctxC` alone. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QXFinal3

namespace QULm

open QPT1Def QPT1Price QPRLT1

variable (P : DisorderLaw) (q : Par)

/-! ## 1. The first drafts with `bvol` are refuted at `F3` -/

theorem not_gateRestDp_F3 {γ : ℝ} (hγ : (F3 P q).InRange γ) : ¬ GateRestDp (F3 P q) q.par1 γ :=
  fun G => QULj.not_bvol_pos_F3 P q hγ fun L e r ω H μ j hL hW => G.bvol L e r ω H μ j hW hL

theorem not_gateRestp_F3 {γ : ℝ} (hγ : (F3 P q).InRange γ)
    (Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : ¬ GateRestp (F3 P q) q.par1 γ Km :=
  fun G => QULj.not_bvol_pos_F3 P q hγ fun L e r ω H μ j hL hW β hβ hbox =>
    (G.loc L e r ω H μ j hW hL β hβ hbox).1

theorem not_t1LocWRp_F3 {γ : ℝ} (hγ : (F3 P q).InRange γ) : ¬ T1LocWRp (F3 P q) q.par1 γ := by
  rintro ⟨K, Km, -, -, hG⟩
  exact not_gateRestp_F3 P q hγ Km hG

/-- **The first draft `Remaining3LSRp` is unsatisfiable** (QULj's ghost birth, through `GateRestp`). -/
theorem not_remaining3LSRp : ¬ Remaining3LSRp P q := fun h =>
  not_t1LocWRp_F3 P q (QULcL0.inRange_half P q h.S_pos) (h.t1locW _ (QULcL0.inRange_half P q h.S_pos))

/-- **The first draft `Remaining3LDRp` is unsatisfiable** (QULj's ghost birth, through `GateRestDp`). -/
theorem not_remaining3LDRp (cp r0 D0 : ℕ) : ¬ Remaining3LDRp P q cp r0 D0 := fun h =>
  not_gateRestDp_F3 P q (QULcL0.inRange_half P q h.S_pos) (h.gate _ (QULcL0.inRange_half P q h.S_pos))

/-! ## 2. `PrinRestDpC` at `F3` from QULj's proved fields -/

/-- **The clipped-box context clause at `F3`** (the field `ctxC` of `PrinRestDpC`, written out). -/
def CtxC (γ : ℝ) : Prop :=
  ∀ L e n r ω H μ j, RowWit (F3 P q) q.par1 γ L e r ω H μ j → 0 < L →
    ∀ i, IsPrin (F3 P q) γ ω e n (runT (F3 P q) q.par1 γ L ω μ H j).Y.st
        (runT (F3 P q) q.par1 γ L ω μ H j).F i →
      boxOf 0 L (PP.preimage
          (runL (F3 P q) q.par1 γ L e r (QPT2Moment.sample (coords e) ω) (jOf (F3 P q).par e)).F.cells
          (ivOf ((runT (F3 P q) q.par1 γ L ω μ H j).Y.st.part.phys
            ((runT (F3 P q) q.par1 γ L ω μ H j).Y.st.ord.entry i).book))
          (12 * ((F3 P q).Pr γ ω).a (runT (F3 P q) q.par1 γ L ω μ H j).Y.st.k))
          (reach (F3 P q).bp ((F3 P q).Pr γ ω) (runT (F3 P q) q.par1 γ L ω μ H j).Y.st.k + 1) =
        boxOf 0 L (PP.preimage (runT (F3 P q) q.par1 γ L ω μ H j).F.cells
          (ivOf ((runT (F3 P q) q.par1 γ L ω μ H j).Y.st.part.phys
            ((runT (F3 P q) q.par1 γ L ω μ H j).Y.st.ord.entry i).book))
          (12 * ((F3 P q).Pr γ ω).a (runT (F3 P q) q.par1 γ L ω μ H j).Y.st.k))
          (reach (F3 P q).bp ((F3 P q).Pr γ ω) (runT (F3 P q) q.par1 γ L ω μ H j).Y.st.k + 1)

/-- **`PrinRestDpC` at `F3`** from QULj's `diam0_F3`, `selFin_F3` and the clipped-box context. -/
theorem prinRestDpC_F3 {γ : ℝ} (hγ : (F3 P q).InRange γ) {D0 : ℕ} (hD : 40 ≤ D0) (hctx : CtxC P q γ) :
    PrinRestDpC (F3 P q) q.par1 γ D0 :=
  ⟨fun L e r ω H μ hW _ => QULj.diam0_F3 P q γ hD L e r ω H μ hW,
    fun L e r ω H μ j hW _ => QULj.selFin_F3 P q hγ L e r ω H μ j hW, hctx⟩

/-- **QUFinR's Type I field at QULd's families from `T1RunsDRp` and the clipped-box context alone**
(`D0 = 40`, `r0 ≤ 441`, `c_p ≤ 4000`). -/
theorem t1_of_DRj {cp r0 : ℕ} (hcp : cp ≤ 4000) (hr0 : r0 ≤ 441)
    (hT : ∀ γ, (F3 P q).InRange γ → T1RunsDRp (F3 P q) q.par1 γ r0 (QULd.pF cp))
    (hctx : ∀ γ, (F3 P q).InRange γ → CtxC P q γ) :
    ∀ γ, (F3 P q).InRange γ →
      QPRLK.PrinLocT1'' (F3 P q) q.par1 γ ∧ QPRLVGate.GateLocT1 (F3 P q) q.par1 γ :=
  t1_of_DRc P q (D0 := 40) hcp (by omega) hT fun γ hγ => prinRestDpC_F3 P q hγ le_rfl (hctx γ hγ)

end QULm

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QULm
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
open QPT1Def QPT1Price QPRLT1
variable (P : DisorderLaw) (q : Par)

def CtxCg (γ : ℝ) : Prop :=
  ∀ L e n r ω H μ j, RowWit (F3g Crec P q) q.par1 γ L e r ω H μ j → 0 < L →
    ∀ i, IsPrin (F3g Crec P q) γ ω e n (runT (F3g Crec P q) q.par1 γ L ω μ H j).Y.st
        (runT (F3g Crec P q) q.par1 γ L ω μ H j).F i →
      boxOf 0 L (PP.preimage
          (runL (F3g Crec P q) q.par1 γ L e r (QPT2Moment.sample (coords e) ω) (jOf (F3g Crec P q).par e)).F.cells
          (ivOf ((runT (F3g Crec P q) q.par1 γ L ω μ H j).Y.st.part.phys
            ((runT (F3g Crec P q) q.par1 γ L ω μ H j).Y.st.ord.entry i).book))
          (12 * ((F3g Crec P q).Pr γ ω).a (runT (F3g Crec P q) q.par1 γ L ω μ H j).Y.st.k))
          (reach (F3g Crec P q).bp ((F3g Crec P q).Pr γ ω) (runT (F3g Crec P q) q.par1 γ L ω μ H j).Y.st.k + 1) =
        boxOf 0 L (PP.preimage (runT (F3g Crec P q) q.par1 γ L ω μ H j).F.cells
          (ivOf ((runT (F3g Crec P q) q.par1 γ L ω μ H j).Y.st.part.phys
            ((runT (F3g Crec P q) q.par1 γ L ω μ H j).Y.st.ord.entry i).book))
          (12 * ((F3g Crec P q).Pr γ ω).a (runT (F3g Crec P q) q.par1 γ L ω μ H j).Y.st.k))
          (reach (F3g Crec P q).bp ((F3g Crec P q).Pr γ ω) (runT (F3g Crec P q) q.par1 γ L ω μ H j).Y.st.k + 1)

end QULm
