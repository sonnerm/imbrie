import imbrie.QUDom
import imbrie.QULrFin
import imbrie.QPRun
import imbrie.QPRaise
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.I1RLDefs
import imbrie.QLRun
import imbrie.QXFinal3

/-! # QUDomLoc · `QCDom.WitAgree` at `F3 P qStar`: what root locality gives, what is left (block D1)

Round of 2026-12-08, worker `QUCore`, block D1 (`UP_BRIEF2.md`). Log: `QU_FINQ_log.md` §5.

At a witness `ω` of a row (witness history `H`, mask `μ`, principal clock `j`), on positive volume:

* **`t1RunsWRp_of_opIn`**: QULm's `T1RunsWRp` at QULk's families at gate depth `gdB` (`KB`, `KmB` at
  `c_p = 4000`, `r0 = 0`) from the two operator clauses (QULr's route: `t1ResBA_of_opIn`, `t1RunsKLp_BA`;
  the witness clocks `QULk.w_F3g`; the margins).
* **`locEq_wit_loc`**: hence root locality's two-run theorem (`QULm.T1RunsWRp.two`,
  `QULb.TwoRunsR.midLoc`): after the completed pass of every clock `k ≤ j`, the witness's COMPLETED run and
  the local COMPLETED run are `LocEq` on `KmB … k` (same names, same metadata, same operators inside the
  box). No transport from the formal runs is left to do: `midLoc` is already stated for `FC.wRunC`, and
  `QCDom.zOwn` is that state (`QUDom.zOwn_eq`).
* `CanonLow`: the two inputs that root locality does NOT give, per witness and clock `k < j`:
  (R1) a stage `j'` of the canonical run with the tested births of clock `k` in its log and
  `passZ F γ ω L j'` `LocEq` on `KmB … k` to the witness's completed pass state at clock `k` (the witness's
  run along its admissible history against the canonical run of the rule: GF's pass identity and the
  identification of the witness history with the canonical one);
  (R3) `QUDom.LowPendIn`: the low pending records of the own local state near the tested guards lie in
  `KmB … k`.
* **`witAgree_qStar`**: `QCDom.WitAgree (F3 P qStar) qStar.par1 γ L e n r` from the two operator clauses and
  `CanonLow`. At `L = 0` there is no witness.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPRaise QPT1Def

namespace QUDom
open QPT1Price QPRLT1 QPRLK I1RLDefs
  QLRun QXFinal3

section Star
variable {P : DisorderLaw} {γ : ℝ}

/-- **QULm's `T1RunsWRp` at QULk's families (gate depth `gdB`, `c_p = 4000`, `r0 = 0`) from the two operator
clauses.** -/
theorem t1RunsWRp_of_opIn (hγ : (F3 P QUConst.qStar).InRange γ)
    (opIn : ∀ L e r x N, QUFinP.LocRead P γ L e r x N → ∀ t < N,
      QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L) x t)
    (opInF : ∀ L e r ω H μ j,
      RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
        QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
          (QPT2Moment.sample (coords e) ω) t) :
    QULm.T1RunsWRp (F3 P QUConst.qStar) QUConst.qStar.par1 γ (QUFinP.KB P QUConst.qStar 4000 0)
      (QUFinP.KmB P QUConst.qStar 4000 0) := by
  have hres := QULr.t1ResBA_of_opIn hγ opIn opInF
  have hT := QULr.t1RunsKLp_BA hγ (by norm_num) (by norm_num) (by norm_num) hres.supp
    (QULr.postPassRA_of_out hγ (by norm_num) hres.out)
  exact ⟨fun L e r ω H μ j hW _ => ⟨QULk.KmT_sub_KT 0 _ _ QULq.gdB L e j,
      QULk.KT_succ_sub_KmT 0 _ _ QULq.gdB L e j,
      QULk.w_F3g P QUConst.qStar (by norm_num) (QXFinal.legal_X P.densityBound hγ) 0
        (QULq.gd_le_gdB P QUConst.qStar γ) L e r ω H μ j hW⟩,
    fun L e r ω H μ j hW hL0 => ⟨QULk.KmT_sub_KT 0 _ _ QULq.gdB L e j,
      QULk.KT_succ_sub_KmT 0 _ _ QULq.gdB L e j, hT.l L e r ω H μ j hW hL0⟩,
    hT.iv, hT.mid, fun L e r ω H μ j _ _ k _ => QULk.margin 0 _ _ QULq.gdB L e j k⟩

/-- **Root locality between the two COMPLETED runs after the pass of clock `k ≤ j`**, on `KmB … k`, at a
row witness on positive volume, from the two operator clauses. -/
theorem locEq_wit_loc (hγ : (F3 P QUConst.qStar).InRange γ)
    (opIn : ∀ L e r x N, QUFinP.LocRead P γ L e r x N → ∀ t < N,
      QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L) x t)
    (opInF : ∀ L e r ω H μ j,
      RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
        QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
          (QPT2Moment.sample (coords e) ω) t)
    {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j) (hL : 0 < L) {k : ℕ}
    (hk : k < j + 1) :
    LocEq (QUFinP.KmB P QUConst.qStar 4000 0 L e j k)
      (FC.wPassC QUConst.qStar.par1 (WT (F3 P QUConst.qStar) QUConst.qStar.par1 γ ω)
        (FC.wRunC QUConst.qStar.par1 (WT (F3 P QUConst.qStar) QUConst.qStar.par1 γ ω)
          ((F3 P QUConst.qStar).D L) ω 0
          (FC.fstartY ((F3 P QUConst.qStar).Pr γ ω) ((F3 P QUConst.qStar).n γ) μ ω 0 L
            ((F3 P QUConst.qStar).plus L)) I1Geom.reg0 H k))
      (FC.wPassC QUConst.qStar.par1
        (WT (F3 P QUConst.qStar) QUConst.qStar.par1 γ (QPLR.wL e ω))
        (FC.wRunC QUConst.qStar.par1 (WT (F3 P QUConst.qStar) QUConst.qStar.par1 γ (QPLR.wL e ω))
          ((F3 P QUConst.qStar).D L) (QPLR.wL e ω) 0
          (FC.fstartY ((F3 P QUConst.qStar).Pr γ (QPLR.wL e ω)) ((F3 P QUConst.qStar).n γ)
            (maskL e r) (QPLR.wL e ω) 0 L ((F3 P QUConst.qStar).plus L)) I1Geom.reg0 (decH r.1) k)) :=
  (QULm.T1RunsWRp.two (QXFinal.legal_X P.densityBound hγ) (t1RunsWRp_of_opIn hγ opIn opInF) hW
    hL).midLoc k hk

/-- **What root locality does not give** (per witness of a row and clock `k < j`): (R1) a stage `j'` of
the canonical run with the tested births of clock `k` in its log and `passZ … j'` `LocEq` on `KmB … k` to
the witness's completed pass state at clock `k`; (R3) the low pending records of the own local state near
the tested guards lie in `KmB … k`. -/
def CanonLow (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey'') : Prop :=
  ∀ (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool) (j : ℕ),
    RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 ω H μ j → ∀ k < j, ∃ j' : ℕ,
      (∀ b ∈ QCDom.testedAt (F3 P QUConst.qStar) γ L e r k,
        b ∈ births ((F3 P QUConst.qStar).logAt γ ω L (j' + 1))) ∧
      LocEq (QUFinP.KmB P QUConst.qStar 4000 0 L e j k)
        (passZ (F3 P QUConst.qStar) γ ω L j')
        (FC.wPassC QUConst.qStar.par1 (WT (F3 P QUConst.qStar) QUConst.qStar.par1 γ ω)
          (FC.wRunC QUConst.qStar.par1 (WT (F3 P QUConst.qStar) QUConst.qStar.par1 γ ω)
            ((F3 P QUConst.qStar).D L) ω 0
            (FC.fstartY ((F3 P QUConst.qStar).Pr γ ω) ((F3 P QUConst.qStar).n γ) μ ω 0 L
              ((F3 P QUConst.qStar).plus L)) I1Geom.reg0 H k)) ∧
      LowPendIn ((F3 P QUConst.qStar).Pr γ (ofBox e (QPT2Moment.sample (coords e) ω)))
        (QCDom.zOwn (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r
          (QPT2Moment.sample (coords e) ω) k)
        (QCDom.testedAt (F3 P QUConst.qStar) γ L e r k)
        (QUFinP.KmB P QUConst.qStar 4000 0 L e j k)

/-- **`QCDom.WitAgree` at `F3 P qStar` from the two operator clauses and `CanonLow`.** -/
theorem witAgree_qStar (hγ : (F3 P QUConst.qStar).InRange γ)
    (opIn : ∀ L e r x N, QUFinP.LocRead P γ L e r x N → ∀ t < N,
      QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L) x t)
    (opInF : ∀ L e r ω H μ j,
      RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
        QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
          (QPT2Moment.sample (coords e) ω) t)
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (hL : 0 < L) (hc : CanonLow P γ L e r) :
    QCDom.WitAgree (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r := by
  refine ⟨fun ω hω k hk => ?_⟩
  obtain ⟨hu, H, μ, hA, hμ, hB, j, hj, hkey, hm, -⟩ := hω
  have hW : RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 ω H μ j :=
    ⟨hu, hA, hμ, hB, hj, hkey, hm⟩
  have hjo : jOf (F3 P QUConst.qStar).par e = j :=
    QUSur.jOf_wit (QXFinal.legal_X P.densityBound hγ) hW
  have hkj : k < j := by rw [← hjo]; exact hk
  obtain ⟨j', hsub, hcan, hlow⟩ := hc ω H μ j hW k hkj
  have hloc := locEq_wit_loc hγ opIn opInF hW hL (Nat.lt_succ_of_lt hkj)
  have hag := locEq_canon_own (r := r) hcan hloc
  refine ⟨j', hsub, ?_, pendAgree_of_locEq hag hlow⟩
  obtain ⟨e', -⟩ := hag
  exact e'.k_eq

end Star

end QUDom
