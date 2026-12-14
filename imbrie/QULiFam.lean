import imbrie.QULiRun
import imbrie.QULcL0
import imbrie.QULdR
import imbrie.QPRun
import imbrie.QLRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QULiFam · `iv`, `mid` and the local clocks of every row witness, for any box families (worker QULi)

Round of 2026-12-07 20:00, item 3, row `QULi`. Log: `QU_LI_log.md`.

* `LocStepR` (the local step, QULf's F3: the shape QULh delivers), `RqT1` (the windows), `FamOK` (what RLV
  reads of the families: `Km ⊆ clip (Qiv e)`, nesting, the guard margin, `K 0 ⊆ resBox e`); every family
  with these (QULd's, QULk's) is allowed: nothing depends on the depth functions.
* **`ivmid_fam`**: on positive volume, `iv` at every clock `≤ j + 1`, `mid` and the local clock at every
  clock `< j + 1` of every row witness, from the witness's clocks, `LocStepR`, `RqT1` and `LegalRunHyp`.
  The start values are QULc's (`QULcH0.iv0_T1`, `L ≥ 1`): no hypothesis.
* `T1RunsPos` (`QULdR.T1RunsDR` on positive volume, at any families) and `t1RunsPos_of`.
* `famOK_QULd` (QULd's `KT`, `KmT`), and the refutation of `QULdR.T1RunsDR` as typed (`not_t1RunsDR`,
  `not_remaining3LDR`: QULc's `L = 0` witness, `QULcL0.iv_false`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULi

open ImbrieModel PX PX.RS QPRun QLRun QPT1Def QPT1Price QPRLT1

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-! ## 1. The hypotheses -/

/-- **The local step** (QULf's F3: the local clock at `k` needs the two-run comparison below `k`): at a
row witness on positive volume, the local clock at `k < j + 1` from the witness's clocks, the local
clocks below `k`, `iv` at the clocks `≤ k` and `mid` at the clocks `< k` (the exact clauses of
`QULdR.T1RunsDR`). -/
def LocStepR (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop :=
  ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
    (∀ k' < j + 1, QULb.CClockFR par' (WT F par' γ ω) (F.D L) ω 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H (K L e j) (Km L e j) k') →
    (∀ k' < k, QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      (K L e j) (Km L e j) k') →
    (∀ k' ≤ k, LocEq (K L e j k')
      (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k')
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k')) →
    (∀ k' < k, LocEq (Km L e j k')
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k'))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k'))) →
    QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      (K L e j) (Km L e j) k

/-- **The windows**: at every clock `k < j + 1` of a row witness on positive volume, a record of the
witness's formal state booked inside `Km k` reads the same window factor `rq` as its partner in the local
formal state (RLV's `ValSt.rq` between the two formal runs; the two runs read `rq = r_{Q_g}` at the two
samples `ω` and `wL e ω`). -/
def RqT1 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop :=
  ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
    RqAt (F.Pr γ ω) (F.Pr γ (QPLR.wL e ω)) (Km L e j k) (K L e j k)
      (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k)
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k)

/-- **What RLV reads of the box families** (no depth function): the value boxes lie in `clip L (Qiv e)`,
`Km k ⊆ K k ⊇ … `, `K (k+1) ⊆ Km k`, the guard margin of `QUGSep`, and `K 0` inside `resBox e` (QULc's
start values). -/
structure FamOK (F : RuleFam) (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop where
  KQ : ∀ L e j k, Km L e j k ⊆ clip L (Qiv e)
  mK : ∀ L e j k, Km L e j k ⊆ K L e j k
  Km1 : ∀ L e j k, K L e j (k + 1) ⊆ Km L e j k
  margin : ∀ L e j k, QUGSep.Margin (K L e j (k + 1)) (Km L e j k) (QUGSep.gk F.par k)
  K0 : ∀ L e j, ∀ x ∈ K L e j 0, ((x : ℕ) : ℤ) ∈ resBox e

/-! ## 2. The induction at every row witness -/

/-- **`iv`, `mid` and the local clocks of every row witness on positive volume**, for any families with
`FamOK`, from `LegalRunHyp`, the witness's clocks (`w`), the local step and the windows. The start
values are QULc's `QULcH0.iv0_T1`. -/
theorem ivmid_fam {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)} (hK : FamOK F K Km)
    (hw : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
      QULb.CClockFR par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
        (K L e j) (Km L e j) k)
    (hl : LocStepR F par' γ K Km) (hrq : RqT1 F par' γ K Km) :
    ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
      (∀ k ≤ j + 1, LocEq (K L e j k)
        (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k)
        (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
          (decH r.1) k)) ∧
      (∀ k < j + 1, LocEq (Km L e j k)
        (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k))
        (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
          (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))) ∧
      (∀ k < j + 1, QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
        (K L e j) (Km L e j) k) :=
  fun L e r ω H μ j hW hL0 =>
    ivmid_row hL hW (hK.KQ L e j) (hK.mK L e j) (hK.Km1 L e j) (fun k _ => hK.margin L e j k)
      (hw L e r ω H μ j hW hL0)
      (fun k hk hlc hiv hmid => hl L e r ω H μ j hW hL0 k hk (hw L e r ω H μ j hW hL0) hlc hiv hmid)
      (hrq L e r ω H μ j hW hL0) (QULcH0.iv0_T1 hW hL0 (hK.K0 L e j))

/-- **`QULdR.T1RunsDR` on positive volume, at any families** (`L = 0` excluded: there the clause `iv` is
false, QULc's F1). -/
structure T1RunsPos (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop where
  w : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
    QULb.CClockFR par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
      (K L e j) (Km L e j) k
  l : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
    QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      (K L e j) (Km L e j) k
  iv : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k ≤ j + 1,
    LocEq (K L e j k)
      (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k)
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k)
  mid : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
    LocEq (Km L e j k)
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))

/-- **`T1RunsPos` from the witness's clocks, the local step and the windows** (any families with
`FamOK`, `LegalRunHyp`). -/
theorem t1RunsPos_of {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)} (hK : FamOK F K Km)
    (hw : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
      QULb.CClockFR par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
        (K L e j) (Km L e j) k)
    (hl : LocStepR F par' γ K Km) (hrq : RqT1 F par' γ K Km) : T1RunsPos F par' γ K Km :=
  ⟨hw, fun L e r ω H μ j hW hL0 => (ivmid_fam hL hK hw hl hrq L e r ω H μ j hW hL0).2.2,
    fun L e r ω H μ j hW hL0 => (ivmid_fam hL hK hw hl hrq L e r ω H μ j hW hL0).1,
    fun L e r ω H μ j hW hL0 => (ivmid_fam hL hK hw hl hrq L e r ω H μ j hW hL0).2.1⟩

/-! ## 3. QULd's families; `T1RunsDR` as typed is false -/

/-- **QULd's families satisfy `FamOK`** (every `r0`, `p`, `g`): `KmT_sub_clip`, `famKm_sub`,
`famK_succ_sub`, `margin_fam`, `famK_mem`. -/
theorem famOK_QULd (F : RuleFam) (r0 : ℕ) (p : ℕ → ℕ) :
    FamOK F (QULd.KT r0 p (QUGSep.gk F.par)) (QULd.KmT r0 p (QUGSep.gk F.par)) :=
  ⟨fun L e j k => QULd.KmT_sub_clip r0 p _ L e j k,
    fun _ e _ k => QULd.famKm_sub (resBox e) r0 p _ k,
    fun _ e _ k => QULd.famK_succ_sub (resBox e) r0 p _ k,
    fun _ e _ k => QULd.margin_fam (resBox e) r0 p _ k,
    fun _ e _ _ hx => QULd.famK_mem (resBox e) r0 p _ hx⟩

/-- **`QULdR.T1RunsDR` is false as typed**, for every family, `par'`, `γ`, `r0`, `p`: its clause `iv`
at `L = 0`, clock `0`, is refuted by QULc's witness (`QULcL0.iv_false`: the boundary bond `J_{−1}` is a
bare atom of empty support at `L = 0`, which `wL e ω` sets to `0`). -/
theorem not_t1RunsDR (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (r0 : ℕ) (p : ℕ → ℕ) :
    ¬ QULd.T1RunsDR F par' γ r0 p :=
  fun h => QULcL0.iv_false F par' γ _ h.iv

/-- **`QULdR.Remaining3LDR` is unsatisfiable** (its `S_pos` puts `γb / 2` in range, where `t1runs` asks
the false `T1RunsDR`). -/
theorem not_remaining3LDR (P : DisorderLaw) (q : QXFinal3.Par) (cp r0 D0 : ℕ) :
    ¬ QULd.Remaining3LDR P q cp r0 D0 :=
  fun h => not_t1RunsDR _ _ _ _ _ (h.t1runs _ (QULcL0.inRange_half P q h.S_pos))

end QULi
