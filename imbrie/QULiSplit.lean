import imbrie.QULiFam
import imbrie.QPRun
import imbrie.QLRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QXFinal3

/-! # QULiSplit · the joint induction with the local clock split into its pass and the rest (worker QULi)

Round of 2026-12-07 20:00, item 3, row `QULi`. Log: `QU_LI_log.md`.

QULh's LH3 (`QU_LH_log.md`): the field `rest` of the local clock at `k` needs the agreement of the two runs
AFTER the pass of clock `k`, while the local PASS of clock `k` does not. So the local clock is supplied in two
steps:

* `LocPassR`: the local pass at `k` (`QPLR.PassC`, the field `pass` of `QULb.CClockGR`) from the witness's
  clocks, the local clocks below `k`, `iv` at the clocks `≤ k`, `mid` at the clocks `< k`;
* `LocRestR`: the local clock at `k` from the same, the local pass at `k`, and `mid` at the clocks `≤ k`
  (clock `k` included).

`mid k` needs only the two passes of clock `k` (`mid_pass`), so the induction runs: `pass k` → `mid k` →
local clock `k` → `iv (k+1)` (`ivmid_row2`, `ivmid_fam2`, `t1RunsPos_of2`, `t1RunsPos_F3_split`). Either
shape (`LocStepR`, or `LocPassR` + `LocRestR`) gives `T1RunsPos`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULi

open ImbrieModel PX PX.RS QPRun QLRun QPT1Def QPT1Price QPRLT1

variable {L : ℕ} {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- The pass of the local run at clock `k` (the type of the field `pass` of `QULb.CClockGR`). -/
abbrev LPass (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (ω : Disorder) (K Km : ℕ → Finset (Fin L)) (k : ℕ) : Prop :=
  QPLR.PassC par' (WT F par' γ (QPLR.wL e ω)) (K k) (Km k)
    (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) k)
    (QPLR.fZ (WT F par' γ (QPLR.wL e ω)) (F.D L)
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) k)

/-- **`mid` at clock `k` from the two passes of clock `k` only** (no other field of the local clock). -/
theorem mid_pass {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key} {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    {K Km : ℕ → Finset (Fin L)} (hmK : ∀ k, Km k ⊆ K k) {k : ℕ}
    (hwp : QPLR.PassC par' (WT F par' γ ω) (K k) (Km k)
      (FC.wRunC par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
        I1Geom.reg0 H k)
      (QPLR.fZ (WT F par' γ ω) (F.D L) (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) I1Geom.reg0 H k))
    (hlp : LPass F par' γ L e r ω K Km k)
    (hrq : RqAt (F.Pr γ ω) (F.Pr γ (QPLR.wL e ω)) (Km k) (K k) (fW F γ L ω μ H k) (fL F γ L e r ω k))
    (hiv : LocEq (K k) (fW F γ L ω μ H k) (fL F γ L e r ω k)) :
    LocEq (Km k) (I1JPass.gpassF (F.Pr γ ω) (fW F γ L ω μ H k))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (fL F γ L e r ω k)) :=
  midStep (sameMeta_Pr F γ ω (QPLR.wL e ω)) (hmK k) hwp.nearF hlp.nearF
    ⟨sameVal_Pr F γ ω (QPLR.wL e ω), (supp_wit hL hW k).1, hwp.val.asup', hlp.val.asup',
      hwp.val.clos', hlp.val.clos', hrq⟩ hiv

/-- **The joint strong induction with the local clock split** (pass, then the rest with `mid` at the
clock itself). -/
theorem ivmid_row2 {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key} {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    {K Km : ℕ → Finset (Fin L)} (hKQ : ∀ k, Km k ⊆ clip L (Qiv e)) (hmK : ∀ k, Km k ⊆ K k)
    (hKm : ∀ k, K (k + 1) ⊆ Km k)
    (hmg : ∀ k < j + 1, QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k))
    (hw : ∀ k < j + 1, WClock F par' γ L ω μ H K Km k)
    (hlp : ∀ k < j + 1, (∀ k' < k, LClock F par' γ L e r ω K Km k') →
      (∀ k' ≤ k, LocEq (K k') (fW F γ L ω μ H k') (fL F γ L e r ω k')) →
      (∀ k' < k, LocEq (Km k') (I1JPass.gpassF (F.Pr γ ω) (fW F γ L ω μ H k'))
        (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (fL F γ L e r ω k'))) →
      LPass F par' γ L e r ω K Km k)
    (hlr : ∀ k < j + 1, (∀ k' < k, LClock F par' γ L e r ω K Km k') →
      LPass F par' γ L e r ω K Km k →
      (∀ k' ≤ k, LocEq (K k') (fW F γ L ω μ H k') (fL F γ L e r ω k')) →
      (∀ k' ≤ k, LocEq (Km k') (I1JPass.gpassF (F.Pr γ ω) (fW F γ L ω μ H k'))
        (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (fL F γ L e r ω k'))) →
      LClock F par' γ L e r ω K Km k)
    (hrq : ∀ k < j + 1,
      RqAt (F.Pr γ ω) (F.Pr γ (QPLR.wL e ω)) (Km k) (K k) (fW F γ L ω μ H k) (fL F γ L e r ω k))
    (h0 : LocEq (K 0) (fW F γ L ω μ H 0) (fL F γ L e r ω 0)) :
    (∀ k ≤ j + 1, LocEq (K k) (fW F γ L ω μ H k) (fL F γ L e r ω k)) ∧
      (∀ k < j + 1, LocEq (Km k) (I1JPass.gpassF (F.Pr γ ω) (fW F γ L ω μ H k))
        (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (fL F γ L e r ω k))) ∧
      (∀ k < j + 1, LClock F par' γ L e r ω K Km k) := by
  have key : ∀ n, n ≤ j + 1 →
      (∀ k ≤ n, LocEq (K k) (fW F γ L ω μ H k) (fL F γ L e r ω k)) ∧
      (∀ k < n, LocEq (Km k) (I1JPass.gpassF (F.Pr γ ω) (fW F γ L ω μ H k))
        (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (fL F γ L e r ω k))) ∧
      (∀ k < n, LClock F par' γ L e r ω K Km k) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun k hk => ?_, fun k hk => absurd hk (Nat.not_lt_zero _),
        fun k hk => absurd hk (Nat.not_lt_zero _)⟩
      obtain rfl : k = 0 := by omega
      exact h0
    | succ n ih =>
      intro hn
      obtain ⟨hiv, hmid, hlc⟩ := ih (by omega)
      have hn' : n < j + 1 := by omega
      have lpn := hlp n hn' hlc hiv hmid
      have midn := mid_pass hL hW hmK (hw n hn').pass lpn (hrq n hn') (hiv n le_rfl)
      have hmid' : ∀ k ≤ n, LocEq (Km k) (I1JPass.gpassF (F.Pr γ ω) (fW F γ L ω μ H k))
          (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (fL F γ L e r ω k)) := by
        intro k hk
        rcases Nat.lt_or_ge k n with h | h
        · exact hmid k h
        · obtain rfl : k = n := by omega
          exact midn
      have lcn : LClock F par' γ L e r ω K Km n := hlr n hn' hlc lpn hiv hmid'
      have ivn := iv_row hL hW hKQ hmK hKm hn' (hmg n hn') (hw n hn') lcn (hrq n hn') (hiv n le_rfl)
      refine ⟨fun k hk => ?_, fun k hk => hmid' k (by omega), fun k hk => ?_⟩
      · rcases Nat.lt_or_ge k (n + 1) with h | h
        · exact hiv k (by omega)
        · obtain rfl : k = n + 1 := by omega
          exact ivn
      · rcases Nat.lt_or_ge k n with h | h
        · exact hlc k h
        · obtain rfl : k = n := by omega
          exact lcn
  exact key (j + 1) le_rfl

/-- **The local pass from the comparison below `k`** (the gate-dependent part of the local clock, QULf's F3). -/
def LocPassR (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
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
    QPLR.PassC par' (WT F par' γ (QPLR.wL e ω)) (K L e j k) (Km L e j k)
      (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k)
      (QPLR.fZ (WT F par' γ (QPLR.wL e ω)) (F.D L)
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k)

/-- **The local clock from its pass and the comparison up to `k`** (`mid` at `k` itself included: QULh's LH3). -/
def LocRestR (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop :=
  ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
    (∀ k' < j + 1, QULb.CClockFR par' (WT F par' γ ω) (F.D L) ω 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H (K L e j) (Km L e j) k') →
    (∀ k' < k, QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      (K L e j) (Km L e j) k') →
    QPLR.PassC par' (WT F par' γ (QPLR.wL e ω)) (K L e j k) (Km L e j k)
      (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k)
      (QPLR.fZ (WT F par' γ (QPLR.wL e ω)) (F.D L)
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k) →
    (∀ k' ≤ k, LocEq (K L e j k')
      (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k')
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k')) →
    (∀ k' ≤ k, LocEq (Km L e j k')
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k'))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k'))) →
    QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      (K L e j) (Km L e j) k

/-- **`T1RunsPos` from the split form** of the local clock (`LocPassR` + `LocRestR`), the witness's clocks
and the windows (any families with `FamOK`, `LegalRunHyp`; start values from `QULcH0.iv0_T1`). -/
theorem ivmid_fam2 {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)} (hK : FamOK F K Km)
    (hw : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
      QULb.CClockFR par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
        (K L e j) (Km L e j) k)
    (hlp : LocPassR F par' γ K Km) (hlr : LocRestR F par' γ K Km) (hrq : RqT1 F par' γ K Km) :
    T1RunsPos F par' γ K Km := by
  have h := fun L e r ω H μ j (hW : RowWit F par' γ L e r ω H μ j) (hL0 : 0 < L) =>
    ivmid_row2 hL hW (hK.KQ L e j) (hK.mK L e j) (hK.Km1 L e j) (fun k _ => hK.margin L e j k)
      (hw L e r ω H μ j hW hL0)
      (fun k hk hlc hiv hmid => hlp L e r ω H μ j hW hL0 k hk (hw L e r ω H μ j hW hL0) hlc hiv hmid)
      (fun k hk hlc hpass hiv hmid =>
        hlr L e r ω H μ j hW hL0 k hk (hw L e r ω H μ j hW hL0) hlc hpass hiv hmid)
      (hrq L e r ω H μ j hW hL0) (QULcH0.iv0_T1 hW hL0 (hK.K0 L e j))
  exact ⟨hw, fun L e r ω H μ j hW hL0 => (h L e r ω H μ j hW hL0).2.2,
    fun L e r ω H μ j hW hL0 => (h L e r ω H μ j hW hL0).1,
    fun L e r ω H μ j hW hL0 => (h L e r ω H μ j hW hL0).2.1⟩

open QXFinal3 in
/-- **At `F3`, any families with `FamOK`, the split form.** -/
theorem t1RunsPos_F3_split (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ)
    {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)} (hK : FamOK (F3 P q) K Km)
    (hw : ∀ L e r ω H μ j, RowWit (F3 P q) q.par1 γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
      QULb.CClockFR q.par1 (WT (F3 P q) q.par1 γ ω) ((F3 P q).D L) ω 0
        (FC.fstartY ((F3 P q).Pr γ ω) ((F3 P q).n γ) μ ω 0 L ((F3 P q).plus L)) H (K L e j) (Km L e j) k)
    (hlp : LocPassR (F3 P q) q.par1 γ K Km) (hlr : LocRestR (F3 P q) q.par1 γ K Km)
    (hrq : RqT1 (F3 P q) q.par1 γ K Km) : T1RunsPos (F3 P q) q.par1 γ K Km :=
  ivmid_fam2 (QXFinal.legal_X P.densityBound hγ) hK hw hlp hlr hrq

end QULi

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QULi
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open ImbrieModel PX QPT1Def QPRLT1
open QXFinal3 in

theorem t1RunsPos_F3_splitg (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)} (hK : FamOK (F3g Crec P q) K Km)
    (hw : ∀ L e r ω H μ j, RowWit (F3g Crec P q) q.par1 γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
      QULb.CClockFR q.par1 (WT (F3g Crec P q) q.par1 γ ω) ((F3g Crec P q).D L) ω 0
        (FC.fstartY ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).n γ) μ ω 0 L ((F3g Crec P q).plus L)) H (K L e j) (Km L e j) k)
    (hlp : LocPassR (F3g Crec P q) q.par1 γ K Km) (hlr : LocRestR (F3g Crec P q) q.par1 γ K Km)
    (hrq : RqT1 (F3g Crec P q) q.par1 γ K Km) : T1RunsPos (F3g Crec P q) q.par1 γ K Km :=
  ivmid_fam2 (QXFinal.legal_X P.densityBound hγ) hK hw hlp hlr hrq

end QULi
