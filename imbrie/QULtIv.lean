import imbrie.QULtDiam
import imbrie.QLPass
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPRLT2
import imbrie.QLRun
import imbrie.QPConstExT2
import imbrie.QPConstExFam
import imbrie.QXFinal3

/-! # QULtIv · RLV between the full and the class formal run of Type II, jointly with the class clocks
(worker QULt)

Round of 2026-12-07 22:25 (extra worker); log `QU_LT_log.md`.

The Type II port of QULi's joint induction (`QULi.ivmid_row`). The second run is the canonical completed run
at ANY sample `ω'` and mask `μ'` along the restriction `H' = rHY … j |_Q` of the actual history (the class
run of a record is the case `ω' = ext (QuC e) ω`, `μ' = maskFn (Qu e) c`, `Q = QIv e`, `QULg.maskFn_eq_mask`).
On the full side every input of RLV's step is PROVED from one margin per clock (`QULg`: the full run is its
own formal run after `stripW`, its history is admissible): `NearOK`, the formal supports before and after
the pass (`osupF`, `suppMidF`), `InterOK`, `AsgSt` of the formal state. The history inputs (`QULi.hist_wit`
for Type I) hold at every clock here, since `H'` IS the restriction (`restrict_restrict`); RLV's `StepSt2R`
is QULb's Type II pair `stepSt2R_rlvAdm`. What is read of the second run: its clocks (`QULb.CClockGR`:
`nearF`, `val.asup'`, `val.clos'`, `interF`, `rest.st'`), and the windows (`QULi.RqAt`).

* `ivStep2`, `midStep2` (one clock), **`ivmid2`** (the joint strong induction: `iv` at every clock `≤ j + 1`,
  `mid` and the second run's clocks at every clock `< j + 1`, from the class STEP, the windows, the start
  values and the full run's margins);
* at `F3`, QULk's families at `gdB`: `ClsStepB` (the Type II twin of `QULi.LocStepR`), `RqT2B` (the windows),
  **`t2RunsNC_of`**, **`t2_rl_F3S`** (the field `t2_rl` from `ClsStepB` and `RqT2B`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULt

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.FH QLPass
open QPRun QPT2Cat QPT2Cover QPT2Code QPRLT2 QLRun

/-! ## 1. Histories -/

theorem restrict_restrict (Q : PP.Iv) (H : FH.Hist) :
    FH.Hist.restrict Q (FH.Hist.restrict Q H) = FH.Hist.restrict Q H := by
  simp only [FH.Hist.restrict, List.filter_filter, Bool.and_self]

theorem restrict_nodup {par : PP.RegParams} {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool}
    {H : FH.Hist} (hA : FH.Adm (FPar.ofReg par) g hard CC.empty H) (Q : PP.Iv) :
    (FH.Hist.restrict Q H).Nodup :=
  (I1HistAdm.adm_of_FH hA).1.2.1.filter _

/-! ## 2. The second run -/

/-- The formal run at the sample `ω'`, mask `μ'`, history `H'` (the class run's formal run). -/
abbrev Z2 (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω' : Disorder) (μ' : ℤ → Bool) (H' : FH.Hist)
    (k : ℕ) : GState L :=
  QPLR.fZ (wpar T F γ ω') (F.D L) (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L))
    I1Geom.reg0 H' k

/-- The clock of the completed run at `ω'`, `μ'`, `H'` (the type of `T2RunsN.cls` at one clock). -/
abbrev C2 (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω' : Disorder) (μ' : ℤ → Bool) (H' : FH.Hist)
    (K Km : ℕ → Finset (Fin L)) (k : ℕ) : Prop :=
  QULb.CClockGR T.fp (wpar T F γ ω') (F.D L) ω' 0
    (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) H' K Km k

/-! ## 3. The full side, from one margin per clock -/

section Full
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}

/-- The full run's formal records are supported on their bookings (before the pass). -/
theorem osupF (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (L j k : ℕ) (hk : k ≤ j) : QULi.OSupp (QULg.ZF T F γ L ω j k) := by
  have hos : ∀ i, MFI.SupportedOn ((QULg.RF T F γ L ω j k).Y.st.part.phys
      ((QULg.RF T F γ L ω j k).Y.st.ord.entry i).book) ((QULg.RF T F γ L ω j k).Y.st.ord.entry i).op :=
    fun i => ((QULg.wf_full hL hϑ hτ hu L j k hk).j2.ord i).1
  rw [← QULg.st_full hL hϑ hτ hu L j k hk] at hos
  exact hos

/-- The full run's formal records after the pass: ordinary on bookings, pending on bases. -/
theorem suppMidF (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ) {ω : Disorder}
    (hu : AJGood.UnitBox ω) (L j k : ℕ) (hk : k ≤ j) :
    QULi.OSupp (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k)) ∧
      QULi.PSupp (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k)) := by
  have hR := QULg.stepRest_full hL hϑ hτ hfp hu L j k hk
  have e0 := congrArg GState.st (QULg.stripW_mid_full hL hϑ hτ hu L j k hk)
  have e : (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k)).st =
      (FC.wPassC T.fp (wpar T F γ ω) (QULg.RF T F γ L ω j k)).st := e0
  have h1 := hR.osup
  have h2 := hR.psup
  rw [← e] at h1 h2
  exact ⟨h1, h2⟩

end Full

/-! ## 4. One clock, and the joint induction -/

section Step
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}

/-- **RLV's `ValSt` between the full and the second formal run at clock `k ≤ j`.** -/
theorem valSt2 (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ) {L : ℕ} {ω ω' : Disorder}
    (hu : AJGood.UnitBox ω) {j : ℕ} {μ' : ℤ → Bool} {H' : FH.Hist} {K Km : ℕ → Finset (Fin L)} {k : ℕ}
    (hkj : k ≤ j) (hclF : QLShell.AllClos (Km k) (K k) (QULg.RF T F γ L ω j k).Y)
    (hl : C2 T F γ L ω' μ' H' K Km k)
    (hrq : QULi.RqAt (wpar T F γ ω).P (wpar T F γ ω').P (Km k) (K k) (QULg.ZF T F γ L ω j k)
      (Z2 T F γ L ω' μ' H' k)) :
    ValSt (wpar T F γ ω).P (wpar T F γ ω').P (Km k) (K k) (QULg.ZF T F γ L ω j k)
      (Z2 T F γ L ω' μ' H' k) :=
  have hw := QULg.cClockG_full (T := T) hL hϑ hτ hfp hu L j k hkj (Kf := K) (Kmf := Km) hclF
  ⟨QULi.sameVal_Pr F γ ω ω', osupF hL hϑ hτ hu L j k hkj, hw.pass.val.asup', hl.pass.val.asup',
    hw.pass.val.clos', hl.pass.val.clos', hrq⟩

/-- **`mid` at clock `k ≤ j`**: `iv` at `k`, the passes of both runs, the window. -/
theorem midStep2 (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ) {L : ℕ} {ω ω' : Disorder}
    (hu : AJGood.UnitBox ω) {j : ℕ} {μ' : ℤ → Bool} {H' : FH.Hist} {K Km : ℕ → Finset (Fin L)}
    (hmK : ∀ k, Km k ⊆ K k) {k : ℕ} (hkj : k ≤ j)
    (hclF : QLShell.AllClos (Km k) (K k) (QULg.RF T F γ L ω j k).Y)
    (hl : C2 T F γ L ω' μ' H' K Km k)
    (hrq : QULi.RqAt (wpar T F γ ω).P (wpar T F γ ω').P (Km k) (K k) (QULg.ZF T F γ L ω j k)
      (Z2 T F γ L ω' μ' H' k))
    (hiv : LocEq (K k) (QULg.ZF T F γ L ω j k) (Z2 T F γ L ω' μ' H' k)) :
    LocEq (Km k) (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k))
      (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k)) :=
  have hw := QULg.cClockG_full (T := T) hL hϑ hτ hfp hu L j k hkj (Kf := K) (Kmf := Km) hclF
  QULi.midStep (QULi.sameMeta_Pr F γ ω ω') (hmK k) hw.pass.nearF hl.pass.nearF
    (valSt2 hL hϑ hτ hfp hu hkj hclF hl hrq) hiv

/-- **`iv` at clock `k + 1`** (`k ≤ j`), the second history being the restriction `rHY … j |_Q`. -/
theorem ivStep2 (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ) {L : ℕ} {ω ω' : Disorder}
    (hu : AJGood.UnitBox ω) {j : ℕ} {Q : PP.Iv} {μ' : ℤ → Bool} {H' : FH.Hist}
    (hH' : H' = FH.Hist.restrict Q (QULg.HF F γ L ω j)) {K Km : ℕ → Finset (Fin L)}
    (hKQ : ∀ k, Km k ⊆ clip L Q) (hmK : ∀ k, Km k ⊆ K k) (hKm : ∀ k, K (k + 1) ⊆ Km k) {k : ℕ}
    (hkj : k ≤ j) (hmg : QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k))
    (hclF : QLShell.AllClos (Km k) (K k) (QULg.RF T F γ L ω j k).Y)
    (hl : C2 T F γ L ω' μ' H' K Km k)
    (hrq : QULi.RqAt (wpar T F γ ω).P (wpar T F γ ω').P (Km k) (K k) (QULg.ZF T F γ L ω j k)
      (Z2 T F γ L ω' μ' H' k))
    (hiv : LocEq (K k) (QULg.ZF T F γ L ω j k) (Z2 T F γ L ω' μ' H' k)) :
    LocEq (K (k + 1)) (QULg.ZF T F γ L ω j (k + 1)) (Z2 T F γ L ω' μ' H' (k + 1)) := by
  subst hH'
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hu L j
  have hw := QULg.cClockG_full (T := T) hL hϑ hτ hfp hu L j k hkj (Kf := K) (Kmf := Km) hclF
  have hH : FH.Hist.before (FH.Hist.restrict Q (QULg.HF F γ L ω j)) (j + 1) =
      FH.Hist.before (FH.Hist.restrict Q (FH.Hist.restrict Q (QULg.HF F γ L ω j))) (j + 1) := by
    rw [restrict_restrict]
  have hk : k < j + 1 := Nat.lt_succ_of_le hkj
  have hsupp := suppMidF (T := T) hL hϑ hτ hfp hu L j k hkj
  exact QULi.ivStep (P := (wpar T F γ ω).P) (P' := (wpar T F γ ω').P) (D := F.D L)
    (a := (FPar.ofReg F.par).a) (Z0 := QULg.Y0F T F γ L ω)
    (Z0' := FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) (x0 := CC.empty)
    (H := QULg.HF F γ L ω j) (H' := FH.Hist.restrict Q (QULg.HF F γ L ω j)) (Q := Q)
    K Km k (hKQ k) (hmK k) (hKm k)
    (fun _ hK' => QULi.trips_nearN hH hk hK')
    (QULi.cellsN hH _ _ (by omega))
    (fun x hx => ⟨(hA.recs x hx).CB, (hA.recs x hx).BS⟩)
    (fun x hx => ⟨(hA.recs x (mem_of_restrict hx)).CB, (hA.recs x (mem_of_restrict hx)).BS⟩)
    (QULi.sameMeta_Pr F γ ω ω') ⟨hw.interF, hl.interF⟩ ⟨hw.pass.nearF, hl.pass.nearF⟩
    (valSt2 hL hϑ hτ hfp hu hkj hclF hl hrq)
    (QULb.stepSt2R_rlvAdm hA (restrict_sorted hA Q) (restrict_nodup hA Q)
      (fun _ h => mem_of_restrict h) (fun r hr r' hr' t => QUGSep.restrict_up Q _ r hr r' hr' t) k hmg
      hsupp.1 hsupp.2 (QULb.AsgStR.of hw.rest.st' (Km k)) hl.rest.st')
    hiv

/-- **The joint strong induction for Type II** (`QULi.ivmid_row`'s twin): from the full run's margins
(`hclF`), the STEP of the second run (`hl`: its clock at `k` from its clocks below `k`, `iv` at the clocks
`≤ k` and `mid` below `k`), the windows (`hrq`) and the start values (`h0`): `iv` at every clock `≤ j + 1`,
`mid` and the second run's clocks at every clock `< j + 1`. Any families with `Km ⊆ clip Q`, nesting and
the guard margin. -/
theorem ivmid2 (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ) {L : ℕ} {ω ω' : Disorder}
    (hu : AJGood.UnitBox ω) {j : ℕ} {Q : PP.Iv} {μ' : ℤ → Bool} {H' : FH.Hist}
    (hH' : H' = FH.Hist.restrict Q (QULg.HF F γ L ω j)) {K Km : ℕ → Finset (Fin L)}
    (hKQ : ∀ k, Km k ⊆ clip L Q) (hmK : ∀ k, Km k ⊆ K k) (hKm : ∀ k, K (k + 1) ⊆ Km k)
    (hmg : ∀ k < j + 1, QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k))
    (hclF : ∀ k < j + 1, QLShell.AllClos (Km k) (K k) (QULg.RF T F γ L ω j k).Y)
    (hl : ∀ k < j + 1, (∀ k' < k, C2 T F γ L ω' μ' H' K Km k') →
      (∀ k' ≤ k, LocEq (K k') (QULg.ZF T F γ L ω j k') (Z2 T F γ L ω' μ' H' k')) →
      (∀ k' < k, LocEq (Km k') (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k'))
        (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k'))) →
      C2 T F γ L ω' μ' H' K Km k)
    (hrq : ∀ k < j + 1, QULi.RqAt (wpar T F γ ω).P (wpar T F γ ω').P (Km k) (K k)
      (QULg.ZF T F γ L ω j k) (Z2 T F γ L ω' μ' H' k))
    (h0 : LocEq (K 0) (QULg.ZF T F γ L ω j 0) (Z2 T F γ L ω' μ' H' 0)) :
    (∀ k ≤ j + 1, LocEq (K k) (QULg.ZF T F γ L ω j k) (Z2 T F γ L ω' μ' H' k)) ∧
      (∀ k < j + 1, LocEq (Km k) (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k))
        (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k))) ∧
      (∀ k < j + 1, C2 T F γ L ω' μ' H' K Km k) := by
  have key : ∀ n, n ≤ j + 1 →
      (∀ k ≤ n, LocEq (K k) (QULg.ZF T F γ L ω j k) (Z2 T F γ L ω' μ' H' k)) ∧
      (∀ k < n, LocEq (Km k) (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k))
        (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k))) ∧
      (∀ k < n, C2 T F γ L ω' μ' H' K Km k) := by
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
      have hnj : n ≤ j := by omega
      have lcn : C2 T F γ L ω' μ' H' K Km n := hl n hn' hlc hiv hmid
      have midn := midStep2 hL hϑ hτ hfp hu hmK hnj (hclF n hn') lcn (hrq n hn') (hiv n le_rfl)
      have ivn := ivStep2 hL hϑ hτ hfp hu hH' hKQ hmK hKm hnj (hmg n hn') (hclF n hn') lcn (hrq n hn')
        (hiv n le_rfl)
      refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
      · rcases Nat.lt_or_ge k (n + 1) with h | h
        · exact hiv k (by omega)
        · obtain rfl : k = n + 1 := by omega
          exact ivn
      · rcases Nat.lt_or_ge k n with h | h
        · exact hmid k h
        · obtain rfl : k = n := by omega
          exact midn
      · rcases Nat.lt_or_ge k n with h | h
        · exact hlc k h
        · obtain rfl : k = n := by omega
          exact lcn
  exact key (j + 1) le_rfl

end Step

/-! ## 5. At `F3`, QULk's families with gate depth `gdB` -/

section F3
open QPConstEx QXFinal3

theorem KmT2_sub_clip (r0 : ℕ) (p g gd : ℕ → ℕ) (L : ℕ) (ω : Disorder) (j : ℕ) (e : CD.Key)
    (c : T2Class) (k : ℕ) : KmT2 r0 p g gd L ω j e c k ⊆ clip L (QIv e) :=
  QULd.inner_sub_clip (fun z hz => by
    simp only [QPT1Def.resBox, Finset.mem_Icc] at hz
    simp only [QIv]
    exact ⟨hz.1, le_max_of_le_right hz.2⟩) _

/-- **The class STEP at QULk's families, gate depth `gdB`** (the Type II twin of `QULi.LocStepR`): at every
capped shell of step `j ≥ 1` and every class with the actual local data, the class run's clock at `k ≤ j`
from the full run's clocks (all proved: `QULg.cClockG_full`), the class clocks below `k`, `iv` at the clocks
`≤ k` and `mid` below `k`. -/
def ClsStepB (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1,
      (∀ k' < j + 1, QUGSep.CClockG T.fp (wpar T F γ ω) (F.D L) ω 0 (QULg.Y0F T F γ L ω)
        (QULg.HF F γ L ω j)
        (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c)
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c) k') →
      (∀ k' < k, C2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
        (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c)
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c) k') →
      (∀ k' ≤ k, LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k')
        (QULg.ZF T F γ L ω j k')
        (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k')) →
      (∀ k' < k, LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k')
        (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k'))
        (I1JPass.gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
          (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k'))) →
      C2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
        (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c)
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c) k

/-- **The windows of the two Type II formal runs** at QULk's families, gate depth `gdB` (the twin of
`QULi.RqT1`): a record booked in `Km k` reads the same window factor on both runs, every clock `k ≤ j`. -/
def RqT2B (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1,
        QULi.RqAt (wpar T F γ ω).P (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
          (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k)
          (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k)
          (QULg.ZF T F γ L ω j k)
          (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k)

/-- **`T2RunsNC` from the class step and the windows** (`617 ≤ c_p ≤ 4000`, `r0 ≤ 481`): the full run's
clocks and margins (diameters, `diamF_F3`), the start values (QULc's `iv0_T2`), and the joint induction
`ivmid2` give `cls`, `iv1`, `mid`. -/
theorem t2RunsNC_of (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    (hcp : 617 ≤ cp) (hl : ClsStepB (T3 P q) (F3 P q) γ r0 cp) (hrq : RqT2B (T3 P q) (F3 P q) γ r0 cp) :
    T2RunsNC (T3 P q) (F3 P q) γ r0 cp := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2of_ϑ_one P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  have key : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (F3 P q) γ ω L j).ord.idx)
      (t : ShellIx (St (F3 P q) γ ω L j).aIdx), 1 ≤ j → CapFail (F3 P q) γ L ω j i t → ∀ c : T2Class,
      LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c →
      (∀ k ≤ j + 1, LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j
          (key (F3 P q) γ ω L j i) c k)
        (QULg.ZF (T3 P q) (F3 P q) γ L ω j k)
        (Z2 (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist k)) ∧
      (∀ k < j + 1, LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j
          (key (F3 P q) γ ω L j i) c k)
        (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ ω).P (QULg.ZF (T3 P q) (F3 P q) γ L ω j k))
        (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P
          (Z2 (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
            (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist k))) ∧
      (∀ k < j + 1, C2 (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
        (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c)
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c) k) := by
    intro L ω j i t hj hf c hc
    have hclF : ∀ k < j + 1, QLShell.AllClos
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k)
        (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k)
        (QULg.RF (T3 P q) (F3 P q) γ L ω j k).Y := by
      intro k _
      have hd := diamF_F3 P q hγ hf k
      have hm : 617 * aT (k + 1) ≤ QULd.pF cp k := Nat.mul_le_mul_right _ hcp
      exact QLPass.allClos_of_diam hd (fun x hx y h1 h2 =>
        QULk.pass _ _ _ _ L _ j k x hx y (h1.trans (by omega)) (h2.trans (by omega)))
    have hfull : ∀ k' < j + 1, QUGSep.CClockG (T3 P q).fp (wpar (T3 P q) (F3 P q) γ ω) ((F3 P q).D L) ω 0
        (QULg.Y0F (T3 P q) (F3 P q) γ L ω) (QULg.HF (F3 P q) γ L ω j)
        (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c)
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c) k' :=
      fun k' hk' => QULg.cClockG_full hL hϑ hτ rfl hf.1 L j k' (Nat.lt_succ_iff.1 hk') (hclF k' hk')
    exact ivmid2 hL hϑ hτ rfl hf.1 (Q := QIv (key (F3 P q) γ ω L j i)) hc.1
      (fun k => KmT2_sub_clip _ _ _ _ L ω j _ c k)
      (fun k => QULk.KmT_sub_KT _ _ _ _ L _ j k) (fun k => QULk.KT_succ_sub_KmT _ _ _ _ L _ j k)
      (fun k _ => QULk.margin _ _ _ _ L _ j k) hclF
      (fun k hk hlc hiv hmid => hl L ω j i t hj hf c hc k hk hfull hlc hiv hmid)
      (hrq L ω j i t hj hf c hc)
      (QULcH0.iv0_T2 hc (QULn.pos_L i) (fun x hx => QULk.KT_mem _ _ _ _ L _ j hx))
  exact ⟨fun L ω j i t hj hf c hc k hk => (key L ω j i t hj hf c hc).2.2 k hk,
    fun L ω j i t hj hf c hc k _ hk => (key L ω j i t hj hf c hc).1 k hk,
    fun L ω j i t hj hf c hc k hk => (key L ω j i t hj hf c hc).2.1 k hk⟩

/-- **The field `QXFinal3.Remaining3.t2_rl` from the class step and the windows** at QULk's families with
gate depth `gdB` (`617 ≤ c_p ≤ 4000`, `r0 ≤ 481`). -/
theorem t2_rl_F3S (P : DisorderLaw) (q : Par) {cp r0 : ℕ} (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000)
    (hr0 : r0 ≤ 481) (hl : ∀ γ, (F3 P q).InRange γ → ClsStepB (T3 P q) (F3 P q) γ r0 cp)
    (hrq : ∀ γ, (F3 P q).InRange γ → RqT2B (T3 P q) (F3 P q) γ r0 cp) :
    ∀ γ, (F3 P q).InRange γ → QPRLT2.RLT2Hyp (T3 P q) (F3 P q) γ :=
  t2_rl_F3C P q hcp hcp' hr0 fun γ hγ => t2RunsNC_of P q hγ hcp (hl γ hγ) (hrq γ hγ)

end F3

end QULt

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QULt
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.FH QLPass
open QPRun QPT2Cat QPT2Cover QPT2Code QPRLT2 QLRun
open QPConstEx QXFinal3

theorem t2RunsNC_ofg (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ}
    (hcp : 617 ≤ cp) (hl : ClsStepB (T3g Crec P q) (F3g Crec P q) γ r0 cp) (hrq : RqT2B (T3g Crec P q) (F3g Crec P q) γ r0 cp) :
    T2RunsNC (T3g Crec P q) (F3g Crec P q) γ r0 cp := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := (QPConstEx.T2ofg_ϑ_one Crec) P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  have key : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (F3g Crec P q) γ ω L j).ord.idx)
      (t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx), 1 ≤ j → CapFail (F3g Crec P q) γ L ω j i t → ∀ c : T2Class,
      LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c →
      (∀ k ≤ j + 1, LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j
          (key (F3g Crec P q) γ ω L j i) c k)
        (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j k)
        (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist k)) ∧
      (∀ k < j + 1, LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j
          (key (F3g Crec P q) γ ω L j i) c k)
        (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω).P (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j k))
        (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
          (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
            (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist k))) ∧
      (∀ k < j + 1, C2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
        (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) k) := by
    intro L ω j i t hj hf c hc
    have hclF : ∀ k < j + 1, QLShell.AllClos
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k)
        (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k)
        (QULg.RF (T3g Crec P q) (F3g Crec P q) γ L ω j k).Y := by
      intro k _
      have hd := diamF_F3g P q hγ hf k
      have hm : 617 * aT (k + 1) ≤ QULd.pF cp k := Nat.mul_le_mul_right _ hcp
      exact QLPass.allClos_of_diam hd (fun x hx y h1 h2 =>
        QULk.pass _ _ _ _ L _ j k x hx y (h1.trans (by omega)) (h2.trans (by omega)))
    have hfull : ∀ k' < j + 1, QUGSep.CClockG (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ ω) ((F3g Crec P q).D L) ω 0
        (QULg.Y0F (T3g Crec P q) (F3g Crec P q) γ L ω) (QULg.HF (F3g Crec P q) γ L ω j)
        (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) k' :=
      fun k' hk' => QULg.cClockG_full hL hϑ hτ rfl hf.1 L j k' (Nat.lt_succ_iff.1 hk') (hclF k' hk')
    exact ivmid2 hL hϑ hτ rfl hf.1 (Q := QIv (key (F3g Crec P q) γ ω L j i)) hc.1
      (fun k => KmT2_sub_clip _ _ _ _ L ω j _ c k)
      (fun k => QULk.KmT_sub_KT _ _ _ _ L _ j k) (fun k => QULk.KT_succ_sub_KmT _ _ _ _ L _ j k)
      (fun k _ => QULk.margin _ _ _ _ L _ j k) hclF
      (fun k hk hlc hiv hmid => hl L ω j i t hj hf c hc k hk hfull hlc hiv hmid)
      (hrq L ω j i t hj hf c hc)
      (QULcH0.iv0_T2 hc (QULn.pos_L i) (fun x hx => QULk.KT_mem _ _ _ _ L _ j hx))
  exact ⟨fun L ω j i t hj hf c hc k hk => (key L ω j i t hj hf c hc).2.2 k hk,
    fun L ω j i t hj hf c hc k _ hk => (key L ω j i t hj hf c hc).1 k hk,
    fun L ω j i t hj hf c hc k hk => (key L ω j i t hj hf c hc).2.1 k hk⟩

theorem t2_rl_F3Sg (P : DisorderLaw) (q : Par) {cp r0 : ℕ} (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000)
    (hr0 : r0 ≤ 481) (hl : ∀ γ, (F3g Crec P q).InRange γ → ClsStepB (T3g Crec P q) (F3g Crec P q) γ r0 cp)
    (hrq : ∀ γ, (F3g Crec P q).InRange γ → RqT2B (T3g Crec P q) (F3g Crec P q) γ r0 cp) :
    ∀ γ, (F3g Crec P q).InRange γ → QPRLT2.RLT2Hyp (T3g Crec P q) (F3g Crec P q) γ :=
  t2_rl_F3Cg P q hcp hcp' hr0 fun γ hγ => t2RunsNC_ofg P q hγ hcp (hl γ hγ) (hrq γ hγ)

end QULt
