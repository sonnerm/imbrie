import imbrie.QPGhEIso
import imbrie.QPRun
import imbrie.QPRaise
import imbrie.QCIso
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPRLT2
import imbrie.QLRun
import imbrie.QUO2aRun

/-! # QPS6eBr · the Theorem-A bridge of ghost route (e)(B): isolation of the real side, transported

Truth check of `QP_GHE_log.md` item 4 ("unverified bridge"). Log: `QP_S6EBR_log.md`.

Isolation is proved for the canonical run (`QCIso.isoAt_canon`: on `passZ F γ ω L k`, at the births of
`logAt (k + 1)`). The class-step comparison (Dan's `QULt.ivmid2`) and `QPGhE.AgreeIsoStmt` read the real side as
the formal pass `gpassF (ZF j k)` of the full run, resp. the completed pass `wPassC (RF j k)`. Here:

* **Part 2 (formal/completed pass): TRUE.** `IsoAt` reads only `st`, `geo.live`, `geo.origin` and `orig`, and
  `FH.stripW` keeps all four (it drops only waiting objects and cores): `isoAt_stripW_iff` is `Iff.rfl`. Hence
  `isoAt_iff_of_stripW` (any two states with the same `stripW`), and with `QULg.stripW_mid_full`
  `isoAt_mid_full_iff`: `IsoAt` at `gpassF (ZF j k)` iff at `wPassC (RF j k)`. The same for `I1OpStep.strip`
  (the strip of Theorem A): `isoAt_strip_iff`.
* **Part 1 (transport of `isoAt_canon`): TRUE.** `stripW_passZ_full`: for `k ≤ j`,
  `stripW (passZ F γ ω L k) = stripW (gpassF (ZF j k))` (Theorem A `FC.wRunC_rule` in strip form, no record
  refused so `gpassZ = gpassF`, `FC.gpassF_strip`, `QPEXB.wPassC_eq_gpassF` at `QULg.primAt_full`,
  `QULg.stripW_mid_full`). The births: `birthsAt (HF j) k = births (logAt (k + 1))` for `k < j`
  (`birthsAt_HF`), and `= []` for `k ≥ j` (`birthsAt_HF_ge`). Headlines **`isoAt_formal_full`**,
  **`isoAt_compl_full`**: the real side is isolated at EVERY clock `k`, at the births of the actual history at
  clock `k`, on the formal pass and on the completed pass.
* The class's tested births are among them (`tstCls_sub_HF`, from `QPLRT2.trips_full`), and the `b`-schedule of
  the class sample is the real one (`b_ext`, `rfl`).
* **Milestone 4.** `agreeIso_of_runsR`: `QULb.T2RunsR T F γ K Km` (the two-run residual that route C's chain
  already produces from Dan's `ClsStepB`) gives `QPGhE.AgreeIsoStmt T X Km`, with the real state the completed
  full pass (`TwoRunsR.midLoc`) at `k < j` and the class state itself (empty tested list) at `k ≥ j`.
  `isoMid_formal`: the form the filtered `ivmid2` port uses (real state `gpassF (ZF j k)`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPRaise QCIso QPT2Cat QPT2Cover QPT2Code QPRLT2
  QLRun QUO2aRun

namespace QPS6eBr

variable {L : ℕ}

/-! ## 1. Part 2: `IsoAt` does not see `stripW` -/

section Strip
variable {P : PX.Params} {bs : List Trip}

/-- **`IsoAt` reads only what `stripW` keeps** (state, origins, liveness, origin map). -/
theorem isoAt_stripW_iff {Z : GState L} : IsoAt P (FH.stripW Z) bs ↔ IsoAt P Z bs := Iff.rfl

/-- The same for the strip of Theorem A (`I1OpStep.strip`: keeps the cores, drops the waiting objects). -/
theorem isoAt_strip_iff {Z : GState L} : IsoAt P (I1OpStep.strip Z) bs ↔ IsoAt P Z bs := Iff.rfl

/-- **Two states with the same `stripW` are isolated at the same births.** -/
theorem isoAt_iff_of_stripW {Z Z' : GState L} (h : FH.stripW Z = FH.stripW Z') :
    IsoAt P Z bs ↔ IsoAt P Z' bs := by
  rw [← isoAt_stripW_iff (Z := Z), h, isoAt_stripW_iff]

/-- `IsoAt` at the empty list. -/
theorem isoAt_nil (Z : GState L) : IsoAt P Z [] := fun _ hb => absurd hb List.not_mem_nil

end Strip

/-! ## 2. Part 1: the canonical pass state is the full run's formal pass state, after `stripW` -/

section Full
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}

/-- **Part 2 at the full run: formal and completed pass are isolated at the same births** (`k ≤ j`). -/
theorem isoAt_mid_full_iff (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (L j k : ℕ) (hk : k ≤ j) {P : PX.Params} {bs : List Trip} :
    IsoAt P (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k)) bs ↔
      IsoAt P (FC.wPassC T.fp (wpar T F γ ω) (QULg.RF T F γ L ω j k)) bs :=
  isoAt_iff_of_stripW (QULg.stripW_mid_full h hϑ hτ hu L j k hk)

/-- Theorem A in strip form: the actual state after `k` steps, stripped, is the full run's state. -/
theorem stripW_runAt (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (L j k : ℕ) (hk : k ≤ j) :
    FH.stripW (F.runAt γ ω L k).1 = FH.stripW (QULg.RF T F γ L ω j k).Y := by
  have hNR : ∀ i < j, I1JPass.NoRef (RT.withRq F.bp (F.P γ) ω 0)
      (FC.rXY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) i).1.st :=
    fun i hi => FC.noRefRun_of h F.bp ω hu (F.plus L) (F.D L) j i hi
  obtain ⟨h1, -⟩ := FC.wRunC_rule F.bp (F.plus L) (F.D L) θ0 Kc (h.hypY hu) h.small_θ h.compat j
    T.ϑ hϑ hτ h.valid.ε_pos T.fp hNR k hk
  have e := congrArg (fun x => FH.stripW x.1) h1
  exact e

/-- **The canonical pass state is the formal pass state of the full run, after `stripW`** (`k ≤ j`). -/
theorem stripW_passZ_full (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (L j k : ℕ) (hk : k ≤ j) :
    FH.stripW (passZ F γ ω L k) =
      FH.stripW (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k)) := by
  have R := QUDelRun.runFacts (T := T) h hϑ hτ (L := L) hu
  have hNR : I1JPass.NoRef (F.Pr γ ω) (F.runAt γ ω L k).1.st := fun i => R.noRef k i
  have e1 : passZ F γ ω L k = I1JPass.gpassF (F.Pr γ ω) (F.runAt γ ω L k).1 :=
    (I1JPass.gpassF_eq_of (F.Pr γ ω) (I1JPass.isLongF_eq_of_noRef (F.Pr γ ω) hNR)).symm
  rw [QULg.stripW_mid_full h hϑ hτ hu L j k hk, e1, ← FC.gpassF_strip,
    stripW_runAt (T := T) h hϑ hτ hu L j k hk, FC.gpassF_strip,
    QPEXB.wPassC_eq_gpassF (QULg.primAt_full h hϑ hτ hu L j k hk)]
  rfl

/-- The births of clock `k < j` of the actual history are the births of the log of stage `k + 1`. -/
theorem birthsAt_HF (L : ℕ) (ω : Disorder) {j k : ℕ} (hk : k < j) :
    I1OpRun.birthsAt (QULg.HF F γ L ω j) k = births (F.logAt γ ω L (k + 1)) :=
  I1OpRun.birthsAt_runHist _ _ _ _ _ j k hk

/-- No birth of the actual history of `j` steps has clock `≥ j`. -/
theorem birthsAt_HF_ge (L : ℕ) (ω : Disorder) {j k : ℕ} (hk : j ≤ k) :
    I1OpRun.birthsAt (QULg.HF F γ L ω j) k = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro q hq
  obtain ⟨β, hβ, hkβ, -⟩ := I1TAdm.mem_birthsAt.1 hq
  have := I1OpRun.runHist_clock _ _ _ _ _ j β hβ
  omega

/-- **Part 1, formal pass: the real side of the class-step comparison is isolated** at every clock `k`, at the
births of the actual history at clock `k` (`isoAt_canon` transported; `G + C_org ≤ A`). -/
theorem isoAt_formal_full (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : F.par.G + F.par.Corg ≤ F.par.A) (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0)
    {ω : Disorder} (hu : AJGood.UnitBox ω) (L j k : ℕ) :
    IsoAt (wpar T F γ ω).P (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k))
      (I1OpRun.birthsAt (QULg.HF F γ L ω j) k) := by
  rcases Nat.lt_or_ge k j with hk | hk
  · rw [birthsAt_HF L ω hk]
    exact (isoAt_iff_of_stripW (stripW_passZ_full (T := T) h hϑ hτ hu L j k hk.le)).1
      (isoAt_canon h hA hu L k)
  · rw [birthsAt_HF_ge L ω hk]
    exact isoAt_nil _

/-- **Part 1, completed pass** (the state `IsoClsStmt`'s side and `TwoRunsR.midLoc` read). -/
theorem isoAt_compl_full (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : F.par.G + F.par.Corg ≤ F.par.A) (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0)
    {ω : Disorder} (hu : AJGood.UnitBox ω) (L j k : ℕ) :
    IsoAt (wpar T F γ ω).P (FC.wPassC T.fp (wpar T F γ ω) (QULg.RF T F γ L ω j k))
      (I1OpRun.birthsAt (QULg.HF F γ L ω j) k) := by
  rcases Nat.lt_or_ge k j with hk | hk
  · exact (isoAt_mid_full_iff h hϑ hτ hu L j k hk.le).1 (isoAt_formal_full h hA hϑ hτ hu L j k)
  · rw [birthsAt_HF_ge L ω hk]
    exact isoAt_nil _

end Full

/-! ## 3. The class's tested births, the `b`-schedule, and the per-clock filter step -/

section Cls
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}

/-- **The class's tested births of clock `k` are births of the actual history at clock `k`.** -/
theorem tstCls_sub_HF {L : ℕ} {ω : Disorder} {j : ℕ} {e : CD.Key} {c : T2Class}
    (hc : LocData F γ L ω j e c) (k : ℕ) :
    ∀ b ∈ QPGhE.tstCls c k, b ∈ I1OpRun.birthsAt (QULg.HF F γ L ω j) k := by
  intro b hb
  have hb' := (List.mem_filter.1 hb).1
  obtain ⟨β, hβ, hk, rfl⟩ := I1TAdm.mem_birthsAt.1 hb'
  rw [hc.1] at hβ
  exact I1TAdm.mem_birthsAt.2 ⟨β, (List.mem_filter.1 hβ).1, hk, rfl⟩

/-- No tested birth of a class with the actual local data has clock `≥ j`. -/
theorem tstCls_ge {L : ℕ} {ω : Disorder} {j : ℕ} {e : CD.Key} {c : T2Class}
    (hc : LocData F γ L ω j e c) {k : ℕ} (hk : j ≤ k) : QPGhE.tstCls c k = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro b hb
  have := tstCls_sub_HF hc k b hb
  rw [birthsAt_HF_ge L ω hk] at this
  exact List.not_mem_nil this

/-- The `b`-schedule does not see the sample (`RT.withRq` changes only the window). -/
theorem b_wpar (T : T2Par) (F : RuleFam) (γ : ℝ) (ω ω' : Disorder) :
    (wpar T F γ ω').P.b = (wpar T F γ ω).P.b := rfl

/-- **The bridge in the form the filtered `ivmid2` port uses**: at the class of a record (actual local data),
every clock `k`, the real formal pass state `gpassF (ZF j k)` is isolated at a list containing the class's
tested births, at the class's `b`-schedule. -/
theorem isoMid_formal (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : F.par.G + F.par.Corg ≤ F.par.A) (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0)
    {L : ℕ} {ω ω' : Disorder} (hu : AJGood.UnitBox ω) {j : ℕ} {e : CD.Key} {c : T2Class}
    (hc : LocData F γ L ω j e c) (k : ℕ) :
    IsoAt (wpar T F γ ω).P (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k))
        (I1OpRun.birthsAt (QULg.HF F γ L ω j) k) ∧
      (∀ b ∈ QPGhE.tstCls c k, b ∈ I1OpRun.birthsAt (QULg.HF F γ L ω j) k) ∧
      (wpar T F γ ω').P.b = (wpar T F γ ω).P.b :=
  ⟨isoAt_formal_full h hA hϑ hτ hu L j k, tstCls_sub_HF hc k, rfl⟩

/-- **The per-clock filter step of route (B) against the real formal pass**: any class-side state `Z'` that
agrees with `gpassF (ZF j k)` on a box `K` keeps agreeing after the ghost filter at the class's tested births
(`QPGhE.locEq_zeroBad_of_iso` with the real side discharged by this file). -/
theorem locEq_zeroBad_real (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : F.par.G + F.par.Corg ≤ F.par.A) (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0)
    {L : ℕ} {ω ω' : Disorder} (hu : AJGood.UnitBox ω) {j : ℕ} {e : CD.Key} {c : T2Class}
    (hc : LocData F γ L ω j e c) (k : ℕ) {K : Finset (Fin L)} {Z' : GState L}
    (hloc : LocEq K (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k)) Z') :
    LocEq K (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k))
      (QPFRowRing.zeroBad (wpar T F γ ω').P (QPGhE.tstCls c k) Z') :=
  QPGhE.locEq_zeroBad_of_iso hloc (isoAt_formal_full h hA hϑ hτ hu L j k) (tstCls_sub_HF hc k)
    (b_wpar T F γ ω ω')

/-- The same against the real completed pass `wPassC (RF j k)`. -/
theorem locEq_zeroBad_realC (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : F.par.G + F.par.Corg ≤ F.par.A) (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0)
    {L : ℕ} {ω ω' : Disorder} (hu : AJGood.UnitBox ω) {j : ℕ} {e : CD.Key} {c : T2Class}
    (hc : LocData F γ L ω j e c) (k : ℕ) {K : Finset (Fin L)} {Z' : GState L}
    (hloc : LocEq K (FC.wPassC T.fp (wpar T F γ ω) (QULg.RF T F γ L ω j k)) Z') :
    LocEq K (FC.wPassC T.fp (wpar T F γ ω) (QULg.RF T F γ L ω j k))
      (QPFRowRing.zeroBad (wpar T F γ ω').P (QPGhE.tstCls c k) Z') :=
  QPGhE.locEq_zeroBad_of_iso hloc (isoAt_compl_full h hA hϑ hτ hu L j k) (tstCls_sub_HF hc k)
    (b_wpar T F γ ω ω')

end Cls

/-! ## 4. Milestone 4: `AgreeIsoStmt` from the two-run residual -/

section Agree
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}

/-- **`QPGhE.AgreeIsoStmt` at the box family `Km` from `QULb.T2RunsR T F γ K Km`** (the two-run residual of
route C, produced at `F3` from Dan's `ClsStepB` and the windows `RqT2B`). At a clock `k < j` the real state is
the completed full pass `wPassC (RF j k)` (isolated: `isoAt_compl_full`; agreement on `Km k`:
`QULb.TwoRunsR.midLoc`); at `k ≥ j` the class has no tested birth (`tstCls_ge`) and the class state itself is
the witness. -/
theorem agreeIso_of_runsR (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : F.par.G + F.par.Corg ≤ F.par.A) (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0)
    (X : ActualBX F γ) {K Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)}
    (hR : QULb.T2RunsR T F γ K Km) : QPGhE.AgreeIsoStmt T X Km := by
  intro L ω j i t hf p hp k
  have hc := locData_of_rec X hp
  rcases Nat.lt_or_ge k j with hk | hk
  · exact ⟨(wpar T F γ ω).P, FC.wPassC T.fp (wpar T F γ ω) (QULg.RF T F γ L ω j k),
      I1OpRun.birthsAt (QULg.HF F γ L ω j) k, isoAt_compl_full h hA hϑ hτ hf.1 L j k,
      tstCls_sub_HF hc k, rfl, (hR.two L ω j i t hf (toClass p.2) hc).midLoc k (by omega)⟩
  · refine ⟨(wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P,
      QPGhE.zCls T F γ L ω (key F γ ω L j i) (toClass p.2) k, [], isoAt_nil _, ?_, rfl,
      LocEq.refl _ _⟩
    rw [tstCls_ge hc hk]
    exact fun b hb => hb

/-- **The ghost-free class state agrees with the class state on `Km`** at every clock, from `T2RunsR` alone
(`QPGhE.locEq_zeroCls_of_agree` at `agreeIso_of_runsR`). -/
theorem locEq_zeroCls_of_runsR (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : F.par.G + F.par.Corg ≤ F.par.A) (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0)
    (X : ActualBX F γ) {K Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)}
    (hR : QULb.T2RunsR T F γ K Km) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs X L ω j i t, ∀ k,
        LocEq (Km L ω j (key F γ ω L j i) (toClass p.2) k)
          (QPGhE.zCls T F γ L ω (key F γ ω L j i) (toClass p.2) k)
          (QPFRowRing.zeroBad (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (QPGhE.tstCls (toClass p.2) k)
            (QPGhE.zCls T F γ L ω (key F γ ω L j i) (toClass p.2) k)) :=
  QPGhE.locEq_zeroCls_of_agree (agreeIso_of_runsR h hA hϑ hτ X hR)

end Agree

end QPS6eBr
