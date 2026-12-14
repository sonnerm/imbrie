import imbrie.QULgFull
import imbrie.QUGSepT2
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2RL
import imbrie.QPT2Cover
import imbrie.QPRLT2
import imbrie.I1RLDefs
import imbrie.QLRun
import imbrie.QXFinal3

/-! # QULgLoc · `QPLR.T2Loc` at `F3` from smaller hypotheses (`RowRest`, `TestRest`, the full side)

Round of 2026-12-07 19:00, worker QULg (item 3, `T2Loc`); log `QU_LG_log.md`.

`QPLR.T2Loc T F γ = ∃ K Km, T2Runs ∧ RowRest ∧ TestRest` (upstream; class run read at
`ext (QuC e) ω`, mask `maskFn (Qu e) c`). Reductions here:

* **`T2RunsL`** (`T2RunsL.toT2RunsG`, then `QUGSep.T2RunsG.toT2Runs`): `QUGSep.T2RunsG` with the full
  run's `CRunCG` REPLACED by one margin per clock, `AllClos (Km k) (K k)` on the actual state
  (`QULgFull.cRunCG_full`). The class run's `CRunCG`, `iv`, `mid`, `margin` are kept as they are.
  Converse: `T2RunsL.of_T2Runs` (every field read off `T2Runs`, given QUGSep's margin).
* **`RowRestR`** (`rowRest_of`): the full run's `WinClos.asup` is proved (`J2`/`AtomSupp` of the actual
  state); the windows of the rows `RowOK` lie in the principal's context `ctxG`, so the two `clos`
  clauses are asked once, for the CONTEXT instead of every window (`ctxSites`). Left: the class run's
  atom supports, and the two context closures. Converse: `RowRestR.of` (one-site windows are rows), so
  `RowRestR` is exactly `RowRest` minus the proved part.
* **`TestRestR`** (`testRest_of`): the clock clause is proved (`I1OpRun.runHist_clock`: the class
  births are births of `rHY … j`, of clock `< j`). Left (exactly, `TestRestR.of`): the class births
  with box in `Q` meet `Λ` and have their guard in `Km`. `TestRestR.of_box`: the guard clause from the
  BOX condition `innerΛ L (rB … (k+1)) (Qu e) ⊆ Km k` (the sites whose birth-box neighbourhood stays in
  `Q`; `guard_sub_of_box`: a guard whose box `Q_β` lies in `Q` is inside it).
* `t2Loc_of_L`, **`t2Loc_F3`** (exactly `Remaining3L.t2loc`'s type), `t2_rl_F3L`, and the final
  assembly `Remaining3Lg`, `qaStatement_of_remaining3Lg` (with QUGSep's `T1LocW` on the Type I side). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RS PX.RP QPRun QPT2Cat QPT2RL QPT2Cover QPRLT2 I1RLDefs QLRun

namespace QULg

variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}

/-! ## 1. `T2Runs` with the full side reduced to one margin -/

/-- **`QUGSep.T2RunsG` with the full run's clock conditions replaced by one margin per clock**
(`AllClos (Km k) (K k)` on the full run's state: every atom whose booking meets `Km k` lies in `K k`).
The class side (`cls`), `iv`, `mid`, `margin` are those of `T2RunsG`. -/
structure T2RunsL (T : T2Par) (F : RuleFam) (γ : ℝ)
    (K Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)) : Prop where
  cls : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c →
        QUGSep.CRunCG T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
          (ext (QuC (key F γ ω L j i)) ω) 0
          (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
            (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
          c.hist (K L ω j (key F γ ω L j i) c) (Km L ω j (key F γ ω L j i) c) (j + 1)
  closF : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
        QLShell.AllClos (Km L ω j (key F γ ω L j i) c k) (K L ω j (key F γ ω L j i) c k)
          (fullRun T F γ L ω j k).Y
  iv : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k ≤ j + 1,
        LocEq (K L ω j (key F γ ω L j i) c k)
          (QPLR.fZ (wpar T F γ ω) (F.D L) (Y0F T F γ L ω) I1Geom.reg0 (HF F γ L ω j) k)
          (QPLR.fZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
            (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
              (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
            I1Geom.reg0 c.hist k)
  mid : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
        LocEq (Km L ω j (key F γ ω L j i) c k)
          (I1JPass.gpassF (wpar T F γ ω).P
            (QPLR.fZ (wpar T F γ ω) (F.D L) (Y0F T F γ L ω) I1Geom.reg0 (HF F γ L ω j) k))
          (I1JPass.gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
            (QPLR.fZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
              (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
                (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
              I1Geom.reg0 c.hist k))
  margin : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
        QUGSep.Margin (K L ω j (key F γ ω L j i) c (k + 1)) (Km L ω j (key F γ ω L j i) c k)
          (QUGSep.gk F.par k)

/-- **`T2RunsG` from `T2RunsL`**: the full side by `QULgFull.cRunCG_full`. -/
theorem T2RunsL.toT2RunsG (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ)
    {K Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)}
    (H : T2RunsL T F γ K Km) : QUGSep.T2RunsG T F γ K Km := by
  refine ⟨fun L ω j i t hf c hc => ?_, H.margin⟩
  have hcl := H.cls L ω j i t hf c hc
  exact ⟨cRunCG_full h hϑ hτ hfp hf.1 L j hcl.mK hcl.Km1 (H.closF L ω j i t hf c hc), hcl,
    H.iv L ω j i t hf c hc, H.mid L ω j i t hf c hc⟩

/-- **`T2Runs` gives `T2RunsL`** given QUGSep's margin (which replaces `∃ W, BoxOK`): every field of
`T2RunsL` is read off `T2Runs` (`closF` is the full run's `ValSt.clos`, `cls` the class run's `CRun`
with `StepSt2` cut down to `StepRest`). -/
theorem T2RunsL.of_T2Runs {K Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)}
    (h : QPLR.T2Runs T F γ K Km)
    (hm : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
        LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
          QUGSep.Margin (K L ω j (key F γ ω L j i) c (k + 1)) (Km L ω j (key F γ ω L j i) c k)
            (QUGSep.gk F.par k)) :
    T2RunsL T F γ K Km := by
  refine ⟨fun L ω j i t hf c hc => ?_, fun L ω j i t hf c hc k hk => ?_,
    fun L ω j i t hf c hc => (h.two L ω j i t hf c hc).iv,
    fun L ω j i t hf c hc => (h.two L ω j i t hf c hc).mid, hm⟩
  · have h2 := (h.two L ω j i t hf c hc).c'
    refine ⟨h2.mK, h2.Km1, fun k hk => ?_⟩
    have hc2 := h2.clock k hk
    exact ⟨hc2.pass, hc2.interC, hc2.interF,
      ⟨hc2.step.osup, hc2.step.psup, ⟨hc2.step.gs.asg, hc2.step.gs.aop, hc2.step.gs.pop⟩,
        ⟨hc2.step.gs'.asg, hc2.step.gs'.aop, hc2.step.gs'.pop⟩⟩⟩
  · exact ((h.two L ω j i t hf c hc).c.clock k hk).pass.val.clos

/-! ## 2. `RowRest` -/

/-- The sites of the principal's context `I_g = ctxG` (every window `I_h` of a row `RowOK` lies in
it). -/
def ctxSites (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) :
    Finset (Fin L) :=
  QPRLV2Row.winSites L (ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (St F γ ω L j) i)

theorem winSites_sub_ctx {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx} {r : KRow}
    (hr : RowOK F γ L ω j i r) : QPRLV2Row.winSites L r.I ⊆ ctxSites F γ L ω j i := by
  intro x hx
  simp only [QPRLV2Row.winSites, ctxSites, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact ⟨hr.2.1.trans hx.1, hx.2.trans hr.2.2⟩

/-- **What is left of `RowRest`**: the class run's atoms supported on their supports, and the closure
of the box `K t` around the principal's context on both states, at every clock `t ≤ j`. -/
structure RowRestR (T : T2Par) (F : RuleFam) (γ : ℝ)
    (K : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)) : Prop where
  asupC : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ s ≤ j,
        ∀ a, MFI.SupportedOn
          (aSupp (frun T F γ L (Qu (key F γ ω L j i)) c (ext (QuC (key F γ ω L j i)) ω) s).Y a)
          ((frun T F γ L (Qu (key F γ ω L j i)) c (ext (QuC (key F γ ω L j i)) ω) s).Y.st.atom a).op
  closF : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ s ≤ j,
        ∀ a, ¬ Disjoint (aSupp (fullRun T F γ L ω j s).Y a) (ctxSites F γ L ω j i) →
          aSupp (fullRun T F γ L ω j s).Y a ⊆ K L ω j (key F γ ω L j i) c s
  closC : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ s ≤ j,
        ∀ a, ¬ Disjoint
            (aSupp (frun T F γ L (Qu (key F γ ω L j i)) c (ext (QuC (key F γ ω L j i)) ω) s).Y a)
            (ctxSites F γ L ω j i) →
          aSupp (frun T F γ L (Qu (key F γ ω L j i)) c (ext (QuC (key F γ ω L j i)) ω) s).Y a ⊆
            K L ω j (key F γ ω L j i) c s

/-- **`RowRest` from `RowRestR`** (the full run's atom supports proved). -/
theorem rowRest_of (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0)
    {K : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)} (R : RowRestR T F γ K) :
    QPLR.RowRest T F γ K := by
  refine ⟨fun L ω j i t hf c hc r hr => ⟨⟨fun a => ?_, fun a ha => ?_⟩,
    ⟨R.asupC L ω j i t hf c hc r.t hr.1, fun a ha => ?_⟩⟩⟩
  · exact (QUT1Ref.atomSupp_of_wellFormed (wf_full (T := T) h hϑ hτ hf.1 L j r.t hr.1) a).mono
      Finset.subset_union_left
  · exact R.closF L ω j i t hf c hc r.t hr.1 a
      fun hd => ha (Finset.disjoint_of_subset_right (winSites_sub_ctx hr) hd)
  · exact R.closC L ω j i t hf c hc r.t hr.1 a
      fun hd => ha (Finset.disjoint_of_subset_right (winSites_sub_ctx hr) hd)

/-- `RowRest` gives `RowRestR` (one-site windows `[x, x]` inside the context are rows `RowOK`), so
`RowRestR` is exactly `RowRest` without the full run's atom supports. -/
theorem RowRestR.of {K : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)}
    (R : QPLR.RowRest T F γ K) : RowRestR T F γ K := by
  refine ⟨fun L ω j i t hf c hc s hs a => ?_, fun L ω j i t hf c hc s hs a ha => ?_,
    fun L ω j i t hf c hc s hs a ha => ?_⟩
  · set I := ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (St F γ ω L j) i with hI
    have hr : RowOK F γ L ω j i ⟨s, ⟨I.lo, I.lo, le_rfl⟩, ∅, ∅⟩ := ⟨hs, le_rfl, I.le⟩
    exact (R.win L ω j i t hf c hc _ hr).2.asup a
  · obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.1 ha
    simp only [ctxSites, QPRLV2Row.winSites, Finset.mem_filter, Finset.mem_univ, true_and] at hx2
    have hr : RowOK F γ L ω j i ⟨s, ⟨(x.val : ℤ), (x.val : ℤ), le_rfl⟩, ∅, ∅⟩ := ⟨hs, hx2.1, hx2.2⟩
    refine (R.win L ω j i t hf c hc _ hr).1.clos a (Finset.not_disjoint_iff.2 ⟨x, hx1, ?_⟩)
    simp [QPRLV2Row.winSites]
  · obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.1 ha
    simp only [ctxSites, QPRLV2Row.winSites, Finset.mem_filter, Finset.mem_univ, true_and] at hx2
    have hr : RowOK F γ L ω j i ⟨s, ⟨(x.val : ℤ), (x.val : ℤ), le_rfl⟩, ∅, ∅⟩ := ⟨hs, hx2.1, hx2.2⟩
    refine (R.win L ω j i t hf c hc _ hr).2.clos a (Finset.not_disjoint_iff.2 ⟨x, hx1, ?_⟩)
    simp [QPRLV2Row.winSites]

/-! ## 3. `TestRest` -/

/-- The radius of the box `Q_β` of a birth at PX clock `k` (`I1WRun.boxS`). -/
def rB (bp : BoxPar) (P : Params) (k : ℕ) : ℕ :=
  bp.Kcmp * P.a k + (reach bp P k + bp.Cinv * P.a k + 3)

/-- **The sites of `Λ` whose `r`-neighbourhood in `Λ` lies in `Q`.** -/
def innerΛ (L r : ℕ) (Q : Finset ℤ) : Finset (Fin L) :=
  Finset.univ.filter fun x : Fin L =>
    ∀ y : Fin L, (y.val : ℤ) ≤ x.val + r → (x.val : ℤ) ≤ y.val + r → (y.val : ℤ) ∈ Q

/-- A site of `Λ` within `r` of a site of `S ∩ Λ` lies in the box `boxOf 0 L S r`. -/
theorem mem_boxOf_sites {L r : ℕ} {S : PP.Iv} {x y : Fin L} (hx : x ∈ clip L S)
    (h1 : (y.val : ℤ) ≤ x.val + r) (h2 : (x.val : ℤ) ≤ y.val + r) :
    (y.val : ℤ) ∈ (boxOf 0 L S r).sites := by
  rw [mem_clip] at hx
  have hS := S.le
  have hy := y.isLt
  have hxL := x.isLt
  simp only [boxOf, Birth.Geometry.Ival.clip, Birth.Geometry.Ival.pad, absIv,
    Birth.Geometry.Ival.ofEnds, Birth.Geometry.Ival.sites, Birth.Geometry.Ival.hi, Finset.mem_Icc]
  omega

theorem clock_frun {L : ℕ} (Q : Finset ℤ) (c : T2Class) (ω : Disorder) (k : ℕ) :
    (FC.wPassC T.fp (wpar T F γ ω) (frun T F γ L Q c ω k)).st.k = k + 1 := by
  have := QPRLBox.clock_wRunC T.fp (wpar T F γ ω) (F.D L) ω 0
    (FC.fstartY (wpar T F γ ω).P (F.n γ) (maskFn Q c) ω 0 L (F.plus L)) I1Geom.reg0 c.hist k
  have h1 : (FC.fstartY (wpar T F γ ω).P (F.n γ) (maskFn Q c) ω 0 L (F.plus L)).st.k = 1 := rfl
  show (frun T F γ L Q c ω k).Y.st.k = k + 1
  unfold frun FC.wRunPC
  omega

/-- **A guard whose birth box lies in `Q` is inside `innerΛ`** of the birth-box radius. -/
theorem guard_sub_of_box {L : ℕ} {S Q : Finset ℤ} {c : T2Class} {ω : Disorder} {k : ℕ}
    {q : PP.Iv × PP.Iv × PP.Iv} (hbox : locBox T F γ L S Q c ω k q ⊆ Q) :
    clip L q.2.2 ⊆ innerΛ L (rB F.bp (F.P γ) (k + 1)) Q := by
  intro x hx
  simp only [innerΛ, Finset.mem_filter, Finset.mem_univ, true_and]
  intro y h1 h2
  apply hbox
  unfold locBox
  rw [clock_frun]
  exact mem_boxOf_sites hx h1 h2

/-- The class births have clock `< j` (they are births of `rHY … j`). -/
theorem clock_lt {L : ℕ} {ω : Disorder} {j : ℕ} {e : CD.Key} {c : T2Class}
    (hc : LocData F γ L ω j e c) {k : ℕ} {q : PP.Iv × PP.Iv × PP.Iv}
    (hq : q ∈ I1OpRun.birthsAt c.hist k) : k < j := by
  obtain ⟨β, hβ, hk, -⟩ := I1TAdm.mem_birthsAt.1 (QPLR.trips_full hc hq)
  rw [← hk]
  exact I1OpRun.runHist_clock _ _ _ _ _ j β hβ

/-- **What is left of `TestRest`** (its clock clause is proved, `clock_lt`): the class births whose box
lies in `Q` meet `Λ` and have their guard in `Km` at their clock. Exactly `TestRest` without the
clock clause (`TestRestR.of`). -/
structure TestRestR (T : T2Par) (F : RuleFam) (γ : ℝ)
    (Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)) : Prop where
  meet : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k, ∀ q ∈ I1OpRun.birthsAt c.hist k,
        locBox T F γ L (QuC (key F γ ω L j i)) (Qu (key F γ ω L j i)) c ω k q ⊆ Qu (key F γ ω L j i) →
          (clip L q.2.1).Nonempty
  guard : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k, ∀ q ∈ I1OpRun.birthsAt c.hist k,
        locBox T F γ L (QuC (key F γ ω L j i)) (Qu (key F γ ω L j i)) c ω k q ⊆ Qu (key F γ ω L j i) →
          clip L q.2.2 ⊆ Km L ω j (key F γ ω L j i) c k

/-- **`TestRest` from `TestRestR`** (the clock clause proved). -/
theorem testRest_of {Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)}
    (R : TestRestR T F γ Km) : QPLR.TestRest T F γ Km := by
  refine ⟨fun L ω j i t hf c hc k q hq hbox => ?_⟩
  exact ⟨(clock_lt hc hq).le, R.meet L ω j i t hf c hc k q hq hbox,
    R.guard L ω j i t hf c hc k q hq hbox⟩

/-- `TestRest` gives `TestRestR` (so `TestRestR` is exactly `TestRest` without its clock clause). -/
theorem TestRestR.of {Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)}
    (R : QPLR.TestRest T F γ Km) : TestRestR T F γ Km :=
  ⟨fun L ω j i t hf c hc k q hq hbox => (R.loc L ω j i t hf c hc k q hq hbox).2.1,
    fun L ω j i t hf c hc k q hq hbox => (R.loc L ω j i t hf c hc k q hq hbox).2.2⟩

/-- **A sufficient BOX condition for the guard clause**: `Km k` contains the sites whose
birth-box neighbourhood (radius `rB … (k+1)`) lies in `Q` (`guard_sub_of_box`). -/
theorem TestRestR.of_box {Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)}
    (meet : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
        LocData F γ L ω j (key F γ ω L j i) c → ∀ k, ∀ q ∈ I1OpRun.birthsAt c.hist k,
          locBox T F γ L (QuC (key F γ ω L j i)) (Qu (key F γ ω L j i)) c ω k q ⊆
            Qu (key F γ ω L j i) → (clip L q.2.1).Nonempty)
    (inner : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
        LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j,
          innerΛ L (rB F.bp (F.P γ) (k + 1)) (Qu (key F γ ω L j i)) ⊆ Km L ω j (key F γ ω L j i) c k) :
    TestRestR T F γ Km :=
  ⟨meet, fun L ω j i t hf c hc k _ hq hbox =>
    (guard_sub_of_box hbox).trans (inner L ω j i t hf c hc k (clock_lt hc hq))⟩

/-! ## 4. `T2Loc` -/

/-- **`QPLR.T2Loc` with `T2RunsL`, `RowRestR`, `TestRestR`.** Every field is implied by the
corresponding field of `T2Loc`'s witness (`T2RunsL` drops the full run's clock conditions but one
margin, `RowRestR` the full run's supports and the per-window closures, `TestRestR` the clock clause);
none is vacuous (`closF`/`closC`/`inner` fail for `K = Km = ∅` at an atom near the principal; `cls`,
`iv`, `mid` are statements on actual states). -/
def T2LocL (T : T2Par) (F : RuleFam) (γ : ℝ) : Prop :=
  ∃ K Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L),
    T2RunsL T F γ K Km ∧ RowRestR T F γ K ∧ TestRestR T F γ Km

theorem t2Loc_of_L (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ) (hL : T2LocL T F γ) :
    QPLR.T2Loc T F γ := by
  obtain ⟨K, Km, hr, hw, ht⟩ := hL
  exact ⟨K, Km, (hr.toT2RunsG h hϑ hτ hfp).toT2Runs h, rowRest_of h hϑ hτ hw, testRest_of ht⟩

open QXFinal3 in
/-- **`Remaining3L.t2loc` at `F3`** from `T2LocL` on the range. -/
theorem t2Loc_F3 (P : DisorderLaw) (q : Par)
    (h : ∀ γ, (F3 P q).InRange γ → T2LocL (T3 P q) (F3 P q) γ) :
    ∀ γ, (F3 P q).InRange γ → QPLR.T2Loc (T3 P q) (F3 P q) γ :=
  fun γ hγ => t2Loc_of_L (QXFinal.legal_X _ hγ) (QPConstEx.T2of_ϑ_one _ _ _)
    (QPConstEx.τT_pos _) rfl (h γ hγ)

open QXFinal3 in
/-- **`Remaining3.t2_rl` at `F3`** from `T2LocL` on the range. -/
theorem t2_rl_F3L (P : DisorderLaw) (q : Par)
    (h : ∀ γ, (F3 P q).InRange γ → T2LocL (T3 P q) (F3 P q) γ) :
    ∀ γ, (F3 P q).InRange γ → QPRLT2.RLT2Hyp (T3 P q) (F3 P q) γ :=
  QPLR.t2_rl_F3 P q (t2Loc_F3 P q h)

/-- **`QUGSep.Remaining3LW` with `t2loc` replaced by `T2LocL`.** -/
structure Remaining3Lg (P : DisorderLaw) (q : QXFinal3.Par) : Prop where
  S_pos : 0 < q.S
  bx : ∀ γ, (QXFinal3.F3 P q).InRange γ →
    QPBX.BXTheorem (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ (QXFinal3.cBX q)
  t2locL : ∀ γ, (QXFinal3.F3 P q).InRange γ → T2LocL (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ
  iso : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPCI.Reg.IsoHyp (QXFinal3.F3 P q) γ
  t1locW : ∀ γ, (QXFinal3.F3 P q).InRange γ → QUGSep.T1LocW (QXFinal3.F3 P q) q.par1 γ
  meas : ∀ γ, (QXFinal3.F3 P q).InRange γ → QXFinal3.Meas'' (QXFinal3.F3 P q) q.par1 γ
  dr : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPRLK.DRT1Hyp'' (QXFinal3.F3 P q) q.par1 γ QXFinal2.K1

theorem Remaining3Lg.toRemaining3LW {P : DisorderLaw} {q : QXFinal3.Par} (h : Remaining3Lg P q) :
    QUGSep.Remaining3LW P q :=
  ⟨h.S_pos, h.bx, t2Loc_F3 P q h.t2locL, h.iso, h.t1locW, h.meas, h.dr⟩

/-- **`QAStatement P` from `Remaining3Lg`.** -/
theorem qaStatement_of_remaining3Lg (P : DisorderLaw) {q : QXFinal3.Par} (h : Remaining3Lg P q) :
    ImbrieModel.QAStatement P :=
  QUGSep.qaStatement_of_remaining3LW P h.toRemaining3LW

end QULg
