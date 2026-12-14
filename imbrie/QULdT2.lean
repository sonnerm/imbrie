import imbrie.QULdT1
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPRLT2
import imbrie.QUGSepT2

/-! # QULdT2 · the Type II box families: `margin`, `RowRest`, `TestRest` (worker QULd)

Round of 2026-12-07 19:00, Item 3, row `QULd`. Log: `QU_LD_log.md`.

The families of `QUGSep.T2LocG` (hence `QPLR.T2Loc`): `KT2 r0 p g L ω j e c k = inner L (Qu e) (dK r0 p g k)`,
`KmT2 … = inner L (Qu e) (dKm r0 p g k)` (`Qu e` is the box `Q_g` of the principal: `regKey` puts
`lo e = Q_g.lo − 1`, `hi e = Q_g.hi`).

* `marginT2`: the field `margin` of `QUGSep.T2RunsG` holds for these families, for every `F`.
* `T2RunsD`, `T2RunsD.toT2RunsG`.
* `rowRest_of`: `QPLR.RowRest` from the numeric condition `hW` (for `j ≥ 1`: an atom of diameter
  `Dw t` meeting a window inside the context `ctxG` of step `j` lies in `K t`) and `RowRestD` (the
  support clauses, the diameters `Dw t` at the row's clock on both runs for `j ≥ 1`, and `row0`, the
  rows of step `0` verbatim: see the log, finding F3, for why no family can give them).
* `testRest_of`: `QPLR.TestRest` from the numeric condition `hB` of Type I and `TestRestD` (`B` meets
  the volume); the clause `k ≤ j` is proved (`I1OpRun.runHist_clock`).
* `t2LocG_of`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULd

open ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPRLT2

/-! ## 1. The families and the `margin` field -/

/-- **The Type II family `K`.** -/
def KT2 (r0 : ℕ) (p g : ℕ → ℕ) : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L) :=
  fun L _ _ e _ k => famK L (Qu e) r0 p g k

/-- **The Type II family `Km`.** -/
def KmT2 (r0 : ℕ) (p g : ℕ → ℕ) : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L) :=
  fun L _ _ e _ k => famKm L (Qu e) r0 p g k

variable {T : T2Par} {F : RuleFam} {γ : ℝ}

/-- **The field `margin` of `QUGSep.T2RunsG` holds for the families**, for every `F`. -/
theorem marginT2 (F : RuleFam) (γ : ℝ) (r0 : ℕ) (p : ℕ → ℕ) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
        LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
          QUGSep.Margin (KT2 r0 p (QUGSep.gk F.par) L ω j (key F γ ω L j i) c (k + 1))
            (KmT2 r0 p (QUGSep.gk F.par) L ω j (key F γ ω L j i) c k) (QUGSep.gk F.par k) :=
  fun L ω j i _ _ _ _ k _ => margin_fam (Qu (key F γ ω L j i)) r0 p (QUGSep.gk F.par) k

/-- **`QUGSep.T2RunsG` at the families, without the box fields**: per clock `k ≤ j` the clock
hypotheses of the full run and of the class run (`CClockG`; the nesting and the `margin` are proved
for the families), and RLV's `iv`, `mid` between their formal runs. -/
structure T2RunsD (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 : ℕ) (p : ℕ → ℕ) : Prop where
  full : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
        QUGSep.CClockG T.fp (wpar T F γ ω) (F.D L) ω 0
          (FC.fstartY (wpar T F γ ω).P (F.n γ) (SB.mask (F.n γ) ω) ω 0 L (F.plus L))
          (FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j)
          (KT2 r0 p (QUGSep.gk F.par) L ω j (key F γ ω L j i) c)
          (KmT2 r0 p (QUGSep.gk F.par) L ω j (key F γ ω L j i) c) k
  cls : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
        QUGSep.CClockG T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
          (ext (QuC (key F γ ω L j i)) ω) 0
          (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
            (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
          c.hist
          (KT2 r0 p (QUGSep.gk F.par) L ω j (key F γ ω L j i) c)
          (KmT2 r0 p (QUGSep.gk F.par) L ω j (key F γ ω L j i) c) k
  iv : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k ≤ j + 1,
        QLRun.LocEq (KT2 r0 p (QUGSep.gk F.par) L ω j (key F γ ω L j i) c k)
          (QPLR.fZ (wpar T F γ ω) (F.D L)
            (FC.fstartY (wpar T F γ ω).P (F.n γ) (SB.mask (F.n γ) ω) ω 0 L (F.plus L)) I1Geom.reg0
            (FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j) k)
          (QPLR.fZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
            (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
              (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
            I1Geom.reg0 c.hist k)
  mid : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
        QLRun.LocEq (KmT2 r0 p (QUGSep.gk F.par) L ω j (key F γ ω L j i) c k)
          (I1JPass.gpassF (wpar T F γ ω).P (QPLR.fZ (wpar T F γ ω) (F.D L)
            (FC.fstartY (wpar T F γ ω).P (F.n γ) (SB.mask (F.n γ) ω) ω 0 L (F.plus L)) I1Geom.reg0
            (FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j) k))
          (I1JPass.gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
            (QPLR.fZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
              (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
                (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
              I1Geom.reg0 c.hist k))

theorem T2RunsD.toT2RunsG {r0 : ℕ} {p : ℕ → ℕ} (h : T2RunsD T F γ r0 p) :
    QUGSep.T2RunsG T F γ (KT2 r0 p (QUGSep.gk F.par)) (KmT2 r0 p (QUGSep.gk F.par)) :=
  ⟨fun L ω j i t hf c hc =>
    ⟨⟨famKm_sub (Qu (key F γ ω L j i)) r0 p _, famK_succ_sub (Qu (key F γ ω L j i)) r0 p _,
        h.full L ω j i t hf c hc⟩,
      ⟨famKm_sub (Qu (key F γ ω L j i)) r0 p _, famK_succ_sub (Qu (key F γ ω L j i)) r0 p _,
        h.cls L ω j i t hf c hc⟩,
      h.iv L ω j i t hf c hc, h.mid L ω j i t hf c hc⟩,
    marginT2 F γ r0 p⟩

/-! ## 2. `RowRest` -/

/-- **The box `Q_g` of the principal is `Qu (key …)`.** -/
theorem icc_boxG_sub_Qu (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) :
    Finset.Icc (boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (St F γ ω L j) i).lo
        (boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (St F γ ω L j) i).hi ⊆
      Qu (key F γ ω L j i) := by
  intro z hz
  simp only [Finset.mem_Icc] at hz
  simp only [Qu, key, QPEvents.regKey, CD.lo, CD.hi, Finset.mem_Icc]
  omega

/-- **The non-box part of `QPLR.RowRest`**: the support clauses of `WinClos` (both runs), the
diameter `Dw t` of the atoms of both runs at the row's clock for steps `j ≥ 1`, and the rows of step
`0` (`row0`, `WinClos` itself: at step `0` the reach is `0` and no family can serve, log F3). -/
structure RowRestD (T : T2Par) (F : RuleFam) (γ : ℝ) (Dw : ℕ → ℕ)
    (K : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)) : Prop where
  asup : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ r : KRow, RowOK F γ L ω j i r →
        (∀ a, MFI.SupportedOn (I1RLDefs.aSupp (QPT2RL.fullRun T F γ L ω j r.t).Y a)
          ((QPT2RL.fullRun T F γ L ω j r.t).Y.st.atom a).op) ∧
        (∀ a, MFI.SupportedOn
          (I1RLDefs.aSupp (frun T F γ L (Qu (key F γ ω L j i)) c (ext (QuC (key F γ ω L j i)) ω) r.t).Y a)
          ((frun T F γ L (Qu (key F γ ω L j i)) c (ext (QuC (key F γ ω L j i)) ω) r.t).Y.st.atom a).op)
  diam : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ r : KRow, RowOK F γ L ω j i r → 1 ≤ j →
        QLPass.AllDiam (Dw r.t) (QPT2RL.fullRun T F γ L ω j r.t).Y ∧
          QLPass.AllDiam (Dw r.t)
            (frun T F γ L (Qu (key F γ ω L j i)) c (ext (QuC (key F γ ω L j i)) ω) r.t).Y
  row0 : ∀ (L : ℕ) (ω : Disorder) (i : (St F γ ω L 0).ord.idx)
    (t : ShellIx (St F γ ω L 0).aIdx), CapFail F γ L ω 0 i t → ∀ c : T2Class,
      LocData F γ L ω 0 (key F γ ω L 0 i) c → ∀ r : KRow, RowOK F γ L ω 0 i r →
        QPRLV2Row.WinClos (K L ω 0 (key F γ ω L 0 i) c r.t) (QPRLV2Row.winSites L r.I)
            (QPT2RL.fullRun T F γ L ω 0 r.t).Y ∧
          QPRLV2Row.WinClos (K L ω 0 (key F γ ω L 0 i) c r.t) (QPRLV2Row.winSites L r.I)
            (frun T F γ L (Qu (key F γ ω L 0 i)) c (ext (QuC (key F γ ω L 0 i)) ω) r.t).Y

/-- **An atom of diameter `≤ D` meeting a window inside the context of step `j` lies in the inner box
of `Qu (key …)` of depth `d`** once `d + D ≤ reach_{j+1} + 1`. -/
theorem win_inner {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx} {r : KRow}
    (hr : RowOK F γ L ω j i r) {Y : GState L} {D d : ℕ} (hdiam : QLPass.AllDiam D Y)
    (hd : d + D ≤ reach F.bp (F.P γ) (j + 1) + 1) {a : Y.st.aIdx}
    (ha : ¬ Disjoint (I1RLDefs.aSupp Y a) (QPRLV2Row.winSites L r.I)) :
    I1RLDefs.aSupp Y a ⊆ inner L (Qu (key F γ ω L j i)) d := by
  obtain ⟨y0, hy0, hyw⟩ := Finset.not_disjoint_iff.1 ha
  have hyw' := (Finset.mem_filter.1 hyw).2
  intro x hx
  have h1 := hdiam a y0 hy0 x hx
  have h2 := hdiam a x hx y0 hy0
  have hk : (St F γ ω L j).k = 1 + j := runStW_clock _ _ _ _ _ _ j
  refine ctx_inner (s := -(D : ℤ)) (icc_boxG_sub_Qu L ω j i) ?_ ?_ ?_
  · rw [hk, Nat.add_comm 1 j, reach_Pr]
    omega
  · have := hr.2.1
    omega
  · have := hr.2.2
    omega

/-- **`QPLR.RowRest` at the family `KT2`** from `RowRestD` and the numeric condition `hW`. -/
theorem rowRest_of {r0 : ℕ} {p : ℕ → ℕ} {Dw : ℕ → ℕ}
    (hW : ∀ j t, 1 ≤ j → t ≤ j →
      dK r0 p (QUGSep.gk F.par) t + Dw t ≤ reach F.bp (F.P γ) (j + 1) + 1)
    (R : RowRestD T F γ Dw (KT2 r0 p (QUGSep.gk F.par))) :
    QPLR.RowRest T F γ (KT2 r0 p (QUGSep.gk F.par)) := by
  refine ⟨fun L ω j i t hf c hc r hr => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact R.row0 L ω i t hf c hc r hr
  · obtain ⟨hs, hs'⟩ := R.asup L ω j i t hf c hc r hr
    obtain ⟨hd, hd'⟩ := R.diam L ω j i t hf c hc r hr hj
    have hw := hW j r.t hj hr.1
    exact ⟨⟨hs, fun a ha => win_inner hr hd hw ha⟩, ⟨hs', fun a ha => win_inner hr hd' hw ha⟩⟩

/-! ## 3. `TestRest` -/

/-- **The non-box part of `QPLR.TestRest`**: a birth of the class's history whose box lies in `Q`
has `B` meeting the volume. -/
structure TestRestD (T : T2Par) (F : RuleFam) (γ : ℝ) : Prop where
  bvol : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k, ∀ q ∈ I1OpRun.birthsAt c.hist k,
        locBox T F γ L (QuC (key F γ ω L j i)) (Qu (key F γ ω L j i)) c ω k q ⊆ Qu (key F γ ω L j i) →
          (clip L q.2.1).Nonempty

/-- The births of the class's history have clock `< j`. -/
theorem clock_lt_of_locData {L : ℕ} {ω : Disorder} {j : ℕ} {e : CD.Key} {c : T2Class}
    (hc : LocData F γ L ω j e c) {k : ℕ} {q : PP.Iv × PP.Iv × PP.Iv}
    (hq : q ∈ I1OpRun.birthsAt c.hist k) : k < j := by
  obtain ⟨β, hβ, hk, -⟩ := I1TAdm.mem_birthsAt.1 hq
  rw [hc.1] at hβ
  have hβ' := List.mem_of_mem_filter hβ
  rw [← hk]
  exact I1OpRun.runHist_clock _ _ _ _ _ j β hβ'

/-- **`QPLR.TestRest` at the family `KmT2`** from `TestRestD` and the numeric condition `hB` (the same
as for Type I). -/
theorem testRest_of {r0 : ℕ} {p : ℕ → ℕ}
    (hB : ∀ k, dKm r0 p (QUGSep.gk F.par) k ≤
      F.bp.Kcmp * (F.P γ).a (k + 1) + (reach F.bp (F.P γ) (k + 1) + F.bp.Cinv * (F.P γ).a (k + 1) + 3))
    (G : TestRestD T F γ) : QPLR.TestRest T F γ (KmT2 r0 p (QUGSep.gk F.par)) := by
  refine ⟨fun L ω j i t hf c hc k q hq hbox => ⟨(clock_lt_of_locData hc hq).le,
    G.bvol L ω j i t hf c hc k q hq hbox, ?_⟩⟩
  have hk : (FC.wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
      (frun T F γ L (Qu (key F γ ω L j i)) c (ext (QuC (key F γ ω L j i)) ω) k)).st.k = k + 1 :=
    QPRLVGate.clock_frun T F γ L _ c _ k
  have hbox' : (I1WRun.boxS F.bp (F.Pr γ (ext (QuC (key F γ ω L j i)) ω)) 0 L (k + 1) q.2.2).sites ⊆
      Qu (key F γ ω L j i) := by
    unfold locBox at hbox
    rw [hk] at hbox
    exact hbox
  exact (clip_inner_of_boxS hbox').trans (inner_anti (hB k))

/-! ## 4. `T2LocG` -/

/-- **`QUGSep.T2LocG` from the families**: `T2RunsD`, `RowRestD`, `TestRestD` and the numeric
conditions `hW`, `hB`. -/
theorem t2LocG_of {r0 : ℕ} {p : ℕ → ℕ} {Dw : ℕ → ℕ}
    (hW : ∀ j t, 1 ≤ j → t ≤ j →
      dK r0 p (QUGSep.gk F.par) t + Dw t ≤ reach F.bp (F.P γ) (j + 1) + 1)
    (hB : ∀ k, dKm r0 p (QUGSep.gk F.par) k ≤
      F.bp.Kcmp * (F.P γ).a (k + 1) + (reach F.bp (F.P γ) (k + 1) + F.bp.Cinv * (F.P γ).a (k + 1) + 3))
    (hT : T2RunsD T F γ r0 p) (R : RowRestD T F γ Dw (KT2 r0 p (QUGSep.gk F.par)))
    (G : TestRestD T F γ) : QUGSep.T2LocG T F γ :=
  ⟨KT2 r0 p (QUGSep.gk F.par), KmT2 r0 p (QUGSep.gk F.par), hT.toT2RunsG, rowRest_of hW R,
    testRest_of hB G⟩

end QULd
