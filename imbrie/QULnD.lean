import imbrie.QULnMeet
import imbrie.QULdF3
import imbrie.QULjDiam
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2RL
import imbrie.QPT2Cover
import imbrie.QPRLT2
import imbrie.I1RLDefs
import imbrie.QLRun
import imbrie.QPConstExGeom
import imbrie.QPConstExRule
import imbrie.QXFinal3

/-! # QULnD · `T2LocN` at QULd's explicit families: the residual fields (worker QULn)

Round of 2026-12-07 20:00 (extra worker); log `QU_LN_log.md`.

At `F3` with QULd's families `KT2 r0 (pF c_p) gk`, `KmT2 …` (`inner (Qu e) d`, depths growing by the pass
increment `c_p a_{k+1}` and the guard margin `432 a_{k+1}`; `c_p ≤ 4000`, `r0 ≤ 481`), every box field of
`T2LocN` is a theorem:
* nesting and QUGSep's margin (`famKm_sub`, `famK_succ_sub`, `marginT2`);
* clause (iv) at clock `0` (the families lie in `Qu e`: `famK_mem`; QULc's start values via `T2RunsN.of_box0`);
* the full run's margin `AllClos (Km k) (K k)` from a diameter bound (`QLPass.allClos_of_diam`, `pass_fam`);
* the context closures of `RowRestN` on both runs from diameter bounds (`QULd.win_inner`, `QULd.hW_F3`: at
  steps `j ≥ 1` the reach collar exceeds `dK t + c_p a_{t+1}`);
* `TestRestN.guard` (`QULd.testRest_of`, `hB_F3`) and `TestRestN.meet` (`QULnMeet.meet_F3`).
* the diameters at clock `0` (start atoms have diameter `≤ a_1 = 40 ≤ c_p a_1`: QULj's `allDiam_start`).
What remains is `T2RunsND`: the class run's clocks under `GuardSepR` (`cls`), the diameters of the atoms of
both runs at the clocks `1 ≤ k ≤ j` (`diamF`, `diamC`), the class run's atom supports (`asupC`), and RLV's (iv)
at clocks `1 ≤ k ≤ j + 1` and mid-pass relations (`iv1`, `mid`), all at steps `j ≥ 1` only.

`t2LocN_of_D`, **`t2_rl_F3D`** (the field `Remaining3.t2_rl` from `T2RunsND`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2RL QPT2Cover QPRLT2
open I1RLDefs QLRun

namespace QULn

/-- **The residual of `T2LocN` at QULd's families** (`KT2 r0 (pF cp) gk`, `KmT2 r0 (pF cp) gk`), at steps
`j ≥ 1` only. Non-vacuity: `cls`, `iv1`, `mid` are statements on two different runs; `diamF`, `diamC` bound
every atom of an actual state (they fail as soon as one atom is longer than `c_p a_{k+1}`); `asupC` fails for
an atom whose operator reads a site outside its support. -/
structure T2RunsND (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop where
  cls : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
        QULb.CClockGR T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
          (ext (QuC (key F γ ω L j i)) ω) 0
          (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
            (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
          c.hist
          (QULd.KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) L ω j (key F γ ω L j i) c)
          (QULd.KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) L ω j (key F γ ω L j i) c) k
  diamF : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k, 1 ≤ k → k ≤ j →
        QLPass.AllDiam (QULd.pF cp k) (fullRun T F γ L ω j k).Y
  diamC : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k, 1 ≤ k → k ≤ j →
        QLPass.AllDiam (QULd.pF cp k)
          (frun T F γ L (Qu (key F γ ω L j i)) c (ext (QuC (key F γ ω L j i)) ω) k).Y
  asupC : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ s ≤ j,
        ∀ a, MFI.SupportedOn
          (aSupp (frun T F γ L (Qu (key F γ ω L j i)) c (ext (QuC (key F γ ω L j i)) ω) s).Y a)
          ((frun T F γ L (Qu (key F γ ω L j i)) c (ext (QuC (key F γ ω L j i)) ω) s).Y.st.atom a).op
  iv1 : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k, 1 ≤ k → k ≤ j + 1 →
        LocEq (QULd.KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) L ω j (key F γ ω L j i) c k)
          (QPLR.fZ (wpar T F γ ω) (F.D L) (QULg.Y0F T F γ L ω) I1Geom.reg0 (QULg.HF F γ L ω j) k)
          (QPLR.fZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
            (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
              (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
            I1Geom.reg0 c.hist k)
  mid : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
        LocEq (QULd.KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) L ω j (key F γ ω L j i) c k)
          (I1JPass.gpassF (wpar T F γ ω).P
            (QPLR.fZ (wpar T F γ ω) (F.D L) (QULg.Y0F T F γ L ω) I1Geom.reg0 (QULg.HF F γ L ω j) k))
          (I1JPass.gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
            (QPLR.fZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
              (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
                (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
              I1Geom.reg0 c.hist k))

theorem allDiam_mono {L : ℕ} {r r' : ℕ} {Y : GState L} (h : QLPass.AllDiam r Y) (hr : r ≤ r') :
    QLPass.AllDiam r' Y :=
  fun j x hx y hy => (h j x hx y hy).trans (by omega)

open QPConstEx QXFinal3 in
/-- **The diameters at clock `0`** (both runs: the start atoms, QULj's `allDiam_start`), for `1 ≤ c_p`. -/
theorem diam0_F3 (P : DisorderLaw) (q : Par) (γ : ℝ) {cp : ℕ} (hcp1 : 1 ≤ cp) {L : ℕ} (ω : Disorder)
    (j : ℕ) (e : CD.Key) (c : T2Class) :
    QLPass.AllDiam (QULd.pF cp 0) (fullRun (T3 P q) (F3 P q) γ L ω j 0).Y ∧
      QLPass.AllDiam (QULd.pF cp 0) (frun (T3 P q) (F3 P q) γ L (Qu e) c (ext (QuC e) ω) 0).Y := by
  have hK : PX.SB.K ((F3 P q).Pr γ ω) + 1 ≤ QULd.pF cp 0 := by
    show aT 1 - 1 + 1 ≤ cp * aT (0 + 1)
    rw [aT_one]
    omega
  have hK' : PX.SB.K ((F3 P q).Pr γ (ext (QuC e) ω)) + 1 ≤ QULd.pF cp 0 := by
    show aT 1 - 1 + 1 ≤ cp * aT (0 + 1)
    rw [aT_one]
    omega
  exact ⟨allDiam_mono (QULj.allDiam_start _ _ _ _ _ _ _) hK,
    allDiam_mono (QULj.allDiam_start _ _ _ _ _ _ _) hK'⟩

open QPConstEx QXFinal3 in
/-- **`T2LocN` at `F3` from `T2RunsND`** (`1 ≤ c_p ≤ 4000`, `r0 ≤ 481`): every box field proved. -/
theorem t2LocN_of_D (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    (hcp1 : 1 ≤ cp) (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481) (h : T2RunsND (T3 P q) (F3 P q) γ r0 cp) :
    T2LocN (T3 P q) (F3 P q) γ := by
  have dF : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (F3 P q) γ ω L j).ord.idx)
      (t : ShellIx (St (F3 P q) γ ω L j).aIdx), 1 ≤ j → CapFail (F3 P q) γ L ω j i t → ∀ c : T2Class,
        LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c → ∀ k ≤ j,
          QLPass.AllDiam (QULd.pF cp k) (fullRun (T3 P q) (F3 P q) γ L ω j k).Y := by
    intro L ω j i t hj hf c hc k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · exact (diam0_F3 P q γ hcp1 ω j (key (F3 P q) γ ω L j i) c).1
    · exact h.diamF L ω j i t hj hf c hc k hk1 hk
  have dC : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (F3 P q) γ ω L j).ord.idx)
      (t : ShellIx (St (F3 P q) γ ω L j).aIdx), 1 ≤ j → CapFail (F3 P q) γ L ω j i t → ∀ c : T2Class,
        LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c → ∀ k ≤ j,
          QLPass.AllDiam (QULd.pF cp k) (frun (T3 P q) (F3 P q) γ L (Qu (key (F3 P q) γ ω L j i)) c
            (ext (QuC (key (F3 P q) γ ω L j i)) ω) k).Y := by
    intro L ω j i t hj hf c hc k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · exact (diam0_F3 P q γ hcp1 ω j (key (F3 P q) γ ω L j i) c).2
    · exact h.diamC L ω j i t hj hf c hc k hk1 hk
  refine ⟨QULd.KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par),
    QULd.KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par), ?_, ?_, ?_⟩
  · refine T2RunsN.of_box0
      (fun L ω j i t hj hf c hc =>
        ⟨QULd.famKm_sub (Qu (key (F3 P q) γ ω L j i)) r0 (QULd.pF cp) _,
          QULd.famK_succ_sub (Qu (key (F3 P q) γ ω L j i)) r0 (QULd.pF cp) _,
          h.cls L ω j i t hj hf c hc⟩)
      (fun L ω j i t hj hf c hc k hk =>
        QLPass.allClos_of_diam (dF L ω j i t hj hf c hc k (Nat.lt_succ_iff.1 hk))
          (QULd.pass_fam (Qu (key (F3 P q) γ ω L j i)) r0 (QULd.pF cp) _ k))
      (fun L ω j i t _ _ c _ x hx => QULd.famK_mem _ _ _ _ hx)
      h.iv1 h.mid
      (fun L ω j i t _ hf c hc => QULd.marginT2 (F3 P q) γ r0 (QULd.pF cp) L ω j i t hf c hc)
  · refine ⟨h.asupC, fun L ω j i t hj hf c hc s hs a ha => ?_, fun L ω j i t hj hf c hc s hs a ha => ?_⟩
    · have hr : RowOK (F3 P q) γ L ω j i
          ⟨s, ctxG ((F3 P q).Pr γ ω) ((F3 P q).runAt γ ω L j).2 (St (F3 P q) γ ω L j) i, ∅, ∅⟩ :=
        ⟨hs, le_rfl, le_rfl⟩
      exact QULd.win_inner hr (dF L ω j i t hj hf c hc s hs)
        (QULd.hW_F3 P.densityBound (epsOf γ) hcp hr0 j s hj hs) ha
    · have hr : RowOK (F3 P q) γ L ω j i
          ⟨s, ctxG ((F3 P q).Pr γ ω) ((F3 P q).runAt γ ω L j).2 (St (F3 P q) γ ω L j) i, ∅, ∅⟩ :=
        ⟨hs, le_rfl, le_rfl⟩
      exact QULd.win_inner hr (dC L ω j i t hj hf c hc s hs)
        (QULd.hW_F3 P.densityBound (epsOf γ) hcp hr0 j s hj hs) ha
  · have hT := QULd.testRest_of (T := T3 P q) (F := F3 P q) (γ := γ) (r0 := r0) (p := QULd.pF cp)
      (QULd.hB_F3 P.densityBound (epsOf γ) hcp hr0)
      ⟨fun L ω j i t hf c hc k qb hq _ => meet_F3 P q hγ L ω j i t hf c hc k qb hq⟩
    exact ⟨fun L ω j i t _ hf c hc k qb hq hbox => (hT.loc L ω j i t hf c hc k qb hq hbox).2.1,
      fun L ω j i t _ hf c hc k qb hq hbox => (hT.loc L ω j i t hf c hc k qb hq hbox).2.2⟩

open QXFinal3 in
/-- **The field `QXFinal3.Remaining3.t2_rl` from `T2RunsND`** at QULd's families on the range. -/
theorem t2_rl_F3D (P : DisorderLaw) (q : Par) {cp r0 : ℕ} (hcp1 : 1 ≤ cp) (hcp : cp ≤ 4000)
    (hr0 : r0 ≤ 481) (h : ∀ γ, (F3 P q).InRange γ → T2RunsND (T3 P q) (F3 P q) γ r0 cp) :
    ∀ γ, (F3 P q).InRange γ → QPRLT2.RLT2Hyp (T3 P q) (F3 P q) γ :=
  fun γ hγ => t2_rl_N P q γ hγ (t2LocN_of_D P q hγ hcp1 hcp hr0 (h γ hγ))

end QULn
