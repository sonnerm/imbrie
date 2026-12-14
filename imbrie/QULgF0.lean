import imbrie.QULgClass
import imbrie.QULaMech
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover

/-! # QULgF0 · F0 refutes the corrected `QPLR.T2Loc` (conditionally on one actual capped shell)

Round of 2026-12-07 19:00, worker QULg (item 3, `T2Loc`); log `QU_LG_log.md`.

Worker QULa proved every step of F0 (`QU_GSEP_log.md`) on the actual definitions, for any mask and any
sample (`QULaMech`). Here they are put together for the Type II class run at upstream's corrected sample
`ext (QuC e) ω`:

* the FULL run (actual history `rHY … j`, admissible for its own guard oracle: `QULgFull.admC_full`) has
  `lo e ≤ S.lo` for every clock-0 birth with `B.lo = lo e + 1` when `ω` is soft at the collar site `lo e`
  (`QULa.witness_guard_lo`);
* such a birth is in the class history (its guard meets `QIv e`: `trip_mem_class`);
* the CLASS run's mask is hard at `lo e ∉ Qu e` (`QULgClass.maskFn_off`), so its start has the positive
  atom at `lo e`, booked on `{lo e − 1, lo e, lo e + 1}`, assigned to that birth and leaving `clip S`
  (`QULa.not_asgIn_wPass0`);
* hence `QPLR.T2Runs`, and `QPLR.T2Loc`, is false (`not_t2Loc_F0`), for every choice of boxes.

The only conditions: an actual capped shell whose key has `1 ≤ lo e`, `lo e + 1 < L`, `ω` soft at `lo e`,
a clock-0 birth of the actual history with `B.lo = lo e + 1`, and prefix depth `K = a_1 − 1 ≥ 2` (at `F3`,
`a_1 = 40`, QULa). No capped shell is known in Lean, so this is a conditional refutation, of the same
kind as `QU_LEFT_log.md`'s; nothing in the definitions excludes the configuration. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RS QPT2Cat QPT2Cover

namespace QULg

variable {T : T2Par} {F : QPRun.RuleFam} {γ : ℝ}

/-- **The class of the actual record data** (actual local history and mask; no rows, no pivots). -/
def actClass (F : QPRun.RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (e : CD.Key) : T2Class :=
  ⟨sitesOf (CD.lo e + 1) (QPT2Code.maskBits (F.n γ).τ0 ω (CD.lo e + 1) (QPT2Code.mQ e)),
    QPT2Code.locHist F γ L ω j e, [], []⟩

theorem locData_actClass (L : ℕ) (ω : Disorder) (j : ℕ) (e : CD.Key) :
    QPRLT2.LocData F γ L ω j e (actClass F γ L ω j e) :=
  ⟨rfl, rfl⟩

/-- **An actual birth whose `B` starts at the left end of `Q` is a birth of the class history.** -/
theorem trip_mem_class {L : ℕ} {ω : Disorder} {j : ℕ} {e : CD.Key} {c : T2Class}
    (hc : QPRLT2.LocData F γ L ω j e c) {β : PX.FH.BirthRec} (hβ : β ∈ HF F γ L ω j) (hk : β.k = 0)
    (hBS : β.B.Sub β.S) (hB : β.B.lo = CD.lo e + 1) : β.trip ∈ PX.FH.Hist.trips c.hist 0 := by
  rw [hc.1]
  have hle := β.B.le
  have h1 : β.S.lo ≤ CD.lo e + 1 := by have := hBS.1; omega
  have h2 : CD.lo e + 1 ≤ β.S.hi := by have := hBS.2; omega
  refine List.mem_map.2 ⟨β, List.mem_filter.2 ⟨List.mem_filter.2 ⟨hβ, ?_⟩, by simp [hk]⟩, rfl⟩
  simp only [decide_eq_true_eq]
  exact ⟨h1.trans (le_max_left _ _), h2⟩

/-- **F0 refutes `QPLR.T2Loc`**: one actual capped shell whose key has its collar site `lo e = x`
soft at `ω` (`1 ≤ x`, `x + 1 < L`) and one clock-0 birth of the actual history with `B.lo = x + 1`
(prefix depth `≥ 2`) make `T2Loc` false. -/
theorem not_t2Loc_F0 {C θ0 β' : ℝ} {Kc : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc) (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1)
    (hτ : 0 < F.bp.τ0) (hK : 2 ≤ PX.SB.K (F.P γ)) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t)
    (x : Fin L) (hxe : (x.val : ℤ) = CD.lo (key F γ ω L j i)) (hx1 : 1 ≤ x.val) (hxL : x.val + 1 < L)
    (hsoft : PX.SB.mask (F.n γ) ω (x.val : ℤ) = false) {β : PX.FH.BirthRec}
    (hβ : β ∈ HF F γ L ω j) (hk : β.k = 0) (hB : β.B.lo = (x.val : ℤ) + 1) :
    ¬ QPLR.T2Loc T F γ := by
  set e := key F γ ω L j i with he
  set c := actClass F γ L ω j e with hcdef
  have hc : QPRLT2.LocData F γ L ω j e c := locData_actClass L ω j e
  have hA := admC_full (T := T) h hϑ hτ hf.1 L j
  have hBS : β.B.Sub β.S := (hA.recs β hβ).BS
  have hle := β.B.le
  have hB1 : β.B.lo ≤ (x.val : ℤ) + 1 := hB.le
  have hB2 : (x.val : ℤ) + 1 ≤ β.B.hi := by omega
  have hBΛ : (clip L β.B).Nonempty := QULa.clip_nonempty_of hxL hB1 hB2
  have hsoft' : PX.SB.mask (F.n γ) ω (0 + (x.val : ℤ)) = false := by simpa using hsoft
  have hS : (x.val : ℤ) ≤ β.S.lo := QULa.witness_guard_lo hA hsoft' hβ hk hB hBΛ
  have hmem : β.trip ∈ PX.FH.Hist.trips c.hist 0 := trip_mem_class hc hβ hk hBS (by rw [hB, hxe])
  have hxQ : (0 : ℤ) + (x.val : ℤ) ∉ Qu e := by
    simp only [Qu, Finset.mem_Icc]
    omega
  have hhard : maskFn (Qu e) c ((0 : ℤ) + (x.val : ℤ)) = true := maskFn_off c hxQ
  refine not_t2Loc_of_classAsg (T := T) hf hc (Nat.zero_le j) hmem hBΛ ?_
  exact QULa.not_asgIn_wPass0 T.fp (wpar T F γ (ext (QuC e) ω)) (F.D L) (ext (QuC e) ω)
    I1Geom.reg0 c.hist (wpar T F γ (ext (QuC e) ω)).P (P0 := (wpar T F γ (ext (QuC e) ω)).P) hK
    hhard hx1 hxL hB1 hB2 hS

/-- **At `F3`** (`T3 P q`, `F3 P q`, `γ` in range), the same. -/
theorem not_t2Loc_F0_F3 (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) (hK : 2 ≤ PX.SB.K ((QXFinal3.F3 P q).P γ)) {L : ℕ}
    {ω : Disorder} {j : ℕ} {i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx}
    {t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx} (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t)
    (x : Fin L) (hxe : (x.val : ℤ) = CD.lo (key (QXFinal3.F3 P q) γ ω L j i)) (hx1 : 1 ≤ x.val)
    (hxL : x.val + 1 < L) (hsoft : PX.SB.mask ((QXFinal3.F3 P q).n γ) ω (x.val : ℤ) = false)
    {β : PX.FH.BirthRec} (hβ : β ∈ HF (QXFinal3.F3 P q) γ L ω j) (hk : β.k = 0)
    (hB : β.B.lo = (x.val : ℤ) + 1) :
    ¬ QPLR.T2Loc (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ :=
  not_t2Loc_F0 (QXFinal.legal_X _ hγ) (QPConstEx.T2of_ϑ_one _ _ _) (QPConstEx.τT_pos _) hK hf x hxe
    hx1 hxL hsoft hβ hk hB

/-- **Hence `QPLR.Remaining3L` is false** as soon as one coupling of the range has such a shell. -/
theorem not_remaining3L_F0 (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) (hK : 2 ≤ PX.SB.K ((QXFinal3.F3 P q).P γ)) {L : ℕ}
    {ω : Disorder} {j : ℕ} {i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx}
    {t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx} (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t)
    (x : Fin L) (hxe : (x.val : ℤ) = CD.lo (key (QXFinal3.F3 P q) γ ω L j i)) (hx1 : 1 ≤ x.val)
    (hxL : x.val + 1 < L) (hsoft : PX.SB.mask ((QXFinal3.F3 P q).n γ) ω (x.val : ℤ) = false)
    {β : PX.FH.BirthRec} (hβ : β ∈ HF (QXFinal3.F3 P q) γ L ω j) (hk : β.k = 0)
    (hB : β.B.lo = (x.val : ℤ) + 1) : ¬ QPLR.Remaining3L P q :=
  fun hR => not_t2Loc_F0_F3 P q hγ hK hf x hxe hx1 hxL hsoft hβ hk hB (hR.t2loc γ hγ)

end QULg
