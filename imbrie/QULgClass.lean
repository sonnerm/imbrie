import imbrie.QULgFull
import imbrie.QUCLoc
import imbrie.QULeftMech
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code

/-! # QULgClass · the class run of a Type II record: its mask, where F0 bites, the left-boundary regression

Round of 2026-12-07 19:00, worker QULg (item 3, `T2Loc`); log `QU_LG_log.md`.

**1. What the class run is.** The class run `frun T F γ L (Qu e) c (ext (QuC e) ω)` has the mask
`maskFn (Qu e) c` (the class's mask on `Q = Qu e`, hard outside). With the actual local data (`LocData`:
`c.mask` = the hard sites of `ω` in `Q`) and `τ₀ ≤ 1` (a field of `FC.LegalRunHyp`), this mask IS the
rule's mask at the class sample `ext (QuC e) ω` at every site `x ≥ 0` (`maskFn_eq_mask`; the prefix reads
the mask on `Λ` only). So the class run is the canonical completed run at the class sample, but along a
FOREIGN history: the restriction to `Q` of the actual history at `ω`, whose guards were computed on the
full run at `ω`.

**2. Where F0 bites (`QU_GSEP_log.md` F0, Type II form).** At the class sample every site of `Λ` outside
`Qu e` is hard (`maskFn_off`, `Γ = 1` off `QuC e`), while at `ω` the collar site `lo e` may be soft. So the
local-run mechanism of F0 applies verbatim to the class run: an atom of the class run's start at a hard
site outside `Q` can be assigned to a birth of `c.hist` whose guard (computed at `ω`) does not contain
its booking. `not_t2Loc_of_classAsg`: ONE such assignment failure at one actual capped shell refutes
`QPLR.T2Loc` (for every choice of boxes: `GuardSep` reads no box). The existence of the atom on the
actual definitions is QULa's item (same start `FC.fstartY`, any mask); it is not re-proved here.

**3. The left-boundary regression.** `QU_LEFT_log.md` refuted the OLD `T2Loc` (sample `ext (Qu e) ω`) at
left-clipped keys: `T2Runs`' `iv` at clock 0 is a `LocEq (K 0)` between the two starts, which forces equal
`J_{−1}` as soon as `0 ∈ K 0` (`QULeftMech.bond_eq_of_locEq_wRunPC`), while the row `r0` (window `{0}`)
forces `0 ∈ K 0`; with `J_{−1}(ext (Qu e) ω) = 0 ≠ J_{−1}(ω)` that is a contradiction. At upstream's
corrected sample: whenever the principal's context reaches site `0` (the only case in which a row window
contains `0`), the key is left-clipped, `−1 ∈ QuC e` (so `QULeftMech.not_locEq_fullRun_frun`, which needs
`−1 ∉ Q`, does not apply), `J_{−1}` is the same at both samples (so `QULeftMech.not_locEq_wRunPC`, which
needs different `J_{−1}`, does not apply), and the boundary atoms of the two clock-0 states are equal
(`regression_left`, from `QUCLoc.bareTerm_boundary_eq`). The constraint that the old proof turned into a
contradiction is now satisfied (`boundary_constraint_holds`). Contrast: `old_sample_refuted`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.RS PX.RP QPT2Cat QPT2Cover QPT2Code

namespace QULg

variable {T : T2Par} {F : QPRun.RuleFam} {γ : ℝ}

/-! ## 1. The class mask is the rule's mask at the class sample on `x ≥ 0` -/

theorem mem_sitesOf_maskBits_of {τ0 : ℝ} {ω : Disorder} {q : ℤ} {m : ℕ} {x : ℤ}
    (h1 : q ≤ x) (h2 : x < q + m) (h3 : τ0 ≤ |transverse ω x|) :
    x ∈ sitesOf q (maskBits τ0 ω q m) := by
  have hlen : (maskBits τ0 ω q m).length = m := by
    unfold maskBits; rw [List.length_map, List.length_range]
  simp only [sitesOf, Finset.mem_image, Finset.mem_filter, Finset.mem_range, hlen]
  have hi : (x - q).toNat < m := by omega
  refine ⟨(x - q).toNat, ⟨hi, ?_⟩, by omega⟩
  have hg : (maskBits τ0 ω q m).getD (x - q).toNat false =
      Birth.Stage.hardMask τ0 ω (q + (((x - q).toNat : ℕ) : ℤ)) := by
    unfold maskBits
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    rfl
  rw [hg]
  have e : q + (((x - q).toNat : ℕ) : ℤ) = x := by omega
  rw [e]
  simpa [Birth.Stage.hardMask] using h3

/-- **The class's mask with the actual local data**: a site is in `c.mask` iff it is a site of `Qu e`
that is hard at `ω`. -/
theorem mem_mask_iff {L : ℕ} {ω : Disorder} {j : ℕ} {e : CD.Key} {c : T2Class}
    (hc : QPRLT2.LocData F γ L ω j e c) {x : ℤ} :
    x ∈ c.mask ↔ x ∈ Qu e ∧ (F.n γ).τ0 ≤ |transverse ω x| := by
  rw [hc.2]
  constructor
  · intro hx
    obtain ⟨h1, h2, h3⟩ := mem_sitesOf_maskBits hx
    refine ⟨?_, h3⟩
    simp only [Qu, Finset.mem_Icc, mQ] at h2 ⊢
    omega
  · rintro ⟨hx, h3⟩
    simp only [Qu, Finset.mem_Icc] at hx
    exact mem_sitesOf_maskBits_of (by omega) (by simp only [mQ]; omega) h3

/-- **Off `Q` the class mask is hard** (at every site, in particular at the collar site `lo e ∈ Λ`,
whatever `ω` is there: the Type II source of F0). -/
theorem maskFn_off {Q : Finset ℤ} (c : T2Class) {x : ℤ} (hx : x ∉ Q) : maskFn Q c x = true := by
  simp [maskFn, hx]

/-- **The class mask is the rule's mask at the class sample** at every site `x ≥ 0` (actual local
data, `τ₀ ≤ 1`). -/
theorem maskFn_eq_mask {L : ℕ} {ω : Disorder} {j : ℕ} {e : CD.Key} {c : T2Class}
    (hc : QPRLT2.LocData F γ L ω j e c) (hτ1 : (F.n γ).τ0 ≤ 1) {x : ℤ} (hx : 0 ≤ x) :
    maskFn (Qu e) c x = PX.SB.mask (F.n γ) (ext (QuC e) ω) x := by
  unfold maskFn PX.SB.mask Birth.Stage.hardMask
  rw [decide_eq_decide]
  by_cases hq : x ∈ Qu e
  · have ht : transverse ω x = transverse (ext (QuC e) ω) x :=
      (blockEq_ext (QuC e) ω x (Qu_subset_QuC e hq)).2.1
    rw [← ht, mem_mask_iff hc]
    simp [hq]
  · have hS : x ∉ QuC e := by
      rw [mem_QuC_iff]
      rintro (h | ⟨-, h, -⟩)
      · exact hq h
      · omega
    have ht : transverse (ext (QuC e) ω) x = 1 := by
      rw [ext_apply]
      simp [transverse, hS]
    rw [ht]
    simp [hq, hτ1]

/-! ## 2. F0 on the class run: one assignment failure refutes `T2Loc` -/

/-- **The last step of F0 for Type II.** If at one actual capped shell, for a class with the actual
local data, at a clock `k ≤ j`, some birth `(C, B, S)` of the class history meeting `Λ` has an item of
the class run's completed intermediate state assigned to it outside `clip S`, then `QPLR.T2Loc` is
false (for every choice of box families). -/
theorem not_t2Loc_of_classAsg {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t) {c : T2Class}
    (hc : QPRLT2.LocData F γ L ω j (key F γ ω L j i) c) {k : ℕ} (hk : k ≤ j)
    {q : PP.Iv × PP.Iv × PP.Iv} (hq : q ∈ PX.FH.Hist.trips c.hist k) (hB : (clip L q.2.1).Nonempty)
    (hbad : ¬ QPGLoc.AsgIn (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (clip L q.2.2)
      (FC.wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
        (frun T F γ L (Qu (key F γ ω L j i)) c (ext (QuC (key F γ ω L j i)) ω) k)) q.1 q.2.1) :
    ¬ QPLR.T2Loc T F γ := by
  rintro ⟨K, Km, hr, -, -⟩
  exact hbad (((hr.two L ω j i t hf c hc).c'.clock k (Nat.lt_succ_of_le hk)).step.gs.asg q hq hB)

/-- **The same on the formal side** (`gs'` of the class run's `CClock.step`). -/
theorem not_t2Loc_of_classAsgF {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t) {c : T2Class}
    (hc : QPRLT2.LocData F γ L ω j (key F γ ω L j i) c) {k : ℕ} (hk : k ≤ j)
    {q : PP.Iv × PP.Iv × PP.Iv} (hq : q ∈ PX.FH.Hist.trips c.hist k) (hB : (clip L q.2.1).Nonempty)
    (hbad : ¬ QPGLoc.AsgIn (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (clip L q.2.2)
      (I1JPass.gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
        (QPLR.fZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
          (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
            (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
          I1Geom.reg0 c.hist k)) q.1 q.2.1) :
    ¬ QPLR.T2Loc T F γ := by
  rintro ⟨K, Km, hr, -, -⟩
  exact hbad (((hr.two L ω j i t hf c hc).c'.clock k (Nat.lt_succ_of_le hk)).step.gs'.asg q hq hB)

/-- **The full run is not where F0 bites**: its `GuardSep.asg` holds at every birth of every clock
`k ≤ j` (`QULgFull.stepRestC_full`), on the completed and the formal state. -/
theorem full_asg {C θ0 β' : ℝ} {Kc : Count.Consts} (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ) {ω : Disorder}
    (hu : AJGood.UnitBox ω) (L j k : ℕ) (hk : k ≤ j) {q : PP.Iv × PP.Iv × PP.Iv}
    (hq : q ∈ (HF F γ L ω j).trips k) (hB : (clip L q.2.1).Nonempty) :
    QPGLoc.AsgIn (wpar T F γ ω).P (clip L q.2.2) (FC.wPassC T.fp (wpar T F γ ω) (RF T F γ L ω j k))
        q.1 q.2.1 ∧
      QPGLoc.AsgIn (wpar T F γ ω).P (clip L q.2.2)
        (I1JPass.gpassF (wpar T F γ ω).P (ZF T F γ L ω j k)) q.1 q.2.1 := by
  have hs := stepRest_full h hϑ hτ hfp hu L j k hk
  exact ⟨hs.st.asg q hq hB, hs.st'.asg q hq hB⟩

/-- **The bridge of the guard oracle, stated**: every birth of the actual history carries the guard
computed on the full completed run after its pass (`GF.gC`), by `admC_full`. -/
theorem guard_full {C θ0 β' : ℝ} {Kc : Count.Consts} (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (L j : ℕ) {β : PX.FH.BirthRec} (hβ : β ∈ HF F γ L ω j) :
    β.S = GF.gC T.fp (wpar T F γ ω) (F.D L) ω 0 (Y0F T F γ L ω) I1Geom.reg0 (HF F γ L ω j) β.k β.B :=
  ((admC_full (T := T) h hϑ hτ hu L j).recs β hβ).guard

/-! ## 3. The left-boundary regression -/

/-- **Regression of `QU_LEFT_log.md`'s refutation at the corrected sample.** If the principal's
context reaches site `0` (the only case in which a window of a row `RowOK` can contain `0`, i.e. in which
`RowRest` can force `0 ∈ K 0`), then the key is left-clipped, the sample box contains `−1`, the boundary
bond `J_{−1}` is the same at the class sample and at `ω`, and the boundary atoms `inl (inr 0)` of the two
clock-0 states (supported on `{0}`) have the same operator. -/
theorem regression_left (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (c : T2Class)
    (N : ℕ) (h0 : (ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (St F γ ω L j) i).lo ≤ 0) :
    CD.lo (key F γ ω L j i) = -1 ∧ (-1 : ℤ) ∈ QuC (key F γ ω L j i) ∧
      bond (ext (QuC (key F γ ω L j i)) ω) (-1) = bond ω (-1) ∧
      ((frun T F γ L (Qu (key F γ ω L j i)) c (ext (QuC (key F γ ω L j i)) ω) 0).Y.st.atom
          (Sum.inl (Sum.inr 0))).op =
        ((QPT2RL.fullRun T F γ L ω N 0).Y.st.atom (Sum.inl (Sum.inr 0))).op := by
  have hlo := QULeftMech.ctx_zero_left F γ ω L j i h0
  have hhi : -1 ≤ CD.hi (key F γ ω L j i) := by
    have := QULeftMech.key_hi_ge F γ ω L j i
    omega
  refine ⟨hlo, QUCLoc.mem_QuC_of_clip hlo le_rfl hhi, QUCLoc.bond_boundary hlo hhi ω, ?_⟩
  show (bareTerm (ext (QuC (key F γ ω L j i)) ω) 0 (Sum.inr 0) : Op L) = bareTerm ω 0 (Sum.inr 0)
  exact QUCLoc.bareTerm_boundary_eq hlo hhi ω

/-- **The constraint the old refutation turned into a contradiction now holds**: whatever box `K ∋ 0`
and whatever relation `LocEq K` between the two clock-0 states, the equality of `J_{−1}` that it forces
(`QULeftMech.bond_eq_of_locEq_wRunPC`) is TRUE at the corrected sample when the context reaches `0`. -/
theorem boundary_constraint_holds (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (h0 : (ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (St F γ ω L j) i).lo ≤ 0) :
    ¬ (bond ω (-1) ≠ bond (ext (QuC (key F γ ω L j i)) ω) (-1)) := by
  have hlo := QULeftMech.ctx_zero_left F γ ω L j i h0
  have hhi : -1 ≤ CD.hi (key F γ ω L j i) := by
    have := QULeftMech.key_hi_ge F γ ω L j i
    omega
  rw [QUCLoc.bond_boundary hlo hhi ω]
  exact fun h => h rfl

/-- **Contrast, the old sample**: with `ext (Qu e) ω` (as before QUC) no clock-0 `LocEq` on a box
containing `0` exists when `J_{−1}(ω) ≠ 0` (`QULeftMech.not_locEq_fullRun_frun`, `−1 ∉ Qu e`). -/
theorem old_sample_refuted (L : ℕ) (hL : 0 < L) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (c : T2Class) (N : ℕ) (hJ : bond ω (-1) ≠ 0) {K : Finset (Fin L)} (hK : (⟨0, hL⟩ : Fin L) ∈ K) :
    ¬ QLRun.LocEq K (QPT2RL.fullRun T F γ L ω N 0).Y
      (frun T F γ L (Qu (key F γ ω L j i)) c (ext (Qu (key F γ ω L j i)) ω) 0).Y :=
  QULeftMech.not_locEq_fullRun_frun T F γ hL ω N (QULeftMech.neg_one_not_mem_Qu F γ ω L j i) c hJ hK

end QULg
