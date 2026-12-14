import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPRLT2
import imbrie.QPT1Cover

/-! # QPRLVGate · package RL2: the birth-test fields of Lemma RL, reduced to spectra

Round QA, package **RL2** (follow-up of RL); log `QP_RL2_log.md`.

The fields `QPRLT1.RLT1Hyp'.tests` (T1) and `QPRLT2.RLT2Hyp.tests_loc` (T2) ask that the births of a
local formal run whose box lies in `Q` pass `GapOK` at the local sample. `GapOK` has two parts: the
half-threshold `g_B = r_{Q_B} ε^{κ_B a}/2` is positive, and every gap of every block of the birth
matrix `K_B` is `≥ 2 g_B`. Here:

* the threshold part is **proved**: the radius `r_{Q_B}` reads the sample on `Q_B` and the bond to its
  left only, so at the T1 local sample (`box e` kept, `Q_B ⊆ Q = resBox e`, so the left bond lies in
  `box e`) it is unchanged (`rad_ofBox`); at the T2 extension `ext Q ω` it can only drop (the left
  bond may be set to `0`, `rad_ext_le`), and it stays `≥ τ_0` because every birth of the rule has a
  hard site in its box (`hard_hA`, from the rule's mask clause);
* the clocks agree (`QPRLBox.clock_wRunC`), so the boxes are the same;
* the witness side of the gap is **proved** (T1: the witness's own `BirthTestsIn`; T2: the actual
  run, `QPT1Cover.gapOK_hA`);
* what is left is one value-locality statement per package: **the spectra `lam` of the birth matrix
  `K_B` in the local run equal those in the witness run** (`GateLocT1.lam`, `GateLocT2.lam`; LR's
  design item 3 "equal `birthOp` inside `B`", `LR_design.md` §4).

Headline theorems: `tests_of` (the field `RLT1Hyp'.tests`), `tests_loc_of` (the field
`RLT2Hyp.tests_loc`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def
open Birth.Stage (Numerics)

namespace QPRLVGate

variable {L : ℕ}

private theorem boxS_withRq (bp : BoxPar) (P : PX.Params) (ω : Disorder) (o : ℤ) (L k : ℕ)
    (S : PP.Iv) : I1WRun.boxS bp (RT.withRq bp P ω o) o L k S = I1WRun.boxS bp P o L k S := rfl

/-! ## `GapOK` transfers along equal spectra and a smaller positive threshold -/

/-- **Transfer of the birth test.** If the birth passes `GapOK` in one run, the other run's
threshold is positive and not larger, and the spectra of the two birth matrices agree, then it
passes `GapOK` in the other run. -/
theorem gapOK_transfer {W W' : I1WRun.WPar} {ω ω' : Disorder} {o : ℤ} {Z Z' : GState L}
    {q : PP.Iv × PP.Iv × PP.Iv} (h : I1WAgree.GapOK W ω o Z q)
    (hg0 : 0 < I1WRun.gB W' ω' o L Z'.st.k q.2.2)
    (hgle : I1WRun.gB W' ω' o L Z'.st.k q.2.2 ≤ I1WRun.gB W ω o L Z.st.k q.2.2)
    (hlam : I1WRun.lam (birthOp W'.P Z' q.1 q.2.1) (clip L q.2.1) (clip L q.2.2) =
      I1WRun.lam (birthOp W.P Z q.1 q.2.1) (clip L q.2.1) (clip L q.2.2)) :
    I1WAgree.GapOK W' ω' o Z' q := by
  refine ⟨hg0, fun y a a' haa => ?_⟩
  rw [hlam]
  have := h.2 y a a' haa
  linarith

/-! ## The radius of a box -/

theorem lo_mem_sites (I : Birth.Geometry.Ival) : I.lo ∈ I.sites := by
  simp only [Birth.Geometry.Ival.sites, Birth.Geometry.Ival.hi, Finset.mem_Icc]
  omega

theorem hi_mem_sites (I : Birth.Geometry.Ival) : I.hi ∈ I.sites := by
  simp only [Birth.Geometry.Ival.sites, Birth.Geometry.Ival.hi, Finset.mem_Icc]
  omega

/-- **T1: the radius of a box inside `Q = resBox e` is the same at the local sample** (the local
sample keeps the blocks of the collared `box e`, which contains the box and the bond to its left). -/
theorem rad_ofBox {e : CD.Key} (ω : Disorder) {I : Birth.Geometry.Ival} (hI : I.sites ⊆ resBox e) :
    rad (QPRLT1.ofBox e (QPT2Moment.sample (QPT1Price.coords e) ω)) I = rad ω I := by
  have hb := QPRLT1.blockEq_ofBox e ω
  have hlo := hI (lo_mem_sites I)
  have hhi := hI (hi_mem_sites I)
  simp only [resBox, Finset.mem_Icc] at hlo hhi
  unfold rad Birth.Records.radius
  refine congrArg Real.sqrt (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨e1, e2, -⟩ := hb x (QPRLT1.resBox_subset_box e (hI hx))
    rw [← e1, ← e2]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hk' : k ∈ CD.box e := by
      simp only [CD.box, Finset.mem_Icc]
      omega
    obtain ⟨-, -, e3⟩ := hb k hk'
    rw [← e3]

theorem field_ext {Q : Finset ℤ} {ω : Disorder} {x : ℤ} (hx : x ∈ Q) :
    field (QPT2Cat.ext Q ω) x = field ω x := by
  rw [QPT2Cat.ext_apply]; simp [field, hx]

theorem transverse_ext {Q : Finset ℤ} {ω : Disorder} {x : ℤ} (hx : x ∈ Q) :
    transverse (QPT2Cat.ext Q ω) x = transverse ω x := by
  rw [QPT2Cat.ext_apply]; simp [transverse, hx]

theorem bond_ext_sq_le (Q : Finset ℤ) (ω : Disorder) (k : ℤ) :
    bond (QPT2Cat.ext Q ω) k ^ 2 ≤ bond ω k ^ 2 := by
  rw [QPT2Cat.ext_apply]
  by_cases hk : k ∈ Q
  · simp [bond, hk]
  · simp only [bond, hk, ↓reduceIte]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact sq_nonneg _

/-- **T2: the radius of a box inside `Q` can only drop at the extension `ext Q ω`** (the bond to its
left may be outside `Q`, where `ext` puts `0`). -/
theorem rad_ext_le {Q : Finset ℤ} (ω : Disorder) {I : Birth.Geometry.Ival} (hI : I.sites ⊆ Q) :
    rad (QPT2Cat.ext Q ω) I ≤ rad ω I := by
  unfold rad Birth.Records.radius
  apply Real.sqrt_le_sqrt
  apply add_le_add
  · refine le_of_eq (Finset.sum_congr rfl fun x hx => ?_)
    rw [field_ext (hI hx), transverse_ext (hI hx)]
  · exact Finset.sum_le_sum fun k _ => bond_ext_sq_le Q ω k

/-- A hard site of `ω` in a box inside `Q` bounds the radius at `ext Q ω` from below. -/
theorem tau_le_rad_ext {Q : Finset ℤ} {ω : Disorder} {I : Birth.Geometry.Ival} (hI : I.sites ⊆ Q)
    {τ0 : ℝ} (hτ : 0 ≤ τ0) {x : ℤ} (hx : x ∈ I.sites) (h : τ0 ≤ |transverse ω x|) :
    τ0 ≤ rad (QPT2Cat.ext Q ω) I := by
  refine RP.radius_ge_of_hard hτ hx ?_
  rw [transverse_ext (hI hx)]
  exact h

/-! ## Every birth of the rule's history has a hard site in its box -/

section Hard

/-- A birth of the rule's step has a hard site `|Γ_x| ≥ τ_0` in its box `Q_B` (the mask clause of the
rule's gate, `RP.hardB`). -/
theorem hard_rule_step (bp : BoxPar) (P : PX.Params) (par : PP.RegParams) (ω : Disorder) (o : ℤ)
    (Y : GState L) (R : PP.Reg) {q : PP.Iv × PP.Iv × PP.Iv}
    (hq : q ∈ bsG P par (ruleGate bp P ω o) (gpassZ P) Y R) :
    ∃ x ∈ (I1WRun.boxS bp P o L (gpassZ P Y).st.k q.2.2).sites, bp.τ0 ≤ |transverse ω x| := by
  have hmem : q ∈ births (PP.strongRegLog (cfg par Y.st.k)
      (oracleG P (ruleGate bp P ω o) (gpassZ P) Y R) R).2 := hq
  have hgate := I1ActGate.strongRegLog_gate _ _ _ q.1 q.2.1 q.2.2 (I1ActGate.mem_births hmem)
  have hS := I1WAgree.births_guard _ _ _ hmem
  rw [I1OpStep.oracleG_eq] at hgate hS
  simp only [ruleGate, gapGate, Bool.and_eq_true, decide_eq_true_eq, hardB] at hgate
  obtain ⟨⟨x, hx, hh⟩, -⟩ := hgate
  have hS' : q.2.2 = guardIv (gpassZ P Y) R q.2.1 := hS
  refine ⟨x, ?_, hh⟩
  rw [hS']
  exact hx

end Hard

section Pass
variable (bp : BoxPar) {P : PX.Params} {par : PP.RegParams} {n : Numerics} {C : ℝ}
  {ω : Disorder} {o : ℤ} (plus : Config L) (D : Diag L) (θ0 : ℝ) (K : Count.Consts)
  (h : FC.HypY P par n C ω) (hSm : P.Small θ0) (hK : P.Compat K) (N : ℕ) (ϑ : ℝ → ℝ)
  (hϑ : ∀ s, s ≤ 1 / 4 → ϑ s = 1) (hτ : 0 < bp.τ0) (hε : 0 < P.ε) (par' : I1FRun.Params)
include h hSm hK hϑ hτ hε

/-- **Every birth of the rule's history has a hard site in its box**, the box read at the state of
`𝔚` after its completed pass (the companion of `QPT1Cover.gapOK_hA`, same hypotheses). -/
theorem hard_hA
    (hNR : ∀ i < N, I1JPass.NoRef (RT.withRq bp P ω o) (FC.xA bp P par n ω o plus D i).1.st) :
    ∀ j, ∀ q ∈ I1OpRun.birthsAt (FC.hA bp P par n ω o plus D N) j,
      ∃ x ∈ (I1WRun.boxS bp (RT.withRq bp P ω o) o L
          (FC.wPassC par' (I1MRule.rW bp P par ω o ϑ)
            (FC.wRunPC par' (I1MRule.rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus
              (FC.hA bp P par n ω o plus D N) j)).st.k q.2.2).sites,
        bp.τ0 ≤ |transverse ω x| := by
  intro j q hq
  rcases Nat.lt_or_ge j N with hj | hj
  · have e : FC.wRunPC par' (I1MRule.rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus
        (FC.hA bp P par n ω o plus D N) j = FC.runA bp P par n ω o plus D ϑ N j :=
      FC.wRunC_eq_runA (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε par' hNR j hj.le
    rw [e, QPT1Cover.wPassC_runA bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε par' hNR j hj,
      I1OpStep.strip_gpassZ]
    rw [I1OpRun.birthsAt_runHist _ _ _ _ _ N j hj] at hq
    exact hard_rule_step bp (RT.withRq bp P ω o) par ω o _ _ hq
  · have hnil : I1OpRun.birthsAt (FC.hA bp P par n ω o plus D N) j = [] :=
      I1OpRun.birthsAt_of_lt fun β hβ =>
        lt_of_lt_of_le (I1OpRun.runHist_clock _ _ _ _ _ N β hβ) hj
    rw [hnil] at hq
    exact absurd hq List.not_mem_nil

end Pass

/-! ## T1: the field `RLT1Hyp'.tests` -/

section T1
open QPT1Price QPRLT1

/-- **Lemma RL, spectra of the birth matrices, for the Type I rows** (LC §4.1; CP2-P §2.1 "the
birth tests inside `Q` are local"; LR's design item 3 "equal `birthOp` inside `B`"): at a witness
of a row, for every recorded birth `β` (guard meeting `Q`, clock `≤ j`) whose box `Q_β` lies in
`Q = resBox e`, the blocks of the birth matrix `K_β` have the same eigenvalues in the local run (at
the local sample, the local mask and the decoded local history) as in the witness's run. -/
structure GateLocT1 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop where
  lam : ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool)
    (j : ℕ), RowWit F par' γ L e r ω H μ j → ∀ β ∈ (H.restrict (Qiv e)).before (j + 1),
      (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (β.k + 1) β.S).sites ⊆ resBox e →
      I1WRun.lam (birthOp (WT F par' γ (ofBox e (QPT2Moment.sample (coords e) ω))).P
          (FC.wPassC par' (WT F par' γ (ofBox e (QPT2Moment.sample (coords e) ω)))
            (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) β.k)) β.C β.B)
          (clip L β.B) (clip L β.S) =
        I1WRun.lam (birthOp (WT F par' γ ω).P
          (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H β.k)) β.C β.B)
          (clip L β.B) (clip L β.S)

/-- A birth of the decoded local history is a recorded birth of the witness's history. -/
theorem mem_decH {e : CD.Key} {j : ℕ} {H : I1Hist.Hist} {r : RowKey}
    (hk : QPT1PriceCount.locKey (Qiv e) (j + 1) H = r.1) {k : ℕ} {q : PP.Iv × PP.Iv × PP.Iv}
    (hq : q ∈ I1OpRun.birthsAt (decH r.1) k) :
    ∃ β ∈ (H.restrict (Qiv e)).before (j + 1), β.k = k ∧ q = (β.C, β.B, β.S) := by
  obtain ⟨β', hβ', hk', rfl⟩ := I1TAdm.mem_birthsAt.1 hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (mem_decH_iff.1 hβ')
  rw [Finset.mem_toList, ← hk] at hc
  unfold QPT1PriceCount.locKey at hc
  obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hc
  rw [decode_code] at hk' ⊢
  exact ⟨β, List.mem_toFinset.1 hβ, hk', rfl⟩

theorem mem_of_before_restrict {Q : PP.Iv} {t : ℕ} {H : I1Hist.Hist} {β : PX.FH.BirthRec}
    (h : β ∈ (H.restrict Q).before t) : β ∈ H :=
  (List.mem_filter.1 (List.mem_filter.1 h).1).1

private theorem gB_WT (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (ω : Disorder)
    (L k : ℕ) (S : PP.Iv) :
    I1WRun.gB (WT F par' γ ω) ω 0 L k S =
      rad ω (I1WRun.boxS F.bp (F.P γ) 0 L k S) * (F.P γ).ε ^ (F.bp.κB * (F.P γ).a k) / 2 :=
  rfl

/-- **The field `RLT1Hyp'.tests`** from the spectra field `GateLocT1.lam`. -/
theorem tests_of {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} (G : GateLocT1 F par' γ) :
    ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool)
      (j : ℕ), RowWit F par' γ L e r ω H μ j →
      BirthTestsIn F par' γ L (ofBox e (QPT2Moment.sample (coords e) ω)) (maskL e r) (decH r.1) e := by
  intro L e r ω H μ j hW k q hq hbox
  obtain ⟨β, hβ, rfl, rfl⟩ := mem_decH hW.2.2.2.2.2.1 hq
  set ω' := ofBox e (QPT2Moment.sample (coords e) ω) with hω'
  have hk1 : (FC.wPassC par' (WT F par' γ ω') (runT F par' γ L ω' (maskL e r) (decH r.1) β.k)).st.k =
      β.k + 1 := QPRLBox.clock_runT F par' γ L ω' (maskL e r) (decH r.1) β.k
  have hk2 : (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H β.k)).st.k = β.k + 1 :=
    QPRLBox.clock_runT F par' γ L ω μ H β.k
  have hboxP : (I1WRun.boxS F.bp (F.P γ) 0 L (β.k + 1) β.S).sites ⊆ resBox e := by
    rw [hk1, RuleFam.Pr, boxS_withRq] at hbox
    exact hbox
  have hbox' : (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (β.k + 1) β.S).sites ⊆ resBox e := by
    rw [RuleFam.Pr, boxS_withRq]
    exact hboxP
  have hgap : I1WAgree.GapOK (WT F par' γ ω) ω 0
      (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H β.k)) (β.C, β.B, β.S) := by
    refine hW.2.2.2.1 β.k (β.C, β.B, β.S)
      (I1TAdm.mem_birthsAt.2 ⟨β, mem_of_before_restrict hβ, rfl, rfl⟩) ?_
    rw [hk2]
    exact hbox'
  have hg : I1WRun.gB (WT F par' γ ω') ω' 0 L
        (FC.wPassC par' (WT F par' γ ω') (runT F par' γ L ω' (maskL e r) (decH r.1) β.k)).st.k β.S =
      I1WRun.gB (WT F par' γ ω) ω 0 L
        (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H β.k)).st.k β.S := by
    rw [hk1, hk2, gB_WT, gB_WT, hω', rad_ofBox ω hboxP]
  have hg0 : 0 < I1WRun.gB (WT F par' γ ω') ω' 0 L
        (FC.wPassC par' (WT F par' γ ω') (runT F par' γ L ω' (maskL e r) (decH r.1) β.k)).st.k β.S := by
    rw [hg]; exact hgap.1
  have hl : I1WRun.lam (birthOp (WT F par' γ ω').P
        (FC.wPassC par' (WT F par' γ ω') (runT F par' γ L ω' (maskL e r) (decH r.1) β.k)) β.C β.B)
        (clip L β.B) (clip L β.S) =
      I1WRun.lam (birthOp (WT F par' γ ω).P
        (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H β.k)) β.C β.B)
        (clip L β.B) (clip L β.S) :=
    G.lam L e r ω H μ j hW β hβ hbox'
  exact gapOK_transfer hgap hg0 hg.le hl

end T1

/-! ## T2: the field `RLT2Hyp.tests_loc` -/

section T2
open QPT2Cat QPT2Cover QPRLT2

/-- **Lemma RL, spectra of the birth matrices, for the Type II records** (LC §4.1; CP2-B §10; LR's
design item 3): at an actual capped shell, for a class with the actual local data, every birth of
its history whose box lies in `Q` has the same birth-matrix spectra in the class's formal run at
`ext Q ω` as in the formal run at the full data (`QPT2RL.fullRun`, horizon `j`). -/
structure GateLocT2 (T : T2Par) (F : RuleFam) (γ : ℝ) : Prop where
  lam : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k, ∀ q ∈ I1OpRun.birthsAt c.hist k,
        locBox T F γ L (QuC (key F γ ω L j i)) (Qu (key F γ ω L j i)) c ω k q ⊆ Qu (key F γ ω L j i) →
          I1WRun.lam (birthOp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
              (FC.wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
                (frun T F γ L (Qu (key F γ ω L j i)) c (ext (QuC (key F γ ω L j i)) ω) k))
              q.1 q.2.1) (clip L q.2.1) (clip L q.2.2) =
            I1WRun.lam (birthOp (wpar T F γ ω).P
              (FC.wPassC T.fp (wpar T F γ ω) (QPT2RL.fullRun T F γ L ω j k)) q.1 q.2.1)
              (clip L q.2.1) (clip L q.2.2)

theorem clock_frun (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (Q : Finset ℤ) (c : T2Class)
    (ω : Disorder) (k : ℕ) : (frun T F γ L Q c ω k).Y.st.k = k + 1 := by
  unfold frun FC.wRunPC
  rw [QPRLBox.clock_wRunC]
  have : (FC.fstartY (wpar T F γ ω).P (F.n γ) (maskFn Q c) ω 0 L (F.plus L)).st.k = 1 := rfl
  omega

theorem clock_fullRun (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (N k : ℕ) :
    (QPT2RL.fullRun T F γ L ω N k).Y.st.k = k + 1 := by
  unfold QPT2RL.fullRun FC.wRunPC
  rw [QPRLBox.clock_wRunC]
  have : (FC.fstartY (wpar T F γ ω).P (F.n γ) (SB.mask (F.n γ) ω) ω 0 L (F.plus L)).st.k = 1 := rfl
  omega

private theorem gB_wpar (T : T2Par) (F : RuleFam) (γ : ℝ) (ω : Disorder) (L k : ℕ) (S : PP.Iv) :
    I1WRun.gB (wpar T F γ ω) ω 0 L k S =
      rad ω (I1WRun.boxS F.bp (F.P γ) 0 L k S) * (F.P γ).ε ^ (F.bp.κB * (F.P γ).a k) / 2 :=
  rfl

variable {T : T2Par} {F : RuleFam} {γ : ℝ}

/-- **The field `RLT2Hyp.tests_loc`** from `LegalRunHyp`, `ϑ = 1` on `(−∞, 1/4]`, `τ_0 > 0` and the
spectra field `GateLocT2.lam`. -/
theorem tests_loc_of {C θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1)
    (hτ : 0 < F.bp.τ0) (G : GateLocT2 T F γ) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
        LocData F γ L ω j (key F γ ω L j i) c → ∀ k, ∀ q ∈ I1OpRun.birthsAt c.hist k,
          locBox T F γ L (QuC (key F γ ω L j i)) (Qu (key F γ ω L j i)) c ω k q ⊆ Qu (key F γ ω L j i) →
            I1WAgree.GapOK (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
              (ext (QuC (key F γ ω L j i)) ω) 0
              (FC.wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
                (frun T F γ L (Qu (key F γ ω L j i)) c (ext (QuC (key F γ ω L j i)) ω) k)) q := by
  intro L ω j i t hf c hloc k q hq hbox
  set Q := Qu (key F γ ω L j i) with hQ
  set S := QuC (key F γ ω L j i) with hS
  have hQS : Q ⊆ S := Qu_subset_QuC _
  have hu : AJGood.UnitBox ω := hf.1
  have hY := h.hypY hu
  have hε : 0 < (F.P γ).ε := h.valid.ε_pos
  have hNR : ∀ i' < j, I1JPass.NoRef (RT.withRq F.bp (F.P γ) ω 0)
      (FC.xA F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) i').1.st :=
    fun i' _ k' => FC.legal_not_isLongY_of h F.bp ω hu (F.plus L) (F.D L) i' k'
  -- the birth is a birth of the actual history
  have hq' : q ∈ I1OpRun.birthsAt (FC.hA F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j) k := by
    rw [hloc.1] at hq
    obtain ⟨β, hβ, hk, rfl⟩ := I1TAdm.mem_birthsAt.1 hq
    exact I1TAdm.mem_birthsAt.2 ⟨β, (List.mem_filter.1 hβ).1, hk, rfl⟩
  have hgap : I1WAgree.GapOK (wpar T F γ ω) ω 0
      (FC.wPassC T.fp (wpar T F γ ω) (QPT2RL.fullRun T F γ L ω j k)) q :=
    QPT1Cover.gapOK_hA F.bp (F.plus L) (F.D L) θ0 K hY h.small_θ h.compat j T.ϑ hϑ hτ hε T.fp hNR
      k q hq'
  obtain ⟨x, hx, hxh⟩ := hard_hA F.bp (F.plus L) (F.D L) θ0 K hY h.small_θ h.compat j T.ϑ hϑ hτ hε
    T.fp hNR k q hq'
  have hk1 : (FC.wPassC T.fp (wpar T F γ (ext S ω)) (frun T F γ L Q c (ext S ω) k)).st.k = k + 1 :=
    clock_frun T F γ L Q c (ext S ω) k
  have hk2 : (FC.wPassC T.fp (wpar T F γ ω) (QPT2RL.fullRun T F γ L ω j k)).st.k = k + 1 :=
    clock_fullRun T F γ L ω j k
  have hboxP : (I1WRun.boxS F.bp (F.P γ) 0 L (k + 1) q.2.2).sites ⊆ Q := by
    have : locBox T F γ L S Q c ω k q = (I1WRun.boxS F.bp (F.P γ) 0 L (k + 1) q.2.2).sites := by
      unfold locBox
      rw [hk1]
      exact congrArg Birth.Geometry.Ival.sites (boxS_withRq F.bp (F.P γ) (ext S ω) 0 L (k + 1) q.2.2)
    rw [← this]
    exact hbox
  have hx' : x ∈ (I1WRun.boxS F.bp (F.P γ) 0 L (k + 1) q.2.2).sites := by
    rw [boxS_withRq] at hx
    have e : (FC.wPassC T.fp (I1MRule.rW F.bp (F.P γ) F.par ω 0 T.ϑ)
        (FC.wRunPC T.fp (I1MRule.rW F.bp (F.P γ) F.par ω 0 T.ϑ) (F.D L) (F.n γ)
          (SB.mask (F.n γ) ω) ω 0 (F.plus L)
          (FC.hA F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j) k)).st.k = k + 1 := hk2
    rw [e] at hx
    exact hx
  have hrad := tau_le_rad_ext (hboxP.trans hQS) hτ.le hx' hxh
  have hrle := rad_ext_le (Q := S) ω (hboxP.trans hQS)
  have hg1 : I1WRun.gB (wpar T F γ (ext S ω)) (ext S ω) 0 L
        (FC.wPassC T.fp (wpar T F γ (ext S ω)) (frun T F γ L Q c (ext S ω) k)).st.k q.2.2 =
      rad (ext S ω) (I1WRun.boxS F.bp (F.P γ) 0 L (k + 1) q.2.2) *
        (F.P γ).ε ^ (F.bp.κB * (F.P γ).a (k + 1)) / 2 := by
    rw [hk1, gB_wpar]
  have hg2 : I1WRun.gB (wpar T F γ ω) ω 0 L
        (FC.wPassC T.fp (wpar T F γ ω) (QPT2RL.fullRun T F γ L ω j k)).st.k q.2.2 =
      rad ω (I1WRun.boxS F.bp (F.P γ) 0 L (k + 1) q.2.2) *
        (F.P γ).ε ^ (F.bp.κB * (F.P γ).a (k + 1)) / 2 := by
    rw [hk2, gB_wpar]
  have hp : 0 < (F.P γ).ε ^ (F.bp.κB * (F.P γ).a (k + 1)) := Real.rpow_pos_of_pos hε _
  refine gapOK_transfer hgap ?_ ?_ (G.lam L ω j i t hf c hloc k q hq hbox)
  · rw [hg1]
    have : 0 < rad (ext S ω) (I1WRun.boxS F.bp (F.P γ) 0 L (k + 1) q.2.2) :=
      lt_of_lt_of_le hτ hrad
    positivity
  · rw [hg1, hg2]
    have := mul_le_mul_of_nonneg_right hrle hp.le
    linarith

end T2

end QPRLVGate
