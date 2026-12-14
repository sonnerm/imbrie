import imbrie.QPT1Def
import imbrie.QPObs
import imbrie.GFRule
import imbrie.FCGenRun

/-! # QPT1Cover · package T1A: the Type I cover `lowObs e ⊆ ⋃_n typeI e (scale e + n)`

Round QA (2026-12-07), package T1A of `QP_workorder.md`. Log: `QP_T1A_log.md`.

Paper: `CP2_MachineReadout.md` §4 "Regular low-frequency residuals"; `cover_lemma.md` 5.2
(Proposition I with (H4)); MR §7 row S3 ("with §3 (I) the witness is the actual pair
`(H(ω), μ(ω))`: RL not used").

At a sample `ω` of `lowObs F γ L e` (unit box, hard site, step `j`, selected record `i` with
`PN.lo ≠ 0`, `regKey = e`) the witness of `baseI` is the actual pair: `H = FC.hA … j` (the rule's
history of the first `j` steps), `μ = SB.mask (n γ) ω`. Then

* admissibility: `GF.admC_rule`;
* agreement: `FC.wRunC_rule` (Theorem A for `wRunC`: the actual run, stripped, is `𝔚_{H,μ}`);
* the birth tests: every birth of the rule passed its gate (`I1WAgree.gapOK_rule_step`), and the
  completed pass of `𝔚` at clock `j' < j` is `gpassZ` of the actual state (`wPassC_runA`, from
  `FC.ident_A`, `FC.split_A`, no refusal);
* no record is refused along the run: `FC.legal_not_isLongY_of`;
* the low part factorises over cells (`PN.H4`): labels `u ≠ v`, equal off `Σ_g`, with
  `|E(u) − E(v)| < 2 δ_g` and `E(u) − E(v) = 𝔈(u) − 𝔈(v)`;
* `δ_g = r_{Q_g} ε^{κ n}` (`FC.rule_run_legalY_of`), and `2 r_{Q_g} ε^{κn} ≤ t_n` on the unit box
  from `r_Q² ≤ 3|Q| + 1` (`radius_sq_le`) and (C-box) `|Q_g| ≤ C_seed a`, `C_dim ≥ 3C_seed + 1`.

Hypotheses: `FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K` (as the FC/GF theorems take it),
`0 < F.bp.τ0` (the gate's mask level, an argument of `admC_rule`, `wRunC_rule`), the gate function
`par'.ϑ = 1` on `(−∞, 1/4]`, and the structure `BoxBound` (RS (C-box), one field, not proved in
Lean). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.RS PX.RP QPT1Def
open Birth.Stage (Numerics)

namespace QPT1Cover

/-! ## The radius of a box on the unit box -/

/-- **`r_Q² ≤ 3|Q| + 1` on the unit box**: `|Q|` sites with two coordinates each, `|Q| + 1` bonds. -/
theorem radius_arg_le {ω : Disorder} (hu : AJGood.UnitBox ω) (Q : Birth.Geometry.Ival) :
    (∑ x ∈ Q.sites, (field ω x ^ 2 + transverse ω x ^ 2) +
      ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond ω k ^ 2) ≤ 3 * (Q.len : ℝ) + 1 := by
  have hs : ∀ x, field ω x ^ 2 + transverse ω x ^ 2 ≤ 2 := by
    intro x
    have h1 := (sq_le_one_iff_abs_le_one (field ω x)).2 (hu.2.1 x)
    have h2 := (sq_le_one_iff_abs_le_one (transverse ω x)).2 (hu.1 x)
    linarith
  have hb : ∀ k, bond ω k ^ 2 ≤ 1 := fun k => (sq_le_one_iff_abs_le_one (bond ω k)).2 (hu.2.2 k)
  have c1 : (Q.sites.card : ℝ) = Q.len := by
    unfold Birth.Geometry.Ival.sites Birth.Geometry.Ival.len Birth.Geometry.Ival.hi
    rw [Int.card_Icc]
    have : (Q.lo + Q.span + 1 - Q.lo) = (Q.span + 1 : ℕ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have c2 : ((Finset.Icc (Q.lo - 1) Q.hi).card : ℝ) = Q.len + 1 := by
    unfold Birth.Geometry.Ival.len Birth.Geometry.Ival.hi
    rw [Int.card_Icc]
    have : (Q.lo + Q.span + 1 - (Q.lo - 1)) = (Q.span + 2 : ℕ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
    push_cast
    try ring
  have s1 : ∑ x ∈ Q.sites, (field ω x ^ 2 + transverse ω x ^ 2) ≤ Q.sites.card * 2 := by
    have := Finset.sum_le_card_nsmul Q.sites _ 2 (fun x _ => hs x)
    simpa [nsmul_eq_mul] using this
  have s2 : ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond ω k ^ 2 ≤ (Finset.Icc (Q.lo - 1) Q.hi).card * 1 := by
    have := Finset.sum_le_card_nsmul (Finset.Icc (Q.lo - 1) Q.hi) _ 1 (fun k _ => hb k)
    simpa [nsmul_eq_mul] using this
  rw [c1] at s1
  rw [c2] at s2
  linarith

/-- `r_Q ≤ √(3|Q| + 1)` on the unit box. -/
theorem rad_le {ω : Disorder} (hu : AJGood.UnitBox ω) (Q : Birth.Geometry.Ival) :
    rad ω Q ≤ Real.sqrt (3 * (Q.len : ℝ) + 1) := by
  unfold rad Birth.Records.radius
  exact Real.sqrt_le_sqrt (radius_arg_le hu Q)

/-- **`2 r_Q ε^{κn} ≤ t_n`** on the unit box under (C-box): a difference below twice the window
`r_Q δ` is below `t_n = 2√(C_dim n) δ`. -/
theorem lt_tI {F : QPRun.RuleFam} {γ : ℝ} {ω : Disorder} (hu : AJGood.UnitBox ω) {Cseed : ℕ}
    (hC : 3 * (Cseed : ℝ) + 1 ≤ F.Cdim) {Q : Birth.Geometry.Ival} {a g : ℕ}
    (hlen : Q.len ≤ Cseed * a) (hag : a ≤ g) (ha1 : 1 ≤ a) (hδ : 0 ≤ (F.P γ).δ g) {w d : ℝ}
    (hw : w = rad ω Q * (F.P γ).δ g) (hd : |d| < 2 * w) : |d| < tI F γ g := by
  have hlenR : (Q.len : ℝ) ≤ Cseed * (g : ℝ) := by
    have h1 : (Q.len : ℝ) ≤ Cseed * (a : ℝ) := by exact_mod_cast hlen
    have h2 : (a : ℝ) ≤ g := by exact_mod_cast hag
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast ha1.trans hag
  have hrad : rad ω Q ≤ Real.sqrt (F.Cdim * g) := by
    refine (rad_le hu Q).trans (Real.sqrt_le_sqrt ?_)
    have hCg := mul_le_mul_of_nonneg_right hC (zero_le_one.trans hg1)
    linarith
  have hw' : w ≤ Real.sqrt (F.Cdim * g) * (F.P γ).δ g := by
    rw [hw]
    exact mul_le_mul_of_nonneg_right hrad hδ
  unfold tI
  linarith

/-! ## The hypothesis (C-box) -/

/-- **(C-box)** (`envelope_delta_audit.md` §3.4; FR 7.2; MR §7 row S3 "`|Q_g| ≤ C_seed a ≤ da`
((C-box))"): along the run on the hard unit sector, the residual box `Q_g = RP.boxG` of every
selected record at step `j` has at most `C_seed a_{j+1}` sites, and `C_dim ≥ 3 C_seed + 1` (MR §3,
`QP_workorder.md` T1A). Not proved in Lean: the register geometry of the run (the reach
`h_{k−1}`, the context `I_g` through the stored cells) has no size bound in Lean yet. -/
structure BoxBound (F : QPRun.RuleFam) (γ : ℝ) (Cseed : ℕ) : Prop where
  Cdim_ge : 3 * (Cseed : ℝ) + 1 ≤ F.Cdim
  len_le : ∀ L ω, AJGood.UnitBox ω → F.HardIn L ω → ∀ j,
    ∀ i ∈ Weak.sel (F.Pr γ ω) (F.runAt γ ω L j).1.st,
      (boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i).len ≤
        Cseed * (F.P γ).a (j + 1)

/-! ## The completed pass of `𝔚` along the rule's history -/

section Pass
variable {L : ℕ} (bp : BoxPar) {P : PX.Params} {par : PP.RegParams} {n : Numerics} {C : ℝ}
  {ω : Disorder} {o : ℤ} (plus : Config L) (D : Diag L) (θ0 : ℝ) (K : Count.Consts)
  (h : FC.HypY P par n C ω) (hSm : P.Small θ0) (hK : P.Compat K) (N : ℕ) (ϑ : ℝ → ℝ)
  (hϑ : ∀ s, s ≤ 1 / 4 → ϑ s = 1) (hτ : 0 < bp.τ0) (hε : 0 < P.ε) (par' : I1FRun.Params)
include h hSm hK hϑ hτ hε

/-- **The completed pass of `𝔚` at a clock `j < N` of the rule's history is `gpassZ` of the actual
state** (the pass identity inside `FC.wRunC_eq_runA`). -/
theorem wPassC_runA
    (hNR : ∀ i < N, I1JPass.NoRef (RT.withRq bp P ω o) (FC.xA bp P par n ω o plus D i).1.st)
    (j : ℕ) (hj : j < N) :
    FC.wPassC par' (I1MRule.rW bp P par ω o ϑ) (FC.runA bp P par n ω o plus D ϑ N j) =
      gpassZ (RT.withRq bp P ω o) (I1OpStep.strip (FC.xA bp P par n ω o plus D j).1) := by
  obtain ⟨hY, -, h1⟩ := FC.ident_A (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j hj.le
  have hs := FC.split_A (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε par' j hj.le
  have hnr : I1JPass.NoRef (I1MRule.rW bp P par ω o ϑ).P
      (FC.runA bp P par n ω o plus D ϑ N j).Y.st := by
    rw [hY]
    exact hNR j hj
  unfold FC.wPassC
  rw [I1WTAgree.compPrimT_eq _ hs, I1WPrim.compPrim_allOne _ h1, FC.cpassC_rulePrim]
  have e := I1JPass.gpassF_eq_of_noRef _ hnr
  unfold I1JPass.gpassF at e
  rw [e, hY]

/-- **The birth tests along the rule's history**: every birth of `hA N` at every clock passes
`GapOK` at the state of `𝔚` after its completed pass. -/
theorem gapOK_hA
    (hNR : ∀ i < N, I1JPass.NoRef (RT.withRq bp P ω o) (FC.xA bp P par n ω o plus D i).1.st) :
    ∀ j, ∀ q ∈ I1OpRun.birthsAt (FC.hA bp P par n ω o plus D N) j,
      I1WAgree.GapOK (I1MRule.rW bp P par ω o ϑ) ω o
        (FC.wPassC par' (I1MRule.rW bp P par ω o ϑ)
          (FC.wRunPC par' (I1MRule.rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus
            (FC.hA bp P par n ω o plus D N) j)) q := by
  intro j q hq
  rcases Nat.lt_or_ge j N with hj | hj
  · have e : FC.wRunPC par' (I1MRule.rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus
        (FC.hA bp P par n ω o plus D N) j = FC.runA bp P par n ω o plus D ϑ N j :=
      FC.wRunC_eq_runA (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε par' hNR j hj.le
    rw [e, wPassC_runA bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε par' hNR j hj, I1OpStep.strip_gpassZ]
    rw [I1OpRun.birthsAt_runHist _ _ _ _ _ N j hj] at hq
    exact I1WAgree.gapOK_rule_step bp (RT.withRq bp P ω o) par ϑ ω o hτ hε _ _ hq
  · have hnil : I1OpRun.birthsAt (FC.hA bp P par n ω o plus D N) j = [] :=
      I1OpRun.birthsAt_of_lt fun β hβ =>
        lt_of_lt_of_le (I1OpRun.runHist_clock _ _ _ _ _ N β hβ) hj
    rw [hnil] at hq
    exact absurd hq List.not_mem_nil

end Pass

/-! ## The cover -/

variable {F : QPRun.RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {K : Count.Consts}

/-- A record selected at step `j` of the run has grade `≥ a_{j+1}` (W1 at PX clock `j + 1`). -/
theorem grade_ge (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {L : ℕ} {ω : Disorder}
    (hu : AJGood.UnitBox ω) {j : ℕ} {i : (F.runAt γ ω L j).1.st.ord.idx}
    (hi : i ∈ Weak.sel (F.Pr γ ω) (F.runAt γ ω L j).1.st) :
    (F.P γ).a (j + 1) ≤ ((F.runAt γ ω L j).1.st.ord.entry i).grade := by
  have hs : i ∈ Weak.selSet (F.Pr γ ω) (F.runAt γ ω L j).1.st := by
    have hi' := hi
    unfold Weak.sel at hi'
    split_ifs at hi' with hf
    · exact hf.mem_toFinset.1 hi'
    · exact absurd hi' (Finset.notMem_empty i)
  have hk : (F.runAt γ ω L j).1.st.k = j + 1 :=
    ((FC.rule_run_legalY_of h F.bp ω hu 0 (F.plus L) (F.D L)).1 j).1.1.1
  have := hs.1
  rw [hk] at this
  exact this

/-- **The Type I cover at one sample**: a selected record with a nonzero low part at step `j` with
regular key `e` puts the sample into `baseI` at the record's grade. -/
theorem mem_baseI (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (hτ : 0 < F.bp.τ0)
    (par' : I1FRun.Params) (hϑ : ∀ s, s ≤ 1 / 4 → par'.ϑ s = 1) {Cseed : ℕ} (hB : BoxBound F γ Cseed)
    {L : ℕ} {ω : Disorder} (hu : AJGood.UnitBox ω) (hh : F.HardIn L ω) {j : ℕ}
    {i : (F.runAt γ ω L j).1.st.ord.idx} (hi : i ∈ Weak.sel (F.Pr γ ω) (F.runAt γ ω L j).1.st)
    (hlo : PN.lo (F.Pr γ ω) (F.runAt γ ω L j).1.st i ≠ 0) :
    ω ∈ baseI F par' γ L (QPEvents.regKey F.bp (F.Pr γ ω) j (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i)
      ((F.runAt γ ω L j).1.st.ord.entry i).grade := by
  have hga := grade_ge h hu hi
  set e := QPEvents.regKey F.bp (F.Pr γ ω) j (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i with he
  have hε : 0 < (F.P γ).ε := h.valid.ε_pos
  have hY := h.hypY hu
  have hNR : ∀ i' < j, I1JPass.NoRef (RT.withRq F.bp (F.P γ) ω 0)
      (FC.xA F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) i').1.st :=
    fun i' _ k => FC.legal_not_isLongY_of h F.bp ω hu (F.plus L) (F.D L) i' k
  have hRun := (FC.rule_run_legalY_of h F.bp ω hu 0 (F.plus L) (F.D L)).1 j
  have hG := hRun.1.1.2.1
  have hwin : Weak.win (F.Pr γ ω) (F.runAt γ ω L j).1.st i =
      thrG F.bp (F.P γ) ω 0 (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i :=
    hRun.1.1.2.2.2.2.2.2 i
  -- agreement at step `j`
  obtain ⟨hA, -⟩ := FC.wRunC_rule (o := 0) F.bp (F.plus L) (F.D L) θ0 K hY h.small_θ h.compat j
    par'.ϑ hϑ hτ hε par' hNR j le_rfl
  have hYj : (runT F par' γ L ω (SB.mask (F.n γ) ω)
      (FC.hA F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j) j).Y =
      I1OpStep.strip (F.runAt γ ω L j).1 := (congrArg Prod.fst hA).symm
  have hFj : (runT F par' γ L ω (SB.mask (F.n γ) ω)
      (FC.hA F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j) j).F =
      I1OpStep.cc (F.runAt γ ω L j).2 := (congrArg Prod.snd hA).symm
  refine ⟨hu, FC.hA F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j, SB.mask (F.n γ) ω,
    GF.admC_rule (o := 0) F.bp (F.plus L) (F.D L) θ0 K hY h.small_θ h.compat j par'.ϑ hϑ hτ hε par'
      hNR, rfl, ?_, j, rfl, ?_⟩
  · -- the birth tests
    intro j' q hq _
    exact gapOK_hA F.bp (F.plus L) (F.D L) θ0 K hY h.small_θ h.compat j par'.ϑ hϑ hτ hε par' hNR
      j' q hq
  · -- the principal
    rw [hYj, hFj]
    change PrincipalAt F γ ω e _ (F.runAt γ ω L j).1.st (I1OpStep.cc (F.runAt γ ω L j).2)
    have hV : (F.Pr γ ω).Valid := PX.SH.withRq_valid F.bp h.valid
    have hrq : 0 < (F.Pr γ ω).rq L (F.runAt γ ω L j).1.st.part
        ((F.runAt γ ω L j).1.st.ord.entry i).book (F.runAt γ ω L j).1.st.k :=
      lt_of_lt_of_le h.tau_pos (FC.rq_ge_runY_of h F.bp ω (F.plus L) (F.D L) j i)
    obtain ⟨u, v, huv, -, hag, hlt, heq⟩ := PN.H4 hV hG.wf i hrq hlo
    refine ⟨i, hi, rfl, ?_, rfl, u, v, huv, hag, ?_⟩
    · show (boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i).lo =
        (boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i).lo - 1 + 1
      ring
    · -- `|𝔈(u) − 𝔈(v)| < 2 r_Q ε^{κn} ≤ t_n`
      have ha1 : 1 ≤ (F.P γ).a (j + 1) :=
        h.valid.one_le_a0.trans (h.valid.a_mono.monotone (Nat.zero_le _))
      rw [heq] at hlt
      exact lt_tI hu hB.Cdim_ge (hB.len_le L ω hu hh j i hi) hga ha1
        (Real.rpow_pos_of_pos hε _).le hwin hlt

/-- **`typeI_cover`** (the field of `QPLadder.SeedPrices` at `typeI := QPT1Def.typeI F par' γ`):
every selected record with a nonzero low-frequency part and regular key `e` puts the sample into
the Type I event of `e` at its grade `scale e + (grade − scale e)`. -/
theorem typeI_cover (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (hτ : 0 < F.bp.τ0)
    (par' : I1FRun.Params) (hϑ : ∀ s, s ≤ 1 / 4 → par'.ϑ s = 1) {Cseed : ℕ}
    (hB : BoxBound F γ Cseed) :
    ∀ L e, QPObs.lowObs F γ L e ⊆ ⋃ n : ℕ, typeI F par' γ L e (CD.scale e + n) := by
  rintro L e ω ⟨hu, hh, j, i, hi, hlo, rfl⟩
  have hga := grade_ge h hu hi
  refine Set.mem_iUnion.2 ⟨((F.runAt γ ω L j).1.st.ord.entry i).grade - (F.P γ).a (j + 1), ?_⟩
  have e1 : CD.scale (QPEvents.regKey F.bp (F.Pr γ ω) j (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i) +
      (((F.runAt γ ω L j).1.st.ord.entry i).grade - (F.P γ).a (j + 1)) =
      ((F.runAt γ ω L j).1.st.ord.entry i).grade := by
    show (F.P γ).a (j + 1) + _ = _
    omega
  rw [e1]
  exact baseI_subset_typeI F par' γ L _ _ (mem_baseI h hτ par' hϑ hB hu hh hi hlo)

end QPT1Cover
