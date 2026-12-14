import imbrie.QPAssembly
import imbrie.QPConstExCut
import imbrie.QPConstExFam
import imbrie.QPConstExGeom
import imbrie.QPConstExPre
import imbrie.QPConstExRule
import imbrie.QPElem
import imbrie.QPFacts
import imbrie.QPLadder
import imbrie.QPRaise
import imbrie.QPRun
import imbrie.QPT1Cover
import imbrie.QPT2CatDef
import imbrie.QDBridgeQP
import imbrie.QPPreCover

/-! # QXFinal · the conditional assembly of `QAStatement P` (QA round, package FIN)

Log: `QX_FIN_log.md`.

* `seedConsts_c`, `keyConsts_c`: the constant conditions of KEYS (`QPKeys.SeedConsts`,
  `QPRaise.KeyConsts`) hold at CONST's values (T\*): `C_inv = 210`, `K_cmp = 12145`, `q_- = 17/10`,
  `d = 144979`, `G = 216`, `C_cmp = 24506`.
* `FX ρ_0 ε_x`: CONST's family `FP ρ_0` cut once more at `ε_x` (the band rows CP2 (7.5) lines 1–2
  are upper bounds on `ε`; `FTc` as `QP_CONST_log.md` prescribes). Nothing but `γ_b` changes.
* `Remaining P`: exactly the inputs that no finished package supplies, each about the actual objects.
* `qaStatement_of_remaining`: `QAStatement P` from `Remaining P` through `QPAssembly.qa_of_family`
  (radius `QPRun.RuleFam.R`), with the deterministic half from `QDBridgeQP.deterministicOn_QP`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal
open ImbrieModel PX PX.RP QPRun QPLadder QPConstEx

namespace QXFinal

/-! ## Task 1: the constant conditions of KEYS -/

/-- `SeedConsts` for every cut of CONST's family (it reads only `bp` and the machine). -/
theorem seedConsts_c (ρ0 : ℝ≥0) (εx : ℝ) : QPKeys.SeedConsts MT (FTc ρ0 εx) where
  d_seed := by
    show (210 : ℝ) + 2 * ((210 + 12145 + 3 : ℕ) : ℝ) / (17 / 10 - 1) + 3 ≤ (144979 : ℝ)
    norm_num

/-- `KeyConsts` for every cut of CONST's family. -/
theorem keyConsts_c (ρ0 : ℝ≥0) (εx : ℝ) : QPRaise.KeyConsts (FTc ρ0 εx) where
  Kcmp_pos := by show 1 ≤ 12145; norm_num
  Ccmp_ge := by
    show (216 : ℝ) + 2 * ((12145 : ℕ) : ℝ) ≤ ((24506 : ℕ) : ℝ)
    norm_num

/-! ## The family with the band cut -/

/-- **CONST's family `FP ρ_0`, cut further at `ε_x`**: `γ_b = min(ε_b, e26 ρ_0, ε_x)^{162}`. -/
def FX (ρ0 : ℝ≥0) (εx : ℝ) : RuleFam := FTc ρ0 (min (e26 ρ0) εx)

theorem FX_pos {ρ0 : ℝ≥0} {εx : ℝ} (hx : 0 < εx) : 0 < min (e26 ρ0) εx :=
  lt_min (e26_pos ρ0) hx

/-- The range of `FX` lies in the range of `FP`. -/
theorem inRange_P {ρ0 : ℝ≥0} {εx γ : ℝ} (hx : 0 < εx) (h : (FX ρ0 εx).InRange γ) :
    (FP ρ0).InRange γ := by
  refine ⟨h.1, lt_of_lt_of_le h.2 ?_⟩
  show min (γbT ρ0) (min (e26 ρ0) εx ^ (162 : ℝ)) ≤ min (γbT ρ0) (e26 ρ0 ^ (162 : ℝ))
  exact min_le_min_left _
    (Real.rpow_le_rpow (FX_pos hx).le (min_le_left _ _) (by norm_num))

/-- The range of `FX` lies in the range of `FT`. -/
theorem inRange_T {ρ0 : ℝ≥0} {εx γ : ℝ} (h : (FX ρ0 εx).InRange γ) : (FT ρ0).InRange γ :=
  inRange_of_c h

theorem consts_X (ρ0 : ℝ≥0) {εx : ℝ} (hx : 0 < εx) (P : DisorderLaw)
    (hρ : P.densityBound ≤ ρ0) : Consts MT (FX ρ0 εx) P lamT :=
  consts_c ρ0 (FX_pos hx) P hρ

theorem legal_X (ρ0 : ℝ≥0) {εx γ : ℝ} (h : (FX ρ0 εx).InRange γ) :
    PX.FC.LegalRunHyp ((FX ρ0 εx).P γ) (FX ρ0 εx).par ((FX ρ0 εx).n γ) 1 θT (19 / 20) KT :=
  legal_inRange_c ρ0 h

/-- `0 < ε ≤ 1` on the range. -/
theorem eps_X {ρ0 : ℝ≥0} {εx γ : ℝ} (h : (FX ρ0 εx).InRange γ) :
    0 < ((FX ρ0 εx).P γ).ε ∧ ((FX ρ0 εx).P γ).ε ≤ 1 := by
  obtain ⟨h0, h1⟩ := eps_of_inRange (inRange_T h)
  exact ⟨h0, h1.le.trans ((εb_le_half ρ0).trans (by norm_num))⟩

/-! ## The two box fields from one context bound

KEYS' `CtxBound` asks `|I_g| ≤ C_inv a_k` for selected records with `R_g ≠ 0`; T1A's
`BoxBound.len_le` asks `|Q_g| ≤ C_seed a_k` for every selected record. With KEYS' width lemma
`|Q̂_g| ≤ |I_g| + 2h_{k−1} + 3` and the geometric reach, the context bound for **every** selected
record gives `len_le` at CONST's `C_seed = 144978` (`210 + 2·12358/0.7 + 2 ≤ 35522`). So one CBOX
statement (`CtxAll`) discharges both fields (`ctx_of_all`, `box_len_of_ctx`). -/

/-- The context bound for every selected record (no `R_g ≠ 0` restriction). -/
def CtxAll (F : RuleFam) (γ : ℝ) : Prop :=
  ∀ L ω, AJGood.UnitBox ω → F.HardIn L ω → ∀ j,
    ∀ i ∈ Weak.sel (F.Pr γ ω) (F.runAt γ ω L j).1.st,
      ((ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i).len : ℝ) ≤
        F.bp.Cinv * (F.P γ).a (j + 1)

theorem ctx_of_all {F : RuleFam} {γ : ℝ} (h : CtxAll F γ) : QPKeys.CtxBound F γ :=
  ⟨fun L ω hu hh j i hi _ => h L ω hu hh j i hi⟩

/-- `|Q_g| + 1 = |Q̂_g|` (the key's box is `Q_g` with one more site on the left). -/
theorem boxG_len_le (bp : BoxPar) (P : PX.Params) {L : ℕ} (j : ℕ) (R : PP.Reg) (X : State L)
    (i : X.ord.idx) :
    (boxG bp P 0 R X i).len ≤ (ctxG P R X i).len + 2 * reach bp P X.k + 2 := by
  have hw := QPKeys.regKey_width bp P j R X i
  have hlen : ((boxG bp P 0 R X i).len : ℤ) + 1 =
      CD.hi (QPEvents.regKey bp P j R X i) - CD.lo (QPEvents.regKey bp P j R X i) + 1 := by
    simp only [QPEvents.regKey, CD.lo, CD.hi, Birth.Geometry.Ival.len, Birth.Geometry.Ival.hi]
    push_cast
    ring
  omega

/-- **`len_le` from the context bound**, for any family with CONST's machine, `C_inv = 210`,
`K_cmp = 12145`. -/
theorem box_len_of_ctx {F : RuleFam} {P : DisorderLaw} {lam γ : ℝ}
    (hC : Consts MT F P lam) (hCi : F.bp.Cinv = 210) (hKc : F.bp.Kcmp = 12145)
    (h : CtxAll F γ) :
    ∀ L ω, AJGood.UnitBox ω → F.HardIn L ω → ∀ j,
    ∀ i ∈ Weak.sel (F.Pr γ ω) (F.runAt γ ω L j).1.st,
      (boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i).len ≤
        144978 * (F.P γ).a (j + 1) := by
  intro L ω hu hh j i hi
  have hw := boxG_len_le F.bp (F.Pr γ ω) j (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i
  have hk : (F.runAt γ ω L j).1.st.k = j + 1 := QPKeys.clock F γ ω L j
  have hPa : ∀ n, (F.Pr γ ω).a n = MT.a n := fun n => by
    rw [RuleFam.Pr_a, hC.sched_P, hC.sched_M]
  have hr := QPKeys.reach_le MT F.bp (F.Pr γ ω) hPa (j + 1)
  rw [hk] at hw
  have hwR : ((boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i).len : ℝ) ≤
      ((ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i).len : ℝ) +
        2 * (reach F.bp (F.Pr γ ω) (j + 1) : ℝ) + 2 := by exact_mod_cast hw
  have hc := h L ω hu hh j i hi
  have ha : MT.a (j + 1) = (F.P γ).a (j + 1) := (hPa (j + 1)).symm
  rw [ha] at hr
  have hq : MT.qm - 1 = 7 / 10 := by norm_num [MT]
  rw [hq, hCi, hKc] at hr
  rw [hCi] at hc
  have ha1 : (1 : ℝ) ≤ ((F.P γ).a (j + 1) : ℝ) := by
    rw [← ha]
    have h0 := MT.a0
    have h1 : MT.a 0 < MT.a (j + 1) := MT.mono (by omega)
    exact_mod_cast (show 1 ≤ MT.a (j + 1) by omega)
  push_cast at hr hc
  have key : ((boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i).len : ℝ) ≤
      144978 * ((F.P γ).a (j + 1) : ℝ) := by
    linarith
  exact_mod_cast key

/-! ## Task 2: what remains -/

/-- **The Type II parameters and their constant conditions** (package QC4, `QPConstExT2*`): the
concrete `T : T2Par` (`fp`, `ϑ`, T2B's constants, `E_H`, `E_enc`), `E_cat ≥ 0`, the parts of
`QPT2Moment.Consts.Legal` that the rule does not fix (in `kOf T F γ` the `κ`, `τ_0` are the rule's;
`0 < τ_0 ≤ 1` and `0 < ε ≤ 1` are proved here from CONST), and the Type II half of the band
(CP2 (7.5) line 2, normalized; it gives `rII ≤ 1/2`). Any `(kOf T F γ).Legal` gives the six
`K`-fields. -/
structure T2Side (P : DisorderLaw) (F : RuleFam) where
  T : QPT2Cat.T2Par
  Ecat_nonneg : 0 ≤ QPT2Cat.Ecat T
  GH_pos : 0 < T.K.GH
  V_nonneg : 0 ≤ T.K.V
  Cκ_nonneg : 0 ≤ T.K.Cκ
  κB_nonneg : 0 ≤ T.K.κB
  g0_pos : 0 < T.K.g0
  ηJ_lt : T.K.ηJ < 1
  /-- `r_II = e^{E_cat + E_*} ε^η ≤ e^{−λ}/12` on the range. -/
  rII_band : ∀ γ, F.InRange γ → QPT2Cat.rII P T F γ ≤ Real.exp (-lamT) / 12

/-- The six `K`-fields of `T2Side` from `Legal` at one coupling (the form QC4 may deliver). -/
def T2Side.mk_of_legal {P : DisorderLaw} {F : RuleFam} (T : QPT2Cat.T2Par) {γ0 : ℝ}
    (hE : 0 ≤ QPT2Cat.Ecat T) (hK : (QPT2Cat.kOf T F γ0).Legal)
    (hb : ∀ γ, F.InRange γ → QPT2Cat.rII P T F γ ≤ Real.exp (-lamT) / 12) : T2Side P F :=
  ⟨T, hE, hK.GH_pos, hK.V_nonneg, hK.Cκ_nonneg, hK.κB_nonneg, hK.g0_pos, hK.ηJ_lt, hb⟩

/-- **The inputs of `QAStatement P` that no finished package supplies** (QA round, at the end of
wave 1). `ρ_0 := P.densityBound`; the family is `FX ρ_0 ε_x` (CONST's `FP`, cut at `ε_x`), the
machine `MT`, `λ = lamT`. Every per-coupling field is asked only on the range of the family. -/
structure Remaining (P : DisorderLaw) where
  /-- **The band cut** (CONST, with T1B/T2B's exponents; CP2 (7.5) lines 1–2): an extra upper
  bound on `ε` making `rI, rII ≤ e^{−λ}/12` below. `QPConstEx.rpow_small` reduces it to
  `ε_x ≤ exp(−(E + λ + log 12)/η)` once `r = e^E ε^η` with `η > 0`. -/
  εx : ℝ
  εx_pos : 0 < εx
  /-- **T1B**: the completed split's parameters `par'` of the Type I event (`QPT1Def.typeI`); the
  gate condition `ϑ = 1` on `(−∞, 1/4]` that T1A needs is a field of `I1FRun.Params`. -/
  par1 : I1FRun.Params
  /-- **T1B**: the Type I rate `r_I(γ) = e^{E_I} ε^{η_I}` (CP2 prices (5.2)). -/
  rI : ℝ → ℝ
  rI_nonneg : ∀ γ, (FX P.densityBound εx).InRange γ → 0 ≤ rI γ
  /-- **T1B + CONST** (band, CP2 (7.5) line 1, normalized as in `QPConstEx.band_of_le`). -/
  rI_band : ∀ γ, (FX P.densityBound εx).InRange γ → rI γ ≤ Real.exp (-lamT) / 12
  /-- **T1B**: the Type I price (CP2 prices (2.3) → (5.2); derivative package DR). -/
  typeI_price : ∀ γ, (FX P.densityBound εx).InRange γ → ∀ L e n,
    law P (QPT1Def.typeI (FX P.densityBound εx) par1 γ L e n) ≤ ENNReal.ofReal (rI γ ^ n)
  /-- **QC4**: the Type II parameters and their constant conditions (`T2Side`). -/
  t2 : T2Side P (FX P.densityBound εx)
  /-- **T2C**: the Type II cover (CP2 Actual_Budget (10.2); route `QPT2Cat.mem_typeII_of_prog` +
  ShortCode + `Cert` of the actual class + Lemma RL). -/
  typeII_cover : ∀ γ, (FX P.densityBound εx).InRange γ → ∀ L e,
    QPObs.capObs (FX P.densityBound εx) γ L e ⊆
      ⋃ n : ℕ, QPT2Cat.typeII t2.T (FX P.densityBound εx) γ L e (CD.scale e + n)
  /-- **CBOX** (RS 1.2 (X8)): `|I_g| ≤ C_inv a_k` for selected records with a nonzero residual
  (KEYS' `QPKeys.CtxBound`). -/
  ctx : ∀ γ, (FX P.densityBound εx).InRange γ → QPKeys.CtxBound (FX P.densityBound εx) γ
  /-- **CBOX** (RS (C-box)): `|Q_g| ≤ C_seed a_k` for every selected record, `C_seed = 144978`
  (the field `len_le` of T1A's `QPT1Cover.BoxBound`; its `Cdim_ge` is CONST's). -/
  box_len : ∀ γ, (FX P.densityBound εx).InRange γ → ∀ L ω, AJGood.UnitBox ω →
    (FX P.densityBound εx).HardIn L ω → ∀ j,
    ∀ i ∈ Weak.sel ((FX P.densityBound εx).Pr γ ω) ((FX P.densityBound εx).runAt γ ω L j).1.st,
      (boxG (FX P.densityBound εx).bp ((FX P.densityBound εx).Pr γ ω) 0
        ((FX P.densityBound εx).runAt γ ω L j).2 ((FX P.densityBound εx).runAt γ ω L j).1.st i).len ≤
        144978 * ((FX P.densityBound εx).P γ).a (j + 1)
  /-- **CI2** (CP2-I Theorem CP2-CI): the gap half of (E-raise), `QPRaise.GapOwner`. -/
  gapOwner : ∀ γ, (FX P.densityBound εx).InRange γ → QPRaise.GapOwner MT (FX P.densityBound εx) γ
  /-- **COMP1/COMP2** (CP2 Register §§1–6, Theorem R): `QPLadder.Compile`. -/
  compile : ∀ γ, (FX P.densityBound εx).InRange γ → Compile MT (FX P.densityBound εx) γ

/-! ## The assembly -/

section Assembly

variable {P : DisorderLaw} (h : Remaining P)

/-- T2B's constants at the rule are legal (`τ_0 = τT ρ_0 ∈ (0, 1/4]` from CONST). -/
theorem kLegal {γ : ℝ} : (QPT2Cat.kOf h.t2.T (FX P.densityBound h.εx) γ).Legal where
  GH_pos := h.t2.GH_pos
  V_nonneg := h.t2.V_nonneg
  Cκ_nonneg := h.t2.Cκ_nonneg
  κB_nonneg := h.t2.κB_nonneg
  g0_pos := h.t2.g0_pos
  ηJ_lt := h.t2.ηJ_lt
  τ0_pos := τT_pos _
  τ0_le := (τT_le _).trans (by norm_num)

theorem rII_nonneg (γ : ℝ) (hγ : (FX P.densityBound h.εx).InRange γ) :
    0 ≤ QPT2Cat.rII P h.t2.T (FX P.densityBound h.εx) γ := by
  unfold QPT2Cat.rII
  have := Real.rpow_nonneg (eps_X hγ).1.le (QPT2Cat.kOf h.t2.T (FX P.densityBound h.εx) γ).η
  positivity

theorem exp_div_le : Real.exp (-lamT) / 12 ≤ 1 / 2 := by
  have : Real.exp (-lamT) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [lamT_pos])
  linarith

/-- **`SeedPrices` at one coupling** from the finished packages and `Remaining`. -/
def seedPrices (γ : ℝ) (hγ : (FX P.densityBound h.εx).InRange γ) :
    SeedPrices P (FX P.densityBound h.εx) γ lamT where
  pre := QPPre.pre (FX P.densityBound h.εx) γ
  typeI := QPT1Def.typeI (FX P.densityBound h.εx) h.par1 γ
  typeII := QPT2Cat.typeII h.t2.T (FX P.densityBound h.εx) γ
  rI := h.rI γ
  rII := QPT2Cat.rII P h.t2.T (FX P.densityBound h.εx) γ
  pre_local := QPPre.pre_local _ γ
  typeI_local := QPT1Def.typeI_local _ h.par1 γ
  typeII_local := QPT2Cat.typeII_local h.t2.T _ γ
  pre_cover := by
    obtain ⟨-, c2, -⟩ := pre_conds P.densityBound P le_rfl (inRange_P h.εx_pos hγ)
    exact QPPre.pre_cover _ γ (τT_pos P.densityBound) c2
  typeI_cover :=
    QPT1Cover.typeI_cover (legal_X _ hγ) (consts_X _ h.εx_pos P le_rfl).tau_pos h.par1
      h.par1.ϑ_one (Cseed := 144978)
      ⟨Cdim_ge _ _, fun L ω hu hh j i hi => h.box_len γ hγ L ω hu hh j i hi⟩
  typeII_cover := h.typeII_cover γ hγ
  pre_price := by
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ :=
      pre_conds P.densityBound P le_rfl (inRange_P h.εx_pos hγ)
    exact QPPre.pre_price _ γ P lamT c1 c2 c3 c4 c5 c6 c7
  rI_nonneg := h.rI_nonneg γ hγ
  rII_nonneg := rII_nonneg h γ hγ
  rI_le := (h.rI_band γ hγ).trans exp_div_le
  rII_le := (h.t2.rII_band γ hγ).trans exp_div_le
  typeI_price := h.typeI_price γ hγ
  typeII_price :=
    QPT2Cat.typeII_price P h.t2.T h.t2.Ecat_nonneg _ γ (kLegal h) (eps_X hγ).1 (eps_X hγ).2
  band := band_of_le (h.rI_nonneg γ hγ) (rII_nonneg h γ hγ) (h.rI_band γ hγ)
    (h.t2.rII_band γ hγ)

/-- **The bundles at one coupling** (`QPAssembly.InputsAt`). -/
def inputsAt (γ : ℝ) (hγ : (FX P.densityBound h.εx).InRange γ) :
    QPAssembly.InputsAt MT (FX P.densityBound h.εx) P γ lamT where
  seed := seedPrices h γ hγ
  dich := QPFacts.dichotomy (legal_X _ hγ)
  run := QPFacts.runFacts (legal_X _ hγ)
  compile := h.compile γ hγ
  seedGeom := QPKeys.seedGeom (consts_X _ h.εx_pos P le_rfl) (seedConsts_c _ _) (h.ctx γ hγ)
  raise := QPRaise.raiseCover_of_gap (h.gapOwner γ hγ) (consts_X _ h.εx_pos P le_rfl)
    (keyConsts_c _ _) (QPFacts.runFacts (legal_X _ hγ)) (QPRaise.runExtra_of_legal (legal_X _ hγ))

/-- **The deterministic half** for DP's radius on the range of `FX` (QD's bundle from CONST's
`LegalRunHyp`, `QDBridgeQP.deterministicOn_QP`, the sign symmetry `QDSignPf.signFacts`). -/
theorem det (P : DisorderLaw) {ρ0 : ℝ≥0} (hρ : P.densityBound ≤ ρ0) {εx : ℝ} (hx : 0 < εx)
    (γ : ℝ) (hγ : (FX ρ0 εx).InRange γ) :
    ∃ Kw μ : ℝ, 1 ≤ Kw ∧ 0 < μ ∧
      AJTarget.DeterministicOn (fun γ L i m => {ω | (FX ρ0 εx).R γ L i ω ≤ m}) γ Kw μ := by
  let hd : QDFrame.DetHyp (QDBridgeQP.toRunPar (FX ρ0 εx) γ) γ :=
    ⟨1, θT, 19 / 20, KT, 1, 1 / 4, (legal_X ρ0 hγ).toL,
      (consts_X ρ0 hx P hρ).coupling γ hγ⟩
  exact ⟨hd.Kw, hd.μ, hd.one_le_Kw, hd.μ_pos,
    QDBridgeQP.deterministicOn_QP (FX ρ0 εx) hγ hd fun _ => QDSignPf.signFacts⟩

end Assembly

/-- **`QAStatement P` from `Remaining P`** (`QPAssembly.qa_of_family` with `F = FX ρ_0 ε_x`,
`M = MT`, `λ = lamT`). -/
theorem qaStatement_of_remaining (P : DisorderLaw) (h : Remaining P) : ImbrieModel.QAStatement P :=
  QPAssembly.qa_of_family P (FX P.densityBound h.εx) MT lamT hα
    (consts_X _ h.εx_pos P le_rfl) (QPElem.elem P)
    (fun γ hγ => ⟨inputsAt h γ hγ⟩)
    (det P le_rfl h.εx_pos)

end QXFinal
