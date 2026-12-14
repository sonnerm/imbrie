import imbrie.QXFinal
import imbrie.QPCompRunB
import imbrie.QPCBoxEx
import imbrie.QPConstExT2Side
import imbrie.QPCIScene
import imbrie.QPConstExRate
import imbrie.QPDRCert
import imbrie.QPRLT1
import imbrie.QPRLT2

/-! # QXFinal2 · interim final assembly after wave 2 (package FIN2)

Log: `QX_FIN2_log.md`.

`QXFinal.qaStatement_of_remaining` proves `QAStatement P` from `QXFinal.Remaining P`. Here every
field of `Remaining` that a finished package discharges is discharged, and the rest is collected in
`Remaining2 P q`, one field per open hypothesis, in the exact form the finished packages expose:

* `ctx`, `box_len`: CBOX (`QPCBoxEx.ctxAll_fin` with `QXFinal.ctx_of_all`, `box_len_of_ctx`);
* `compile`: COMP2 (`QPCompRun.remaining_compile`);
* `t2`: QC4 (`QPConstEx.t2SideOf`, with T1's `par1` as the Type II filter parameters, so the two
  gates are the same);
* `rI`, `rI_nonneg`, `rI_band`, `typeI_price`: T1B (`QPT1Price`), from `T1Hyp` assembled by RL's
  `QPRLT1.t1Hyp'` (`grade_ge`, `box_le` proved by RL with CBOX's `r1_c`/`seed_c`); open: `RLT1Hyp'`
  and `hexp'` (on `Dr'`);
* `typeII_cover`: T2C + T2C-SC (`QPT2Cover.typeII_cover`, `QPT2Code.toCoverHyp`), the counting
  field `CountHyp.box` bridged from CBOX (`countHyp_of`, `c_Q = 144978`), `RestHyp` from DR's
  `QPDR.cert_of_kept` and RL's `QPRLT2.restHyp` (`restHyp_of`); open: `ActualBX`, `CountRest`,
  `KeptRowsDR`, `Budget`, `RLT2Hyp`, `RowsOK`, `PivOK`;
* `gapOwner`: CI2/CI2a/CONST2/CONST3 (`QPCI.gapOwner`, `QPCI.ciHyp_run`, `QPConstExCI.epsCI_X`,
  `dimC_X`, `QPConstExRate.rateHyp_X`); only `Scene` stays open.

The parameters (`Par`): `par1` (Type I/II filter), `S`, `C_rem` (CI), `E_enc` and the five counting
constants of T2C-SC. The band cut is `εX P q = min(eIIof ρ_0 E_enc, εAll ρ_0 S C_rem, eI P)`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal Matrix.Norms.L2Operator
open ImbrieModel PX PX.RP QPConstEx QXFinal

namespace QXFinal2

/-! ## Parameters and the cut -/

/-- **The free parameters of the assembly** (no condition here; the conditions are fields of
`Remaining2`): the filter parameters `par1` of the Type I event (also used as Type II's `fp`), the
interaction budget `S` and tail constant `C_rem` of CI (CONST2's `cT S C_rem ε`), the encoding
constant `E_enc` of Type II (QC4's `T2of`), and the counting constants `h_O, h_B, c_O, c_B, c_W` of
T2C-SC's `CountHyp` (the box constant `c_Q = 144978` is fixed by CBOX). -/
structure Par where
  par1 : I1FRun.Params
  S : ℝ
  Crem : ℝ
  Eenc : ℝ
  hO : ℝ
  hB : ℝ
  cO : ℝ
  cB : ℝ
  cW : ℝ

/-- T1B's constants at CONST: `C_seed = 144978` (T1A/CBOX), `η_0 = 1/5` (QC4's `g_0 = 1 − η_0 = 4/5`). -/
def K1 : QPT1Price.T1Consts := ⟨144978, 1 / 5⟩

/-- `η_I = κ − κ_B/q_-` at T\*. -/
def ηI : ℝ := κT - κBT / (17 / 10)

theorem ηI_pos : 0 < ηI := by unfold ηI κBT κT; norm_num

/-- T1B's band cut `exp(−(E_I + λ + log 12)/η_I)` (`E_I` read at `FT ρ_0`; it is the same at every
cut, `etaI_eq`, `EI_eq`). -/
def eI (P : DisorderLaw) : ℝ :=
  Real.exp (-(QPT1Price.EI P (FT P.densityBound) K1 + lamT + Real.log 12) / ηI)

/-- **The cut**: QC4's Type II band, CONST2/CONST3's `εAll = min(εCI S C_rem, eRate ρ_0 S)`,
T1B's Type I band. -/
def εX (P : DisorderLaw) (q : Par) : ℝ :=
  min (min (eIIof P.densityBound q.Eenc) (QPConstExRate.εAll P.densityBound q.S q.Crem)) (eI P)

theorem εX_pos (P : DisorderLaw) (q : Par) (hS : 0 < q.S) (hC : 0 ≤ q.Crem) : 0 < εX P q :=
  lt_min (lt_min (eIIof_pos _ _) (QPConstExRate.εAll_pos _ hS hC)) (Real.exp_pos _)

theorem εX_le_II (P : DisorderLaw) (q : Par) : εX P q ≤ eIIof P.densityBound q.Eenc :=
  (min_le_left _ _).trans (min_le_left _ _)

theorem εX_le_All (P : DisorderLaw) (q : Par) :
    εX P q ≤ QPConstExRate.εAll P.densityBound q.S q.Crem :=
  (min_le_left _ _).trans (min_le_right _ _)

theorem εX_le_CI (P : DisorderLaw) (q : Par) : εX P q ≤ QPConstExCI.εCI q.S q.Crem :=
  (εX_le_All P q).trans (min_le_left _ _)

theorem εX_le_rate (P : DisorderLaw) (q : Par) : εX P q ≤ QPConstExRate.eRate P.densityBound q.S :=
  (εX_le_All P q).trans (min_le_right _ _)

theorem εX_le_I (P : DisorderLaw) (q : Par) : εX P q ≤ eI P := min_le_right _ _

/-- **The family of the assembly**: FIN's `FX ρ_0 εX`. -/
abbrev F2 (P : DisorderLaw) (q : Par) : QPRun.RuleFam := FX P.densityBound (εX P q)

theorem etaI_eq (ρ0 : ℝ≥0) (εx γ : ℝ) : QPT1Price.etaI (FX ρ0 εx) γ = ηI := rfl

theorem EI_eq (P : DisorderLaw) (ρ0 : ℝ≥0) (εx : ℝ) :
    QPT1Price.EI P (FX ρ0 εx) K1 = QPT1Price.EI P (FT ρ0) K1 := rfl

/-! ## The counting step without its box field -/

section Count

variable {F : QPRun.RuleFam} {γ : ℝ}

/-- **T2C-SC's `CountHyp` without the field `box`** (which CBOX proves at `c_Q = 144978`,
`countHyp_of`). Fields copied from `QPT2Code.CountHyp`; sources there (CP2-P (3.3), CP2-T §§1, 5–7). -/
structure CountRest (X : QPT2Code.ActualBX F γ) (hO hB cO cB cW : ℝ) : Prop where
  hist_card : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (QPT2Cover.St F γ ω L j).ord.idx)
    (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx), QPT2Cover.CapFail F γ L ω j i t →
      ((QPT2Code.locHist F γ L ω j (QPT2Cover.key F γ ω L j i)).length : ℝ) ≤
        hO * QPT2Cover.grade F γ ω L j i
  hist_bits : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (QPT2Cover.St F γ ω L j).ord.idx)
    (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx), QPT2Cover.CapFail F γ L ω j i t →
      (QPT2Code.histBits F γ L ω j (QPT2Cover.key F γ ω L j i) : ℝ) ≤
        hB * QPT2Cover.grade F γ ω L j i
  flow_ops : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (QPT2Cover.St F γ ω L j).ord.idx)
    (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx), QPT2Cover.CapFail F γ L ω j i t →
      ∀ τ ∈ X.terms L ω j i t,
        ((QPT2Code.compile τ.flow).length : ℝ) ≤ cO * QPT2Cover.grade F γ ω L j i
  flow_bits : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (QPT2Cover.St F γ ω L j).ord.idx)
    (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx), QPT2Cover.CapFail F γ L ω j i t →
      ∀ τ ∈ X.terms L ω j i t,
        (((QPT2Code.compile τ.flow).map QPT2Code.fbits).sum : ℝ) ≤ cB * QPT2Cover.grade F γ ω L j i
  flow_win : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (QPT2Cover.St F γ ω L j).ord.idx)
    (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx), QPT2Cover.CapFail F γ L ω j i t →
      ∀ τ ∈ X.terms L ω j i t,
        (((QPT2Code.compile τ.flow).map QPT2Code.wlen).sum : ℝ) ≤ cW * QPT2Cover.grade F γ ω L j i

/-- **CP2-B ActualBudget (10.2)** for `recs X`: the field `budget` of `QPT2Code.RestHyp`, verbatim. -/
def Budget (T : QPT2Cat.T2Par) (X : QPT2Code.ActualBX F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (QPT2Cover.St F γ ω L j).ord.idx)
    (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx), QPT2Cover.CapFail F γ L ω j i t →
      ENNReal.ofReal ‖Weak.A (F.Pr γ ω) (QPT2Cover.St F γ ω L j) i t‖ ≤
        ENNReal.ofReal (Weak.tM (F.Pr γ ω) (QPT2Cover.St F γ ω L j) i t *
            Real.exp ((QPT2Cat.kOf T F γ).C * QPT2Cover.grade F γ ω L j i) *
            (F.P γ).ε ^ QPT2Cover.grade F γ ω L j i) *
          ((QPT2Code.recs X L ω j i t).map fun p =>
            QPT2Cover.Zact T F γ L ω (QPT2Cover.grade F γ ω L j i) (QPT2Cat.toClass p.2)).foldr
            max 0

/-- DR's property of every record of every actual capped shell (`QPDR.KeptRowsDR`). -/
def Kept (T : QPT2Cat.T2Par) (X : QPT2Code.ActualBX F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (QPT2Cover.St F γ ω L j).ord.idx)
    (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx), QPT2Cover.CapFail F γ L ω j i t →
      ∀ p ∈ QPT2Code.recs X L ω j i t,
        QPDR.KeptRowsDR T F γ L (QPT2Cover.key F γ ω L j i) (QPT2Cover.grade F γ ω L j i)
          (QPT2Cat.toClass p.2)

/-- **`RestHyp` from DR and RL**: `cert` from `KeptRowsDR` (`QPDR.cert_of_kept`, `V ≥ 0`),
`rl_gate`/`rl_row` from `RLT2Hyp`, `RowsOK`, `PivOK` (`QPRLT2.restHyp`; gate `ϑ = 1` on `(−∞, 1/4]`,
`τ_0 > 0`), `budget` as given. -/
theorem restHyp_of {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {T : QPT2Cat.T2Par}
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hV : 0 ≤ T.K.V)
    {X : QPT2Code.ActualBX F γ} (hK : Kept T X) (hB : Budget T X) (R : QPRLT2.RLT2Hyp T F γ)
    (hR : QPRLT2.RowsOK X) (hP : QPRLT2.PivOK T X) : QPT2Code.RestHyp T X :=
  QPRLT2.restHyp hL hϑ hτ X R hR hP (QPDR.cert_of_kept T X hV hK) hB

end Count

/-- `|Q_u(e)| = |Q_g|` for the regular key (the key's box is `Q_g` with one more site on the left). -/
theorem card_Qu_key (bp : BoxPar) (P : PX.Params) (j : ℕ) (R : PP.Reg) {L : ℕ} (X : State L)
    (i : X.ord.idx) :
    (QPT2Cat.Qu (QPEvents.regKey bp P j R X i)).card = (boxG bp P 0 R X i).len := by
  rw [QPT2Code.card_Qu, QPT2Code.mQ]
  simp only [QPEvents.regKey, CD.lo, CD.hi, Birth.Geometry.Ival.len, Birth.Geometry.Ival.hi]
  omega

/-- **Bridge CBOX → T2C-SC**: on the range of FIN's family, `CountHyp.box` holds at
`c_Q = 144978` (`|Q_u| = |Q_g| ≤ 144978 a_{j+1} ≤ 144978 n`, from `CtxAll`, `box_len_of_ctx`,
`scale_le_grade`). -/
theorem countHyp_of {ρ0 : ℝ≥0} {εx γ : ℝ} (P : DisorderLaw) (hρ : P.densityBound ≤ ρ0)
    (hx : 0 < εx) (hγ : (FX ρ0 εx).InRange γ) {X : QPT2Code.ActualBX (FX ρ0 εx) γ}
    {hO hB cO cB cW : ℝ} (h : CountRest X hO hB cO cB cW) :
    QPT2Code.CountHyp X 144978 hO hB cO cB cW := by
  refine ⟨?_, h.hist_card, h.hist_bits, h.flow_ops, h.flow_bits, h.flow_win⟩
  intro L ω j i t hf
  have hb := box_len_of_ctx (consts_X ρ0 hx P hρ) rfl rfl (QPCBoxEx.ctxAll_fin ρ0 hγ)
    L ω hf.1 hf.2.1 j i hf.2.2.1
  have hs := QPT2Cover.scale_le_grade (legal_X ρ0 hγ) hf.1 hf.2.2.1
  have he : CD.scale (QPT2Cover.key (FX ρ0 εx) γ ω L j i) = ((FX ρ0 εx).P γ).a (j + 1) := rfl
  rw [card_Qu_key]
  rw [he] at hs
  have h1 : ((boxG (FX ρ0 εx).bp ((FX ρ0 εx).Pr γ ω) 0 ((FX ρ0 εx).runAt γ ω L j).2
      ((FX ρ0 εx).runAt γ ω L j).1.st i).len : ℝ) ≤
      144978 * ((((FX ρ0 εx).P γ).a (j + 1) : ℕ) : ℝ) := by exact_mod_cast hb
  have h2 : ((((FX ρ0 εx).P γ).a (j + 1) : ℕ) : ℝ) ≤
      (QPT2Cover.grade (FX ρ0 εx) γ ω L j i : ℝ) := by exact_mod_cast hs
  linarith

/-! ## What remains -/

/-- **The inputs of `QAStatement P` still open after wave 2** (FIN2). Parameters `q : Par`; family
`F2 P q = FX ρ_0 (εX P q)`, `ρ_0 = P.densityBound`. Four constant conditions on `q`, then the open
hypotheses, each per coupling of the range, in the exact type of the package that consumes it. -/
structure Remaining2 (P : DisorderLaw) (q : Par) where
  /-- CONST2/CONST3 (`QPConstExRate.rateHyp_X`): the interaction budget of `Inter` is positive. -/
  S_pos : 0 < q.S
  /-- CONST2 (`ciConsts`): the tail constant of `Scene` is nonnegative. -/
  Crem_nonneg : 0 ≤ q.Crem
  /-- QC4 (`t2SideOf`): `E_enc ≥ 0`. -/
  Eenc_nonneg : 0 ≤ q.Eenc
  /-- T2C-SC (`short`, `toCoverHyp`): `E_enc ≥ (K_bits + 1) log 2` at `c_Q = 144978`. -/
  Eenc_ge : (QPT2Code.Kbits 144978 q.hO q.hB q.cO q.cB q.cW + 1) * Real.log 2 ≤ q.Eenc
  /-- **RL `RLT1Hyp'`** (Lemma RL values (iv) for the Type I rows, on the superseding domain `Dr'`). -/
  t1_rl : ∀ γ, (F2 P q).InRange γ → QPRLT1.RLT1Hyp' (F2 P q) q.par1 γ
  /-- **`hexp'` of `QPRLT1.t1Hyp'`**: DR (8.3)/(4.4) in radial form on `Dr'`, at T1B's slope. DR's
  `hexp_of_DR` is stated on the superseded `Dr`, so this stays a field. -/
  t1_hexp : ∀ γ, (F2 P q).InRange γ → ∀ L e n (r : QPT1Price.RowKey),
    (QPT1Price.rowBase (F2 P q) q.par1 γ L e n r).Nonempty →
      ∃ S : Finset (QPT1Price.coords e), S.Nonempty ∧
        SLRadial.Expands S (QPRLT1.Dr' (F2 P q) q.par1 γ L e n r)
          (QPRLT1.Fr (F2 P q) q.par1 γ L e n r) (QPT1Price.slopeI (F2 P q) K1 γ n)
  /-- **T2C-SC `ActualBX`** (data + `expand`, `surv`): the BX expansion of each actual capped shell
  (CP2-T §1, §4.2, BX Theorem B). -/
  bx : ∀ γ, (F2 P q).InRange γ → QPT2Code.ActualBX (F2 P q) γ
  /-- **T2C-SC `CountHyp`** minus `box` (CP2-P (3.3), CP2-T §§1, 5–7). -/
  count : ∀ γ (hγ : (F2 P q).InRange γ), CountRest (bx γ hγ) q.hO q.hB q.cO q.cB q.cW
  /-- **DR `KeptRowsDR`** for every record of every actual capped shell (the property BX must
  supply; gives `RestHyp.cert` by `QPDR.cert_of_kept`), at QC4's `T2of ρ_0 par1 E_enc`. -/
  kept : ∀ γ (hγ : (F2 P q).InRange γ), Kept (T2of P.densityBound q.par1 q.Eenc) (bx γ hγ)
  /-- **CP2-B ActualBudget (10.2)** (`RestHyp.budget`). -/
  budget : ∀ γ (hγ : (F2 P q).InRange γ), Budget (T2of P.densityBound q.par1 q.Eenc) (bx γ hγ)
  /-- **RL `RLT2Hyp`** (root locality of values and gates for the formal run of a class). -/
  t2_rl : ∀ γ, (F2 P q).InRange γ → QPRLT2.RLT2Hyp (T2of P.densityBound q.par1 q.Eenc) (F2 P q) γ
  /-- **BX property `RowsOK`** (kept rows of every record are admissible rows, RL's `RowOK`). -/
  rowsOK : ∀ γ (hγ : (F2 P q).InRange γ), QPRLT2.RowsOK (bx γ hγ)
  /-- **BX property `PivOK`** (pivot births of every record have their box inside `Q`). -/
  pivOK : ∀ γ (hγ : (F2 P q).InRange γ), QPRLT2.PivOK (T2of P.densityBound q.par1 q.Eenc) (bx γ hγ)
  /-- **CI2 `Scene`** at CONST2's `cT S C_rem ε` (CP2 §§3, 6, 7, (22)). -/
  scene : ∀ γ, (F2 P q).InRange γ → QPCI.Scene (F2 P q) γ (QPConstExCI.cT q.S q.Crem (epsOf γ))

/-! ## From `Remaining2` to `Remaining` -/

section Build

variable {P : DisorderLaw} {q : Par} (h : Remaining2 P q)
include h

theorem pos : 0 < εX P q := εX_pos P q h.S_pos h.Crem_nonneg

/-- **`T1Hyp` on the range**: constant fields from CONST, open fields from `Remaining2`. -/
theorem t1Hyp (γ : ℝ) (hγ : (F2 P q).InRange γ) : QPT1Price.T1Hyp P (F2 P q) q.par1 γ K1 := by
  have hCd : (0 : ℝ) ≤ (F2 P q).Cdim := by
    have := Cdim_ge P.densityBound (min (e26 P.densityBound) (εX P q))
    show (0 : ℝ) ≤ (FTc P.densityBound (min (e26 P.densityBound) (εX P q))).Cdim
    linarith
  exact QPRLT1.t1Hyp' (legal_X _ hγ) (QPCBoxEx.r1_c _ _) (QPCBoxEx.seed_c _ _) K1 (by norm_num [K1])
    ((consts_X _ (pos h) P le_rfl).sched_P γ) hCd (by show (1 / 5 : ℝ) < 1; norm_num)
    (h.t1_rl γ hγ) (h.t1_hexp γ hγ)

theorem rI_band (γ : ℝ) (hγ : (F2 P q).InRange γ) :
    QPT1Price.rI P (F2 P q) K1 γ ≤ Real.exp (-lamT) / 12 := by
  have hε := (eps_X hγ).1
  refine QPT1Price.rI_band P _ K1 γ lamT (by rw [etaI_eq]; exact ηI_pos) hε ?_
  rw [etaI_eq, EI_eq]
  have h1 : epsOf γ < min (e26 P.densityBound) (εX P q) := eps_lt_x (FX_pos (pos h)) hγ
  have h2 : min (e26 P.densityBound) (εX P q) ≤ eI P := (min_le_right _ _).trans (εX_le_I P q)
  exact (h1.le.trans h2 : epsOf γ ≤ eI P)

/-- QC4's `t2` with T1's filter parameters. -/
def t2 : T2Side P (F2 P q) :=
  QPConstEx.t2SideOf P q.par1 h.Eenc_nonneg (pos h) (εX_le_II P q)

theorem ecat_ge :
    (QPT2Code.Kbits 144978 q.hO q.hB q.cO q.cB q.cW + 1) * Real.log 2 ≤
      QPT2Cat.Ecat (T2of P.densityBound q.par1 q.Eenc) := by
  have := EHT_nonneg
  have := h.Eenc_ge
  show _ ≤ EHT + q.Eenc
  linarith

/-- **`Remaining P` from `Remaining2 P q`.** -/
def toRemaining : Remaining P where
  εx := εX P q
  εx_pos := pos h
  par1 := q.par1
  rI := QPT1Price.rI P (F2 P q) K1
  rI_nonneg := fun γ hγ => QPT1Price.rI_nonneg P _ K1 γ (eps_X hγ).1
  rI_band := rI_band h
  typeI_price := fun γ hγ => QPT1Price.typeI_price (t1Hyp h γ hγ)
  t2 := t2 h
  typeII_cover := fun γ hγ =>
    QPT2Cover.typeII_cover (legal_X _ hγ)
      (QPT2Code.toCoverHyp (T2of P.densityBound q.par1 q.Eenc) (legal_X _ hγ) (h.bx γ hγ)
        (countHyp_of P le_rfl (pos h) hγ (h.count γ hγ)) (ecat_ge h)
        (restHyp_of (legal_X _ hγ) (T2of_ϑ_one P.densityBound q.par1 q.Eenc) (τT_pos _)
          (K2_legal P.densityBound).V_nonneg (h.kept γ hγ) (h.budget γ hγ) (h.t2_rl γ hγ)
          (h.rowsOK γ hγ) (h.pivOK γ hγ)))
  ctx := fun _ hγ => ctx_of_all (QPCBoxEx.ctxAll_fin P.densityBound hγ)
  box_len := fun _ hγ =>
    box_len_of_ctx (consts_X _ (pos h) P le_rfl) rfl rfl (QPCBoxEx.ctxAll_fin P.densityBound hγ)
  gapOwner := fun γ hγ =>
    QPCI.gapOwner
      (QPCI.ciHyp_run (legal_X _ hγ)
        (QPConstExRate.rateHyp_X P.densityBound h.S_pos (pos h) (εX_le_rate P q) hγ)
        (h.scene γ hγ)
        (QPConstExCI.epsCI_X P.densityBound h.S_pos.le h.Crem_nonneg (pos h) (εX_le_CI P q) hγ)
        (QPConstExCI.dimC_X P.densityBound (εX P q)))
      (consts_X _ (pos h) P le_rfl) (keyConsts_c _ _) (QPFacts.runFacts (legal_X _ hγ))
      (QPRaise.runExtra_of_legal (legal_X _ hγ))
  compile := QPCompRun.remaining_compile P (pos h)

end Build

/-- **`QAStatement P` from `Remaining2 P q`** (through `QXFinal.qaStatement_of_remaining`). -/
theorem qaStatement_of_remaining2 (P : DisorderLaw) {q : Par} (h : Remaining2 P q) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remaining P (toRemaining h)

/-! ## Non-vacuity of the constant fields -/

/-- A concrete parameter choice: `par1 = fpT` (QC4's filter, gate `I1GateDer.cutoff`), `S = 1`,
`C_rem = CremP` (CP2's paper instance), counting constants `0`, `E_enc = (K_bits + 1) log 2`. -/
def qT : Par :=
  ⟨fpT, 1, QPConstExCI.CremP, (QPT2Code.Kbits 144978 0 0 0 0 0 + 1) * Real.log 2, 0, 0, 0, 0, 0⟩

/-- **The four constant fields of `Remaining2` are satisfiable** (at `qT`), and the cut is positive. -/
theorem constFields_qT (P : DisorderLaw) :
    0 < qT.S ∧ 0 ≤ qT.Crem ∧ 0 ≤ qT.Eenc ∧
      (QPT2Code.Kbits 144978 qT.hO qT.hB qT.cO qT.cB qT.cW + 1) * Real.log 2 ≤ qT.Eenc ∧
      0 < εX P qT := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 ≤ QPT2Code.Kbits 144978 0 0 0 0 0 + 1 := by unfold QPT2Code.Kbits; norm_num
  exact ⟨zero_lt_one, QPConstExCI.CremP_nonneg, mul_nonneg hK hl.le, le_rfl,
    εX_pos P qT zero_lt_one QPConstExCI.CremP_nonneg⟩

end QXFinal2
