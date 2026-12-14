import imbrie.QUO2aStmt
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QUO2aRun
import imbrie.QPDRA2Ext
import imbrie.I1WRun

/-! # QPFRow · the generic formal row of the later-clock frame route (Dan's plan A3)

Round of 2026-12-08 (log `QP_FROW_log.md`, proposal `FORMALROW_proposal.md`). Interface design: the frame
route of DR-O2 (`QUO2aRun`/`QUO2a`) stated ONCE for a generic formal row, so that Type I rows (Dan's,
`QPFRowI`) and Type II rows (ours, `QPFRowII`) are instances.

**Finding.** Dan's run copy is already generic: `QUO2aRun.wRunR par W R cn ω o Y0 F0 H` takes the
parameters, the sample, the start and the history as arguments, and `wRunR_own`, `wRunR_freeze`,
`wRunR_congr` are proved at that generality. Only the row layer (`runR`, `FeR`, `framesR`, `Phi`, `piF`)
and the statements (`GaugeStmt` …) fix the Type I data (`ofBox e`, `maskL e r`, `decH r.1`, `jOf`, the labels
`labL`, the domain `Dr''`, the box `Ar`). So the generic layer is a thin restatement of that row layer over
`FormalRow`, and Dan's statements are per-row instances up to `Iff.rfl` (`QPFRowI`).

**The structure `FormalRow`** (what the frame route reads of a row): family `F`, filter parameters `par'`,
coupling `γ`, volume `L`; a coordinate type `κ` and the embedding `emb` of a sample into a disorder; the mask;
the birth history and the clock at which the row is read; the two labels (functions of the roster `plus`:
Type I constant `labL`, Type II `lab z I`); the box `box` of the line relation and the domain `dom`; the set
`tst` of tested births (route B freezes exactly these).

**Objects** (`runG`, `FeG`, `val`, `framesG`, `PhiG`, `gaugeProvG`, `piG`) and P3a (`FeG_freeze`, `phi_piG`,
`phiG_congr`, `phiG_eq_val_of_none`), copies of Dan's proofs at the generic row.

**Statements per row** (route `RouteG ρ`: frozen set `T`, table modes `cn`, comparison provider `pv`):
`GaugeG` (P3b), `SensG` (P5), `EndG` (P6), `ProdG` (P7 product), `FrozenG` (P4, any leading part `lead`, any
coordinate set `S`, any rate vector `β`), `ClosureG` (P7 closure, any `rate : κ → ℝ`: Type I free `2/5`, Type I
core `3 b̃^{τm}`, Type II `PK.rate` of the plan's kind). Remainder forms with a frame-dependent leading part
(`QCRem`): `LeadGaugeG`, `SensPsiG`, `FrozenPsiG`.

**Assembly** (proved): `pairLipPsiG` / `pairLipG` (the algebra of `QUGCaRoot.pairLip_of_productFrames`, as in
`QUO2a.lateFreeEx_of_frozen` and `QPBXTCCertP.linesPair_of_parts_rec`), `pairLipG_rate` with the closure.

**Vacuity** (proved): `routeNoneG`; `frozenG_none_iff` (with no frozen birth P4 IS the pair bound of
`val − lead`); `routeBG ρ pv` freezes `ρ.tst`; `phiG_routeB_of_noTested`.

**Tested gaps** (the input of P6): `GapC W ω o Z q c` is `I1WAgree.GapOK` with the factor `2` replaced by `c`
(`gapC_two_iff`); `TestGapG ρ c` (every tested birth of the row has gaps `≥ c g_B` on `dom`); `GateG` (the
gate value `1` read in the run), `A8G ρ c` (gate `1` ⇒ gap factor `c`: Type II only), `testGap_of_A8`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def QUO2aRun QUO2a QPDRA2

namespace QPFRow

/-! ## 1. The structure -/

/-- **A formal row**: what the later-clock frame route reads of a row. -/
structure FormalRow where
  /-- the rule family -/
  F : RuleFam
  /-- the filter parameters of the formal run (Type I `par'`, Type II `T.fp`) -/
  par' : I1FRun.Params
  /-- the coupling -/
  γ : ℝ
  /-- the volume -/
  L : ℕ
  /-- the coordinates of the local sample (Type I `coords e`, Type II `crd (QuC e)`) -/
  κ : Type
  /-- the sample as a disorder (Type I `ofBox e`, Type II `ofSample (QuC e)`) -/
  emb : (κ → ℝ) → Disorder
  /-- the mask (Type I `maskL e r`, Type II `maskFn (Qu e) c`) -/
  mask : ℤ → Bool
  /-- the birth history (Type I `decH r.1`, Type II `c.hist`) -/
  hist : I1Hist.Hist
  /-- the clock at which the row is read (Type I `jOf F.par e`, Type II `h.t`) -/
  clock : ℕ
  /-- the first label, from the roster `plus` (Type I `labL u_Q`, constant; Type II `lab h.z h.I`) -/
  u : Config L → Config L
  /-- the second label -/
  u' : Config L → Config L
  /-- the box of the line relation (Type I `Ar τ0 e r`, Type II `AII τ0 e c`) -/
  box : κ → Set ℝ
  /-- the domain (Type I `Dr''`, Type II `domR`) -/
  dom : Set (κ → ℝ)
  /-- the tested births (Type I `QUO2a.Tst`: box in `Q`, `GapOK` on `Dr''`; Type II: the births of
  `c.piv`, gate `= 1` on `D_c`) -/
  tst : Bix → Prop

variable (ρ : FormalRow)

/-! ## 2. The run copy at a row and `Φ` -/

/-- The run parameters at the input `y`. -/
def W (y : ρ.κ → ℝ) : I1WRun.WPar := WT ρ.F ρ.par' ρ.γ (ρ.emb y)

/-- The canonical start at the input `y` (mask `ρ.mask`). -/
def start (y : ρ.κ → ℝ) : GState ρ.L :=
  FC.fstartY (W ρ y).P (ρ.F.n ρ.γ) ρ.mask (ρ.emb y) 0 ρ.L (ρ.F.plus ρ.L)

/-- **The provider run copy at the row** (`QUO2aRun.runR` for a generic row). -/
def runG (R : Prov ρ.L) (cn : TabMode) (y : ρ.κ → ℝ) : ℕ → I1WRun.WSt ρ.L :=
  wRunR ρ.par' (W ρ y) R cn (ρ.emb y) 0 (start ρ y) I1Geom.reg0 ρ.hist

/-- The readout of a run state: the reference energies at the two labels. -/
def readG (w : I1WRun.WSt ρ.L) : ℝ :=
  Weak.eref w.Y.st (ρ.u w.Y.st.plus) - Weak.eref w.Y.st (ρ.u' w.Y.st.plus)

/-- **The row value of the copy** (`QUO2aRun.FeR` for a generic row). -/
def FeG (R : Prov ρ.L) (cn : TabMode) (y : ρ.κ → ℝ) : ℝ := readG ρ (runG ρ R cn y ρ.clock)

/-- The run's own provider at `y` (`QUO2aRun.ownAt`). -/
def ownG (y : ρ.κ → ℝ) : Prov ρ.L := ownProv (W ρ y).P (ρ.F.D ρ.L)

/-- **The row value**: the copy at the run's own provider and tables. -/
def val (y : ρ.κ → ℝ) : ℝ := FeG ρ (ownG ρ y) (fun _ _ => false) y

/-- The run of `val` is the completed run `FC.wRunC` (P3a (i), `wRunR_own`). -/
theorem runG_own (y : ρ.κ → ℝ) (N : ℕ) :
    runG ρ (ownG ρ y) (fun _ _ => false) y N =
      FC.wRunC ρ.par' (W ρ y) (ρ.F.D ρ.L) (ρ.emb y) 0 (start ρ y) I1Geom.reg0 ρ.hist N :=
  wRunR_own ρ.par' (W ρ y) (ρ.F.D ρ.L) _ _ _ _ _ N

theorem val_eq (y : ρ.κ → ℝ) :
    val ρ y = readG ρ (FC.wRunC ρ.par' (W ρ y) (ρ.F.D ρ.L) (ρ.emb y) 0 (start ρ y) I1Geom.reg0
      ρ.hist ρ.clock) := by
  unfold val FeG
  rw [runG_own]

/-- The frames of a provider along the copy at `y` (`QUO2aRun.framesR`). -/
def framesG (R : Prov ρ.L) (cn : TabMode) (y : ρ.κ → ℝ) : Bix → Frm ρ.L :=
  framesW ρ.par' (W ρ y) R cn (ρ.emb y) 0 (start ρ y) I1Geom.reg0 ρ.hist

/-- **`Φ`** (`QUO2a.Phi`): births of `T` frozen at `p`, the others in-run at `y`; tables by `cn`. -/
def PhiG (T : Bix → Prop) (cn : TabMode) (y : ρ.κ → ℝ) (p : Bix → Frm ρ.L) : ℝ :=
  FeG ρ (mixProv T (frzProv p) (ownG ρ y)) cn y

/-- The gauge run of base `x` at `y` (`QUO2a.gaugeProv`). -/
def gaugeProvG (T : Bix → Prop) (pv : (ρ.κ → ℝ) → Prov ρ.L) (x y : ρ.κ → ℝ) : Prov ρ.L :=
  mixProv T (pv x) (ownG ρ y)

/-- The comparison frames `π x y` (`QUO2a.piF`). -/
def piG (T : Bix → Prop) (cn : TabMode) (pv : (ρ.κ → ℝ) → Prov ρ.L) (x y : ρ.κ → ℝ) :
    Bix → Frm ρ.L :=
  framesG ρ (gaugeProvG ρ T pv x y) cn y

/-- P3a (ii) at the row: freezing a provider at its own frames does not change the row value. -/
theorem FeG_freeze (T : Bix → Prop) (R : Prov ρ.L) (cn : TabMode) (y : ρ.κ → ℝ) :
    FeG ρ (mixProv T (frzProv (framesG ρ R cn y)) R) cn y = FeG ρ R cn y := by
  unfold FeG runG framesG
  rw [wRunR_freeze]

/-- **`Φ y (π x y)` is the gauge run's row value** (`QUO2a.phi_piF`). -/
theorem phi_piG (T : Bix → Prop) (cn : TabMode) (pv : (ρ.κ → ℝ) → Prov ρ.L) (x y : ρ.κ → ℝ) :
    PhiG ρ T cn y (piG ρ T cn pv x y) = FeG ρ (gaugeProvG ρ T pv x y) cn y := by
  have h : mixProv T (frzProv (piG ρ T cn pv x y)) (ownG ρ y) =
      mixProv T (frzProv (framesG ρ (gaugeProvG ρ T pv x y) cn y)) (gaugeProvG ρ T pv x y) := by
    funext j q Z
    by_cases hT : T (j, q)
    · simp only [mixProv, gaugeProvG, hT, ↓reduceIte]
      rfl
    · simp only [mixProv, gaugeProvG, hT, ↓reduceIte]
  unfold PhiG
  rw [h, FeG_freeze]

/-- **`Φ` reads the frames of the births of `T` only** (`QUO2a.phi_congr`). -/
theorem phiG_congr (T : Bix → Prop) (cn : TabMode) (y : ρ.κ → ℝ) {p p' : Bix → Frm ρ.L}
    (h : ∀ b, T b → p b = p' b) : PhiG ρ T cn y p = PhiG ρ T cn y p' := by
  have hm : mixProv T (frzProv p) (ownG ρ y) = mixProv T (frzProv p') (ownG ρ y) := by
    funext j q Z
    by_cases hT : T (j, q)
    · simp only [mixProv, frzProv, hT, ↓reduceIte]
      exact h _ hT
    · simp only [mixProv, hT, ↓reduceIte]
  unfold PhiG
  rw [hm]

/-- **With no frozen birth executed and the run's tables, `Φ` is the row value** at every frame tuple
(`QUO2a.phi_eq_fe_of_none`). -/
theorem phiG_eq_val_of_none (T : Bix → Prop) (cn : TabMode) (y : ρ.κ → ℝ) (p : Bix → Frm ρ.L)
    (hT : ∀ j < ρ.clock, ∀ q ∈ I1OpRun.birthsAt ρ.hist j, ¬ T (j, q))
    (hc : ∀ j < ρ.clock, ∀ q ∈ I1OpRun.birthsAt ρ.hist j, cn j q = false) :
    PhiG ρ T cn y p = val ρ y := by
  have hrun : runG ρ (mixProv T (frzProv p) (ownG ρ y)) cn y ρ.clock =
      runG ρ (ownG ρ y) (fun _ _ => false) y ρ.clock :=
    wRunR_congr ρ.par' _ _ _ _ _ _ ρ.clock
      (fun j hj q hq => by simp only [mixProv, hT j hj q hq, ↓reduceIte])
      (fun j hj q hq => hc j hj q hq)
  unfold PhiG val FeG
  rw [hrun]

/-! ## 3. Routes and the index of births -/

/-- **A frame route at a row**: frozen births `T`, table modes `cn`, comparison provider `pv`. -/
structure RouteG (ρ : FormalRow) where
  T : Bix → Prop
  cn : TabMode
  pv : (ρ.κ → ℝ) → Prov ρ.L

/-- **The births read by the row** (`QUGCaRoot.bix`): births of the history at clocks `< clock`. -/
def bixG : Finset Bix :=
  (Finset.range ρ.clock).biUnion fun k =>
    ((I1OpRun.birthsAt ρ.hist k).toFinset).image fun q => (k, q)

theorem mem_bixG {b : Bix} : b ∈ bixG ρ ↔ b.1 < ρ.clock ∧ b.2 ∈ I1OpRun.birthsAt ρ.hist b.1 := by
  obtain ⟨k, q⟩ := b
  simp only [bixG, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, List.mem_toFinset,
    Prod.mk.injEq]
  constructor
  · rintro ⟨k', hk', q', hq', rfl, rfl⟩
    exact ⟨hk', hq'⟩
  · rintro ⟨hk, hq⟩
    exact ⟨k, hk, q, hq, rfl, rfl⟩

variable {ρ}

/-- The frozen births of the route (`QUO2a.Ix`). -/
def IxG (rt : RouteG ρ) : Finset Bix := (bixG ρ).filter rt.T

/-- `Φ` of the route. -/
abbrev PhiR (rt : RouteG ρ) (y : ρ.κ → ℝ) (p : Bix → Frm ρ.L) : ℝ := PhiG ρ rt.T rt.cn y p

/-- `π` of the route. -/
abbrev piR (rt : RouteG ρ) (x y : ρ.κ → ℝ) : Bix → Frm ρ.L := piG ρ rt.T rt.cn rt.pv x y

/-! ## 4. The frozen statements at a row -/

section Stmts
variable (rt : RouteG ρ)

/-- **P3b (gauge)** (`QUO2a.GaugeStmt` at one row). -/
def GaugeG : Prop :=
  ∀ x ∈ ρ.dom, ∀ y ∈ ρ.dom, val ρ y = FeG ρ (gaugeProvG ρ rt.T rt.pv x y) rt.cn y

/-- **P5 (sensitivity), based** (`QUO2a.SensStmt` at one row). -/
def SensG (J : Bix → (ρ.κ → ℝ) → ℝ) : Prop :=
  (∀ b ∈ IxG rt, ∀ y ∈ ρ.dom, 0 ≤ J b y) ∧
    ∀ S : Finset ρ.κ, ∀ x ∈ ρ.dom, ∀ y ∈ ρ.dom, Rel ρ.box S x y →
      |PhiR rt y (piR rt x y) - PhiR rt y (piR rt x x)| ≤
        ∑ b ∈ IxG rt, J b y * dist (piR rt x y b) (piR rt x x b)

/-- **P6 (endpoint frame bound)** (`QUO2a.EndStmt` at one row). -/
def EndG (M : Bix → (ρ.κ → ℝ) → ρ.κ → ℝ) : Prop :=
  ∀ S : Finset ρ.κ, ∀ x ∈ ρ.dom, ∀ y ∈ ρ.dom, Rel ρ.box S x y → ∀ b ∈ IxG rt,
    dist (piR rt x y b) (piR rt x x b) ≤ rho S (M b y) x y

/-- **P7, product** (`QUO2a.ProdStmt` at one row). -/
def ProdG (J : Bix → (ρ.κ → ℝ) → ℝ) (M : Bix → (ρ.κ → ℝ) → ρ.κ → ℝ) (N : Bix → ρ.κ → ℝ) : Prop :=
  ∀ b ∈ IxG rt, ∀ y ∈ ρ.dom, ∀ c, J b y * M b y c ≤ N b c

/-- **P4 (frozen frames)**, any leading part `lead`, coordinate set `S`, rate vector `β`: at the base frame
`π x x`, `Φ − lead` moves by at most `ρ_S(β)` between line-connected points of `dom`
(`QUO2a.FrozenFreeStmt`'s and `FrozenCoreStmt`'s bound, `QPBXTCCertP.FrozenR`'s bound). -/
def FrozenG (lead : (ρ.κ → ℝ) → ℝ) (S : Finset ρ.κ) (β : ρ.κ → ℝ) : Prop :=
  ∀ x ∈ ρ.dom, ∀ y ∈ ρ.dom, Rel ρ.box S x y →
    |(PhiR rt y (piR rt x x) - lead y) - (PhiR rt x (piR rt x x) - lead x)| ≤ rho S β x y

/-- **P7, closure at a rate vector** (Type I free `2/5`, Type I core `3 b̃^{τm}` with `β = 2 b̃^{τm}`, Type II
`PK.rate` of the plan's kind). -/
def ClosureG (S : Finset ρ.κ) (β : ρ.κ → ℝ) (N : Bix → ρ.κ → ℝ) (rate : ρ.κ → ℝ) : Prop :=
  ∀ c ∈ S, β c + ∑ b ∈ IxG rt, N b c ≤ rate c

/-! Remainder forms: the leading part reads the frames too (`QCRem`). -/

/-- The gauge clause of a frame-dependent leading part `Lam`: at the comparison frames it is `lead`. -/
def LeadGaugeG (Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ) (lead : (ρ.κ → ℝ) → ℝ) : Prop :=
  ∀ x ∈ ρ.dom, ∀ y ∈ ρ.dom, Lam y (piR rt x y) = lead y

/-- P5 for `Ψ = Φ − Lam` (`QCRem.SensPsiStmt` at one row). -/
def SensPsiG (Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ) (J : Bix → (ρ.κ → ℝ) → ℝ) : Prop :=
  (∀ b ∈ IxG rt, ∀ y ∈ ρ.dom, 0 ≤ J b y) ∧
    ∀ S : Finset ρ.κ, ∀ x ∈ ρ.dom, ∀ y ∈ ρ.dom, Rel ρ.box S x y →
      |(PhiR rt y (piR rt x y) - Lam y (piR rt x y)) - (PhiR rt y (piR rt x x) - Lam y (piR rt x x))| ≤
        ∑ b ∈ IxG rt, J b y * dist (piR rt x y b) (piR rt x x b)

/-- P4 for `Ψ = Φ − Lam` (`QCRem.FrozenCorePsiStmt`'s bound). -/
def FrozenPsiG (Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ) (S : Finset ρ.κ) (β : ρ.κ → ℝ) : Prop :=
  ∀ x ∈ ρ.dom, ∀ y ∈ ρ.dom, Rel ρ.box S x y →
    |(PhiR rt y (piR rt x x) - Lam y (piR rt x x)) - (PhiR rt x (piR rt x x) - Lam x (piR rt x x))| ≤
      rho S β x y

theorem sensPsiG_of_sensG {J : Bix → (ρ.κ → ℝ) → ℝ} (lead : (ρ.κ → ℝ) → ℝ) (h : SensG rt J) :
    SensPsiG rt (fun y _ => lead y) J :=
  ⟨h.1, fun S x hx y hy hr => by
    simp only [sub_sub_sub_cancel_right]
    exact h.2 S x hx y hy hr⟩

theorem frozenPsiG_iff (lead : (ρ.κ → ℝ) → ℝ) (S : Finset ρ.κ) (β : ρ.κ → ℝ) :
    FrozenPsiG rt (fun y _ => lead y) S β ↔ FrozenG rt lead S β := Iff.rfl

theorem leadGaugeG_const (lead : (ρ.κ → ℝ) → ℝ) : LeadGaugeG rt (fun y _ => lead y) lead :=
  fun _ _ _ _ => rfl

end Stmts

/-! ## 5. The assembly -/

section Assembly
variable {rt : RouteG ρ}

/-- **The based gauge** (`QUO2a.based`): `val y = Φ y (π x y)` on `dom`. -/
theorem basedG (hg : GaugeG rt) {x y : ρ.κ → ℝ} (hx : x ∈ ρ.dom) (hy : y ∈ ρ.dom) :
    val ρ y = PhiR rt y (piR rt x y) := by
  rw [hg x hx y hy]
  exact (phi_piG ρ _ _ _ x y).symm

theorem pairLip_mono' {κ : Type*} {A : κ → Set ℝ} {S : Finset κ} {β β' : κ → ℝ}
    {D : Set (κ → ℝ)} {g : (κ → ℝ) → ℝ} (hβ : ∀ k ∈ S, β k ≤ β' k) (h : PairLip A S β D g) :
    PairLip A S β' D g := by
  intro x hx y hy hr
  refine (h x hx y hy hr).trans (Finset.sum_le_sum fun k hk => ?_)
  exact mul_le_mul_of_nonneg_right (hβ k hk) (abs_nonneg _)

/-- **The generic assembly, remainder form**: P3b, the gauge clause of `Lam`, P5, P6, P7 (product) and P4 for
`Ψ = Φ − Lam` give the pair bound of `val − lead` on `dom` at `β + Σ_b N_b`. -/
theorem pairLipPsiG {Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ} {lead : (ρ.κ → ℝ) → ℝ}
    {S : Finset ρ.κ} {β : ρ.κ → ℝ} {J : Bix → (ρ.κ → ℝ) → ℝ} {M : Bix → (ρ.κ → ℝ) → ρ.κ → ℝ}
    {N : Bix → ρ.κ → ℝ}
    (hg : GaugeG rt) (hl : LeadGaugeG rt Lam lead) (hs : SensPsiG rt Lam J) (he : EndG rt M)
    (hp : ProdG rt J M N) (hf : FrozenPsiG rt Lam S β) :
    PairLip ρ.box S (fun c => β c + ∑ b ∈ IxG rt, N b c) ρ.dom (fun x => val ρ x - lead x) :=
  QUGCaRoot.pairLip_of_productFrames (A := ρ.box) (S := S) (β := β) (D := ρ.dom)
    (g := fun x => val ρ x - lead x) (IxG rt) (fun y p => PhiR rt y p - Lam y p) (piR rt) J M N
    hs.1 (fun b hb y hy c _ => hp b hb y hy c)
    (fun x hx y hy _ => by rw [basedG hg hx hy, hl x hx y hy])
    (fun x hx => by rw [basedG hg hx hx, hl x hx x hx])
    hf (fun x hx y hy hr => hs.2 _ x hx y hy hr)
    (fun x hx y hy hr b hb _ => he _ x hx y hy hr b hb)

/-- **The generic assembly** (frame-free leading part): the algebra of `QUO2a.lateFreeEx_of_frozen`,
`QUO2a.lateCoreBox_of_frozen` and `QPBXTCCertP.linesPair_of_parts_rec`. -/
theorem pairLipG {lead : (ρ.κ → ℝ) → ℝ} {S : Finset ρ.κ} {β : ρ.κ → ℝ}
    {J : Bix → (ρ.κ → ℝ) → ℝ} {M : Bix → (ρ.κ → ℝ) → ρ.κ → ℝ} {N : Bix → ρ.κ → ℝ}
    (hg : GaugeG rt) (hs : SensG rt J) (he : EndG rt M) (hp : ProdG rt J M N)
    (hf : FrozenG rt lead S β) :
    PairLip ρ.box S (fun c => β c + ∑ b ∈ IxG rt, N b c) ρ.dom (fun x => val ρ x - lead x) :=
  pairLipPsiG hg (leadGaugeG_const rt lead) (sensPsiG_of_sensG rt lead hs) he hp hf

/-- **With the closure**: the pair bound at the rate vector. -/
theorem pairLipG_rate {lead : (ρ.κ → ℝ) → ℝ} {S : Finset ρ.κ} {β rate : ρ.κ → ℝ}
    {J : Bix → (ρ.κ → ℝ) → ℝ} {M : Bix → (ρ.κ → ℝ) → ρ.κ → ℝ} {N : Bix → ρ.κ → ℝ}
    (hg : GaugeG rt) (hs : SensG rt J) (he : EndG rt M) (hp : ProdG rt J M N)
    (hf : FrozenG rt lead S β) (hc : ClosureG rt S β N rate) :
    PairLip ρ.box S rate ρ.dom (fun x => val ρ x - lead x) :=
  pairLip_mono' hc (pairLipG hg hs he hp hf)

end Assembly

/-! ## 6. Vacuity: the route that freezes nothing, route B -/

section Vac
variable (ρ)

/-- The route that freezes no birth. -/
def routeNoneG (pv : (ρ.κ → ℝ) → Prov ρ.L) : RouteG ρ := ⟨fun _ => False, fun _ _ => false, pv⟩

/-- **Route B at a generic row**: the tested births are frozen and write canonical tables. -/
def routeBG (pv : (ρ.κ → ℝ) → Prov ρ.L) : RouteG ρ := ⟨ρ.tst, modeOf ρ.tst, pv⟩

theorem phiNoneG (pv : (ρ.κ → ℝ) → Prov ρ.L) (y : ρ.κ → ℝ) (p : Bix → Frm ρ.L) :
    PhiR (routeNoneG ρ pv) y p = val ρ y :=
  phiG_eq_val_of_none ρ _ _ y p (fun _ _ _ _ h => h) (fun _ _ _ _ => rfl)

theorem ixNoneG (pv : (ρ.κ → ℝ) → Prov ρ.L) : IxG (routeNoneG ρ pv) = ∅ :=
  Finset.filter_false_of_mem fun _ _ h => h

theorem gaugeNoneG (pv : (ρ.κ → ℝ) → Prov ρ.L) : GaugeG (routeNoneG ρ pv) := by
  intro x _ y _
  have h : gaugeProvG ρ (routeNoneG ρ pv).T (routeNoneG ρ pv).pv x y = ownG ρ y := by
    funext j q Z
    simp only [gaugeProvG, mixProv, routeNoneG, ↓reduceIte]
  rw [h]
  rfl

/-- **The vacuity check**: with no frozen birth, P4 IS the pair bound of `val − lead` (P3b, P5, P6, P7 hold
trivially: `gaugeNoneG`, `ixNoneG`). So the generic statements carry content only through the births the
route freezes, as Dan's (`QUO2a.frozenFree_none_iff`). -/
theorem frozenG_none_iff (pv : (ρ.κ → ℝ) → Prov ρ.L) (lead : (ρ.κ → ℝ) → ℝ) (S : Finset ρ.κ)
    (β : ρ.κ → ℝ) :
    FrozenG (routeNoneG ρ pv) lead S β ↔ PairLip ρ.box S β ρ.dom (fun x => val ρ x - lead x) := by
  unfold FrozenG PairLip
  simp only [phiNoneG]

/-- **At a row without a tested birth before its clock route B freezes nothing**: `Φ = val`. -/
theorem phiG_routeB_of_noTested (pv : (ρ.κ → ℝ) → Prov ρ.L) (y : ρ.κ → ℝ) (p : Bix → Frm ρ.L)
    (h : ∀ b ∈ bixG ρ, ¬ ρ.tst b) : PhiR (routeBG ρ pv) y p = val ρ y :=
  phiG_eq_val_of_none ρ _ _ y p
    (fun j hj q hq => h (j, q) ((mem_bixG ρ).2 ⟨hj, hq⟩))
    (fun j hj q hq => decide_eq_false (h (j, q) ((mem_bixG ρ).2 ⟨hj, hq⟩)))

/-- Route B's frozen births are the tested births read by the row. -/
theorem mem_IxG_routeB (pv : (ρ.κ → ℝ) → Prov ρ.L) {b : Bix} :
    b ∈ IxG (routeBG ρ pv) ↔ b ∈ bixG ρ ∧ ρ.tst b := Finset.mem_filter

end Vac

/-! ## 7. The test of the tested births: gap factor, gate, A8 -/

section Gap
open I1WRun

/-- **The gap test with factor `c`** (`I1WAgree.GapOK` is `c = 2`): `g_B > 0` and every slice gap of the birth
matrix is `≥ c g_B`. -/
def GapC {L : ℕ} (W : WPar) (ω : Disorder) (o : ℤ) (Z : GState L) (q : PP.Iv × PP.Iv × PP.Iv)
    (c : ℝ) : Prop :=
  0 < gB W ω o L Z.st.k q.2.2 ∧
    ∀ y a a', a ≠ a' → c * gB W ω o L Z.st.k q.2.2 ≤
      |lam (birthOp W.P Z q.1 q.2.1) (clip L q.2.1) (clip L q.2.2) y a -
        lam (birthOp W.P Z q.1 q.2.1) (clip L q.2.1) (clip L q.2.2) y a'|

theorem gapC_two_iff {L : ℕ} (W : WPar) (ω : Disorder) (o : ℤ) (Z : GState L)
    (q : PP.Iv × PP.Iv × PP.Iv) : GapC W ω o Z q 2 ↔ I1WAgree.GapOK W ω o Z q := Iff.rfl

variable (ρ)

/-- The state of the row's run after the completed pass of clock `j` at `x`. -/
def zG (x : ρ.κ → ℝ) (j : ℕ) : GState ρ.L :=
  FC.wPassC ρ.par' (W ρ x) (runG ρ (ownG ρ x) (fun _ _ => false) x j)

/-- **Tested births have gaps `≥ c g_B` on `dom`** (Type I: `c = 2`, `QUO2a.routeB_gapOK`; Type II: from the
gate through A8). The input of P6. -/
def TestGapG (c : ℝ) : Prop :=
  ∀ x ∈ ρ.dom, ∀ b ∈ bixG ρ, ρ.tst b → GapC (W ρ x) (ρ.emb x) 0 (zG ρ x b.1) b.2 c

/-- **The gate of the birth `b` is `1` in the row's run at `x`** (read after its clock, by its quantum
interval: the test of `QPT2Cat.Dom`). -/
def GateG (x : ρ.κ → ℝ) (b : Bix) : Prop :=
  ((runG ρ (ownG ρ x) (fun _ _ => false) x (b.1 + 1)).gt b.2.2.1).1 = 1

/-- **A8 at a row** (Type II only; the plan's gate-to-gap lemma): on `dom`, a tested birth with gate `1` has
gaps `≥ c g_B`. -/
def A8G (c : ℝ) : Prop :=
  ∀ x ∈ ρ.dom, ∀ b ∈ bixG ρ, ρ.tst b → GateG ρ x b → GapC (W ρ x) (ρ.emb x) 0 (zG ρ x b.1) b.2 c

/-- The domain tests the gate of every tested birth. -/
def DomGated : Prop := ∀ x ∈ ρ.dom, ∀ b ∈ bixG ρ, ρ.tst b → GateG ρ x b

theorem testGap_of_A8 {c : ℝ} (hd : DomGated ρ) (h : A8G ρ c) : TestGapG ρ c :=
  fun x hx b hb ht => h x hx b hb ht (hd x hx b hb ht)

end Gap

end QPFRow
