import imbrie.CDConst
import imbrie.QPCyl
import imbrie.QPMembers
import imbrie.QPRun
import imbrie.QPEvents
import imbrie.QPObs

/-! # QPLadder · the hypothesis structures of the probabilistic half on the run

Round QA (2026-12-07), designer DP. Design: `QP_design.md` §§3–5; packages: `QP_workorder.md`.

Every remaining statement of `MachineReadout M P (R γ)` for the run is a FIELD of one of the
structures below, stated about the actual objects of `QPRun`, `QPEvents`, `QPObs`. Nothing here is
proved except the reduction `reach_hard`; the other reductions are in `QPPrice`, `QPAssembly`.

| group | structure | fields | paper source |
|---|---|---|---|
| C | `Consts` | machine ↔ rule, `λ`, `τ_0`, coupling, gap cutoff | RS 1.1, MR 2.4, CP2 assembly §1, CP2 prices (7.1), (7.5) |
| E | `Elem` | null price, mask product bound, sign of `γ` | MR §5 rows (N), (M); `DisorderLaw` |
| S | `SeedPrices` (data), `QPObs.Dichotomy` | prefix / Type I / Type II events: locality, cover, price | CP2 prices §§2–7, TypeII_Structure, Actual_Budget; CC D5–D8 |
| R | `RunFacts`, `Compile`, `SeedGeom`, `RaiseCover` | register invariants; Theorem R; seed keys; (E-raise) | `FC.rule_run_legalY_of`; CP2 Register §§2–6; RS 3.c.1–3.c.2; CP2 Comparison §7 |

The fields of `S` that rest on the CP package's own unread reconstructions (X1's "weakest links",
`QX_crossread.md` §0 item 7, §5 item 10) are separate fields: the Type I price (CP's derivative
package DR), the Type II count and per-class price (`Catalogue` in `QPPrice`), the Type II cover
(the actual budget). Each is its own prover package; the instruction is to re-derive, not to
transcribe. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX.RS QPCyl QPMembers QPRun QPEvents QPObs

namespace QPLadder

/-- The box of `e` meets the register interval `I` (`SeedOK.meets`). -/
def MeetsIv (e : CD.Key) (I : PP.Iv) : Prop := I.lo ≤ CD.hi e ∧ CD.lo e ≤ I.hi

/-- The normalized gap inequality at `γ` (CP2 prices (7.3) with the third line of (7.5)): the `LLA`
price of every admissible gap key is at most `e^{−λa}/6`. -/
def GapIneq (F : RuleFam) (lam ν C γ : ℝ) : Prop :=
  ∀ k n : ℕ, n ≤ F.Ccmp * F.par.a (k + 1) →
    gapThr F.Cdim (F.P γ).ε F.bp.κB (F.par.a (k + 1)) ^ ν * C ^ n ≤
      Real.exp (-lam * F.par.a (k + 1)) / 6

/-! ## Group C: the constants -/

/-- **The constants** that the fields and their reductions read, in the order in which they are
fixed (RS 1.1; `i1z_constants_full.md` §4): (i) the machine from the rule's geometry (no `ν, C, ε`);
(ii) `λ`; (iii) `τ_0` after `λ`; (iv) the coupling family; (v) after `ν, C`, the cutoff of the gap
price. The constants internal to the Type I/II prices (`C_dim`, `C_env ≥ max(C_old, C_cover)`, the
extra bound on `A`, `κ_B < q_- κ`, `η > 0`, (7.5) lines 1–2) enter only through the normalized
fields `rI`, `rII`, `band` of `SeedPrices`. Package C-EXIST: an inhabitant. -/
structure Consts (M : CD.Params) (F : RuleFam) (P : DisorderLaw) (lam : ℝ) : Prop where
  /-- machine stage `n` = PX clock `n`: `M.a 0 = a_pre`, `M.a (k+1) = a_k` (MR 2.4) -/
  sched_M : ∀ n, M.a n = F.par.a n
  sched_P : ∀ γ n, (F.P γ).a n = F.par.a n
  /-- `K := G` in the readout -/
  G_ge : 1 ≤ F.par.G
  /-- `a_0 ≥ q_+` (RS 1.1 step 4; entirely soft volumes) -/
  qp_le : M.qp ≤ M.a 1
  /-- for Theorem R (`StageData.stable`, `legal`, `born_len`, `born_sep`, `SeedOK.small`, `KeyOK`) -/
  p_eq : M.p = F.par.p
  A_le : M.A ≤ F.par.A
  Ag_ge : F.par.Ageom ≤ M.Ag
  G_le : F.par.G ≤ M.G
  d_org : F.par.Corg ≤ M.d
  d_cmp : (F.Ccmp : ℝ) + 1 ≤ M.d
  d_pre : 2 * (F.par.a 1 : ℝ) + 5 ≤ M.d * F.par.a 0
  /-- `λ > 2 Ecount` (RS 1.1 step 5; CP2 takes `λ > 2Ecount + 4`) -/
  lam_gt : 2 * M.Ecount < lam
  lam_nonneg : 0 ≤ lam
  /-- `τ_0` (RS 1.1 step 6): the mask price `(2ρ_0τ_0)^{|J|} ≤ ½e^{−(λ+3)a}` for `a ≤ a_0|J|` -/
  tau_pos : 0 < F.bp.τ0
  mask_small : 2 * (P.densityBound : ℝ) * F.bp.τ0 ≤ Real.exp (-(lam + 3) * F.par.a 1) / 2
  /-- the rule at `γ` has coupling `ε^B = |γ|` -/
  coupling : ∀ γ, F.InRange γ → (F.P γ).γ = |γ|
  eps_pos : ∀ γ, F.InRange γ → 0 < (F.P γ).ε
  /-- after `ν, C`: a cutoff `γ₀ ≤ γb` for the gap price (CP2 (7.5) third line) -/
  gap_cutoff : ∀ ν C : ℝ, 0 < ν → 1 ≤ C → ∃ γ₀, 0 < γ₀ ∧ γ₀ ≤ F.γb ∧
    ∀ γ, 0 < |γ| → |γ| < γ₀ → GapIneq F lam ν C γ

/-! ## Group E: elementary measure facts -/

/-- **Elementary facts about `law P`** (MR §5 rows (N), (M); the sign of `γ`). Package E. -/
structure Elem (P : DisorderLaw) : Prop where
  /-- (N): every block lies in the unit box almost surely (`DisorderLaw.supported`) -/
  null_block : ∀ x : ℤ, law P {ω | ¬ BlockUnit ω x} = 0
  /-- (M): independence over `T` and the density bound -/
  mask_prod : ∀ τ0 : ℝ, 0 < τ0 → ∀ T : Finset ℤ,
    law P (maskSet τ0 T) ≤ ENNReal.ofReal ((2 * (P.densityBound : ℝ) * τ0) ^ T.card)
  /-- `boxHam (−γ) = Z boxHam γ Z`, `Z = ∏ σ^z`: the gap events of `γ` and `−γ` are equal -/
  gap_sign : ∀ (γ δ : ℝ) (lo hi : ℤ), gapSet γ δ lo hi = gapSet (-γ) δ lo hi

/-! ## Group S: the prices of the seed hull -/

/-- **The explicit events behind the seed hull, with locality, cover and price** (CP2): the prefix
events of CC D8 (prices (7.2)); Type I `E^I_{n,Q}` (prices (2.3), (5.2)); the canonical Type II
`E^{II}_{n,Q}` (prices (6.9), (6.11)), all at the collared key `e` and every grade `n ≥ scale e`.
`rI = e^{E_I}ε^{η_I}`, `rII = e^{E_II}ε^η` in CP2's notation. Data: the events are the provers'
definitions. -/
structure SeedPrices (P : DisorderLaw) (F : RuleFam) (γ lam : ℝ) where
  pre : ℕ → CD.Key → Set Disorder
  typeI : ℕ → CD.Key → ℕ → Set Disorder
  typeII : ℕ → CD.Key → ℕ → Set Disorder
  rI : ℝ
  rII : ℝ
  /-- locality (root locality CP LC §§4.1, 7.4; Lemma RL), at the collared key -/
  pre_local : ∀ L e, DepOn (pre L e) (CD.box e)
  typeI_local : ∀ L e n, DepOn (typeI L e n) (CD.box e)
  typeII_local : ∀ L e n, DepOn (typeII L e n) (CD.box e)
  /-- covers (CP2 MachineReadout §4; CC S1, S2; CC Prop. I with H4; CP2 Actual_Budget (10.2)) -/
  pre_cover : ∀ L e, preObs F γ L e ⊆ pre L e
  typeI_cover : ∀ L e, lowObs F γ L e ⊆ ⋃ n : ℕ, typeI L e (CD.scale e + n)
  typeII_cover : ∀ L e, capObs F γ L e ⊆ ⋃ n : ℕ, typeII L e (CD.scale e + n)
  /-- prices (CP2 prices (7.2); (5.2); (6.11)) -/
  pre_price : ∀ L e, law P (pre L e) ≤ ENNReal.ofReal (Real.exp (-lam * CD.scale e) / 3)
  rI_nonneg : 0 ≤ rI
  rII_nonneg : 0 ≤ rII
  rI_le : rI ≤ 1 / 2
  rII_le : rII ≤ 1 / 2
  typeI_price : ∀ L e n, law P (typeI L e n) ≤ ENNReal.ofReal (rI ^ n)
  typeII_price : ∀ L e n, law P (typeII L e n) ≤ ENNReal.ofReal (rII ^ n)
  /-- the band sum (CP2 (7.5) lines 1–2, normalized) -/
  band : ∀ a : ℕ, 1 ≤ a → 2 * rI ^ a + 2 * rII ^ a ≤ Real.exp (-lam * a) / 3

/-! ## Group R: the readout on the hard unit sector -/

/-- **Register invariants along the canonical run on the unit box**: `WFReg` (K1–K5, (W), (O),
disjointness) and `OCoh`. Source: `FC.rule_run_legalY_of` (`FCGenRun.lean`) under `LegalRunHyp`. -/
structure RunFacts (F : RuleFam) (γ : ℝ) : Prop where
  wf : ∀ L ω, AJGood.UnitBox ω → ∀ j, PP.WFReg F.par j (F.runAt γ ω L j).2
  ocoh : ∀ L ω, AJGood.UnitBox ω → ∀ j, OCoh (F.runAt γ ω L j).1.geo (F.runAt γ ω L j).2

/-- **Theorem R (register compilation)**, `CP2_Register_Readout.md` §§1–6: on a unit sample, if every
nonzero seed and every raise of every stage has an occurring owner key of that stage meeting its
interval, then every closed register of the canonical run compiles to a reachable machine state.
Deterministic; package R-COMPILE. -/
structure Compile (M : CD.Params) (F : RuleFam) (γ : ℝ) : Prop where
  reach : ∀ L ω, AJGood.UnitBox ω → ∀ occ : CD.Key → Prop,
    (∀ j, ∀ s ∈ F.seedsAt γ ω L j, s.nz = true → ∃ e, CD.KeyOK M j e ∧ occ e ∧ MeetsIv e s.iv) →
    (∀ j, ∀ C ∈ F.raisesAt γ ω L j, ∃ e, CD.KeyOK M j e ∧ occ e ∧ MeetsIv e C) →
    ∀ j, CD.Reachable M occ (j + 1) (compile (F.runAt γ ω L j).2)

/-- **The canonical seed keys are owners** (E-seed, geometric half; CP2 Register §3, RS 3.b.3): on the
hard unit sector every nonzero seed of stage `j` has a canonical key of that stage that is `KeyOK` and
meets the seed interval. Package R-SEEDKEY. -/
structure SeedGeom (M : CD.Params) (F : RuleFam) (γ : ℝ) : Prop where
  owner : ∀ L ω, AJGood.UnitBox ω → F.HardIn L ω → ∀ j, ∀ s ∈ F.seedsAt γ ω L j, s.nz = true →
    ∃ e ∈ seedKeysAt F γ ω L j, CD.KeyOK M j e ∧ MeetsIv e s.iv

/-- **(E-raise)**: on the hard unit sector every raise of stage `j` has a `KeyOK` key of stage `j`
meeting the raised interval whose mask member (failed mask clause, RS 3.c.1) or gap member (failed gap
test: CI-run, CP2 Comparison Theorem CP2-CI) contains the sample. Packages R-MASK, R-CI. -/
structure RaiseCover (M : CD.Params) (F : RuleFam) (γ : ℝ) : Prop where
  owner : ∀ L ω, AJGood.UnitBox ω → F.HardIn L ω → ∀ j, ∀ C ∈ F.raisesAt γ ω L j,
    ∃ e, CD.KeyOK M j e ∧ (ω ∈ maskMem F γ L e ∨ ω ∈ gapMem F γ L e) ∧ MeetsIv e C

/-- **Reachability on the hard unit sector** from Theorem R, the seed keys and (E-raise): the seed
owners occur by the definition of `Ev` (`QPEvents.mem_Ev_seedKey`). Proved. -/
theorem reach_hard {M : CD.Params} {F : RuleFam} {γ : ℝ} (hK : Compile M F γ)
    (hS : SeedGeom M F γ) (hR : RaiseCover M F γ) {L : ℕ} {ω : Disorder}
    (hu : AJGood.UnitBox ω) (hh : F.HardIn L ω) :
    ∀ j, CD.Reachable M (fun e => ω ∈ Ev F γ L e) (j + 1) (compile (F.runAt γ ω L j).2) :=
  hK.reach L ω hu _
    (fun j s hs hnz => by
      obtain ⟨e, he, hk, hm⟩ := hS.owner L ω hu hh j s hs hnz
      exact ⟨e, hk, mem_Ev_seedKey F hu hh he, hm⟩)
    (fun j C hC => by
      obtain ⟨e, hk, hmem, hm⟩ := hR.owner L ω hu hh j C hC
      exact ⟨e, hk, hmem.elim (mem_Ev_of_mask F) (mem_Ev_of_gap F), hm⟩)

end QPLadder
