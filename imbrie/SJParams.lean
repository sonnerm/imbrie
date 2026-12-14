import imbrie.SBInstance
import imbrie.SBStart

/-! # SJ · one parameter set for the prefix start and the rule's run, and the joined theorem

`SB.start_inv` (the prefix's output is a start with `RP.StartInv`) was instantiated at `SB.Pnv`
(`ε = εnv`), the hypotheses `Small`, `Compat` of `RP.ruleRunS_inv` at `RP.NVP.PL` (`ε = εL`). The
two sets differ only in `ε`; every hypothesis is monotone in `ε` in the right direction:

* `Hyp.small` (C-pre′) `8 G^{a_0} ε ≤ τ_0 ε^{κ_pre}` holds for every `0 < ε ≤ εnv` (`κ_pre = 1/4`);
* `Small.q` (`q_* = D_* ε ≤ θ_0`) holds for every `0 < ε ≤ εL`; the other clauses of `Small` and
  all of `Compat`, `Sched`, `Valid` (but `0 < ε < 1`) do not read `ε`.

So all five hold together on the whole family `PE χ ε`, `0 < ε ≤ min εnv εL` (`legal_family`),
in particular at `PJ = PE χ εJ`, `εJ = min εnv εL` (`legal_params`), with the register `parP1`
(`q_+ = 3/2 < 2`, `a_pre = 3`, `a_0 = 4`) and every unit-box sample.

* **`run_from_prefix`**: `ruleRunS_inv` composed with `start_inv` (general `Hyp`, `Small`,
  `Compat`). -/

noncomputable section
open scoped Classical

namespace PX.SJ

open MBL ImbrieModel PX.PW PX.RS PX.RP PX.RP.NVP PX.SB
open Birth.Stage (Numerics Cutoff)
open ImbrieModel.Prefix.Inventory (growth δstar)

/-! ## The joined theorem, general form -/

/-- **The rule's run from the prefix's start**: under `Hyp` (which contains `Valid`, `Sched` and
the unit box), `Small` and `Compat`, the run started at `SB.start`/`SB.startReg` has, after `j`
steps, clock `j + 1`, `GInv`, `RInv`, `WFReg par j`, a gated rule step, and the rule's step is
the one taken. -/
theorem run_from_prefix {P : Params} {par : PP.RegParams} {n : Numerics} {C : ℝ}
    {ω : Disorder} {o : ℤ} {L : ℕ} (plus : Config L) (D : Diag L) (gate : GateRule L)
    (θ0 : ℝ) (K : Count.Consts) (h : Hyp P par n C ω) (hSm : P.Small θ0) (hK : P.Compat K)
    (j : ℕ) :
    let Y0 := start P n ω o L par plus
    let R0 := startReg P n ω o L par
    (runStW P par D gate Y0 R0 j).1.st.k = j + 1 ∧
    GInv P ω o (runStW P par D gate Y0 R0 j).1 ∧
    RInv par (runStW P par D gate Y0 R0 j).1 (runStW P par D gate Y0 R0 j).2 ∧
    PP.WFReg par j (runStW P par D gate Y0 R0 j).2 ∧
    IsGated P (ruleDataG P par D gate (gpassZ P) (runStW P par D gate Y0 R0 j).1
      (runStW P par D gate Y0 R0 j).2) ∧
    safeDataZ P par D gate (runStW P par D gate Y0 R0 j).1 (runStW P par D gate Y0 R0 j).2 =
      ruleDataG P par D gate (gpassZ P) (runStW P par D gate Y0 R0 j).1
        (runStW P par D gate Y0 R0 j).2 :=
  RP.ruleRunS_inv D gate θ0 K h.valid hSm hK h.unit h.sched (start_inv h) j

/-! ## The family `PE χ ε` -/

/-- `RunInst.P0 χ` with the register's schedule `aP` (`a 0 = a_pre = 3`, `a 1 = a_0 = 4`) and a
free `ε`. `PE χ εL = PL χ`, `PE χ εnv = Pnv χ`. -/
def PE (χ : Cutoff) (ε : ℝ) : Params := { RunInst.P0 χ with a := aP, ε := ε }

/-- The prefix numbers at `ε`: `κ_pre = 1/4`, `τ_0 = 1/2` (as `SB.nnv`). -/
def nE (ε : ℝ) : Numerics := { Numerics.witness with ε := ε, κpre := 1 / 4, τ0 := 1 / 2 }

theorem PE_valid (χ : Cutoff) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : (PE χ ε).Valid := by
  have h := RunInst.valid χ
  refine ⟨h.three_le_s, ?_, aP_strictMono, ?_, h.β_pos, h.β_lt_one, h.δaux_pos,
    h.δaux_le_one, h.Cph, h.Ksh, h.Cres, h.Cref, h.κ_pos, h.one_lt_B, h0, h1⟩
  · show 1 ≤ aP 0; simp [aP]
  · intro k
    rw [Params.ashell_of_top _ rfl]
    show aP (k + 1) ≤ aP k + aP k
    have h2 := (aP_ratio k).2
    have h3 : ((aP (k + 1) : ℕ) : ℝ) ≤ aP k + aP k := by
      have : (0 : ℝ) ≤ aP k := Nat.cast_nonneg _
      linarith
    exact_mod_cast h3

theorem PE_sched (χ : Cutoff) (ε : ℝ) : Sched (PE χ ε) parP1 := ⟨rfl, fun _ => rfl⟩

theorem PE_compat (χ : Cutoff) (ε : ℝ) : (PE χ ε).Compat RunInst.K0 := by
  rw [Params.compat_of_top _ rfl]
  refine ⟨rfl, by show ((3 : ℕ) : ℝ) = 3; norm_num, rfl, rfl, ?_, le_rfl⟩
  show ((27 : ℕ) : ℝ) = 3 * ((3 : ℕ) : ℝ) ^ 2
  norm_num

theorem PE_qstar (χ : Cutoff) {ε : ℝ} :
    (PE χ ε).qstar = Real.exp (Count.Cinvt RunInst.K0 * Count.Lam aP) * ε := by
  have hΓ : (PE χ ε).Γ = ε := by
    show ε ^ ((2 : ℝ) - 1) = ε
    norm_num
  have hΛ : (PE χ ε).Λ = Count.Lam aP := by
    rw [Params.Λ_of_top _ rfl]; rfl
  unfold Params.qstar
  rw [hΓ, hΛ]
  rfl

theorem PE_small (χ : Cutoff) {ε : ℝ} (hL : ε ≤ εL) :
    (PE χ ε).Small RunInst.θ0 := by
  have hPL := (Params.small_of_top _ rfl _).1 (PL_small χ)
  rw [Params.small_of_top _ rfl]
  refine ⟨hPL.1, hPL.2.1, hPL.2.2.1, hPL.2.2.2.1, hPL.2.2.2.2.1, ?_⟩
  rw [PE_qstar, ← PL_qstar χ]
  have hq : (PL χ).qstar = Real.exp (Count.Cinvt RunInst.K0 * Count.Lam aP) * εL :=
    PE_qstar (ε := εL) χ
  rw [hq]
  exact mul_le_mul_of_nonneg_left hL (Real.exp_pos _).le

/-- (C-pre′) for every `0 < ε ≤ εnv`: `8 G^4 ε ≤ (1/2) ε^{1/4}`. -/
theorem PE_cpre {ε : ℝ} (h0 : 0 < ε) (hnv : ε ≤ εnv) :
    8 * growth 1 ^ (PE Cutoff.witness ε).a 1 * (PE Cutoff.witness ε).ε ≤ δstar (nE ε) := by
  show 8 * growth 1 ^ aP 1 * ε ≤ (1 / 2) * ε ^ (1 / 4 : ℝ)
  rw [aP_one]
  set u : ℝ := ε ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos h0 _
  have hε : ε = u ^ 4 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
  have ht := tnv_pos
  have hut : u ≤ tnv := by
    have h4 : εnv ^ (1 / 4 : ℝ) = tnv := by
      unfold εnv
      rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast ht.le (by norm_num)
    rw [hu, ← h4]
    exact Real.rpow_le_rpow h0.le hnv (by norm_num)
  have hG : growth 1 ^ 4 * tnv = 1 / 16 := by
    unfold tnv
    have : 0 < growth 1 ^ 4 := by have := growth_one_ge; positivity
    calc growth 1 ^ 4 * (1 / (16 * growth 1 ^ 4)) = (growth 1 ^ 4 / growth 1 ^ 4) / 16 := by ring
      _ = 1 / 16 := by rw [div_self this.ne']
  have hG0 : 0 ≤ growth 1 ^ 4 := by have := growth_one_ge; positivity
  have hu1 : u ≤ 1 := hut.trans (tnv_le.trans (by norm_num))
  rw [hε]
  calc 8 * growth 1 ^ 4 * u ^ 4 = 8 * growth 1 ^ 4 * u * u ^ 3 := by ring
    _ ≤ 8 * growth 1 ^ 4 * tnv * u ^ 3 := by gcongr
    _ = u ^ 3 / 2 := by rw [mul_assoc 8, hG]; ring
    _ ≤ 1 / 2 * u := by
      have hu3 : u ^ 3 ≤ u := by
        calc u ^ 3 = u ^ 2 * u := by ring
          _ ≤ 1 * u := mul_le_mul_of_nonneg_right (pow_le_one₀ hu0.le hu1) hu0.le
          _ = u := one_mul u
      linarith

/-- **The five hypotheses hold together** on the family: for `0 < ε ≤ εnv`, `ε ≤ εL` and every
unit-box sample, `Hyp` (with `nE ε`, `C = 1`, the cutoff `Cutoff.witness`), `Valid`, `Small θ_0`,
`Compat K0`, `Sched` with the rule-legal register `parP1`. -/
theorem legal_family {ε : ℝ} (h0 : 0 < ε) (hnv : ε ≤ εnv) (hL : ε ≤ εL) (ω : Disorder)
    (hω : AJGood.UnitBox ω) :
    Hyp (PE Cutoff.witness ε) parP1 (nE ε) 1 ω ∧ (PE Cutoff.witness ε).Valid ∧
      (PE Cutoff.witness ε).Small RunInst.θ0 ∧ (PE Cutoff.witness ε).Compat RunInst.K0 ∧
      Sched (PE Cutoff.witness ε) parP1 ∧ parP1.qp < 2 ∧ 3 ≤ parP1.a 0 := by
  have h1 : ε < 1 := lt_of_le_of_lt hL εL_lt
  have hv := PE_valid Cutoff.witness h0 h1
  refine ⟨⟨hv, PE_sched _ _, rfl, by norm_num [nE], by norm_num [nE], by norm_num [nE], ?_, hω,
    zero_le_one, witness_profile, PE_cpre h0 hnv⟩, hv, PE_small _ hL, PE_compat _ _,
    PE_sched _ _, parP1_qp, ?_⟩
  · show 0 ≤ Count.Cinvt RunInst.K0
    have := RunInst.Cinvt_ge; linarith
  · show 3 ≤ aP 0; simp [aP]

/-! ## The parameter set `PJ` -/

/-- `ε_J = min(εnv, εL)`. -/
def εJ : ℝ := min εnv εL

theorem εJ_pos : 0 < εJ := lt_min εnv_pos εL_pos

/-- **The parameter set**: `RunInst.P0 Cutoff.witness` (`s = 3`, `C_ph = 3`, `K_sh = 1`,
`κ = 1`, `B = 2`, `k_c = ⊤`, `C_invt = Cinvt K0`) with the schedule `aP` and `ε = εJ`. -/
def PJ : Params := PE Cutoff.witness εJ

/-- The prefix numbers: `ε = εJ`, `κ_pre = 1/4`, `τ_0 = 1/2`. -/
def nJ : Numerics := nE εJ

/-- **`Hyp`, `Valid`, `Small`, `Compat`, `Sched` hold together** at `PJ`, `parP1` (`q_+ = 3/2`,
`a_pre = 3`), `nJ`, `C = 1`, `θ_0 = RunInst.θ0`, `K = K0`, for every unit-box sample. -/
theorem legal_params (ω : Disorder) (hω : AJGood.UnitBox ω) :
    Hyp PJ parP1 nJ 1 ω ∧ PJ.Valid ∧ PJ.Small RunInst.θ0 ∧ PJ.Compat RunInst.K0 ∧
      Sched PJ parP1 ∧ parP1.qp < 2 ∧ 3 ≤ parP1.a 0 :=
  legal_family εJ_pos (min_le_left _ _) (min_le_right _ _) ω hω

end PX.SJ
