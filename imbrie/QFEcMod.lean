import imbrie.QFEcPassW
import imbrie.I1QWord
import imbrie.I1RLDefs
import imbrie.QULocNF
import imbrie.QUNearDef
import imbrie.QUNearStep
import imbrie.QUNvItem
import imbrie.QUNvNF
import imbrie.QUNvRun

/-! # QFEcMod · the pass residual `QFEcPassW.PRes` reduced to named scalar moduli

QA workflow, round four, track `engcore`, task `ec3-mod` (heavy worker). New file; no existing file edited.

`QFEcPassW.PRes` (the per-clock residual of the pass leaf `PassW` of the frozen engine) asks, for every
correspondence and coefficients with the invariant's body `InvB` at `W`, new columns `cd cr cR`, sizes `Sz`
with `QPS2.PassMod`, and the envelope and sector clauses of the EXPLICIT outputs `outA/outO/outP` at `W'`.
Here the envelope clauses are derived; what is left is a list of scalar statements about the columns.

* `flr_shift_loc`, **`word_env_sum`**: `QPS2.word_env` from the SUM form of the shell columns of a word,
  `Σ_i Γ^{p_s + Σ_j p_j} cr_i ≤ θ W flr(φ)(p_s + Σ_j p_j)` (the weakest hypothesis its proof uses: the grades of
  the seed and of the other shells are available to each shell); **`shell_sum_of_loc`**: the sum form from
  the local form, with the shell columns at their OWN profile value `φs i` and the extent condition
  `φ + p_i ≤ φs i + (p_s + Σ_j p_j)` (`QPS2.word_env`'s hypothesis is the case `φs i = φ`).
  **`shell_sum_of_amp`**: the sum form from local columns with an amplification `a i` (not small) paid by
  the grades of the rest of the word, `Σ_i a i λ^{p_s + Σ_j p_j − p_i} ≤ θ`.
* `wordT_env`: the same for a `WordT` with `QPS2.word_weight_ge`, at any `W' ≥ (1 + θ) Wx`.
* `WExt P Y ψ m` (the extent condition of the three word kinds of a pass), **`wExt_zero`** (it holds at
  `ψ = 0`, `m = 0`), `WSh` (the shell field of a pass in sum form), **`wSh_of_loc`** (`WSh` from grades
  `≥ 1`, `Γ ≤ λ ε^{us}`, `λ ≤ 1/2`, local shell columns and `WExt`).
* `Cst` (the constants), `ModAt` (the scalar fields at given columns), **`Mod`** (the named leaves of one
  pass), **`pRes_of_mod : Mod → QFEcPassW.PRes`**.
  `W'` in terms of `W`: `W ≤ W1` (the constant of the split and residual columns) and `(1 + θ) W1 ≤ W'`.
* `tg1_of_valid`: the hypothesis `tg1` of `wSh_of_loc` from `P.Valid` (`I1JIso.one_le_tGrade`).
* The parameter part: `piH` (the hybrid primitive of a two-run: the second run's split parameters,
  parameters, register and gates at the FIRST run's state; it typechecks), `ahH`, `RH`, `StPart` (partner
  against hybrid), `ParPart` (hybrid against first run), **`passMod_of_parts`** (from
  `QFEcPassW.passMod_tri`), `passMod_two` (the instance on a two-run).
* `ExtRd` (definition only): the extent condition at the profile floor of a read set.

Not proved here: any field of `Mod` at any clock of any run; `StPart`, `ParPart` at any run.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QFEcMod

open MBL PX PX.PW I1RLDefs I1QWord QUNear QUNv QULocNF

variable {L : ℕ}

/-! ## 1. Scalar lemmas -/

/-- `QPS2.flr_shift` with a change of the profile value: added grades pay for a profile gap of the same size. -/
theorem flr_shift_loc {ε u Γ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hu : 0 ≤ u) (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ ε ^ u)
    (Pb : ℕ) {φ φ' : ℝ} (a p : ℕ) (hφ : φ ≤ φ' + a) :
    Γ ^ a * QPS2.flr ε u Pb φ' p ≤ QPS2.flr ε u Pb φ (p + a) := by
  have h1 : Γ ^ a ≤ ε ^ (u * a) := by
    rw [Real.rpow_mul hε.le, Real.rpow_natCast]; exact pow_le_pow_left₀ hΓ0 hΓ a
  calc Γ ^ a * QPS2.flr ε u Pb φ' p ≤ ε ^ (u * a) * QPS2.flr ε u Pb φ' p :=
        mul_le_mul_of_nonneg_right h1 (QPS2.flr_nonneg hε.le _ _ _ _)
    _ = ε ^ (u * a + u * max (max (p : ℝ) (Pb : ℝ)) φ') := by rw [QPS2.flr, ← Real.rpow_add hε]
    _ ≤ QPS2.flr ε u Pb φ (p + a) := by
        unfold QPS2.flr
        apply Real.rpow_le_rpow_of_exponent_ge hε hε1
        have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
        have hm : max (max ((p + a : ℕ) : ℝ) (Pb : ℝ)) φ ≤ a + max (max (p : ℝ) (Pb : ℝ)) φ' := by
          push_cast
          refine max_le (max_le ?_ ?_) ?_
          · exact (add_comm _ _).trans_le (add_le_add le_rfl ((le_max_left _ _).trans (le_max_left _ _)))
          · exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_add_of_nonneg_left ha)
          · exact hφ.trans ((add_comm _ _).trans_le (add_le_add le_rfl (le_max_right _ _)))
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left hm hu

/-- **The envelope of a word from the SUM form of the shell columns** (the weakest hypothesis the proof of
`QPS2.word_env` uses): `Σ_i Γ^{p_s + Σ_j p_j} cr_i ≤ θ W flr(p_s + Σ_j p_j)`. The grades of the seed and of
the OTHER shells are available to every shell's relative column; no `λ`, no lower bound on the grades. -/
theorem word_env_sum {m : ℕ} {Ms tw cr : Fin m → ℝ} {tg : Fin m → ℕ}
    {κ seedc N αs W θ Γ ε u φ : ℝ} {ps Pb : ℕ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hu : 0 ≤ u) (hΓ0 : 0 ≤ Γ) (hΓε : Γ ≤ ε ^ u)
    (hMs0 : ∀ i, 0 ≤ Ms i) (hMs : ∀ i, Ms i ≤ |tw i| * Γ ^ tg i)
    (hs0 : 0 ≤ seedc) (hs : seedc ≤ W * |αs| * QPS2.flr ε u Pb φ ps)
    (hN0 : 0 ≤ N) (hN : N ≤ |αs| * Γ ^ ps)
    (hcr0 : ∀ i, 0 ≤ cr i)
    (hsum : ∑ i, Γ ^ (ps + ∑ j, tg j) * cr i ≤ θ * W * QPS2.flr ε u Pb φ (ps + ∑ i, tg i))
    (hκ : 0 ≤ κ) (hW : 0 ≤ W) :
    κ * 2 ^ m * (∏ i, Ms i) * (seedc + (∑ i, cr i) * N) ≤
      (1 + θ) * W * (κ * 2 ^ m * |αs| * ∏ i, |tw i|) * QPS2.flr ε u Pb φ (ps + ∑ i, tg i) := by
  set T : ℝ := ∏ i, |tw i| with hT
  have hT0 : 0 ≤ T := Finset.prod_nonneg fun i _ => abs_nonneg _
  set F : ℝ := QPS2.flr ε u Pb φ (ps + ∑ i, tg i) with hF
  have hF0 : 0 ≤ F := QPS2.flr_nonneg hε.le _ _ _ _
  have hP : ∏ i, Ms i ≤ T * Γ ^ (∑ i, tg i) := by
    calc ∏ i, Ms i ≤ ∏ i, (|tw i| * Γ ^ tg i) :=
          Finset.prod_le_prod₀ (fun i _ => hMs0 i) (fun i _ => hMs i)
      _ = T * Γ ^ (∑ i, tg i) := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hP0 : 0 ≤ ∏ i, Ms i := Finset.prod_nonneg fun i _ => hMs0 i
  -- part 1: the seed
  have h1 : (∏ i, Ms i) * seedc ≤ T * W * |αs| * F := by
    have hsh := QPS2.flr_shift hε hε1 hu hΓ0 hΓε Pb φ (∑ i, tg i) ps
    calc (∏ i, Ms i) * seedc ≤ (T * Γ ^ (∑ i, tg i)) * (W * |αs| * QPS2.flr ε u Pb φ ps) :=
          mul_le_mul hP hs hs0 (mul_nonneg hT0 (pow_nonneg hΓ0 _))
      _ = T * W * |αs| * (Γ ^ (∑ i, tg i) * QPS2.flr ε u Pb φ ps) := by ring
      _ ≤ T * W * |αs| * F := by
          exact mul_le_mul_of_nonneg_left hsh (mul_nonneg (mul_nonneg hT0 hW) (abs_nonneg _))
  -- part 2: the shells
  have h2 : (∏ i, Ms i) * ((∑ i, cr i) * N) ≤ T * |αs| * (θ * W * F) := by
    have hcs : 0 ≤ ∑ i, cr i := Finset.sum_nonneg fun i _ => hcr0 i
    calc (∏ i, Ms i) * ((∑ i, cr i) * N)
        ≤ (T * Γ ^ (∑ i, tg i)) * ((∑ i, cr i) * (|αs| * Γ ^ ps)) :=
          mul_le_mul hP (mul_le_mul_of_nonneg_left hN hcs) (mul_nonneg hcs hN0)
            (mul_nonneg hT0 (pow_nonneg hΓ0 _))
      _ = T * |αs| * ∑ i, Γ ^ (ps + ∑ j, tg j) * cr i := by
          rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_add]; ring
      _ ≤ T * |αs| * (θ * W * F) := mul_le_mul_of_nonneg_left hsum (mul_nonneg hT0 (abs_nonneg _))
  have hk : 0 ≤ κ * 2 ^ m := mul_nonneg hκ (pow_nonneg zero_le_two m)
  calc κ * 2 ^ m * (∏ i, Ms i) * (seedc + (∑ i, cr i) * N)
      = κ * 2 ^ m * ((∏ i, Ms i) * seedc + (∏ i, Ms i) * ((∑ i, cr i) * N)) := by ring
    _ ≤ κ * 2 ^ m * (T * W * |αs| * F + T * |αs| * (θ * W * F)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hk
    _ = (1 + θ) * W * (κ * 2 ^ m * |αs| * T) * F := by ring

/-- **The sum form from the local form**: relative shell columns at their OWN profile value `φs i`
(`Γ^{p_i} cr_i ≤ θ W flr(φs i)(p_i)`), grades `≥ 1`, `Γ ≤ λ ε^u` with `λ ≤ 1/2`, and the extent condition
`φ + p_i ≤ φs i + (p_s + Σ_j p_j)`. `QPS2.word_env` is the case `φs i = φ`. -/
theorem shell_sum_of_loc {m : ℕ} {cr φs : Fin m → ℝ} {tg : Fin m → ℕ} {W θ lam Γ ε u φ : ℝ} {ps Pb : ℕ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hu : 0 ≤ u) (hΓ0 : 0 ≤ Γ) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 2)
    (hΓ : Γ ≤ lam * ε ^ u) (htg : ∀ i, 1 ≤ tg i) (hcr0 : ∀ i, 0 ≤ cr i)
    (hcr : ∀ i, Γ ^ tg i * cr i ≤ θ * W * QPS2.flr ε u Pb (φs i) (tg i))
    (hφ : ∀ i, φ + (tg i : ℝ) ≤ φs i + ((ps + ∑ j, tg j : ℕ) : ℝ)) (hW : 0 ≤ W) (hθ : 0 ≤ θ) :
    ∑ i, Γ ^ (ps + ∑ j, tg j) * cr i ≤ θ * W * QPS2.flr ε u Pb φ (ps + ∑ i, tg i) := by
  have heu : 0 ≤ ε ^ u := Real.rpow_nonneg hε.le u
  set F : ℝ := QPS2.flr ε u Pb φ (ps + ∑ i, tg i) with hF
  have hF0 : 0 ≤ F := QPS2.flr_nonneg hε.le _ _ _ _
  have hθW : 0 ≤ θ * W := mul_nonneg hθ hW
  have hone : ∀ i, Γ ^ (ps + ∑ j, tg j) * cr i ≤ lam ^ (m - 1) * (θ * W * F) := by
    intro i
    have hle : tg i ≤ ∑ j, tg j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have hφi := hφ i
    set R : ℕ := ps + ∑ j, tg j - tg i with hR
    have hsplit : ps + ∑ j, tg j = R + tg i := by omega
    have hRm : m - 1 ≤ R := by
      have hsum : ∑ j, tg j = tg i + ∑ j ∈ univ.erase i, tg j :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      have hcard : (univ.erase i).card ≤ ∑ j ∈ univ.erase i, tg j := by
        have := Finset.card_nsmul_le_sum (univ.erase i) tg 1 (fun j _ => htg j)
        simpa using this
      have : (univ.erase i).card = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    have hφR : φ ≤ φs i + (R : ℝ) := by
      have hc : ((ps + ∑ j, tg j : ℕ) : ℝ) = (R : ℝ) + (tg i : ℝ) := by
        rw [hsplit]; push_cast; ring
      rw [hc, ← add_assoc] at hφi
      exact le_of_add_le_add_right hφi
    have hΓR : Γ ^ R ≤ lam ^ R * (ε ^ u) ^ R := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hΓ0 hΓ R
    have hlamR : lam ^ R ≤ lam ^ (m - 1) := pow_le_pow_of_le_one hlam0 (hlam.trans one_half_lt_one.le) hRm
    have hsh := flr_shift_loc hε hε1 hu heu le_rfl Pb R (tg i) hφR
    rw [show tg i + R = ps + ∑ j, tg j by omega] at hsh
    calc Γ ^ (ps + ∑ j, tg j) * cr i = Γ ^ R * (Γ ^ tg i * cr i) := by rw [hsplit, pow_add]; ring
      _ ≤ (lam ^ R * (ε ^ u) ^ R) * (θ * W * QPS2.flr ε u Pb (φs i) (tg i)) :=
          mul_le_mul hΓR (hcr i) (mul_nonneg (pow_nonneg hΓ0 _) (hcr0 i))
            (mul_nonneg (pow_nonneg hlam0 _) (pow_nonneg heu _))
      _ = lam ^ R * (θ * W) * ((ε ^ u) ^ R * QPS2.flr ε u Pb (φs i) (tg i)) := by ring
      _ ≤ lam ^ R * (θ * W) * F :=
          mul_le_mul_of_nonneg_left hsh (mul_nonneg (pow_nonneg hlam0 _) hθW)
      _ ≤ lam ^ (m - 1) * (θ * W) * F :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlamR hθW) hF0
      _ = lam ^ (m - 1) * (θ * W * F) := by ring
  calc ∑ i, Γ ^ (ps + ∑ j, tg j) * cr i ≤ ∑ _i : Fin m, lam ^ (m - 1) * (θ * W * F) :=
        Finset.sum_le_sum fun i _ => hone i
    _ = ((m : ℝ) * lam ^ (m - 1)) * (θ * W * F) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ 1 * (θ * W * F) :=
        mul_le_mul_of_nonneg_right (QPS2.m_pow_le_one hlam0 hlam m) (mul_nonneg hθW hF0)
    _ = θ * W * F := one_mul _

/-- **The sum form from local columns with an amplification**: the relative column of shell `i` is under
`a i · W · flr(φs i)(p_i)` (an amplification `a i ≥ 0`, not assumed small: for a base shell the window's
`c₀/δ`), under the extent condition, and the amplifications are PAID by the grades of the rest of the word:
`Σ_i a i · λ^{p_s + Σ_j p_j − p_i} ≤ θ` where `Γ ≤ λ ε^u`. (`shell_sum_of_loc` is the case `a i = θ`, where
`m λ^{m−1} ≤ 1` pays.) -/
theorem shell_sum_of_amp {m : ℕ} {cr φs a : Fin m → ℝ} {tg : Fin m → ℕ} {W θ lam Γ ε u φ : ℝ} {ps Pb : ℕ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hu : 0 ≤ u) (hΓ0 : 0 ≤ Γ) (hlam0 : 0 ≤ lam)
    (hΓ : Γ ≤ lam * ε ^ u) (hcr0 : ∀ i, 0 ≤ cr i) (ha0 : ∀ i, 0 ≤ a i)
    (hcr : ∀ i, Γ ^ tg i * cr i ≤ a i * W * QPS2.flr ε u Pb (φs i) (tg i))
    (hφ : ∀ i, φ + (tg i : ℝ) ≤ φs i + ((ps + ∑ j, tg j : ℕ) : ℝ))
    (hpay : ∑ i, a i * lam ^ (ps + ∑ j, tg j - tg i) ≤ θ) (hW : 0 ≤ W) :
    ∑ i, Γ ^ (ps + ∑ j, tg j) * cr i ≤ θ * W * QPS2.flr ε u Pb φ (ps + ∑ i, tg i) := by
  have heu : 0 ≤ ε ^ u := Real.rpow_nonneg hε.le u
  set F : ℝ := QPS2.flr ε u Pb φ (ps + ∑ i, tg i) with hF
  have hF0 : 0 ≤ F := QPS2.flr_nonneg hε.le _ _ _ _
  have hone : ∀ i, Γ ^ (ps + ∑ j, tg j) * cr i ≤
      (a i * lam ^ (ps + ∑ j, tg j - tg i)) * (W * F) := by
    intro i
    have hle : tg i ≤ ∑ j, tg j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have hφi := hφ i
    set R : ℕ := ps + ∑ j, tg j - tg i with hR
    have hsplit : ps + ∑ j, tg j = R + tg i := by omega
    have hφR : φ ≤ φs i + (R : ℝ) := by
      have hc : ((ps + ∑ j, tg j : ℕ) : ℝ) = (R : ℝ) + (tg i : ℝ) := by
        rw [hsplit]; push_cast; ring
      rw [hc, ← add_assoc] at hφi
      exact le_of_add_le_add_right hφi
    have hΓR : Γ ^ R ≤ lam ^ R * (ε ^ u) ^ R := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hΓ0 hΓ R
    have hsh := flr_shift_loc hε hε1 hu heu le_rfl Pb R (tg i) hφR
    rw [show tg i + R = ps + ∑ j, tg j by omega] at hsh
    calc Γ ^ (ps + ∑ j, tg j) * cr i = Γ ^ R * (Γ ^ tg i * cr i) := by rw [hsplit, pow_add]; ring
      _ ≤ (lam ^ R * (ε ^ u) ^ R) * (a i * W * QPS2.flr ε u Pb (φs i) (tg i)) :=
          mul_le_mul hΓR (hcr i) (mul_nonneg (pow_nonneg hΓ0 _) (hcr0 i))
            (mul_nonneg (pow_nonneg hlam0 _) (pow_nonneg heu _))
      _ = lam ^ R * (a i * W) * ((ε ^ u) ^ R * QPS2.flr ε u Pb (φs i) (tg i)) := by ring
      _ ≤ lam ^ R * (a i * W) * F :=
          mul_le_mul_of_nonneg_left hsh
            (mul_nonneg (pow_nonneg hlam0 _) (mul_nonneg (ha0 i) hW))
      _ = (a i * lam ^ R) * (W * F) := by ring
  calc ∑ i, Γ ^ (ps + ∑ j, tg j) * cr i
      ≤ ∑ i, (a i * lam ^ (ps + ∑ j, tg j - tg i)) * (W * F) := Finset.sum_le_sum fun i _ => hone i
    _ = (∑ i, a i * lam ^ (ps + ∑ j, tg j - tg i)) * (W * F) := by rw [Finset.sum_mul]
    _ ≤ θ * (W * F) := mul_le_mul_of_nonneg_right hpay (mul_nonneg hW hF0)
    _ = θ * W * F := by ring

/-- **The envelope of a `WordT`** at any `W' ≥ (1 + θ) Wx`: `word_env_sum` and `QPS2.word_weight_ge`. The
seed's coefficient is under its envelope at `Wx`; the relative shell columns satisfy the sum form at the
word's grade and the profile value `φ` of the seed's anchor. -/
theorem wordT_env {n : ℕ} {S A : Type} {K : S → Finset (Fin n)} {tb : A → Finset (Fin n)}
    (w : WordT S A K tb) (sw : S → ℝ) (sg : S → ℕ) (tw : A → ℝ) (tg : A → ℕ) (Ms cr : A → ℝ)
    {κ seedc N Wx W' θ Γ ε u φ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hu : 0 ≤ u) (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ ε ^ u) (hWx : 0 ≤ Wx) (hθ : 0 ≤ θ)
    (hW' : (1 + θ) * Wx ≤ W')
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / (w.1.factorial : ℝ))
    (hMs0 : ∀ a, 0 ≤ Ms a) (hMs : ∀ a, Ms a ≤ |tw a| * Γ ^ tg a)
    (hs0 : 0 ≤ seedc) (hs : seedc ≤ Wx * |sw w.2.1.1| * QPS2.flr ε u 0 φ (sg w.2.1.1))
    (hN0 : 0 ≤ N) (hN : N ≤ |sw w.2.1.1| * Γ ^ sg w.2.1.1)
    (hcr0 : ∀ a, 0 ≤ cr a)
    (hsum : ∑ i, Γ ^ (WordT.grade sg tg w) * cr (w.2.1.2 i) ≤
      θ * Wx * QPS2.flr ε u 0 φ (WordT.grade sg tg w)) :
    κ * (2 ^ w.1 * (∏ i, Ms (w.2.1.2 i)) * (seedc + (∑ i, cr (w.2.1.2 i)) * N)) ≤
      QPS2.env W' ε u (WordT.weight sw tw w) (WordT.grade sg tg w) 0 φ := by
  have h1 := word_env_sum (m := w.1) (Ms := fun i => Ms (w.2.1.2 i)) (tw := fun i => tw (w.2.1.2 i))
    (cr := fun i => cr (w.2.1.2 i)) (tg := fun i => tg (w.2.1.2 i))
    (κ := κ) (seedc := seedc) (N := N) (αs := sw w.2.1.1) (W := Wx) (θ := θ) (Γ := Γ)
    (ε := ε) (u := u) (φ := φ) (ps := sg w.2.1.1) (Pb := 0) hε hε1 hu hΓ0 hΓ
    (fun i => hMs0 _) (fun i => hMs _) hs0 hs hN0 hN (fun i => hcr0 _) hsum hκ0 hWx
  have h2 := QPS2.word_weight_ge sw tw w hκ
  have hF : 0 ≤ QPS2.flr ε u 0 φ (sg w.2.1.1 + ∑ i, tg (w.2.1.2 i)) := QPS2.flr_nonneg hε.le _ _ _ _
  have h0 : 0 ≤ (1 + θ) * Wx := mul_nonneg (add_nonneg zero_le_one hθ) hWx
  show _ ≤ W' * |WordT.weight sw tw w| * QPS2.flr ε u 0 φ (sg w.2.1.1 + ∑ i, tg (w.2.1.2 i))
  calc κ * (2 ^ w.1 * (∏ i, Ms (w.2.1.2 i)) * (seedc + (∑ i, cr (w.2.1.2 i)) * N))
      = κ * 2 ^ w.1 * (∏ i, Ms (w.2.1.2 i)) * (seedc + (∑ i, cr (w.2.1.2 i)) * N) := by ring
    _ ≤ (1 + θ) * Wx * (κ * 2 ^ w.1 * |sw w.2.1.1| * ∏ i, |tw (w.2.1.2 i)|) *
          QPS2.flr ε u 0 φ (sg w.2.1.1 + ∑ i, tg (w.2.1.2 i)) := h1
    _ ≤ (1 + θ) * Wx * |WordT.weight sw tw w| *
          QPS2.flr ε u 0 φ (sg w.2.1.1 + ∑ i, tg (w.2.1.2 i)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h0) hF
    _ ≤ W' * |WordT.weight sw tw w| * QPS2.flr ε u 0 φ (sg w.2.1.1 + ∑ i, tg (w.2.1.2 i)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW' (abs_nonneg _)) hF

/-- The envelope is monotone in `W` and antitone in the profile value. -/
theorem env_anti {W W' ε us : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us) (hW : 0 ≤ W) (hWW : W ≤ W')
    (α : ℝ) (p : ℕ) {f f' : ℝ} (hf : f' ≤ f) :
    QPS2.env W ε us α p 0 f ≤ QPS2.env W' ε us α p 0 f' := by
  unfold QPS2.env
  refine mul_le_mul (mul_le_mul_of_nonneg_right hWW (abs_nonneg _)) ?_ (Real.rpow_nonneg hε.le _)
    (mul_nonneg (hW.trans hWW) (abs_nonneg _))
  exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (mul_le_mul_of_nonneg_left (max_le_max le_rfl hf) hus)

/-- The coefficient of a word of a selected record is in `[0, 1/m!]`. -/
theorem zcoef_le (p : Prop) [Decidable p] (m : ℕ) :
    0 ≤ (if p then (1 : ℝ) / m.factorial else 1 / (m + 1).factorial) ∧
      (if p then (1 : ℝ) / m.factorial else 1 / (m + 1).factorial) ≤ 1 / (m.factorial : ℝ) := by
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos _
  have hle : (m.factorial : ℝ) ≤ (m + 1).factorial := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ m)
  split_ifs
  · exact ⟨div_nonneg zero_le_one (Nat.cast_nonneg _), le_rfl⟩
  · exact ⟨div_nonneg zero_le_one (Nat.cast_nonneg _), one_div_le_one_div_of_le hf hle⟩

/-! ## 2. The named leaves of one pass -/

section Def
variable {Y : GState L} {P : Params}

/-- **The extent condition of the words of a pass**, for a profile `ψ` and profile values `m` of the accepted
shells: for every word of the pass (ordinary, `Q`-word, word of a selected record) and every letter `x` of it,
`ψ(anchor of the seed) + p_x ≤ m x + grade(word)`: the profile at the seed's anchor exceeds the shell's own
profile value by at most the grade of the rest of the word (seed and other shells). -/
def WExt (P : Params) (Y : GState L) (ψ : Fin L → ℝ) (m : AccN P Y.st (lF P Y) → ℝ) : Prop :=
  (∀ (v : OWordN P Y.st (lF P Y)) (k : Fin v.1),
    ψ (Y.st.ord.entry v.2.1.1.1.1).anchor + (tgN P Y.st (lF P Y) (v.2.1.2 k) : ℝ) ≤
      m (v.2.1.2 k) +
        (WordT.grade (fun s : OSeedN P Y.st (lF P Y) => (Y.st.ord.entry s.1.1).grade)
          (tgN P Y.st (lF P Y)) v : ℝ)) ∧
  (∀ (w : QWordN P Y.st (lF P Y)) (k : Fin w.1),
    ψ (Y.st.pend.entry w.2.1.1).anchor + (tgN P Y.st (lF P Y) (w.2.1.2 k) : ℝ) ≤
      m (w.2.1.2 k) +
        (WordT.grade (fun q : Y.st.pend.idx => (Y.st.pend.entry q).grade) (tgN P Y.st (lF P Y)) w : ℝ)) ∧
  (∀ (v : PWDN P Y.st (lF P Y)) (k : Fin v.1),
    ψ (Y.st.ord.entry v.2.1.1.1).anchor + (tgN P Y.st (lF P Y) (v.2.1.2 k) : ℝ) ≤
      m (v.2.1.2 k) +
        (WordT.grade (fun i : SelN P Y.st => (Y.st.ord.entry i.1).grade) (tgN P Y.st (lF P Y)) v : ℝ))

/-- **Truth check: the extent condition holds at the flat profile** (`ψ = 0`, shell values `0`). -/
theorem wExt_zero (P : Params) (Y : GState L) : WExt P Y (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun v k => ?_, fun w k => ?_, fun v k => ?_⟩
  · rw [zero_add, zero_add]
    exact Nat.cast_le.2 ((Finset.single_le_sum
      (f := fun i => tgN P Y.st (lF P Y) (v.2.1.2 i)) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ k)).trans (Nat.le_add_left _ _))
  · rw [zero_add, zero_add]
    exact Nat.cast_le.2 ((Finset.single_le_sum
      (f := fun i => tgN P Y.st (lF P Y) (w.2.1.2 i)) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ k)).trans (Nat.le_add_left _ _))
  · rw [zero_add, zero_add]
    exact Nat.cast_le.2 ((Finset.single_le_sum
      (f := fun i => tgN P Y.st (lF P Y) (v.2.1.2 i)) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ k)).trans (Nat.le_add_left _ _))

/-- **The shell field of a pass, sum form** (per word; `b = θ · W`): for every word of the pass (ordinary,
`Q`-word, word of a selected record), the relative columns `cr` of its letters, each times `Γ^{grade(word)}`,
sum to at most `b · flr(ψ(anchor of the seed))(grade(word))`. This is the weakest statement on the shell
columns that `word_env_sum` consumes: the grades of the seed and of the other letters are available to each
letter. -/
def WSh (P : Params) (Y : GState L) (Γ b ε us : ℝ) (ψ : Fin L → ℝ) (cr : AccN P Y.st (lF P Y) → ℝ) :
    Prop :=
  (∀ v : OWordN P Y.st (lF P Y),
    ∑ k, Γ ^ (WordT.grade (fun s : OSeedN P Y.st (lF P Y) => (Y.st.ord.entry s.1.1).grade)
        (tgN P Y.st (lF P Y)) v) * cr (v.2.1.2 k) ≤
      b * QPS2.flr ε us 0 (ψ (Y.st.ord.entry v.2.1.1.1.1).anchor)
        (WordT.grade (fun s : OSeedN P Y.st (lF P Y) => (Y.st.ord.entry s.1.1).grade)
          (tgN P Y.st (lF P Y)) v)) ∧
  (∀ w : QWordN P Y.st (lF P Y),
    ∑ k, Γ ^ (WordT.grade (fun q : Y.st.pend.idx => (Y.st.pend.entry q).grade)
        (tgN P Y.st (lF P Y)) w) * cr (w.2.1.2 k) ≤
      b * QPS2.flr ε us 0 (ψ (Y.st.pend.entry w.2.1.1).anchor)
        (WordT.grade (fun q : Y.st.pend.idx => (Y.st.pend.entry q).grade) (tgN P Y.st (lF P Y)) w)) ∧
  (∀ v : PWDN P Y.st (lF P Y),
    ∑ k, Γ ^ (WordT.grade (fun i : SelN P Y.st => (Y.st.ord.entry i.1).grade)
        (tgN P Y.st (lF P Y)) v) * cr (v.2.1.2 k) ≤
      b * QPS2.flr ε us 0 (ψ (Y.st.ord.entry v.2.1.1.1).anchor)
        (WordT.grade (fun i : SelN P Y.st => (Y.st.ord.entry i.1).grade) (tgN P Y.st (lF P Y)) v))

/-- **The sum form from the local form** (the fields the lead's guidance names): every accepted shell has
grade `≥ 1`, `Γ ≤ λ ε^{us}` with `λ ≤ 1/2`, the relative column of a shell is under `θ W flr(m x)(p_x)` at the
shell's OWN profile value `m x`, and the extent condition `WExt P Y ψ m` holds. -/
theorem wSh_of_loc {P : Params} {Y : GState L} {W θ lam Γ ε us : ℝ} {ψ : Fin L → ℝ}
    {cr m : AccN P Y.st (lF P Y) → ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us) (hΓ0 : 0 ≤ Γ) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 2)
    (hΓ : Γ ≤ lam * ε ^ us) (hW : 0 ≤ W) (hθ : 0 ≤ θ)
    (tg1 : ∀ x : AccN P Y.st (lF P Y), 1 ≤ tgN P Y.st (lF P Y) x) (hcr0 : ∀ x, 0 ≤ cr x)
    (shC : ∀ x, Γ ^ tgN P Y.st (lF P Y) x * cr x ≤
      θ * W * QPS2.flr ε us 0 (m x) (tgN P Y.st (lF P Y) x))
    (ext : WExt P Y ψ m) : WSh P Y Γ (θ * W) ε us ψ cr := by
  refine ⟨fun v => ?_, fun w => ?_, fun v => ?_⟩
  · exact shell_sum_of_loc (cr := fun k => cr (v.2.1.2 k)) (φs := fun k => m (v.2.1.2 k))
      (tg := fun k => tgN P Y.st (lF P Y) (v.2.1.2 k)) (ps := (Y.st.ord.entry v.2.1.1.1.1).grade)
      (Pb := 0) (φ := ψ (Y.st.ord.entry v.2.1.1.1.1).anchor) hε hε1 hus hΓ0 hlam0 hlam hΓ
      (fun k => tg1 _) (fun k => hcr0 _) (fun k => shC _) (ext.1 v) hW hθ
  · exact shell_sum_of_loc (cr := fun k => cr (w.2.1.2 k)) (φs := fun k => m (w.2.1.2 k))
      (tg := fun k => tgN P Y.st (lF P Y) (w.2.1.2 k)) (ps := (Y.st.pend.entry w.2.1.1).grade)
      (Pb := 0) (φ := ψ (Y.st.pend.entry w.2.1.1).anchor) hε hε1 hus hΓ0 hlam0 hlam hΓ
      (fun k => tg1 _) (fun k => hcr0 _) (fun k => shC _) (ext.2.1 w) hW hθ
  · exact shell_sum_of_loc (cr := fun k => cr (v.2.1.2 k)) (φs := fun k => m (v.2.1.2 k))
      (tg := fun k => tgN P Y.st (lF P Y) (v.2.1.2 k)) (ps := (Y.st.ord.entry v.2.1.1.1).grade)
      (Pb := 0) (φ := ψ (Y.st.ord.entry v.2.1.1.1).anchor) hε hε1 hus hΓ0 hlam0 hlam hΓ
      (fun k => tg1 _) (fun k => hcr0 _) (fun k => shC _) (ext.2.2 v) hW hθ

/-- The columns of a pass at the invariant's coefficients (`QFEcPassW.colU` with the pending coefficients read
on the whole volume, as `QFEcPassW.PRes` does). -/
abbrev colM (hne : ∀ q, (Y.ori q).I.Nonempty) {κ : Type} (ua : κ → Y.st.aIdx → ℝ)
    (uo : κ → Y.st.ord.idx → ℝ) (up : κ → PSub (UL L) Y → ℝ) (cd : κ → Y.st.ord.idx → ℝ)
    (cr : κ → AccN P Y.st (lF P Y) → ℝ) (cR : κ → Y.st.ord.idx → ℝ) : κ → QPS2.PCol P Y :=
  QFEcPassW.colU ua uo (fun c q => up c ⟨q, Finset.subset_univ _, hne q⟩) cd cr cR

/-- **The constants of a pass**: `ε ∈ (0, 1]`, `us ≥ 0`, `0 ≤ W ≤ W1` (`W1`: the constant of the split and
residual columns), `(1 + θ) W1 ≤ W'`, the majorant base `0 ≤ Γ ≤ ε^{us}`. -/
structure Cst (W W1 W' ε us θ Γ : ℝ) : Prop where
  ε0 : 0 < ε
  ε1 : ε ≤ 1
  us0 : 0 ≤ us
  W0 : 0 ≤ W
  WW1 : W ≤ W1
  W1W' : (1 + θ) * W1 ≤ W'
  θ0 : 0 ≤ θ
  Γ0 : 0 ≤ Γ
  Γle : Γ ≤ ε ^ us

theorem Cst.W1_nonneg {W W1 W' ε us θ Γ : ℝ} (h : Cst W W1 W' ε us θ Γ) : 0 ≤ W1 :=
  h.W0.trans h.WW1

theorem Cst.W1_le {W W1 W' ε us θ Γ : ℝ} (h : Cst W W1 W' ε us θ Γ) : W1 ≤ W' := by
  have h1 := mul_nonneg h.θ0 h.W1_nonneg
  have h2 : (1 + θ) * W1 = W1 + θ * W1 := by ring
  exact (le_add_of_nonneg_right h1).trans (h2.symm.trans_le h.W1W')

theorem Cst.W_le {W W1 W' ε us θ Γ : ℝ} (h : Cst W W1 W' ε us θ Γ) : W ≤ W' :=
  h.WW1.trans h.W1_le

/-- The shell bound at `W` is a shell bound at `W1`. -/
theorem Cst.bW1 {W W1 W' ε us θ Γ : ℝ} (h : Cst W W1 W' ε us θ Γ) {F : ℝ} (hF : 0 ≤ F) :
    θ * W * F ≤ θ * W1 * F :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.WW1 h.θ0) hF

/-- **The scalar fields of one pass at given columns** `cd cr cR` and sizes `Sz` (no primitive, no operator:
statements about real numbers indexed by the names of the pass).
* `shM`: every accepted shell has majorant `Ms x ≤ |α_x| Γ^{p_x}`;
* `shW`: the shell field in sum form, per word (`WSh` at `b = θ W`); `wSh_of_loc` gives it from the local
  form (grades `≥ 1`, `Γ ≤ λ ε^{us}`, `λ ≤ 1/2`, `Γ^{p_x} cr c x ≤ θ W flr(m c x)(p_x)` at the shell's own
  profile value, and the extent condition `WExt P Y (φ c) (m c)`);
* `szO szD szP szR`: the sizes of the seeds against `weight · Γ^{grade}` (unselected and short records, the
  split, old pending records, residuals against `RwN`);
* `spl`: the split column of a short record under the RECORD's envelope at `W1` (the record's weight, grade
  and anchor); `rsd`: the residual column under the envelope at `W1` with the weight `RwN`;
* `secA secO secP`: the sectors: the old part is the invariant's, the new part is named on the explicit
  outputs (promoted atoms; words; residuals, `Q`-words, words of selected records). -/
structure ModAt (P : Params) (Y : GState L) (hne : ∀ q, (Y.ori q).I.Nonempty) (W W1 ε us θ Γ : ℝ)
    {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ) (σ σ' : QRS4C.Sec) (ua : κ → Y.st.aIdx → ℝ)
    (uo : κ → Y.st.ord.idx → ℝ) (up : κ → PSub (UL L) Y → ℝ) (cd : κ → Y.st.ord.idx → ℝ)
    (cr : κ → AccN P Y.st (lF P Y) → ℝ) (cR : κ → Y.st.ord.idx → ℝ) (Sz : QPS2.PSz P Y) : Prop where
  cd0 : ∀ c i, 0 ≤ cd c i
  cr0 : ∀ c x, 0 ≤ cr c x
  cR0 : ∀ c i, 0 ≤ cR c i
  sz0 : Sz.Nonneg
  shM : ∀ x, Sz.Ms x ≤ |twN P Y.st (lF P Y) x| * Γ ^ tgN P Y.st (lF P Y) x
  shW : ∀ c ∈ S, WSh P Y Γ (θ * W) ε us (φ c) (cr c)
  szO : ∀ i, (i ∉ Weak.sel P Y.st ∨ i ∈ shortN P Y.st (lF P Y)) →
    Sz.No i ≤ |(Y.st.ord.entry i).weight| * Γ ^ (Y.st.ord.entry i).grade
  szD : ∀ i, i ∈ shortN P Y.st (lF P Y) →
    Sz.Nd i ≤ |(Y.st.ord.entry i).weight| * Γ ^ (Y.st.ord.entry i).grade
  szP : ∀ q, Sz.Np q ≤ |(Y.st.pend.entry q).weight| * Γ ^ (Y.st.pend.entry q).grade
  szR : ∀ i, i ∈ Weak.sel P Y.st →
    Sz.NR i ≤ |RwN P Y.st (lF P Y) i| * Γ ^ (Y.st.ord.entry i).grade
  spl : ∀ c ∈ S, ∀ i, i ∈ shortN P Y.st (lF P Y) →
    cd c i ≤ QPS2.env W1 ε us (Y.st.ord.entry i).weight (Y.st.ord.entry i).grade 0
      (φ c (Y.st.ord.entry i).anchor)
  rsd : ∀ c ∈ S, ∀ i, i ∈ Weak.sel P Y.st →
    cR c i ≤ QPS2.env W1 ε us (RwN P Y.st (lF P Y) i) (Y.st.ord.entry i).grade 0
      (φ c (Y.st.ord.entry i).anchor)
  secA : ∀ c ∈ S, σ.a + ∑ i ∈ shortN P Y.st (lF P Y), cd c i ≤ σ'.a
  secO : ∀ c ∈ S, ∀ t : Finset (OWordN P Y.st (lF P Y)),
    σ.o + ∑ v ∈ t, ((colM hne ua uo up cd cr cR c).bds Sz).bO (.inr v) ≤ σ'.o
  secP : ∀ c ∈ S, ∀ (tR : Finset (SelN P Y.st)) (tQ : Finset (QWordN P Y.st (lF P Y)))
      (tZ : Finset (PWDN P Y.st (lF P Y))),
    σ.p + ∑ i ∈ tR, cR c i.1 +
        ∑ w ∈ tQ, ((colM hne ua uo up cd cr cR c).bds Sz).bP (.inl (.inr (.inr w))) +
        ∑ v ∈ tZ, ((colM hne ua uo up cd cr cR c).bds Sz).bP (.inr v) ≤ σ'.p

end Def

section Red
variable {Y Y' : GState L} {P P' : Params}

/-- **The named leaves of one pass** (at the data of `QFEcPassW.PRes`, with the constants `W1 θ Γ`): the
constants, and for every correspondence and coefficients with the invariant's body at `W`: columns and sizes
with `QPS2.PassMod` and the scalar fields `ModAt`. -/
structure Mod (hm : I1QNat.SameMeta P P') (hY : I1RPPass.NearOK P (UL L) (UL L) Y)
    (hY' : I1RPPass.NearOK P' (UL L) (UL L) Y')
    (hne : ∀ q, (Y.ori q).I.Nonempty) (hne' : ∀ q, (Y'.ori q).I.Nonempty)
    (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st) (W W1 W' ε us θ Γ : ℝ) {κ : Type}
    (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (σ σ' : QRS4C.Sec) (tb : κ → Y.st.aIdx → ℝ) : Prop where
  cst : Cst W W1 W' ε us θ Γ
  cols : ∀ (e : LocIso (UL L) Y Y') ua uo up, QFEcPassW.InvB W ε us S φ dv σ tb e ua uo up →
    ∃ (cd : κ → Y.st.ord.idx → ℝ) (cr : κ → AccN P Y.st (lF P Y) → ℝ) (cR : κ → Y.st.ord.idx → ℝ)
      (Sz : QPS2.PSz P Y),
      QPS2.PassMod (⟨hm, hY, hY', e, hne, hne'⟩ : PCtx P P' Y Y') π π'
        ((QPS2.PCol.lin S dv (colM hne ua uo up cd cr cR)).bds Sz) ∧
      ModAt P Y hne W W1 ε us θ Γ S φ σ σ' ua uo up cd cr cR Sz

variable {hne : ∀ q, (Y.ori q).I.Nonempty} {W W1 W' ε us θ Γ : ℝ} {κ : Type} {S : Finset κ}
  {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {σ σ' : QRS4C.Sec} {tb : κ → Y.st.aIdx → ℝ} {e : LocIso (UL L) Y Y'}
  {ua : κ → Y.st.aIdx → ℝ} {uo : κ → Y.st.ord.idx → ℝ} {up : κ → PSub (UL L) Y → ℝ}
  {cd : κ → Y.st.ord.idx → ℝ} {cr : κ → AccN P Y.st (lF P Y) → ℝ} {cR : κ → Y.st.ord.idx → ℝ}
  {Sz : QPS2.PSz P Y}

/-! ## 3. The envelopes of the explicit outputs -/

/-- **Atoms of the output**: an old atom keeps its bound (a table its ledger entry, any other atom its
envelope, at `W ≤ W'`); the promoted atom of a short record is under its envelope at `W1 ≤ W'` because the
record's anchor lies in the promoted atom's support. -/
theorem envA (hC : Cst W W1 W' ε us θ Γ) (hB : QFEcPassW.InvB W ε us S φ dv σ tb e ua uo up)
    (hA : ModAt P Y hne W W1 ε us θ Γ S φ σ σ' ua uo up cd cr cR Sz) {c : κ} (hc : c ∈ S)
    (π : I1WPass.Prim Y.st) (j : (PX.FC.cpassC P Y π (lF P Y)).st.aIdx) :
    QPS2.outA π (colM hne ua uo up cd cr cR) Sz c j ≤
      QFEcFrz.aBd W' ε us φ (PX.FC.cpassC P Y π (lF P Y))
        (QFEcFrz.ledgPass (P := P) π (lF P Y) tb) c j := by
  obtain ⟨-, -, -, -, -, -, h7, -, -, -, -, -⟩ := hB
  rcases j with j | i
  · have h7j := h7 c hc j
    by_cases ht : (Y.st.atom j).IsTable
    · have ht' : ((PX.FC.cpassC P Y π (lF P Y)).st.atom (Sum.inl j)).IsTable := ht
      rw [QFEcFrz.aBd_tab ht']
      rw [QFEcFrz.aBd_tab ht] at h7j
      exact h7j
    · have ht' : ¬ ((PX.FC.cpassC P Y π (lF P Y)).st.atom (Sum.inl j)).IsTable := ht
      rw [QFEcFrz.aBd_ntab ht']
      rw [QFEcFrz.aBd_ntab ht] at h7j
      exact h7j.trans (QFEcPassW.env_mono_W hC.ε0.le hC.W_le _ _ _ _)
  · have hnt : ¬ ((PX.FC.cpassC P Y π (lF P Y)).st.atom (Sum.inr i)).IsTable := by
      rintro ⟨K, ρ, h⟩
      have h' : AtomKind.pos (Y.st.ord.entry i.1).grade (Y.st.ord.entry i.1).anchor
          (Y.st.ord.entry i.1).weight (Y.st.part.phys (Y.st.ord.entry i.1).book) = AtomKind.table K ρ := h
      cases h'
    rw [QFEcFrz.aBd_ntab hnt]
    have hmem : (Y.st.ord.entry i.1).anchor ∈ aSupp (PX.FC.cpassC P Y π (lF P Y)) (Sum.inr i) :=
      Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    exact (hA.spl c hc i.1 i.2).trans
      (env_anti hC.ε0 hC.ε1 hC.us0 hC.W1_nonneg hC.W1_le _ _ (QFEcFrz.sFloor_le (φ c) hmem))

/-- **The seed of an ordinary word**: its coefficient is under the envelope of the seed's weight (`oswN`: twice
the record's weight for `g^off`), grade and anchor at `W1`; its size under `weight · Γ^{grade}`. -/
theorem seed_le (hC : Cst W W1 W' ε us θ Γ) (hB : QFEcPassW.InvB W ε us S φ dv σ tb e ua uo up)
    (hA : ModAt P Y hne W W1 ε us θ Γ S φ σ σ' ua uo up cd cr cR Sz) {c : κ} (hc : c ∈ S)
    (s : OSeedN P Y.st (lF P Y)) :
    0 ≤ ((colM hne ua uo up cd cr cR c).bds Sz).seedB s ∧
    ((colM hne ua uo up cd cr cR c).bds Sz).seedB s ≤ W1 * |oswN P Y.st (lF P Y) s| *
      QPS2.flr ε us 0 (φ c (Y.st.ord.entry s.1.1).anchor) (Y.st.ord.entry s.1.1).grade ∧
    0 ≤ ((colM hne ua uo up cd cr cR c).bds Sz).seedN s ∧
    ((colM hne ua uo up cd cr cR c).bds Sz).seedN s ≤
      |oswN P Y.st (lF P Y) s| * Γ ^ (Y.st.ord.entry s.1.1).grade := by
  obtain ⟨-, h2, -, -, -, -, -, h8, -, -, -, -⟩ := hB
  obtain ⟨⟨i, k⟩, hv⟩ := s
  have ho : uo c i ≤ W1 * |(Y.st.ord.entry i).weight| *
      QPS2.flr ε us 0 (φ c (Y.st.ord.entry i).anchor) (Y.st.ord.entry i).grade :=
    (h8 c hc i).trans (QFEcPassW.env_mono_W hC.ε0.le hC.WW1 _ _ _ _)
  cases k with
  | unsel => exact ⟨h2 c i, ho, hA.sz0.1 i, hA.szO i (Or.inl hv)⟩
  | diag => exact ⟨hA.cd0 c i, hA.spl c hc i hv, hA.sz0.2.2.1 i, hA.szD i hv⟩
  | off =>
    have hd : cd c i ≤ W1 * |(Y.st.ord.entry i).weight| *
        QPS2.flr ε us 0 (φ c (Y.st.ord.entry i).anchor) (Y.st.ord.entry i).grade := hA.spl c hc i hv
    have hs : uo c i + cd c i ≤ W1 * |2 * (Y.st.ord.entry i).weight| *
        QPS2.flr ε us 0 (φ c (Y.st.ord.entry i).anchor) (Y.st.ord.entry i).grade := by
      rw [abs_mul, abs_two]
      calc uo c i + cd c i ≤ W1 * |(Y.st.ord.entry i).weight| *
            QPS2.flr ε us 0 (φ c (Y.st.ord.entry i).anchor) (Y.st.ord.entry i).grade +
          W1 * |(Y.st.ord.entry i).weight| *
            QPS2.flr ε us 0 (φ c (Y.st.ord.entry i).anchor) (Y.st.ord.entry i).grade :=
            add_le_add ho hd
        _ = _ := by ring
    have hN : Sz.No i + Sz.Nd i ≤ |2 * (Y.st.ord.entry i).weight| * Γ ^ (Y.st.ord.entry i).grade := by
      rw [abs_mul, abs_two]
      calc Sz.No i + Sz.Nd i ≤ |(Y.st.ord.entry i).weight| * Γ ^ (Y.st.ord.entry i).grade +
            |(Y.st.ord.entry i).weight| * Γ ^ (Y.st.ord.entry i).grade :=
            add_le_add (hA.szO i (Or.inr hv)) (hA.szD i hv)
        _ = _ := by ring
    exact ⟨add_nonneg (h2 c i) (hA.cd0 c i), hs, add_nonneg (hA.sz0.1 i) (hA.sz0.2.2.1 i), hN⟩
  | res => exact False.elim hv
  | long => exact False.elim hv

/-- **Ordinary records of the output, in normal form**: an unselected record keeps its envelope; a word over
any seed kind is under the envelope of its weight, grade and seed anchor at `W'` (`wordT_env`). -/
theorem envO_N (hC : Cst W W1 W' ε us θ Γ) (hB : QFEcPassW.InvB W ε us S φ dv σ tb e ua uo up)
    (hA : ModAt P Y hne W W1 ε us θ Γ S φ σ σ' ua uo up cd cr cR Sz) {c : κ} (hc : c ∈ S)
    (n : OIdxN P Y.st (lF P Y)) :
    ((colM hne ua uo up cd cr cR c).bds Sz).bO n ≤
      QPS2.env W' ε us (oWeightN P Y.st (lF P Y) n) (oGradeN P Y.st (lF P Y) n) 0
        (φ c (oAnchorN P Y.st (lF P Y) n)) := by
  rcases n with i | v
  · obtain ⟨-, -, -, -, -, -, -, h8, -, -, -, -⟩ := hB
    exact (h8 c hc i.1).trans (QFEcPassW.env_mono_W hC.ε0.le hC.W_le _ _ _ _)
  · obtain ⟨hs0, hs, hN0, hN⟩ := seed_le hC hB hA hc v.2.1.1
    have hco := QPS2.ocoefN_le v.2.1.1 v.1
    exact wordT_env v (oswN P Y.st (lF P Y))
      (fun s : OSeedN P Y.st (lF P Y) => (Y.st.ord.entry s.1.1).grade) (twN P Y.st (lF P Y))
      (tgN P Y.st (lF P Y)) Sz.Ms (cr c) (Wx := W1) hC.ε0 hC.ε1 hC.us0 hC.Γ0 hC.Γle hC.W1_nonneg hC.θ0
      hC.W1W' (abs_nonneg _) ((le_of_eq (abs_of_nonneg hco.1)).trans hco.2) hA.sz0.2.2.2.1 hA.shM
      hs0 hs hN0 hN (hA.cr0 c)
      (((hA.shW c hc).1 v).trans (hC.bW1 (QPS2.flr_nonneg hC.ε0.le _ _ _ _)))

/-- **Pending records of the output, in normal form**: an old pending record keeps its envelope; the residual
of a selected record is under the envelope with the weight `RwN` at `W1 ≤ W'`; the `Q`-words and the words of
the selected records are under the envelopes of their weights, grades and seed anchors at `W'`. -/
theorem envP_N (hC : Cst W W1 W' ε us θ Γ) (hB : QFEcPassW.InvB W ε us S φ dv σ tb e ua uo up)
    (hA : ModAt P Y hne W W1 ε us θ Γ S φ σ σ' ua uo up cd cr cR Sz) {c : κ} (hc : c ∈ S)
    (n : PIdxN P Y.st (lF P Y)) :
    ((colM hne ua uo up cd cr cR c).bds Sz).bP n ≤
      QPS2.env W' ε us (pWeightN P Y.st (lF P Y) n) (pGradeN P Y.st (lF P Y) n) 0
        (φ c (pAnchorN P Y.st (lF P Y) n)) := by
  obtain ⟨-, -, h3, -, -, -, -, -, h9, -, -, -⟩ := hB
  rcases n with (q | i | w) | v
  · exact (h9 c hc ⟨q, Finset.subset_univ _, hne q⟩).trans
      (QFEcPassW.env_mono_W hC.ε0.le hC.W_le _ _ _ _)
  · exact (hA.rsd c hc i.1 i.2).trans (QFEcPassW.env_mono_W hC.ε0.le hC.W1_le _ _ _ _)
  · have hf : (0 : ℝ) ≤ 1 / (w.1.factorial : ℝ) :=
      div_nonneg zero_le_one (Nat.cast_nonneg _)
    exact wordT_env w (fun q : Y.st.pend.idx => (Y.st.pend.entry q).weight)
      (fun q : Y.st.pend.idx => (Y.st.pend.entry q).grade) (twN P Y.st (lF P Y))
      (tgN P Y.st (lF P Y)) Sz.Ms (cr c) (Wx := W1) hC.ε0 hC.ε1 hC.us0 hC.Γ0 hC.Γle hC.W1_nonneg hC.θ0
      hC.W1W' (abs_nonneg _) (le_of_eq (abs_of_nonneg hf)) hA.sz0.2.2.2.1 hA.shM (h3 c _)
      ((h9 c hc ⟨w.2.1.1, Finset.subset_univ _, hne w.2.1.1⟩).trans
        (QFEcPassW.env_mono_W hC.ε0.le hC.WW1 _ _ _ _))
      (hA.sz0.2.1 w.2.1.1) (hA.szP w.2.1.1) (hA.cr0 c)
      (((hA.shW c hc).2.1 w).trans (hC.bW1 (QPS2.flr_nonneg hC.ε0.le _ _ _ _)))
  · have hz := zcoef_le (lF P Y v.2.1.1.1) v.1
    exact wordT_env v (fun i : SelN P Y.st => RwN P Y.st (lF P Y) i.1)
      (fun i : SelN P Y.st => (Y.st.ord.entry i.1).grade) (twN P Y.st (lF P Y))
      (tgN P Y.st (lF P Y)) Sz.Ms (cr c) (Wx := W1) hC.ε0 hC.ε1 hC.us0 hC.Γ0 hC.Γle hC.W1_nonneg hC.θ0
      hC.W1W' (abs_nonneg _) ((le_of_eq (abs_of_nonneg hz.1)).trans hz.2) hA.sz0.2.2.2.1 hA.shM
      (hA.cR0 c v.2.1.1.1) (hA.rsd c hc v.2.1.1.1 v.2.1.1.2) (hA.sz0.2.2.2.2 v.2.1.1.1)
      (hA.szR v.2.1.1.1 v.2.1.1.2) (hA.cr0 c)
      (((hA.shW c hc).2.2 v).trans (hC.bW1 (QPS2.flr_nonneg hC.ε0.le _ _ _ _)))

/-! ## 4. The sectors of the explicit outputs -/

/-- The pending records of the output lying in the volume, as normal names. -/
def pEmb (P : Params) (Y : GState L) (π : I1WPass.Prim Y.st) :
    PSub (UL L) (PX.FC.cpassC P Y π (lF P Y)) ↪ PIdxN P Y.st (lF P Y) :=
  (Function.Embedding.subtype _).trans (pendE P Y (lF P Y) π).toEmbedding

/-- An old pending record as a pending record of the volume. -/
def oldEmb (hne : ∀ q, (Y.ori q).I.Nonempty) : Y.st.pend.idx ↪ PSub (UL L) Y :=
  ⟨fun q => ⟨q, Finset.subset_univ _, hne q⟩, fun a b hab => congrArg Subtype.val hab⟩

theorem secA_out (hB : QFEcPassW.InvB W ε us S φ dv σ tb e ua uo up)
    (hA : ModAt P Y hne W W1 ε us θ Γ S φ σ σ' ua uo up cd cr cR Sz) {c : κ} (hc : c ∈ S)
    (π : I1WPass.Prim Y.st) :
    ∑ j, QPS2.outA π (colM hne ua uo up cd cr cR) Sz c j ≤ σ'.a := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h10, -, -⟩ := hB
  refine (le_of_eq (Fintype.sum_sum_type (QPS2.outA π (colM hne ua uo up cd cr cR) Sz c))).trans ?_
  have hs : (∑ a₂ : {i // i ∈ PX.FC.short P Y.st π (lF P Y)},
      QPS2.outA π (colM hne ua uo up cd cr cR) Sz c (Sum.inr a₂)) =
      ∑ i ∈ shortN P Y.st (lF P Y), cd c i := Finset.sum_coe_sort (shortN P Y.st (lF P Y)) (cd c)
  exact (add_le_add (h10 c hc) (le_of_eq hs)).trans (hA.secA c hc)

theorem secO_out (hB : QFEcPassW.InvB W ε us S φ dv σ tb e ua uo up)
    (hA : ModAt P Y hne W W1 ε us θ Γ S φ σ σ' ua uo up cd cr cR Sz) {c : κ} (hc : c ∈ S)
    (π : I1WPass.Prim Y.st) (s : Finset (PX.FC.cpassC P Y π (lF P Y)).st.ord.idx) :
    ∑ i ∈ s, QPS2.outO π (colM hne ua uo up cd cr cR) Sz c i ≤ σ'.o := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := hB
  have e1 : ∑ i ∈ s, QPS2.outO π (colM hne ua uo up cd cr cR) Sz c i =
      ∑ n ∈ s.map (ordE P Y (lF P Y) π).toEmbedding, ((colM hne ua uo up cd cr cR c).bds Sz).bO n :=
    (Finset.sum_map s (ordE P Y (lF P Y) π).toEmbedding _).symm
  rw [e1, Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
  have h11' := h11 c hc ((s.map (ordE P Y (lF P Y) π).toEmbedding).toLeft.map
    (Function.Embedding.subtype _))
  rw [Finset.sum_map] at h11'
  exact (add_le_add h11' le_rfl).trans (hA.secO c hc _)

theorem secP_out (hB : QFEcPassW.InvB W ε us S φ dv σ tb e ua uo up)
    (hA : ModAt P Y hne W W1 ε us θ Γ S φ σ σ' ua uo up cd cr cR Sz) {c : κ} (hc : c ∈ S)
    (π : I1WPass.Prim Y.st) (s : Finset (PSub (UL L) (PX.FC.cpassC P Y π (lF P Y)))) :
    ∑ q ∈ s, QPS2.outP π (colM hne ua uo up cd cr cR) Sz c q.1 ≤ σ'.p := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12⟩ := hB
  have e1 : ∑ q ∈ s, QPS2.outP π (colM hne ua uo up cd cr cR) Sz c q.1 =
      ∑ n ∈ s.map (pEmb P Y π), ((colM hne ua uo up cd cr cR c).bds Sz).bP n :=
    (Finset.sum_map s (pEmb P Y π) _).symm
  rw [e1, Finset.sum_sum_eq_sum_toLeft_add_sum_toRight,
    Finset.sum_sum_eq_sum_toLeft_add_sum_toRight (s.map (pEmb P Y π)).toLeft,
    Finset.sum_sum_eq_sum_toLeft_add_sum_toRight (s.map (pEmb P Y π)).toLeft.toRight, ← add_assoc]
  have h12' := h12 c hc ((s.map (pEmb P Y π)).toLeft.toLeft.map (oldEmb hne))
  rw [Finset.sum_map] at h12'
  exact (add_le_add (add_le_add (add_le_add h12' le_rfl) le_rfl) le_rfl).trans
    (hA.secP c hc (s.map (pEmb P Y π)).toLeft.toRight.toLeft
      (s.map (pEmb P Y π)).toLeft.toRight.toRight (s.map (pEmb P Y π)).toRight)

/-! ## 5. The reduction -/

/-- **The pass residual from the named leaves.** -/
theorem pRes_of_mod {hm : I1QNat.SameMeta P P'} {hY : I1RPPass.NearOK P (UL L) (UL L) Y}
    {hY' : I1RPPass.NearOK P' (UL L) (UL L) Y'} {hne' : ∀ q, (Y'.ori q).I.Nonempty}
    {π : I1WPass.Prim Y.st} {π' : I1WPass.Prim Y'.st}
    (h : Mod hm hY hY' hne hne' π π' W W1 W' ε us θ Γ S φ dv σ σ' tb) :
    QFEcPassW.PRes hm hY hY' hne hne' π π' W W' ε us S φ dv σ σ' tb := by
  intro e ua uo up hB
  obtain ⟨cd, cr, cR, Sz, hmod, hA⟩ := h.cols e ua uo up hB
  refine ⟨cd, cr, cR, Sz, hA.cd0, hA.cr0, hA.cR0, hA.sz0, hmod, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc j
    exact envA h.cst hB hA hc π j
  · intro c hc i
    rw [weight_ordE, grade_ordE, anchor_ordE]
    exact envO_N h.cst hB hA hc _
  · intro c hc q
    rw [weight_pendE, grade_pendE, anchor_pendE]
    exact envP_N h.cst hB hA hc _
  · intro c hc
    exact secA_out hB hA hc π
  · intro c hc s
    exact secO_out hB hA hc π s
  · intro c hc s
    exact secP_out hB hA hc π s

end Red

/-- The hypothesis `tg1` of `wSh_of_loc` holds under `P.Valid` (`a′_k ≥ 1`). -/
theorem tg1_of_valid {P : Params} (hP : P.Valid) (Y : GState L) (x : AccN P Y.st (lF P Y)) :
    1 ≤ tgN P Y.st (lF P Y) x :=
  I1JIso.one_le_tGrade hP Y.st (lF P Y) x

/-! ## 6. The parameter part: state part and parameter part of `QPS2.PassMod` -/

section Parts
variable {Y Y' : GState L} {P P' : Params}

/-- The capped shell of an intermediate primitive `πH` on the FIRST state at the parameters `P'` (the cap of
`QUNv.ah` is typed at the parameters of its index; here the index is at `P`, the cap at `P'`). -/
def ahH (P' : Params) (πH : I1WPass.Prim Y.st) (x : AccN P Y.st (lF P Y)) : Op L :=
  I1WPass.Ahat P' Y.st πH x.1.1 x.1.2

/-- The residual of an intermediate primitive `πH` on the first state at the parameters `P'`. -/
def RH (P' : Params) (πH : I1WPass.Prim Y.st) (i : Y.st.ord.idx) : Op L :=
  RN P' Y.st (lF P' Y) πH i

/-- **The state part** (one parameter record `P'`, two states): the partner's split, capped shells and
residuals against those of the intermediate primitive `πH` on the first state, per column. -/
def StPart (c : PCtx P P' Y Y') (π' : I1WPass.Prim Y'.st) (πH : I1WPass.Prim Y.st) {κ : Type}
    (S : Finset κ) (dv : κ → ℝ) (Ms : AccN P Y.st (lF P Y) → ℝ) (cd1 : κ → Y.st.ord.idx → ℝ)
    (cr1 : κ → AccN P Y.st (lF P Y) → ℝ) (cR1 : κ → Y.st.ord.idx → ℝ) : Prop :=
  (∀ i, i ∈ shortN P Y.st (lF P Y) → ‖π'.gd (eoU c.e i) - πH.gd i‖ ≤ ∑ b ∈ S, cd1 b i * dv b) ∧
  (∀ x, ‖ah π' (eAccU c x) - ahH P' πH x‖ ≤ (∑ b ∈ S, cr1 b x * dv b) * Ms x) ∧
  (∀ i, i ∈ Weak.sel P Y.st →
    ‖RN P' Y'.st (lF P' Y') π' (eoU c.e i) - RH P' πH i‖ ≤ ∑ b ∈ S, cR1 b i * dv b)

/-- **The parameter part** (one state, two parameter records): the intermediate primitive `πH` at `P'` against
the first run's primitive `π` at `P`, both on the first state, per column (the one-pass sample sensitivity). -/
def ParPart (P' : Params) (π πH : I1WPass.Prim Y.st) {κ : Type} (S : Finset κ) (dv : κ → ℝ)
    (Ms : AccN P Y.st (lF P Y) → ℝ) (cd2 : κ → Y.st.ord.idx → ℝ)
    (cr2 : κ → AccN P Y.st (lF P Y) → ℝ) (cR2 : κ → Y.st.ord.idx → ℝ) : Prop :=
  (∀ i, i ∈ shortN P Y.st (lF P Y) → ‖πH.gd i - π.gd i‖ ≤ ∑ b ∈ S, cd2 b i * dv b) ∧
  (∀ x, ‖ahH P' πH x - ah π x‖ ≤ (∑ b ∈ S, cr2 b x * dv b) * Ms x) ∧
  (∀ i, i ∈ Weak.sel P Y.st →
    ‖RH P' πH i - RN P Y.st (lF P Y) π i‖ ≤ ∑ b ∈ S, cR2 b i * dv b)

/-- **`QPS2.PassMod` from the two parts** (`QFEcPassW.passMod_tri`): the columns are the sums of the columns
of the state part and of the parameter part; the sizes are named hypotheses. -/
theorem passMod_of_parts (c : PCtx P P' Y Y') (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st)
    (πH : I1WPass.Prim Y.st) {κ : Type} (S : Finset κ) (dv : κ → ℝ) (ua : κ → Y.st.aIdx → ℝ)
    (uo : κ → Y.st.ord.idx → ℝ) (upU : κ → Y.st.pend.idx → ℝ)
    (cd1 cd2 : κ → Y.st.ord.idx → ℝ) (cr1 cr2 : κ → AccN P Y.st (lF P Y) → ℝ)
    (cR1 cR2 : κ → Y.st.ord.idx → ℝ) (Sz : QPS2.PSz P Y)
    (hordN : ∀ i, ‖(Y'.st.ord.entry (eoU c.e i)).op‖ ≤ Sz.No i)
    (hpendN : ∀ q, ‖(Y'.st.pend.entry (epU c.e c.hne c.hne' q)).op‖ ≤ Sz.Np q)
    (hsplitN : ∀ i, i ∈ shortN P Y.st (lF P Y) → ‖π'.gd (eoU c.e i)‖ ≤ Sz.Nd i)
    (hmaj : ∀ x, ‖ah π x‖ ≤ Sz.Ms x) (hmaj' : ∀ x, ‖ah π' (eAccU c x)‖ ≤ Sz.Ms x)
    (hresN : ∀ i, i ∈ Weak.sel P Y.st → ‖RN P' Y'.st (lF P' Y') π' (eoU c.e i)‖ ≤ Sz.NR i)
    (hst : StPart c π' πH S dv Sz.Ms cd1 cr1 cR1) (hpar : ParPart P' π πH S dv Sz.Ms cd2 cr2 cR2) :
    QPS2.PassMod c π π'
      ((QPS2.PCol.lin S dv (QFEcPassW.colU ua uo upU (fun b i => cd1 b i + cd2 b i)
        (fun b x => cr1 b x + cr2 b x) (fun b i => cR1 b i + cR2 b i))).bds Sz) := by
  have hadd : ∀ (f g : κ → ℝ), ∑ b ∈ S, f b * dv b + ∑ b ∈ S, g b * dv b =
      ∑ b ∈ S, (f b + g b) * dv b := fun f g => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  exact QFEcPassW.passMod_tri c π π' _ (fun i => πH.gd i) (ahH P' πH) (RH P' πH)
    (fun i => ∑ b ∈ S, cd1 b i * dv b) (fun i => ∑ b ∈ S, cd2 b i * dv b)
    (fun i => ∑ b ∈ S, cR1 b i * dv b) (fun i => ∑ b ∈ S, cR2 b i * dv b)
    (fun x => ∑ b ∈ S, cr1 b x * dv b) (fun x => ∑ b ∈ S, cr2 b x * dv b)
    hordN hpendN hsplitN hmaj hmaj' hresN hst.1 hpar.1
    (fun i => le_of_eq (hadd (fun b => cd1 b i) (fun b => cd2 b i))) hst.2.1 hpar.2.1
    (fun x => le_of_eq (hadd (fun b => cr1 b x) (fun b => cr2 b x))) hst.2.2 hpar.2.2
    (fun i => le_of_eq (hadd (fun b => cR1 b i) (fun b => cR2 b i)))

end Parts

/-- **The hybrid primitive of a two-run at clock `j`**: the SECOND run's split parameters, parameters,
register and gates at the FIRST run's state. -/
def piH (T : TwoRun L) (j : ℕ) : I1WPass.Prim (T.rA j).Y.st :=
  I1WTRun.compPrimT T.par' T.W'.P (T.rB j).F (T.rB j).gt (T.rA j).Y.st

/-- **`QPS2.PassMod` of a clock of a two-run from its state part and its parameter part** through the hybrid
primitive `piH`. -/
theorem passMod_two (T : TwoRun L) {N : ℕ} (ok : T.OK N) (j : ℕ) (hj : j < N)
    (e : LocIso (UL L) (T.rA j).Y (T.rB j).Y) {κ : Type} (S : Finset κ) (dv : κ → ℝ)
    (ua : κ → (T.rA j).Y.st.aIdx → ℝ) (uo : κ → (T.rA j).Y.st.ord.idx → ℝ)
    (upU : κ → (T.rA j).Y.st.pend.idx → ℝ) (cd1 cd2 : κ → (T.rA j).Y.st.ord.idx → ℝ)
    (cr1 cr2 : κ → AccN T.W.P (T.rA j).Y.st (lF T.W.P (T.rA j).Y) → ℝ)
    (cR1 cR2 : κ → (T.rA j).Y.st.ord.idx → ℝ) (Sz : QPS2.PSz T.W.P (T.rA j).Y)
    (hordN : ∀ i, ‖((T.rB j).Y.st.ord.entry (eoU e i)).op‖ ≤ Sz.No i)
    (hpendN : ∀ q, ‖((T.rB j).Y.st.pend.entry (epU e (ok.neA j hj) (ok.neB j hj) q)).op‖ ≤ Sz.Np q)
    (hsplitN : ∀ i, i ∈ shortN T.W.P (T.rA j).Y.st (lF T.W.P (T.rA j).Y) →
      ‖(T.πB j).gd (eoU e i)‖ ≤ Sz.Nd i)
    (hmaj : ∀ x, ‖ah (T.πA j) x‖ ≤ Sz.Ms x)
    (hmaj' : ∀ x, ‖ah (T.πB j) (eAccU (TwoRun.ctx ok j hj e) x)‖ ≤ Sz.Ms x)
    (hresN : ∀ i, i ∈ Weak.sel T.W.P (T.rA j).Y.st →
      ‖RN T.W'.P (T.rB j).Y.st (lF T.W'.P (T.rB j).Y) (T.πB j) (eoU e i)‖ ≤ Sz.NR i)
    (hst : StPart (TwoRun.ctx ok j hj e) (T.πB j) (piH T j) S dv Sz.Ms cd1 cr1 cR1)
    (hpar : ParPart T.W'.P (T.πA j) (piH T j) S dv Sz.Ms cd2 cr2 cR2) :
    QPS2.PassMod (TwoRun.ctx ok j hj e) (T.πA j) (T.πB j)
      ((QPS2.PCol.lin S dv (QFEcPassW.colU ua uo upU (fun b i => cd1 b i + cd2 b i)
        (fun b x => cr1 b x + cr2 b x) (fun b i => cR1 b i + cR2 b i))).bds Sz) :=
  passMod_of_parts (TwoRun.ctx ok j hj e) (T.πA j) (T.πB j) (piH T j) S dv ua uo upU cd1 cd2 cr1 cr2
    cR1 cR2 Sz hordN hpendN hsplitN hmaj hmaj' hresN hst hpar

/-! ## 7. The extent condition at a read set (definition only) -/

/-- **The extent condition at the profile floor of a read set** (definition; nothing is proved about it for a
run). `rd x`: the sites the capped shell `x` reads (the supports of the atoms and records it meets, the
sample coordinates of its window box and of the gates of its cores). With the shell's profile value the least
value of `ψ` on `rd x`, `WExt` says: for every word and every letter `x` of it, every site `y` the shell reads
has `ψ(anchor of the seed) ≤ ψ y + (grade of the word − p_x)`. -/
def ExtRd (P : Params) (Y : GState L) (ψ : Fin L → ℝ) (rd : AccN P Y.st (lF P Y) → Finset (Fin L)) :
    Prop :=
  WExt P Y ψ (fun x => QRS4C.sFloor ψ (rd x))

end QFEcMod
