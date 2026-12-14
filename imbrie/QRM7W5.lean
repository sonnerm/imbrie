import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QPBXTCCls
import imbrie.QUY1Pack

/-! # QRM7W5 · M7 W5: core separation (`CoreSepR`), located and reduced

Round of 2026-12-09 (second M7 round). Log: `QR_M7_log.md` §11. New file.

**Located.** The counting half of CP2-B (2.2) is proved: `QUY1Pack.pack_sum` (layer cake + `Σ t^{−p} ≤ p/(p−1)`),
used by `QUY1Budget.preb_sum` and `QUY1Iface.PackIn`. `CountAnchor`, `EndpointPivot*` and M9's `TagSumW` are not
this lemma (`TagSumW` bounds the Hall owners' tags, not root-cell cores). The geometric half (the separation count
`N(t) ≤ 1 + (R′/A) t^{−p}` and `R′ ≤ C_R n`) is a hypothesis everywhere in the tree (`QUY1Iface.PackIn`).

**Re-frozen 2026-12-09 (clip-to-Λ, Michael):** `CoreSepB` takes the lattice size `L`, and clause 3 (one root cell for
all cell sites of a birth) is stated only for sites `y < L` (`rootCell x = 0` for `x ≥ L`).

**Proved here.**
* `w5_sum_min`: separation for tags `M` gives `Σ_P min(n, M_P) ≤ n + c·p/(p−1)`, with no bound on the largest tag
  (the n-truncated form W6 uses; the paper's `Σ_{P≠P_max} M_P ≤ C_lc R′/A` plus the largest capped at `n`).
* `CoreSepB` (one shell's body) and the frozen run leaf `CoreSepR`; `coreSepR_sum`:
  `Σ_P min(n, M_P) ≤ (1 + p/(p−1)·C_R/A) n`, every birth of `histF` in one root cell `P ∈ Pc` with `tg b ≤ M_P`.
* `coreSepB_nil`: the body is satisfiable (empty history); `coreSepB_one`: and for any history whose births all
  lie in one root cell (a single core needs no separation).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cover

namespace QRM7

open PX.FH QPBXTCCls

/-! ## 1. The truncated packing sum -/

/-- **The n-truncated core sum**: from the separation count for the tags `M`,
`Σ_P min(n, M_P) ≤ n + c · p/(p − 1)` (no bound on the largest tag needed). -/
theorem w5_sum_min (Pc : Finset ℕ) (M : ℕ → ℕ) (n : ℕ) {p c : ℝ} (hp : 1 < p) (hc : 0 ≤ c)
    (hsep : ∀ t : ℕ, 1 ≤ t → ((Pc.filter fun P => t ≤ M P).card : ℝ) ≤ 1 + c * (t : ℝ) ^ (-p)) :
    ∑ P ∈ Pc, (min n (M P) : ℝ) ≤ n + c * (p / (p - 1)) := by
  have hsep' : ∀ t : ℕ, 1 ≤ t →
      ((Pc.filter fun P => t ≤ min n (M P)).card : ℝ) ≤ 1 + c * (t : ℝ) ^ (-p) := by
    intro t ht
    refine le_trans ?_ (hsep t ht)
    exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ fun P _ h => le_trans h (min_le_right _ _))
  have h := QUY1Pack.pack_sum Pc (fun P => min n (M P)) n hp hc (fun P _ => min_le_left _ _) hsep'
  push_cast at h
  exact h

/-! ## 2. The frozen leaf -/

/-- **Core separation at one shell** (CP2-B (2.1)–(2.2)): root cells `Pc`, a root cell `cb b` for every birth of
the history `H` (all its cell sites lie in it: cells only coarsen), owner tags `M` with `tg b ≤ M_{cb b}`, and the
separation count `N(t) ≤ 1 + (R′/A) t^{−p}` with `0 ≤ R′ ≤ C_R n`. -/
def CoreSepB (L : ℕ) (H : List PX.FH.BirthRec) (ρ : ℕ → ℕ) (tg : PX.FH.BirthRec → ℕ) (n : ℕ) (A p CR : ℝ) : Prop :=
  ∃ (Pc : Finset ℕ) (cb : PX.FH.BirthRec → ℕ) (M : ℕ → ℕ) (R' : ℝ), 0 ≤ R' ∧ R' ≤ CR * n ∧
    (∀ b ∈ H, cb b ∈ Pc ∧ tg b ≤ M (cb b) ∧ ∀ y : ℤ, InCell b y → y < (L : ℤ) → ρ y.toNat = cb b) ∧
    ∀ t : ℕ, 1 ≤ t → ((Pc.filter fun P => t ≤ M P).card : ℝ) ≤ 1 + R' / A * (t : ℝ) ^ (-p)

variable (F : RuleFam) (γ : ℝ)

/-- **CORE-SEP (frozen; M7 W5)**: at every capped shell, the births of the local history `histF`, grouped by
root cell, satisfy `CoreSepB` with tags `tgF` and `n` = the principal's grade. -/
def CoreSepR (A p CR : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      CoreSepB L (histF F γ L ω j i) (QUY1Tree.rootCell (St F γ ω L j)) (tgF F γ) (grade F γ ω L j i) A p CR

variable {F γ}

/-- **The consumer form**: at a capped shell, root cells `Pc` holding every birth with `tg b ≤ M_P`, and
`Σ_P min(n, M_P) ≤ (1 + p/(p−1)·C_R/A) n`. -/
theorem coreSepB_sum {L : ℕ} {H : List PX.FH.BirthRec} {ρ : ℕ → ℕ} {tg : PX.FH.BirthRec → ℕ} {n : ℕ} {A p CR : ℝ}
    (hp : 1 < p) (hA : 0 < A) (h : CoreSepB L H ρ tg n A p CR) :
    ∃ (Pc : Finset ℕ) (cb : PX.FH.BirthRec → ℕ) (M : ℕ → ℕ),
      (∀ b ∈ H, cb b ∈ Pc ∧ tg b ≤ M (cb b) ∧ ∀ y : ℤ, InCell b y → y < (L : ℤ) → ρ y.toNat = cb b) ∧
      ∑ P ∈ Pc, (min n (M P) : ℝ) ≤ (1 + p / (p - 1) * CR / A) * n := by
  obtain ⟨Pc, cb, M, R', hR0, hRn, hb, hsep⟩ := h
  refine ⟨Pc, cb, M, hb, ?_⟩
  have hc : 0 ≤ R' / A := div_nonneg hR0 hA.le
  have h1 := w5_sum_min Pc M n hp hc hsep
  have hp1 : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  have h2 : R' / A * (p / (p - 1)) ≤ CR * n / A * (p / (p - 1)) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hRn hA.le) hp1.le
  have e : (1 + p / (p - 1) * CR / A) * (n : ℝ) = n + CR * n / A * (p / (p - 1)) := by
    field_simp
  rw [e]
  linarith

theorem coreSepR_sum {A p CR : ℝ} (hp : 1 < p) (hA : 0 < A) (h : CoreSepR F γ A p CR) {L : ℕ} {ω : Disorder}
    {j : ℕ} {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t) :
    ∃ (Pc : Finset ℕ) (cb : PX.FH.BirthRec → ℕ) (M : ℕ → ℕ),
      (∀ b ∈ histF F γ L ω j i, cb b ∈ Pc ∧ tgF F γ b ≤ M (cb b) ∧
        ∀ y : ℤ, InCell b y → y < (L : ℤ) → QUY1Tree.rootCell (St F γ ω L j) y.toNat = cb b) ∧
      ∑ P ∈ Pc, (min (grade F γ ω L j i) (M P) : ℝ) ≤ (1 + p / (p - 1) * CR / A) * grade F γ ω L j i :=
  coreSepB_sum hp hA (h L ω j i t hf)

/-! ## 3. Satisfiability -/

/-- The body holds at the empty history. -/
theorem coreSepB_nil (L : ℕ) (ρ : ℕ → ℕ) (tg : PX.FH.BirthRec → ℕ) (n : ℕ) {A p CR : ℝ} (hCR : 0 ≤ CR) :
    CoreSepB L [] ρ tg n A p CR :=
  ⟨∅, fun _ => 0, fun _ => 0, 0, le_rfl, mul_nonneg hCR (Nat.cast_nonneg _), by simp,
    fun t _ => by simp⟩

/-- The body holds at any history whose births all lie in one root cell `P` (one core: `N(t) ≤ 1`). -/
theorem coreSepB_one (L : ℕ) (H : List PX.FH.BirthRec) (ρ : ℕ → ℕ) (tg : PX.FH.BirthRec → ℕ) (n P : ℕ) {A p CR : ℝ}
    (hCR : 0 ≤ CR) (hP : ∀ b ∈ H, ∀ y : ℤ, InCell b y → y < (L : ℤ) → ρ y.toNat = P) :
    CoreSepB L H ρ tg n A p CR := by
  refine ⟨{P}, fun _ => P, fun _ => (H.map tg).sum, 0, le_rfl, mul_nonneg hCR (Nat.cast_nonneg _),
    fun b hb => ⟨Finset.mem_singleton_self P, List.le_sum_of_mem (List.mem_map_of_mem hb), fun y hy hyL => hP b hb y hy hyL⟩,
    fun t _ => ?_⟩
  have : ((({P} : Finset ℕ).filter fun Q => t ≤ (H.map tg).sum).card : ℝ) ≤ 1 := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_singleton P).le
  simp only [zero_div, zero_mul, add_zero]
  exact this

end QRM7
