import imbrie.CDCount
import imbrie.CDPrice
import imbrie.CertificateAssembly
import imbrie.CertificateTail

/-! # The assembled tail (paper E)

For a sample space with events `Ev : Key → Set Ω`, the machine runs on each sample with the
occurrence predicate `e ↦ ω ∈ Ev e`. `BigEv M Ev x R` is the set of samples for which **some**
run (every choice of tie-breaking, padding and active seeds; every number of stages) has an
operational root containing the site `x` of mass at least `R`. The union is bounded over the
deterministic, finite dictionary of witnesses of each weight (`count_witnesses`), never over
runs. No measurability is assumed: the bound is on the outer measure. -/

noncomputable section
namespace ImbrieModel.CD
open Finset Real ReserveFunction MeasureTheory

/-- Some run of the machine, at some stage, has a root containing `x` of mass at least `R`. -/
def BigEv (M : Params) {Ω : Type*} (Ev : Key → Set Ω) (x : ℤ) (R : ℝ) : Set Ω :=
  {ω | ∃ n st, Reachable M (fun e => ω ∈ Ev e) n st ∧
    ∃ r ∈ st.roots, r.lo ≤ x ∧ x ≤ r.hi ∧ R ≤ (r.mass : ℝ)}

theorem Params.Ecount_nonneg (M : Params) (hα : alpha M.p < 1 / 2) : 0 ≤ M.Ecount := by
  unfold Params.Ecount PR.CountRun.Ecert
  have h1 := M.Ecode_nonneg hα
  have h2 := M.Cs_nonneg
  have h3 : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
  have h4 : 0 ≤ log (PR.ownerBase ⌈M.H⌉₊ ⌈M.d⌉₊) :=
    log_nonneg (by
      unfold PR.ownerBase
      have : (1 : ℝ) ≤ 32 ^ (⌈M.d⌉₊ + 2 * ⌈M.H⌉₊ + 1) := one_le_pow₀ (by norm_num)
      linarith)
  have h5 : (0 : ℝ) ≤ ⌈M.Bc⌉₊ := Nat.cast_nonneg _
  have h6 : 0 ≤ (M.Ecode + M.Cs + log 2 + 1) * ⌈M.Bc⌉₊ :=
    mul_nonneg (by linarith) h5
  linarith

theorem Params.one_le_Bc (M : Params) : 1 ≤ M.Bc := by
  unfold Params.Bc
  have hA := M.A_pos'
  have hqm : 0 < M.qm := by linarith [M.hqm]
  have hp1 : 0 < M.p - 1 := by linarith [M.hp]
  have hG : 0 ≤ M.G := by linarith [M.hG]
  have : 0 ≤ M.G * (M.p / (M.p - 1)) * (M.d + 2 * M.H) / M.A :=
    div_nonneg (mul_nonneg (mul_nonneg hG (div_nonneg (by linarith [M.hp]) hp1.le))
      (by linarith [M.hd, M.H_nonneg])) hA.le
  have : 0 ≤ M.G / M.qm := div_nonneg hG hqm.le
  linarith

theorem Params.Bc_pos (M : Params) : 0 < M.Bc := by linarith [M.one_le_Bc]

/-- **The assembled tail (paper E).** Constants: `ζ = 1/α`, `δ = λ/2 - Ecount > 0`,
`C = 1/(1 - e^{-δ})`, `c = δ / (Bc (log(e+1) + Cs)^ζ)`. For every law with the product bound
over keys with pairwise disjoint boxes and single prices `e^{-λ a}`, `λ > 2 Ecount`, every site
`x` and `R ≥ 1`: `μ*(some run ever has a root ∋ x of mass ≥ R) ≤ C exp(-c log(e+R)^ζ)`. -/
theorem tail (M : Params) (hα : alpha M.p < 1 / 2) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Ev : Key → Set Ω) {lam : ℝ} (hlam : 2 * M.Ecount < lam)
    (indep : ∀ S : Finset Key, (∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → Disjoint (box e) (box e')) →
      μ (⋂ e ∈ S, Ev e) ≤ ∏ e ∈ S, μ (Ev e))
    (price : ∀ e, μ (Ev e) ≤ ENNReal.ofReal (exp (-lam * scale e)))
    (x : ℤ) {R : ℝ} (hR : 1 ≤ R) :
    μ (BigEv M Ev x R) ≤ ENNReal.ofReal
      (1 / (1 - exp (-(lam / 2 - M.Ecount))) *
        exp (-((lam / 2 - M.Ecount) / (M.Bc * (log (exp 1 + 1) + M.Cs) ^ (alpha M.p)⁻¹)) *
          log (exp 1 + R) ^ (alpha M.p)⁻¹)) := by
  classical
  have hE0 := M.Ecount_nonneg hα
  have hlam0 : 0 ≤ lam := by linarith
  let W : ℕ → Finset (Tree ID) := fun n => (witnesses_finite hα x n).toFinset
  have hmemW : ∀ n w, w ∈ W n ↔ Wit M w ∧ w.obj.lo ≤ x ∧ x ≤ w.obj.hi ∧ uweight w.tips = n :=
    fun n w => by simp [W]
  let n₀ : ℕ := ⌈(log (exp 1 + R) / (log (exp 1 + 1) + M.Cs)) ^ (alpha M.p)⁻¹ / M.Bc⌉₊
  refine CertificateAssembly.tail_of_certificates μ (κ := fun _ => Tree ID) W
    (fun _ w => ⋂ e ∈ owners w.tips, Ev e) (by linarith) ?_ ?_ M.Bc_pos M.Cs_nonneg hR n₀
    (Nat.le_ceil _) _ ?_
  · intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : W 0 = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro w hw
        obtain ⟨h, -, -, h0⟩ := (hmemW 0 w).mp hw
        have := h.one_le_N
        omega
      simp [this]
    · exact count_witnesses hα x hn (W n) (fun w hw => (hmemW n w).mp hw)
  · intro n w hw
    obtain ⟨h, -, -, hN⟩ := (hmemW n w).mp hw
    obtain ⟨col, hcol⟩ := h.colour
    have hp := witness_price μ Ev lam hlam0 indep price (owners w.tips) col hcol
    have hs : (∑ e ∈ owners w.tips, (scale e : ℝ)) = n := by
      rw [← hN]; unfold uweight; push_cast; rfl
    rwa [hs] at hp
  · intro ω hω
    obtain ⟨n, st, hrun, r, hr, hx1, hx2, hRm⟩ := hω
    obtain ⟨cert, hc⟩ := witness_of_reachable M _ hrun
    obtain ⟨hW, hS, hocc⟩ := hc r hr
    set w := Tree.prune (cert r)
    have hN1 := hW.one_le_N
    have hBN : (1 : ℝ) ≤ M.Bc * uweight w.tips := by
      have h1 := M.one_le_Bc
      have h2 : (1 : ℝ) ≤ uweight w.tips := by exact_mod_cast hN1
      nlinarith
    have hmass : R ≤ F M.p M.Arec M.Cs (M.Bc * uweight w.tips) := by
      have := hW.mass_le
      rw [hS.mass] at this
      linarith
    have lb := CertificateTail.weight_lower_bound M.hp (geometry_Arec_nonneg M.toGeometry)
      M.Cs_nonneg M.Bc_pos hBN hR hmass le_rfl
    have hn0 : n₀ ≤ uweight w.tips := Nat.ceil_le.mpr lb
    simp only [Set.mem_iUnion]
    refine ⟨uweight w.tips, hn0, w, (hmemW _ w).mpr ⟨hW, ?_, ?_, rfl⟩, ?_⟩
    · rw [hS.lo]; exact hx1
    · rw [hS.hi]; exact hx2
    · simp only [Set.mem_iInter]
      exact fun e he => hocc e he

end ImbrieModel.CD
