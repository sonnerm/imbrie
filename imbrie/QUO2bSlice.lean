import imbrie.QUO2bAlign
import imbrie.QPDFull
import imbrie.QUGaugeBorel

/-! # QUO2bSlice · the aligned provider on a birth (controlled form), tables, gauge, P6 per birth

Round of 2026-12-07 20:00, item 2, row `QUO2b`. Log: `QU_O2B_log.md`. Matrix level:
`QUO2bAlign.lean`.

* `rotAc Q ref K`: per slice `e` of the birth matrix `K` on `Q = clip B`, `rotA (slice ref e)
  (slice K e)`, glued as a controlled unitary (the shape of `I1OpStep.sRot`); `provA P ref`: the
  provider in the shape of DR-O2's run copy (`ℕ → PP.Iv → PP.Iv → GState L → U`).
* **Recovery (P3a), exact**: `rotAc_rotF` (`rotAc Q (rotF Q K) K = rotF Q K` for every `K`; `D = Dfull`),
  `provA_self` (at the run's own `sRot` with `Dfull`, the provider returns it), `rotAc_rule`,
  `provA_self_rule` (any canonical rule, Hermitian slices).
* **Tables (P3b)**: `canonTab` (the frame-free table: diagonal of the slices' eigenvalues);
  `table_rotAc` (any reference) and `table_rotF`: the aligned provider and the run write the SAME
  canonical table (birth matrix acting inside `Q`, Hermitian slices).
* **Gauge (P3b)**: `rotAc_gauge`: slices with simple spectrum, a phase-conjugate `p H p*`, any
  reference: `rotAc Q ref (p H p*) = q · rotF Q H · p*` for a diagonal phase `q` of the volume, the
  hypothesis shape of `QPGauge.conj_gauge`, `conj_gauge_diag`, `ftab_gauge`.
* Norms: `norm_join_le` (a block-diagonal operator has operator norm at most its largest block),
  `norm_slice_le` (a slice is a compression), `join_sub`, `slice_sub`.
* **`endpoint_ctrl` (P6 at a birth)**: base birth matrix `K` with Hermitian slices, all gaps `≥ 2g`,
  reference slices canonical for them; moved matrix `K'` with Hermitian slices:
  `‖rotAc Q ref K' − ref‖ ≤ 2 √N ‖K' − K‖ / g`, `N = 2^{|Q|}` (operator norm on the volume; the
  maximum over contexts costs nothing, `norm_join_le`).
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Matrix

namespace QUO2b

open ImbrieModel QPDFull QUGaugeBorel

/-! ## 1. The provider on a birth (controlled form) -/

section Ctrl
variable {L : ℕ}

/-- **The aligned provider on a birth** (the controlled form of `I1OpStep.sRot`): per slice `e` of
the birth matrix `K` on `Q`, `rotA` with the reference slice `slice Q ref e`. -/
def rotAc (Q : Finset (Fin L)) (ref : unitaryGroup (MBL.Config L) ℂ) (K : MBL.Op L) :
    unitaryGroup (MBL.Config L) ℂ :=
  BHFibers.controlled Q fun e =>
    ⟨rotA (BHFibers.slice Q ref.val e) (BHFibers.slice Q K e), rotA_mem _ _⟩

/-- **The provider** in the shape of DR-O2's run copy (`R : ℕ → PP.Iv → PP.Iv → GState L → U`,
clock `j`, `C`, `B`, intermediate state `Z`): reference rotations `ref j C B`, and the birth matrix
`RS.birthOp P Z C B` of the intermediate state. -/
def provA (P : PX.Params) (ref : ℕ → PP.Iv → PP.Iv → unitaryGroup (MBL.Config L) ℂ) :
    ℕ → PP.Iv → PP.Iv → PX.PW.GState L → unitaryGroup (MBL.Config L) ℂ :=
  fun j C B Z => rotAc (PX.RS.clip L B) (ref j C B) (PX.RS.birthOp P Z C B)

theorem slice_join (Q : Finset (Fin L)) (A : BHFibers.Outside Q → BHFibers.Block Q)
    (e : BHFibers.Outside Q) : BHFibers.slice Q (BHFibers.join Q A) e = A e := by
  ext i j
  simp [BHFibers.slice, BHFibers.entry]

theorem slice_controlled (Q : Finset (Fin L))
    (U : BHFibers.Outside Q → unitaryGroup (BHFibers.Inside Q) ℂ) (e : BHFibers.Outside Q) :
    BHFibers.slice Q (BHFibers.controlled Q U).val e = (U e).val :=
  slice_join Q _ e

theorem controlled_congr (Q : Finset (Fin L))
    {U V : BHFibers.Outside Q → unitaryGroup (BHFibers.Inside Q) ℂ}
    (h : ∀ e, (U e).val = (V e).val) : BHFibers.controlled Q U = BHFibers.controlled Q V := by
  have : U = V := funext fun e => Subtype.ext (h e)
  rw [this]

/-- **Recovery at the run's own frames, exact** (`D = Dfull`; every birth matrix, no condition):
the aligned provider with the run's rotation as reference returns the run's rotation. -/
theorem rotAc_rotF (Q : Finset (Fin L)) (K : MBL.Op L) : rotAc Q (rotF Q K) K = rotF Q K := by
  unfold rotAc rotF
  refine controlled_congr Q fun e => ?_
  dsimp only
  rw [slice_controlled, Dfull_U]
  exact rotA_UFm _

/-- **P3a's provider identity**: at the run's own rotation (`sRot` with `D = Dfull`), the provider
returns it, exactly. -/
theorem provA_self (P : PX.Params) (ref : ℕ → PP.Iv → PP.Iv → unitaryGroup (MBL.Config L) ℂ)
    (j : ℕ) (C B : PP.Iv) (Z : PX.PW.GState L)
    (href : ref j C B = I1OpStep.sRot P (Dfull L) Z C B) :
    provA P ref j C B Z = I1OpStep.sRot P (Dfull L) Z C B := by
  unfold provA
  rw [href, sRot_Dfull]
  exact rotAc_rotF _ _

/-- The same for every canonical rule `D` (`QPGauge.Canon`), on Hermitian slices. -/
theorem rotAc_rule {D : PX.RS.Diag L} (hD : QPGauge.Canon D) (Q : Finset (Fin L)) (K : MBL.Op L)
    (hK : ∀ e, (BHFibers.slice Q K e).IsHermitian) :
    rotAc Q (BHFibers.controlled Q fun e => D.U Q (BHFibers.slice Q K e)) K =
      BHFibers.controlled Q fun e => D.U Q (BHFibers.slice Q K e) := by
  refine controlled_congr Q fun e => ?_
  show rotA (BHFibers.slice Q (BHFibers.controlled Q fun e => D.U Q (BHFibers.slice Q K e)).val e)
    (BHFibers.slice Q K e) = (D.U Q (BHFibers.slice Q K e)).val
  rw [slice_controlled]
  exact rotA_rule hD _ (hK e)

/-- The provider identity for a canonical rule. -/
theorem provA_self_rule {D : PX.RS.Diag L} (hD : QPGauge.Canon D) (P : PX.Params)
    (ref : ℕ → PP.Iv → PP.Iv → unitaryGroup (MBL.Config L) ℂ) (j : ℕ) (C B : PP.Iv)
    (Z : PX.PW.GState L) (href : ref j C B = I1OpStep.sRot P D Z C B)
    (hK : ∀ e, (BHFibers.slice (PX.RS.clip L B) (PX.RS.birthOp P Z C B) e).IsHermitian) :
    provA P ref j C B Z = I1OpStep.sRot P D Z C B := by
  unfold provA
  rw [href]
  exact rotAc_rule hD _ _ hK

end Ctrl

/-! ## 2. The canonical table and the gauge (what P3b needs) -/

section Table
variable {L : ℕ}

/-- **The canonical table** of a birth matrix on `Q`: the diagonal of the eigenvalues (Mathlib's
labelling) of each slice. Frame-free (`handoff_DRO2.md`, finding 2). -/
def canonTab (Q : Finset (Fin L)) (K : MBL.Op L) : MBL.Op L :=
  BHFibers.join Q fun e => diagonal (fun a => ((eig (BHFibers.slice Q K e) a : ℝ) : ℂ))

/-- Conjugating a birth matrix that acts inside `Q` by a block-diagonal matrix acts slice by
slice. -/
theorem conj_join (Q : Finset (Fin L)) (U : BHFibers.Outside Q → BHFibers.Block Q) (K : MBL.Op L)
    (hflip : BHFibers.flips K ⊆ Q) :
    BHFibers.join Q U * K * star (BHFibers.join Q U) =
      BHFibers.join Q (fun e => U e * BHFibers.slice Q K e * star (U e)) := by
  have hrec := BHFibers.recover K Q hflip
  calc BHFibers.join Q U * K * star (BHFibers.join Q U)
      = BHFibers.join Q U * BHFibers.join Q (BHFibers.slice Q K) * star (BHFibers.join Q U) := by
        rw [← hrec]
    _ = _ := by rw [BHFibers.star_join, ← BHFibers.mul_join, ← BHFibers.mul_join]

/-- **The table written by the aligned provider is the canonical table** (any reference), when the
birth matrix acts inside `Q` (`flips K ⊆ Q`) and its slices are Hermitian. -/
theorem table_rotAc (Q : Finset (Fin L)) (ref : unitaryGroup (MBL.Config L) ℂ) (K : MBL.Op L)
    (hflip : BHFibers.flips K ⊆ Q) (hK : ∀ e, (BHFibers.slice Q K e).IsHermitian) :
    (rotAc Q ref K).val * K * star (rotAc Q ref K).val = canonTab Q K := by
  show BHFibers.join Q (fun e => rotA (BHFibers.slice Q ref.val e) (BHFibers.slice Q K e)) * K *
    star (BHFibers.join Q (fun e => rotA (BHFibers.slice Q ref.val e) (BHFibers.slice Q K e))) = _
  rw [conj_join Q _ K hflip]
  unfold canonTab
  refine congrArg (BHFibers.join Q) (funext fun e => ?_)
  rw [rotA_canon (hK e), eig_of (hK e)]

/-- The run's own table (`rotF`, `D = Dfull`) is the same canonical table. -/
theorem table_rotF (Q : Finset (Fin L)) (K : MBL.Op L) (hflip : BHFibers.flips K ⊆ Q)
    (hK : ∀ e, (BHFibers.slice Q K e).IsHermitian) :
    (rotF Q K).val * K * star (rotF Q K).val = canonTab Q K := by
  rw [← rotAc_rotF Q K]
  exact table_rotAc Q _ K hflip hK

/-- **Gauge covariance of the provider at a birth** (what P3b's induction needs; the analogue of
`QPGauge.controlled_gauge` / `rotG_gauge` with the aligned provider in place of the second rule):
if the slices of `H` have simple spectrum, the aligned rotation of a phase-conjugate `p H p*` (any
reference) is the run's rotation `rotF Q H` up to diagonal phases on both sides. Then
`QPGauge.conj_gauge`, `conj_gauge_diag`, `ftab_gauge` apply verbatim. -/
theorem rotAc_gauge (Q : Finset (Fin L)) (ref : unitaryGroup (MBL.Config L) ℂ) (H : MBL.Op L)
    (p : QPGauge.Phase (MBL.Config L))
    (hsimp : ∀ e, ∃ h : (BHFibers.slice Q H e).IsHermitian, Function.Injective h.eigenvalues) :
    ∃ q : QPGauge.Phase (MBL.Config L),
      (rotAc Q ref (QPGauge.cj p.U H)).val = q.U.val * (rotF Q H).val * star p.U.val := by
  have hb : ∀ e, ∃ q : QPGauge.Phase (BHFibers.Inside Q),
      rotA (BHFibers.slice Q ref.val e) (BHFibers.slice Q (QPGauge.cj p.U H) e) =
        q.U.val * UFm (BHFibers.slice Q H e) * star (p.restr Q e).U.val := by
    intro e
    obtain ⟨hh, hinj⟩ := hsimp e
    rw [QPGauge.slice_cj]
    exact rotA_conj hh hinj _ _
  choose q hq using hb
  refine ⟨QPGauge.Phase.glue Q q, ?_⟩
  have h1 : BHFibers.join Q (fun e => (q e).U.val) = (QPGauge.Phase.glue Q q).U.val := by
    rw [← QPGauge.join_phase (QPGauge.Phase.glue Q q) Q]
    simp only [QPGauge.Phase.restr_glue]
  have h2 : BHFibers.join Q (fun e => star (p.restr Q e).U.val) = star p.U.val := by
    rw [← QPGauge.Phase.inv_U, ← QPGauge.join_phase p.inv Q]
    refine congrArg (BHFibers.join Q) (funext fun e => ?_)
    rw [← QPGauge.Phase.restr_inv, QPGauge.Phase.inv_U]
  have hrot : (rotF Q H).val = BHFibers.join Q (fun e => UFm (BHFibers.slice Q H e)) := by
    unfold rotF BHFibers.controlled
    exact congrArg (BHFibers.join Q) (funext fun e => Dfull_U _)
  rw [hrot]
  show BHFibers.join Q (fun e =>
      rotA (BHFibers.slice Q ref.val e) (BHFibers.slice Q (QPGauge.cj p.U H) e)) = _
  rw [funext hq, BHFibers.mul_join, BHFibers.mul_join, h1, h2]

end Table

/-! ## 3. Operator norms of block-diagonal operators and of slices -/

section Norms
variable {L : ℕ}

theorem join_mulVec (Q : Finset (Fin L)) (A : BHFibers.Outside Q → BHFibers.Block Q)
    (v : MBL.Config L → ℂ) (i : BHFibers.Inside Q) (e : BHFibers.Outside Q) :
    (BHFibers.join Q A *ᵥ v) ((BHFibers.labels Q).symm (i, e)) =
      (A e *ᵥ fun j => v ((BHFibers.labels Q).symm (j, e))) i := by
  simp only [mulVec, dotProduct]
  rw [← Equiv.sum_comp (BHFibers.labels Q).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single e]
  · rw [BHFibers.entry]
    simp
  · intro f _ hf
    rw [BHFibers.entry]
    simp [Ne.symm hf]
  · simp

/-- **A block-diagonal operator has operator norm at most the largest block norm.** -/
theorem norm_join_le (Q : Finset (Fin L)) (A : BHFibers.Outside Q → BHFibers.Block Q) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ e, ‖A e‖ ≤ M) : ‖BHFibers.join Q A‖ ≤ M := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Matrix.ofLp_toEuclideanCLM]
  rw [← Equiv.sum_comp (BHFibers.labels Q).symm (fun x => ‖(BHFibers.join Q A *ᵥ v.ofLp) x‖ ^ 2),
    ← Equiv.sum_comp (BHFibers.labels Q).symm (fun x => ‖v.ofLp x‖ ^ 2),
    Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm,
    Finset.sum_comm (f := fun i e => ‖v.ofLp ((BHFibers.labels Q).symm (i, e))‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  simp only [join_mulVec]
  calc ∑ i, ‖(A e *ᵥ fun j => v.ofLp ((BHFibers.labels Q).symm (j, e))) i‖ ^ 2
      ≤ ‖A e‖ ^ 2 * ∑ i, ‖v.ofLp ((BHFibers.labels Q).symm (i, e))‖ ^ 2 := sum_sq_mulVec_le _ _
    _ ≤ M ^ 2 * ∑ i, ‖v.ofLp ((BHFibers.labels Q).symm (i, e))‖ ^ 2 := by
        gcongr
        exact h e

theorem slice_sub (Q : Finset (Fin L)) (H H' : MBL.Op L) (e : BHFibers.Outside Q) :
    BHFibers.slice Q (H' - H) e = BHFibers.slice Q H' e - BHFibers.slice Q H e := by
  ext i j
  simp [BHFibers.slice]

theorem join_sub (Q : Finset (Fin L)) (A B : BHFibers.Outside Q → BHFibers.Block Q) :
    BHFibers.join Q A - BHFibers.join Q B = BHFibers.join Q (fun e => A e - B e) := by
  ext x y
  simp only [Matrix.sub_apply, BHFibers.entry]
  split_ifs <;> simp

/-- **A slice has operator norm at most that of the operator** (it is a compression). -/
theorem norm_slice_le (Q : Finset (Fin L)) (H : MBL.Op L) (e : BHFibers.Outside Q) :
    ‖BHFibers.slice Q H e‖ ≤ ‖H‖ := by
  rw [Matrix.cstar_norm_def (BHFibers.slice Q H e)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  set u : MBL.Config L → ℂ := fun x =>
    if (BHFibers.labels Q x).2 = e then v.ofLp (BHFibers.labels Q x).1 else 0 with hu
  have hun : ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (MBL.Config L))‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← Equiv.sum_comp (BHFibers.labels Q).symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single e]
    · simp [hu]
    · intro f _ hf
      simp [hu, hf]
    · simp
  have hsl : ∀ i, (BHFibers.slice Q H e *ᵥ v.ofLp) i =
      (H *ᵥ u) ((BHFibers.labels Q).symm (i, e)) := by
    intro i
    simp only [mulVec, dotProduct, BHFibers.slice, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp (BHFibers.labels Q).symm
      (fun y => H ((BHFibers.labels Q).symm (i, e)) y * u y), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single e]
    · simp [hu]
    · intro f _ hf
      simp [hu, hf]
    · simp
  have h1 : ‖Matrix.toEuclideanCLM (n := BHFibers.Inside Q) (𝕜 := ℂ) (BHFibers.slice Q H e) v‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (n := MBL.Config L) (𝕜 := ℂ) H (WithLp.toLp 2 u)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Matrix.ofLp_toEuclideanCLM]
    simp only [hsl]
    rw [← Equiv.sum_comp (BHFibers.labels Q).symm
      (fun x => ‖(H *ᵥ (WithLp.toLp 2 u : EuclideanSpace ℂ (MBL.Config L)).ofLp) x‖ ^ 2),
      Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    exact Finset.single_le_sum
      (f := fun f => ‖(H *ᵥ (WithLp.toLp 2 u : EuclideanSpace ℂ (MBL.Config L)).ofLp)
        ((BHFibers.labels Q).symm (i, f))‖ ^ 2) (fun f _ => by positivity) (Finset.mem_univ e)
  have h2 : ‖Matrix.toEuclideanCLM (n := MBL.Config L) (𝕜 := ℂ) H (WithLp.toLp 2 u)‖ ≤
      ‖H‖ * ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (MBL.Config L))‖ := by
    rw [Matrix.cstar_norm_def H]
    exact ContinuousLinearMap.le_opNorm _ _
  have hn : ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (MBL.Config L))‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact hun
  rw [hn] at h2
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc _ ≤ ‖Matrix.toEuclideanCLM (n := MBL.Config L) (𝕜 := ℂ) H (WithLp.toLp 2 u)‖ ^ 2 := h1
    _ ≤ (‖H‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2

end Norms

/-! ## 4. P6 at a birth (controlled form) -/

section EndCtrl
variable {L : ℕ}

theorem rotAc_sub (Q : Finset (Fin L)) (U : BHFibers.Outside Q → unitaryGroup (BHFibers.Inside Q) ℂ)
    (K' : MBL.Op L) :
    (rotAc Q (BHFibers.controlled Q U) K').val - (BHFibers.controlled Q U).val =
      BHFibers.join Q (fun e => rotA (U e).val (BHFibers.slice Q K' e) - (U e).val) := by
  show BHFibers.join Q (fun e => rotA (BHFibers.slice Q (BHFibers.controlled Q U).val e)
      (BHFibers.slice Q K' e)) - BHFibers.join Q (fun e => (U e).val) = _
  rw [join_sub]
  refine congrArg (BHFibers.join Q) (funext fun e => ?_)
  rw [slice_controlled]

/-- **P6 at a birth, controlled form.** `K` (the birth matrix at the base point) has Hermitian slices
with every gap `≥ 2g > 0`; the reference is a controlled unitary whose slices are canonical for the
slices of `K` (the run's own rotation `sRot` with a canonical rule); `K'` (the birth matrix of the
aligned run at the moved point) has Hermitian slices. Then
`‖rotAc Q ref K' − ref‖ ≤ 2 √N ‖K' − K‖ / g` in operator norm, `N = 2^{|Q|}` the size of a slice.
(`rotAc Q ref K = ref` exactly: `rotAc_rule`.) -/
theorem endpoint_ctrl {Q : Finset (Fin L)} {K K' : MBL.Op L}
    (U : BHFibers.Outside Q → unitaryGroup (BHFibers.Inside Q) ℂ)
    (hK : ∀ e, (BHFibers.slice Q K e).IsHermitian)
    (hc : ∀ e, (U e).val * BHFibers.slice Q K e * star (U e).val =
      diagonal (fun a => ((hK e).eigenvalues a : ℂ)))
    (hK' : ∀ e, (BHFibers.slice Q K' e).IsHermitian) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ e a b, a ≠ b → 2 * g ≤ |(hK e).eigenvalues a - (hK e).eigenvalues b|) :
    ‖(rotAc Q (BHFibers.controlled Q U) K').val - (BHFibers.controlled Q U).val‖ ≤
      2 * Real.sqrt (Fintype.card (BHFibers.Inside Q)) * ‖K' - K‖ / g := by
  rw [rotAc_sub]
  refine norm_join_le Q _ (by positivity) fun e => ?_
  calc ‖rotA (U e).val (BHFibers.slice Q K' e) - (U e).val‖
      ≤ 2 * Real.sqrt (Fintype.card (BHFibers.Inside Q)) *
          ‖BHFibers.slice Q K' e - BHFibers.slice Q K e‖ / g :=
        endpoint_gap (hK e) (hK' e) (U e).2 (hc e) hg (hgap e)
    _ ≤ 2 * Real.sqrt (Fintype.card (BHFibers.Inside Q)) * ‖K' - K‖ / g := by
        gcongr
        rw [← slice_sub]
        exact norm_slice_le Q (K' - K) e

end EndCtrl

end QUO2b
