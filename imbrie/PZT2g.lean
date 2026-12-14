import imbrie.PZFourier
import imbrie.PXWeak

/-!
# PZ · Contraction checks and the three-resolvent bound `(T2g)` against `PXWeak`

Parts A, B and §275.3 of Brief CJ (`fables_opinion.md` §275):
* **Contraction checks (§275.3):**
  - `entry_norm_le`: `‖A u v‖ ≤ ‖A‖`.
  - `norm_antisym_le`: `‖PX.antisym A‖ ≤ ‖A‖` on `Op L`.
* **Resolvent count per constructor (`ShellIx.res`):**
  `base ↦ 1`, `oneL / oneR / mixD ↦ 2` (note `mixD` is a four-context mixed shell with one
  connector and two resolvents), `mixBC / mixBE ↦ 3`.
* **Sharp per-constructor bounds and `(T2g)` (`T2g_general`, `T2g_zpow`, `T2g`):**
  Proved for **every** state `X : PX.State L`, **every** `i : X.ord.idx`, **every**
  `t : PX.ShellIx X.aIdx`, and **every** `δ > 0`, with **zero hypotheses on `X`**
  (`PX.Transfer.atomOf` already projects each `(X.atom j).op` onto the real part of its diagonal,
  bounded pointwise by `‖(X.atom j).op‖`).
-/

noncomputable section

open MBL Matrix
open scoped Classical Matrix.Norms.L2Operator

namespace PZ

open ImbrieModel.Birth.Stage ImbrieModel.RecordStage

/-! ## 1. Operator-norm bounds (`entry_norm_le`, `antisym`) -/

/-- Every matrix entry is bounded in modulus by the `L²` operator norm. -/
theorem entry_norm_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℂ) (u v : κ) : ‖A u v‖ ≤ ‖A‖ := by
  let e := EuclideanSpace.single v (1 : ℂ)
  simpa [e] using (PiLp.norm_apply_le ((EuclideanSpace.equiv _ ℂ).symm (A.mulVec e)) u).trans
    (Matrix.l2_opNorm_mulVec A e)

/-- `PX.antisym A = (A - Aᴴ)/2` is a contraction in operator norm on `Op L`. -/
theorem norm_antisym_le {L : ℕ} (A : Op L) : ‖PX.antisym A‖ ≤ ‖A‖ := by
  unfold PX.antisym
  rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have h1 := norm_sub_le A Aᴴ
  have h2 : ‖Aᴴ‖ = ‖A‖ := Matrix.l2_opNorm_conjTranspose A
  linarith

/-! ## 2. Number of resolvents per shell constructor (`ShellIx.res`) -/

namespace ShellIx

/-- Number of resolvents `r(t) ∈ {1, 2, 3}` of a shell index `t`:
`1` for `base`, `2` for `oneL`, `oneR`, and the single-connector mixed shell `mixD`, and `3` for
the two-connector mixed shells `mixBC`, `mixBE`. -/
def res {ι : Type} : PX.ShellIx ι → ℕ
  | .base => 1
  | .oneL _ _ => 2
  | .oneR _ _ => 2
  | .mixD _ _ _ => 2
  | .mixBC _ _ _ _ => 3
  | .mixBE _ _ _ _ => 3

@[simp] theorem res_base {ι : Type} : res (PX.ShellIx.base : PX.ShellIx ι) = 1 := rfl
@[simp] theorem res_oneL {ι : Type} (l : ℕ) (j : ι) : res (.oneL l j) = 2 := rfl
@[simp] theorem res_oneR {ι : Type} (r : ℕ) (j : ι) : res (.oneR r j) = 2 := rfl
@[simp] theorem res_mixD {ι : Type} (l r : ℕ) (j : ι) : res (.mixD l r j) = 2 := rfl
@[simp] theorem res_mixBC {ι : Type} (l r : ℕ) (j k : ι) : res (.mixBC l r j k) = 3 := rfl
@[simp] theorem res_mixBE {ι : Type} (l r : ℕ) (j k : ι) : res (.mixBE l r j k) = 3 := rfl

theorem res_le_three {ι : Type} (t : PX.ShellIx ι) : res t ≤ 3 := by
  cases t <;> simp [res]

end ShellIx

/-! ## 3. The shell operator at general threshold `δ` and `(T2g)` -/

/-- The shell operator `A_t` of `PX.Weak.A` at an arbitrary cutoff `χ` and threshold `δ`. -/
def Ad {L : ℕ} (χ : Cutoff) (δ : ℝ) (X : PX.State L) (i : X.ord.idx) (t : PX.ShellIx X.aIdx) :
    Op L :=
  PX.antisym (PX.Transfer.pull X.part
    (t.pv (PX.Weak.frame X i) (χ.fδ δ) (PX.Transfer.lift X.part (PX.Weak.goff X i))))

/-- Specialization to the window `δ = PX.Weak.win P X i` (decision T; `= P.δ (X.ord.entry i).grade`
with the default `rq`) is `PX.Weak.A P X i t` when the window is nonzero (at a zero window the
rule's `f_0 = 1/x` is not `Cutoff.fδ 0`). -/
theorem Ad_eq_A {L : ℕ} (P : PX.Params) (X : PX.State L) (i : X.ord.idx)
    (t : PX.ShellIx X.aIdx) (hw : PX.Weak.win P X i ≠ 0) :
    Ad P.χ (PX.Weak.win P X i) X i t = PX.Weak.A P X i t := by
  unfold Ad PX.Weak.A
  rw [PX.Weak.fd_of_ne P X hw]

section ShellBounds

variable {L : ℕ} (χ : Cutoff) {δ : ℝ} (X : PX.State L) (i : X.ord.idx)

/-- Real diagonal value of atom `j` read in reset context `(l, r)` on `Config L`. -/
def aVal (j : X.aIdx) (l r : ℕ) (u : Config L) : ℝ :=
  ((PX.Weak.frame X i).atom j).val
    ((PX.Weak.frame X i).ev ((PX.Weak.frame X i).win l r) (PX.Transfer.enc X.part u))

/-- Total reset reference energy in context `(l, r)` on `Config L`. -/
def gVal (l r : ℕ) (u : Config L) : ℝ :=
  (PX.Weak.frame X i).E
    ((PX.Weak.frame X i).ev ((PX.Weak.frame X i).win l r) (PX.Transfer.enc X.part u))

lemma abs_aVal_le (j : X.aIdx) (l r : ℕ) (u : Config L) :
    |aVal X i j l r u| ≤ ‖(X.atom j).op‖ := by
  dsimp only [aVal, PX.Weak.frame, PX.State.pvFrame, PX.Transfer.atomOf]
  exact (Complex.abs_re_le_norm _).trans (entry_norm_le (X.atom j).op _ _)

lemma Δ_enc (j : X.aIdx) (l r : ℕ) (u v : Config L) :
    (PX.Weak.frame X i).Δ j l r (PX.Transfer.enc X.part u) (PX.Transfer.enc X.part v) =
      aVal X i j l r u - aVal X i j l r v := rfl

lemma gap_enc (l r : ℕ) (u v : Config L) :
    (PX.Weak.frame X i).gap l r (PX.Transfer.enc X.part u) (PX.Transfer.enc X.part v) =
      gVal X i l r u - gVal X i l r v := by
  simp only [PV.Frame.gap, Δ_enc, gVal, PV.Frame.E, Finset.sum_sub_distrib, aVal]

/-- Endpoint energy increments of atom `j` on single configurations `u : Config L`. -/
def dbVal (j : X.aIdx) (l r : ℕ) (u : Config L) : ℝ := aVal X i j l (r + 1) u - aVal X i j l r u
def deVal (j : X.aIdx) (l r : ℕ) (u : Config L) : ℝ := aVal X i j (l + 1) r u - aVal X i j l r u
def dcVal (j : X.aIdx) (l r : ℕ) (u : Config L) : ℝ := deVal X i j l (r + 1) u
def ddVal (j : X.aIdx) (l r : ℕ) (u : Config L) : ℝ :=
  aVal X i j (l + 1) (r + 1) u - aVal X i j (l + 1) r u - aVal X i j l (r + 1) u + aVal X i j l r u

lemma abs_dbVal_le (j : X.aIdx) (l r : ℕ) (u : Config L) :
    |dbVal X i j l r u| ≤ 2 * ‖(X.atom j).op‖ := by
  have h1 := abs_aVal_le X i j l (r + 1) u
  have h2 := abs_aVal_le X i j l r u
  have hsub := abs_sub (aVal X i j l (r + 1) u) (aVal X i j l r u)
  dsimp only [dbVal]; linarith

lemma abs_deVal_le (j : X.aIdx) (l r : ℕ) (u : Config L) :
    |deVal X i j l r u| ≤ 2 * ‖(X.atom j).op‖ := by
  have h1 := abs_aVal_le X i j (l + 1) r u
  have h2 := abs_aVal_le X i j l r u
  have hsub := abs_sub (aVal X i j (l + 1) r u) (aVal X i j l r u)
  dsimp only [deVal]; linarith

lemma abs_dcVal_le (j : X.aIdx) (l r : ℕ) (u : Config L) :
    |dcVal X i j l r u| ≤ 2 * ‖(X.atom j).op‖ :=
  abs_deVal_le X i j l (r + 1) u

lemma abs_ddVal_le (j : X.aIdx) (l r : ℕ) (u : Config L) :
    |ddVal X i j l r u| ≤ 4 * ‖(X.atom j).op‖ := by
  have h00 := abs_aVal_le X i j l r u
  have h01 := abs_aVal_le X i j l (r + 1) u
  have h10 := abs_aVal_le X i j (l + 1) r u
  have h11 := abs_aVal_le X i j (l + 1) (r + 1) u
  have ha := abs_add_le
    (aVal X i j (l + 1) (r + 1) u - aVal X i j (l + 1) r u - aVal X i j l (r + 1) u)
    (aVal X i j l r u)
  have hb := abs_sub (aVal X i j (l + 1) (r + 1) u - aVal X i j (l + 1) r u) (aVal X i j l (r + 1) u)
  have hc := abs_sub (aVal X i j (l + 1) (r + 1) u) (aVal X i j (l + 1) r u)
  dsimp only [ddVal]; linarith

lemma bI_enc (j : X.aIdx) (l r : ℕ) (u v : Config L) :
    (PX.Weak.frame X i).bI j l r (PX.Transfer.enc X.part u) (PX.Transfer.enc X.part v) =
      dbVal X i j l r u - dbVal X i j l r v := by
  simp only [PV.Frame.bI, Δ_enc, dbVal]; ring

lemma eI_enc (j : X.aIdx) (l r : ℕ) (u v : Config L) :
    (PX.Weak.frame X i).eI j l r (PX.Transfer.enc X.part u) (PX.Transfer.enc X.part v) =
      deVal X i j l r u - deVal X i j l r v := by
  simp only [PV.Frame.eI, Δ_enc, deVal]; ring

lemma cI_enc (j : X.aIdx) (l r : ℕ) (u v : Config L) :
    (PX.Weak.frame X i).cI j l r (PX.Transfer.enc X.part u) (PX.Transfer.enc X.part v) =
      dcVal X i j l r u - dcVal X i j l r v := by
  simp only [PV.Frame.cI, eI_enc, dcVal]

lemma dI_enc (j : X.aIdx) (l r : ℕ) (u v : Config L) :
    (PX.Weak.frame X i).dI j l r (PX.Transfer.enc X.part u) (PX.Transfer.enc X.part v) =
      ddVal X i j l r u - ddVal X i j l r v := by
  simp only [PV.Frame.dI, Δ_enc, ddVal]; ring

/-- Sharp bound for the base shell (`1` resolvent): `c₀(χ) δ⁻¹ ‖g^off‖`. -/
theorem norm_Ad_base (hδ : 0 < δ) :
    ‖Ad χ δ X i .base‖ ≤ c0 χ * δ⁻¹ * ‖PX.Weak.goff X i‖ := by
  refine (norm_antisym_le _).trans ?_
  have heq : PX.Transfer.pull X.part
      ((PX.ShellIx.base).pv (PX.Weak.frame X i) (χ.fδ δ)
        (PX.Transfer.lift X.part (PX.Weak.goff X i))) =
      Matrix.of (fun u v => (χ.fδ δ (gVal X i 0 0 u - gVal X i 0 0 v) : ℂ) *
        PX.Weak.goff X i u v) := by
    ext u v
    simp only [PX.ShellIx.pv, PV.Frame.base, PV.Frame.phi, PX.Transfer.pull_ofScalar_lift,
      gap_enc, Matrix.of_apply]
  rw [heq]
  exact schur0_bound χ hδ (gVal X i 0 0) (PX.Weak.goff X i)

/-- Sharp bound for a left single-end shell (`2` resolvents): `4 c₁(χ) δ⁻² ‖g^off‖ ‖C_j‖`. -/
theorem norm_Ad_oneL (hδ : 0 < δ) (l : ℕ) (j : X.aIdx) :
    ‖Ad χ δ X i (.oneL l j)‖ ≤
      4 * c1 χ * (δ⁻¹) ^ 2 * ‖PX.Weak.goff X i‖ * ‖(X.atom j).op‖ := by
  refine (norm_antisym_le _).trans ?_
  let Y : Op L := Matrix.of fun u v =>
    ((deVal X i j l 0 u - deVal X i j l 0 v : ℝ) : ℂ) * PX.Weak.goff X i u v
  have hY : ‖Y‖ ≤ 4 * ‖(X.atom j).op‖ * ‖PX.Weak.goff X i‖ := by
    have h := diagDiff_bound (deVal X i j l 0) (by positivity) (abs_deVal_le X i j l 0)
      (PX.Weak.goff X i)
    linarith
  have heq : PX.Transfer.pull X.part
      ((PX.ShellIx.oneL l j).pv (PX.Weak.frame X i) (χ.fδ δ)
        (PX.Transfer.lift X.part (PX.Weak.goff X i))) =
      Matrix.of (fun u v =>
        (first (χ.fδ δ) (gVal X i (l + 1) 0 u - gVal X i (l + 1) 0 v)
          (gVal X i l 0 u - gVal X i l 0 v) : ℂ) * Y u v) := by
    ext u v
    simp only [PX.ShellIx.pv, PV.Frame.oneL, PX.Transfer.pull_ofScalar_lift, eI_enc, gap_enc,
      Y, Matrix.of_apply]
    push_cast; ring
  rw [heq]
  have hc : 0 ≤ c1 χ * (δ⁻¹) ^ 2 := mul_nonneg (c1_nonneg χ) (pow_nonneg (inv_nonneg.mpr hδ.le) 2)
  calc ‖Matrix.of (fun u v =>
        (first (χ.fδ δ) (gVal X i (l + 1) 0 u - gVal X i (l + 1) 0 v)
          (gVal X i l 0 u - gVal X i l 0 v) : ℂ) * Y u v)‖
      ≤ c1 χ * (δ⁻¹) ^ 2 * ‖Y‖ := schur1_bound χ hδ _ _ Y
    _ ≤ c1 χ * (δ⁻¹) ^ 2 * (4 * ‖(X.atom j).op‖ * ‖PX.Weak.goff X i‖) :=
        mul_le_mul_of_nonneg_left hY hc
    _ = 4 * c1 χ * (δ⁻¹) ^ 2 * ‖PX.Weak.goff X i‖ * ‖(X.atom j).op‖ := by ring

/-- Sharp bound for a right single-end shell (`2` resolvents): `4 c₁(χ) δ⁻² ‖g^off‖ ‖C_j‖`. -/
theorem norm_Ad_oneR (hδ : 0 < δ) (r : ℕ) (j : X.aIdx) :
    ‖Ad χ δ X i (.oneR r j)‖ ≤
      4 * c1 χ * (δ⁻¹) ^ 2 * ‖PX.Weak.goff X i‖ * ‖(X.atom j).op‖ := by
  refine (norm_antisym_le _).trans ?_
  let Y : Op L := Matrix.of fun u v =>
    ((dbVal X i j 0 r u - dbVal X i j 0 r v : ℝ) : ℂ) * PX.Weak.goff X i u v
  have hY : ‖Y‖ ≤ 4 * ‖(X.atom j).op‖ * ‖PX.Weak.goff X i‖ := by
    have h := diagDiff_bound (dbVal X i j 0 r) (by positivity) (abs_dbVal_le X i j 0 r)
      (PX.Weak.goff X i)
    linarith
  have heq : PX.Transfer.pull X.part
      ((PX.ShellIx.oneR r j).pv (PX.Weak.frame X i) (χ.fδ δ)
        (PX.Transfer.lift X.part (PX.Weak.goff X i))) =
      Matrix.of (fun u v =>
        (first (χ.fδ δ) (gVal X i 0 (r + 1) u - gVal X i 0 (r + 1) v)
          (gVal X i 0 r u - gVal X i 0 r v) : ℂ) * Y u v) := by
    ext u v
    simp only [PX.ShellIx.pv, PV.Frame.oneR, PX.Transfer.pull_ofScalar_lift, bI_enc, gap_enc,
      Y, Matrix.of_apply]
    push_cast; ring
  rw [heq]
  have hc : 0 ≤ c1 χ * (δ⁻¹) ^ 2 := mul_nonneg (c1_nonneg χ) (pow_nonneg (inv_nonneg.mpr hδ.le) 2)
  calc ‖Matrix.of (fun u v =>
        (first (χ.fδ δ) (gVal X i 0 (r + 1) u - gVal X i 0 (r + 1) v)
          (gVal X i 0 r u - gVal X i 0 r v) : ℂ) * Y u v)‖
      ≤ c1 χ * (δ⁻¹) ^ 2 * ‖Y‖ := schur1_bound χ hδ _ _ Y
    _ ≤ c1 χ * (δ⁻¹) ^ 2 * (4 * ‖(X.atom j).op‖ * ‖PX.Weak.goff X i‖) :=
        mul_le_mul_of_nonneg_left hY hc
    _ = 4 * c1 χ * (δ⁻¹) ^ 2 * ‖PX.Weak.goff X i‖ * ‖(X.atom j).op‖ := by ring

/-- Sharp bound for a mixed one-connector shell (`2` resolvents): `8 c₁(χ) δ⁻² ‖g^off‖ ‖C_j‖`. -/
theorem norm_Ad_mixD (hδ : 0 < δ) (l r : ℕ) (j : X.aIdx) :
    ‖Ad χ δ X i (.mixD l r j)‖ ≤
      8 * c1 χ * (δ⁻¹) ^ 2 * ‖PX.Weak.goff X i‖ * ‖(X.atom j).op‖ := by
  refine (norm_antisym_le _).trans ?_
  let Y : Op L := Matrix.of fun u v =>
    ((ddVal X i j l r u - ddVal X i j l r v : ℝ) : ℂ) * PX.Weak.goff X i u v
  have hY : ‖Y‖ ≤ 8 * ‖(X.atom j).op‖ * ‖PX.Weak.goff X i‖ := by
    have h := diagDiff_bound (ddVal X i j l r) (by positivity) (abs_ddVal_le X i j l r)
      (PX.Weak.goff X i)
    linarith
  have heq : PX.Transfer.pull X.part
      ((PX.ShellIx.mixD l r j).pv (PX.Weak.frame X i) (χ.fδ δ)
        (PX.Transfer.lift X.part (PX.Weak.goff X i))) =
      Matrix.of (fun u v =>
        (first (χ.fδ δ) (gVal X i (l + 1) (r + 1) u - gVal X i (l + 1) (r + 1) v)
          (gVal X i (l + 1) r u - gVal X i (l + 1) r v) : ℂ) * Y u v) := by
    ext u v
    simp only [PX.ShellIx.pv, PV.Frame.mixD, PX.Transfer.pull_ofScalar_lift, dI_enc, gap_enc,
      Y, Matrix.of_apply]
    push_cast; ring
  rw [heq]
  have hc : 0 ≤ c1 χ * (δ⁻¹) ^ 2 := mul_nonneg (c1_nonneg χ) (pow_nonneg (inv_nonneg.mpr hδ.le) 2)
  calc ‖Matrix.of (fun u v =>
        (first (χ.fδ δ) (gVal X i (l + 1) (r + 1) u - gVal X i (l + 1) (r + 1) v)
          (gVal X i (l + 1) r u - gVal X i (l + 1) r v) : ℂ) * Y u v)‖
      ≤ c1 χ * (δ⁻¹) ^ 2 * ‖Y‖ := schur1_bound χ hδ _ _ Y
    _ ≤ c1 χ * (δ⁻¹) ^ 2 * (8 * ‖(X.atom j).op‖ * ‖PX.Weak.goff X i‖) :=
        mul_le_mul_of_nonneg_left hY hc
    _ = 8 * c1 χ * (δ⁻¹) ^ 2 * ‖PX.Weak.goff X i‖ * ‖(X.atom j).op‖ := by ring

/-- Sharp bound for the `bc` two-connector mixed shell (`3` resolvents):
`8 c₂(χ) δ⁻³ ‖g^off‖ ‖C_j‖ ‖C_k‖`. -/
theorem norm_Ad_mixBC (hδ : 0 < δ) (l r : ℕ) (j k : X.aIdx) :
    ‖Ad χ δ X i (.mixBC l r j k)‖ ≤
      8 * c2 χ * (δ⁻¹) ^ 3 * ‖PX.Weak.goff X i‖ * ‖(X.atom j).op‖ * ‖(X.atom k).op‖ := by
  refine (norm_antisym_le _).trans ?_
  let Y₁ : Op L := Matrix.of fun u v =>
    ((dcVal X i k l r u - dcVal X i k l r v : ℝ) : ℂ) * PX.Weak.goff X i u v
  let Y₂ : Op L := Matrix.of fun u v =>
    ((dbVal X i j l r u - dbVal X i j l r v : ℝ) : ℂ) * Y₁ u v
  have hY₁ : ‖Y₁‖ ≤ 4 * ‖(X.atom k).op‖ * ‖PX.Weak.goff X i‖ := by
    have h := diagDiff_bound (dcVal X i k l r) (by positivity) (abs_dcVal_le X i k l r)
      (PX.Weak.goff X i)
    linarith
  have hY₂ : ‖Y₂‖ ≤ 16 * ‖PX.Weak.goff X i‖ * ‖(X.atom j).op‖ * ‖(X.atom k).op‖ := by
    have h := diagDiff_bound (dbVal X i j l r) (by positivity) (abs_dbVal_le X i j l r) Y₁
    have h4j : 0 ≤ 4 * ‖(X.atom j).op‖ := by positivity
    calc ‖Y₂‖ ≤ 4 * ‖(X.atom j).op‖ * ‖Y₁‖ := by linarith
      _ ≤ 4 * ‖(X.atom j).op‖ * (4 * ‖(X.atom k).op‖ * ‖PX.Weak.goff X i‖) :=
          mul_le_mul_of_nonneg_left hY₁ h4j
      _ = 16 * ‖PX.Weak.goff X i‖ * ‖(X.atom j).op‖ * ‖(X.atom k).op‖ := by ring
  have heq : PX.Transfer.pull X.part
      ((PX.ShellIx.mixBC l r j k).pv (PX.Weak.frame X i) (χ.fδ δ)
        (PX.Transfer.lift X.part (PX.Weak.goff X i))) =
      Matrix.of (fun u v =>
        (second (χ.fδ δ) (gVal X i (l + 1) (r + 1) u - gVal X i (l + 1) (r + 1) v)
          (gVal X i l r u - gVal X i l r v)
          (gVal X i l (r + 1) u - gVal X i l (r + 1) v) : ℂ) * Y₂ u v) := by
    ext u v
    simp only [PX.ShellIx.pv, PV.Frame.mixBC, PX.Transfer.pull_ofScalar_lift, bI_enc, cI_enc,
      gap_enc, Y₂, Y₁, Matrix.of_apply]
    push_cast; ring
  rw [heq]
  have hc : 0 ≤ (c2 χ / 2) * (δ⁻¹) ^ 3 :=
    mul_nonneg (div_nonneg (c2_nonneg χ) zero_le_two) (pow_nonneg (inv_nonneg.mpr hδ.le) 3)
  calc ‖Matrix.of (fun u v =>
        (second (χ.fδ δ) (gVal X i (l + 1) (r + 1) u - gVal X i (l + 1) (r + 1) v)
          (gVal X i l r u - gVal X i l r v)
          (gVal X i l (r + 1) u - gVal X i l (r + 1) v) : ℂ) * Y₂ u v)‖
      ≤ (c2 χ / 2) * (δ⁻¹) ^ 3 * ‖Y₂‖ := schur2_bound χ hδ _ _ _ Y₂
    _ ≤ (c2 χ / 2) * (δ⁻¹) ^ 3 * (16 * ‖PX.Weak.goff X i‖ * ‖(X.atom j).op‖ * ‖(X.atom k).op‖) :=
        mul_le_mul_of_nonneg_left hY₂ hc
    _ = 8 * c2 χ * (δ⁻¹) ^ 3 * ‖PX.Weak.goff X i‖ * ‖(X.atom j).op‖ * ‖(X.atom k).op‖ := by ring

/-- Sharp bound for the `be` two-connector mixed shell (`3` resolvents):
`8 c₂(χ) δ⁻³ ‖g^off‖ ‖C_j‖ ‖C_k‖`. -/
theorem norm_Ad_mixBE (hδ : 0 < δ) (l r : ℕ) (j k : X.aIdx) :
    ‖Ad χ δ X i (.mixBE l r j k)‖ ≤
      8 * c2 χ * (δ⁻¹) ^ 3 * ‖PX.Weak.goff X i‖ * ‖(X.atom j).op‖ * ‖(X.atom k).op‖ := by
  refine (norm_antisym_le _).trans ?_
  let Y₁ : Op L := Matrix.of fun u v =>
    ((deVal X i k l r u - deVal X i k l r v : ℝ) : ℂ) * PX.Weak.goff X i u v
  let Y₂ : Op L := Matrix.of fun u v =>
    ((dbVal X i j l r u - dbVal X i j l r v : ℝ) : ℂ) * Y₁ u v
  have hY₁ : ‖Y₁‖ ≤ 4 * ‖(X.atom k).op‖ * ‖PX.Weak.goff X i‖ := by
    have h := diagDiff_bound (deVal X i k l r) (by positivity) (abs_deVal_le X i k l r)
      (PX.Weak.goff X i)
    linarith
  have hY₂ : ‖Y₂‖ ≤ 16 * ‖PX.Weak.goff X i‖ * ‖(X.atom j).op‖ * ‖(X.atom k).op‖ := by
    have h := diagDiff_bound (dbVal X i j l r) (by positivity) (abs_dbVal_le X i j l r) Y₁
    have h4j : 0 ≤ 4 * ‖(X.atom j).op‖ := by positivity
    calc ‖Y₂‖ ≤ 4 * ‖(X.atom j).op‖ * ‖Y₁‖ := by linarith
      _ ≤ 4 * ‖(X.atom j).op‖ * (4 * ‖(X.atom k).op‖ * ‖PX.Weak.goff X i‖) :=
          mul_le_mul_of_nonneg_left hY₁ h4j
      _ = 16 * ‖PX.Weak.goff X i‖ * ‖(X.atom j).op‖ * ‖(X.atom k).op‖ := by ring
  have heq : PX.Transfer.pull X.part
      ((PX.ShellIx.mixBE l r j k).pv (PX.Weak.frame X i) (χ.fδ δ)
        (PX.Transfer.lift X.part (PX.Weak.goff X i))) =
      Matrix.of (fun u v =>
        (second (χ.fδ δ) (gVal X i (l + 1) r u - gVal X i (l + 1) r v)
          (gVal X i (l + 1) (r + 1) u - gVal X i (l + 1) (r + 1) v)
          (gVal X i l r u - gVal X i l r v) : ℂ) * Y₂ u v) := by
    ext u v
    simp only [PX.ShellIx.pv, PV.Frame.mixBE, PX.Transfer.pull_ofScalar_lift, bI_enc, eI_enc,
      gap_enc, Y₂, Y₁, Matrix.of_apply]
    push_cast; ring
  rw [heq]
  have hc : 0 ≤ (c2 χ / 2) * (δ⁻¹) ^ 3 :=
    mul_nonneg (div_nonneg (c2_nonneg χ) zero_le_two) (pow_nonneg (inv_nonneg.mpr hδ.le) 3)
  calc ‖Matrix.of (fun u v =>
        (second (χ.fδ δ) (gVal X i (l + 1) r u - gVal X i (l + 1) r v)
          (gVal X i (l + 1) (r + 1) u - gVal X i (l + 1) (r + 1) v)
          (gVal X i l r u - gVal X i l r v) : ℂ) * Y₂ u v)‖
      ≤ (c2 χ / 2) * (δ⁻¹) ^ 3 * ‖Y₂‖ := schur2_bound χ hδ _ _ _ Y₂
    _ ≤ (c2 χ / 2) * (δ⁻¹) ^ 3 * (16 * ‖PX.Weak.goff X i‖ * ‖(X.atom j).op‖ * ‖(X.atom k).op‖) :=
        mul_le_mul_of_nonneg_left hY₂ hc
    _ = 8 * c2 χ * (δ⁻¹) ^ 3 * ‖PX.Weak.goff X i‖ * ‖(X.atom j).op‖ * ‖(X.atom k).op‖ := by ring

/-- **Headline `(T2g)`, general threshold `δ > 0`.**
For every cutoff `χ`, every threshold `δ > 0`, every state `X` (no well-formedness, diagonality,
or inventory hypothesis is needed), every record `i`, and every shell index `t`:
`‖Ad χ δ X i t‖ ≤ Ksh χ · (δ⁻¹)^{res t} · ‖g^off‖ · ∏_{C ∈ conns t} ‖C‖`. -/
theorem T2g_general (hδ : 0 < δ) (t : PX.ShellIx X.aIdx) :
    ‖Ad χ δ X i t‖ ≤
      Ksh χ * (δ⁻¹) ^ (ShellIx.res t) * ‖PX.Weak.goff X i‖ *
        (t.conns.map fun j => ‖(X.atom j).op‖).prod := by
  have hc0_le : c0 χ ≤ Ksh χ := le_max_left _ _
  have hc1_le : 8 * c1 χ ≤ Ksh χ := (le_max_left _ _).trans (le_max_right _ _)
  have hc2_le : 8 * c2 χ ≤ Ksh χ := (le_max_right _ _).trans (le_max_right _ _)
  have h4c1_le : 4 * c1 χ ≤ Ksh χ := by linarith [c1_nonneg χ]
  have hd_nn : ∀ r : ℕ, 0 ≤ (δ⁻¹) ^ r := fun r => pow_nonneg (inv_nonneg.mpr hδ.le) r
  have hW_nn : 0 ≤ ‖PX.Weak.goff X i‖ := norm_nonneg _
  cases t with
  | base =>
    simp only [ShellIx.res_base, pow_one, PX.ShellIx.conns, List.map_nil, List.prod_nil, mul_one]
    exact (norm_Ad_base χ X i hδ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc0_le (inv_nonneg.mpr hδ.le)) hW_nn)
  | oneL l j =>
    simp only [ShellIx.res_oneL, PX.ShellIx.conns, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    exact (norm_Ad_oneL χ X i hδ l j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4c1_le (hd_nn 2)) hW_nn)
      (norm_nonneg _))
  | oneR r j =>
    simp only [ShellIx.res_oneR, PX.ShellIx.conns, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    exact (norm_Ad_oneR χ X i hδ r j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4c1_le (hd_nn 2)) hW_nn)
      (norm_nonneg _))
  | mixD l r j =>
    simp only [ShellIx.res_mixD, PX.ShellIx.conns, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    exact (norm_Ad_mixD χ X i hδ l r j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1_le (hd_nn 2)) hW_nn)
      (norm_nonneg _))
  | mixBC l r j k =>
    simp only [ShellIx.res_mixBC, PX.ShellIx.conns, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    refine (norm_Ad_mixBC χ X i hδ l r j k).trans ?_
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2_le (hd_nn 3)) hW_nn)
      (mul_nonneg (norm_nonneg (X.atom j).op) (norm_nonneg (X.atom k).op))
    linarith
  | mixBE l r j k =>
    simp only [ShellIx.res_mixBE, PX.ShellIx.conns, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    refine (norm_Ad_mixBE χ X i hδ l r j k).trans ?_
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2_le (hd_nn 3)) hW_nn)
      (mul_nonneg (norm_nonneg (X.atom j).op) (norm_nonneg (X.atom k).op))
    linarith

/-- `(T2g)` written with `δ ^ (-(res t : ℤ))` as in Brief CJ §275.2 A. -/
theorem T2g_zpow (hδ : 0 < δ) (t : PX.ShellIx X.aIdx) :
    ‖Ad χ δ X i t‖ ≤
      Ksh χ * δ ^ (-(ShellIx.res t : ℤ)) * ‖PX.Weak.goff X i‖ *
        (t.conns.map fun j => ‖(X.atom j).op‖).prod := by
  rw [_root_.zpow_neg, _root_.zpow_natCast, ← inv_pow]
  exact T2g_general χ X i hδ t

end ShellBounds

/-- **Headline `(T2g)` specialized to `PX.Weak.A P X i t`** (threshold the window
`δ = PX.Weak.win P X i = rq · P.δ (X.ord.entry i).grade`, decision T). Only `0 < P.ε` and a
positive radius factor are needed (to make the window positive). -/
theorem T2g {L : ℕ} {P : PX.Params} (hε : 0 < P.ε) (X : PX.State L) (i : X.ord.idx)
    (t : PX.ShellIx X.aIdx) (hrq : 0 < P.rq L X.part (X.ord.entry i).book X.k) :
    ‖PX.Weak.A P X i t‖ ≤
      Ksh P.χ * (PX.Weak.win P X i) ^ (-(ShellIx.res t : ℤ)) * ‖PX.Weak.goff X i‖ *
        (t.conns.map fun j => ‖(X.atom j).op‖).prod := by
  have hδ : 0 < PX.Weak.win P X i := mul_pos hrq (Real.rpow_pos_of_pos hε _)
  rw [← Ad_eq_A P X i t hδ.ne']
  exact T2g_zpow P.χ X i hδ t

end PZ
