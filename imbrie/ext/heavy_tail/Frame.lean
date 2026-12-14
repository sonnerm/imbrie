import imbrie.ext.heavy_tail.Interval
import imbrie.ext.heavy_tail.Numerics
import imbrie.ext.weak_link.Tensor

/-!
# The frame in which every field points along `z`

The on-site rotation `rot t = (1 + t²)^{-1/2} (σ^z + t σ^x)` is a Hermitian involution that
exchanges `σ^z` with the field axis `a σ^z + b σ^x`, `(a, b) = (1 - t², 2t) / (1 + t²)`.
The product of these rotations over all sites maps the constant-coupling chain with tilted
fields to `chain` (`exists_frame`).
-/

open MBL Matrix

noncomputable section

namespace HeavyTail

open WeakLink (tensor blockOp)

/-- Reflection exchanging the `z` axis with the axis at half-angle tangent `t`. -/
def rot (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((Real.sqrt (1 + t ^ 2))⁻¹ : ℝ) : ℂ) • !![1, (t : ℂ); (t : ℂ), -1]

theorem star_rot (t : ℝ) : star (rot t) = rot t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot, Matrix.star_apply]

theorem rot_scalar (t : ℝ) :
    (((Real.sqrt (1 + t ^ 2))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (1 + t ^ 2))⁻¹ : ℝ) : ℂ) =
      (1 + (t : ℂ) ^ 2)⁻¹ := by
  have h0 : (0 : ℝ) ≤ 1 + t ^ 2 := by positivity
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt h0]
  push_cast
  rfl

theorem rot_ne (t : ℝ) : (1 + (t : ℂ) ^ 2) ≠ 0 := by
  have h0 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  exact_mod_cast h0.ne'

theorem rot_mul_self (t : ℝ) : rot t * rot t = 1 := by
  have hne := rot_ne t
  unfold rot
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, rot_scalar]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;>
    first | (field_simp; ring) | field_simp

theorem rot_mul_pauli_mul_rot (t : ℝ) :
    rot t * pauli 2 * rot t = zeta ((1 - t ^ 2) / (1 + t ^ 2)) (2 * t / (1 + t ^ 2)) := by
  have hne := rot_ne t
  unfold rot zeta
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, rot_scalar]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli] <;> field_simp <;> ring

variable [Site]

theorem rot_conj_pauli (l : ℝ) :
    rot (tilt l) * pauli 2 * star (rot (tilt l)) = zeta (ca l) (cb l) := by
  rw [star_rot, rot_mul_pauli_mul_rot, ca, cb]

theorem rot_conj_zeta (l : ℝ) :
    rot (tilt l) * zeta (ca l) (cb l) * star (rot (tilt l)) = pauli 2 := by
  rw [← rot_conj_pauli, star_rot]
  calc rot (tilt l) * (rot (tilt l) * pauli 2 * rot (tilt l)) * rot (tilt l)
      = (rot (tilt l) * rot (tilt l)) * pauli 2 * (rot (tilt l) * rot (tilt l)) := by
        simp only [mul_assoc]
    _ = pauli 2 := by rw [rot_mul_self, one_mul, mul_one]

omit [Site] in
/-- A product of on-site unitaries acts site by site. -/
theorem exists_siteRot (L : ℕ) (g : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
    (hg : ∀ k, g k * star (g k) = 1) :
    ∃ R : Matrix.unitaryGroup (Config L) ℂ, ∀ (y : Fin L) (P : Matrix (Fin 2) (Fin 2) ℂ),
      (R : Op L) * siteOp y P * star (R : Op L) = siteOp y (g y.val * P * star (g y.val)) := by
  classical
  let c := Composition.ones L
  have hb : ∀ i, c.blocksFun i = 1 := fun i => Composition.ones_blocksFun L i
  let k0 : ∀ i, Fin (c.blocksFun i) := fun i => ⟨0, by rw [hb i]; exact Nat.one_pos⟩
  let u : ∀ i, Op (c.blocksFun i) := fun i => siteOp (k0 i) (g (c.embedding i (k0 i)).val)
  have hu : ∀ i, u i * star (u i) = 1 := fun i => by
    simp only [u]
    rw [MFI.star_siteOp, MFI.siteOp_mul_siteOp, hg, MFI.siteOp_one]
  refine ⟨⟨tensor c u, ?_⟩, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, WeakLink.star_tensor, WeakLink.tensor_mul]
    simpa only [hu] using WeakLink.tensor_one c
  · intro y P
    obtain ⟨i, k, rfl⟩ := WeakLink.exists_embedding_eq c y
    have hk : k = k0 i := Fin.ext (by
      have h1 := k.isLt
      have h2 := hb i
      simp only [k0]
      omega)
    subst hk
    have h := WeakLink.tensor_conj_blockOp c u hu i (siteOp (k0 i) P)
    change tensor c u * _ * star (tensor c u) = _
    rw [← WeakLink.blockOp_siteOp, h, ← WeakLink.blockOp_siteOp]
    congr 1
    simp only [u]
    rw [MFI.star_siteOp, MFI.siteOp_mul_siteOp, MFI.siteOp_mul_siteOp]

/-- The product of on-site rotations that turns every field axis into the `z` axis maps the
constant-coupling chain to `chain`. It maps single-site operators to single-site operators. -/
theorem exists_field_frame (L : ℕ) (ω : WeakLink.Disorder) :
    ∃ R : Matrix.unitaryGroup (Config L) ℂ,
      (R : Op L) * isingHamiltonian L ω * star (R : Op L) =
        chain L (mag ω) (fun k => ca (WeakLink.bondVar ω k)) (fun k => cb (WeakLink.bondVar ω k)) ∧
      ∀ (y : Fin L) (P : Matrix (Fin 2) (Fin 2) ℂ),
        (R : Op L) * siteOp y P * star (R : Op L) = siteOp y
          (rot (tilt (WeakLink.bondVar ω y.val)) * P * star (rot (tilt (WeakLink.bondVar ω y.val)))) := by
  obtain ⟨R, hR⟩ := exists_siteRot L (fun k => rot (tilt (WeakLink.bondVar ω k))) (fun k => by
    rw [star_rot, rot_mul_self])
  refine ⟨R, ?_, hR⟩
  have hRR : star (R : Op L) * (R : Op L) = 1 := Unitary.coe_star_mul_self R
  have hmul (X Y : Op L) : (R : Op L) * (X * Y) * star (R : Op L) =
      ((R : Op L) * X * star (R : Op L)) * ((R : Op L) * Y * star (R : Op L)) := by
    calc (R : Op L) * (X * Y) * star (R : Op L)
        = (R : Op L) * X * 1 * Y * star (R : Op L) := by rw [mul_one]; simp only [mul_assoc]
      _ = (R : Op L) * X * (star (R : Op L) * (R : Op L)) * Y * star (R : Op L) := by rw [hRR]
      _ = _ := by simp only [mul_assoc]
  have hz (y : Fin L) : (R : Op L) * siteOp y (pauli 2) * star (R : Op L) =
      siteOp y (zeta (ca (WeakLink.bondVar ω y.val)) (cb (WeakLink.bondVar ω y.val))) := by
    rw [hR, rot_conj_pauli]
  have hf (y : Fin L) : (R : Op L) *
      siteOp y (zeta (ca (WeakLink.bondVar ω y.val)) (cb (WeakLink.bondVar ω y.val))) *
        star (R : Op L) = siteOp y (pauli 2) := by
    rw [hR, rot_conj_zeta]
  unfold isingHamiltonian chain
  rw [← Fin.sum_univ_eq_sum_range (fun k => siteT L (mag ω) k +
    bondT L (fun k => ca (WeakLink.bondVar ω k)) (fun k => cb (WeakLink.bondVar ω k)) k) L,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hf]
  congr 1
  · simp only [siteT, i.isLt, ↓reduceDIte, Fin.eta]
  · unfold bondT
    split_ifs with h
    · rw [hmul, hz, hz]
    · rw [mul_zero, zero_mul]

theorem exists_frame (L : ℕ) (ω : WeakLink.Disorder) :
    ∃ R : Matrix.unitaryGroup (Config L) ℂ,
      (R : Op L) * isingHamiltonian L ω * star (R : Op L) =
        chain L (mag ω) (fun k => ca (WeakLink.bondVar ω k)) (fun k => cb (WeakLink.bondVar ω k)) ∧
      ∀ (y : Fin L) (P : Matrix (Fin 2) (Fin 2) ℂ),
        ∃ P' : Matrix (Fin 2) (Fin 2) ℂ, (R : Op L) * siteOp y P * star (R : Op L) = siteOp y P' := by
  obtain ⟨R,h,hR⟩ := exists_field_frame L ω
  exact ⟨R,h,fun y P => ⟨_,hR y P⟩⟩

/-- The strong-field chain with the background specified in the field frame. -/
def hamiltonian (L : ℕ) (ω : WeakLink.Disorder) : Op L :=
  let R := (exists_field_frame L ω).choose
  isingHamiltonian L ω + star (R : Op L) * extra ω 0 L false false 0 * (R : Op L)

theorem hamiltonian_empty (h : Site.background = Background.empty) (L : ℕ) (ω : WeakLink.Disorder) :
    hamiltonian L ω = isingHamiltonian L ω := by simp [hamiltonian, extra_empty h]

end HeavyTail
