import imbrie.QPMRPrimA

/-! # QRGLSclPrimSc · scaling of the PV shells (helpers of `QRGLScl.sclPrim`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX

namespace QRGLScl.PrimAux

open ImbrieModel.RecordStage (first second)

/-- `f'(t x) = t^{-k} f(x)`. -/
def Sc (k : ℕ) (t : ℝ) (f f' : ℝ → ℝ) : Prop := ∀ x, f' (t * x) = (t ^ k)⁻¹ * f x

theorem Sc_eq {k : ℕ} {t : ℝ} (ht : t ≠ 0) {f f' : ℝ → ℝ} (h : Sc k t f f') :
    f' = fun y => (t ^ k)⁻¹ * f (t⁻¹ * y) := by
  funext y
  have := h (t⁻¹ * y)
  rwa [← mul_assoc, mul_inv_cancel₀ ht, one_mul] at this

theorem Sc_deriv {k : ℕ} {t : ℝ} (ht : t ≠ 0) {f f' : ℝ → ℝ} (h : Sc k t f f') :
    Sc (k + 1) t (deriv f) (deriv f') := by
  intro x
  rw [Sc_eq ht h, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel_left₀ ht, pow_succ, mul_inv]


theorem fW_Sc (χ : Birth.Stage.Cutoff) {t : ℝ} (ht : 0 < t) (δ : ℝ) :
    Sc 1 t (PX.fW χ δ) (PX.fW χ (t * δ)) := by
  intro x
  have ht0 : t ≠ 0 := ht.ne'
  unfold PX.fW
  by_cases hδ : δ = 0
  · simp [hδ]; ring
  · have : t * δ ≠ 0 := mul_ne_zero ht0 hδ
    simp only [hδ, this, ite_false, Birth.Stage.Cutoff.fδ]
    rw [mul_div_mul_left _ _ ht0, pow_one]
    simp only [div_eq_mul_inv, mul_inv]
    ring

theorem first_Sc {k : ℕ} {t : ℝ} (ht : t ≠ 0) {f f' : ℝ → ℝ} (h : Sc k t f f') (a b : ℝ) :
    first f' (t * a) (t * b) = (t ^ (k + 1))⁻¹ * first f a b := by
  unfold first
  by_cases hab : a = b
  · subst hab
    simp only [ite_true]
    exact Sc_deriv ht h a
  · have : t * a ≠ t * b := fun e => hab (mul_left_cancel₀ ht e)
    simp only [hab, this, ite_false]
    rw [h a, h b]
    have : a - b ≠ 0 := sub_ne_zero.2 hab
    field_simp
    ring

theorem second_Sc {t : ℝ} (ht : t ≠ 0) {f f' : ℝ → ℝ} (h : Sc 1 t f f') (a b c : ℝ) :
    second f' (t * a) (t * b) (t * c) = (t ^ 3)⁻¹ * second f a b c := by
  have h1 := Sc_deriv ht h
  have h2 := Sc_deriv ht h1
  unfold second
  by_cases hac : a = c
  · subst hac
    by_cases hab : a = b
    · subst hab
      simp only [ite_true]
      rw [h2 a]
      ring
    · have : t * a ≠ t * b := fun e => hab (mul_left_cancel₀ ht e)
      simp only [hab, this, ite_true, ite_false]
      rw [h1 a, first_Sc ht h a b]
      have : a - b ≠ 0 := sub_ne_zero.2 hab
      field_simp
      ring
  · have : t * a ≠ t * c := fun e => hac (mul_left_cancel₀ ht e)
    simp only [hac, this, ite_false]
    rw [first_Sc ht h a b, first_Sc ht h c b]
    have : a - c ≠ 0 := sub_ne_zero.2 hac
    field_simp
    ring


section PV
variable {n : ℕ} {σ : Type} {ι : Type} [Fintype ι]

theorem pv_scale {t : ℝ} (ht : 0 < t) (F F' : PV.Frame n σ ι) (hp : F'.plus = F.plus)
    (hP : F'.p = F.p) (hq : F'.q = F.q) (ha : ∀ j u, (F'.atom j).val u = t * (F.atom j).val u)
    {f f' : ℝ → ℝ} (hf : Sc 1 t f f') (W : PV.Mat n σ) (s : ShellIx ι) :
    s.pv F' f' ((t : ℂ) • W) = s.pv F f W := by
  have ht0 : t ≠ 0 := ht.ne'
  have hΔ : ∀ j l r u v, F'.Δ j l r u v = t * F.Δ j l r u v := by
    intro j l r u v
    simp only [PV.Frame.Δ, PV.Frame.ev, PV.Frame.win, ha, hp, hP, hq]
    ring
  have hg : ∀ l r u v, F'.gap l r u v = t * F.gap l r u v := by
    intro l r u v
    unfold PV.Frame.gap
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hΔ j l r u v
  have hb : ∀ j l r u v, F'.bI j l r u v = t * F.bI j l r u v := by
    intro j l r u v; simp only [PV.Frame.bI, hΔ]; ring
  have he : ∀ j l r u v, F'.eI j l r u v = t * F.eI j l r u v := by
    intro j l r u v; simp only [PV.Frame.eI, hΔ]; ring
  have hc : ∀ j l r u v, F'.cI j l r u v = t * F.cI j l r u v := by
    intro j l r u v; simp only [PV.Frame.cI, he]
  have hd : ∀ j l r u v, F'.dI j l r u v = t * F.dI j l r u v := by
    intro j l r u v; simp only [PV.Frame.dI, hΔ]; ring
  have h1 := fun a b => first_Sc (k := 1) ht0 hf a b
  have h2 := fun a b c => second_Sc ht0 hf a b c
  have hf' : ∀ x, f' (t * x) = (t ^ 1)⁻¹ * f x := hf
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0
  ext u v
  cases s <;>
    simp only [ShellIx.pv, PV.Frame.base, PV.Frame.phi, PV.Frame.oneL, PV.Frame.oneR,
      PV.Frame.mixD, PV.Frame.mixBC, PV.Frame.mixBE, PV.ofScalar, Matrix.smul_apply, smul_eq_mul,
      hg, hb, he, hc, hd, h1, h2, hf'] <;>
    push_cast <;> field_simp
end PV


theorem lift_smul {L : ℕ} (P : PX.Partition L) (c : ℂ) (G : Op L) :
    Transfer.lift P (c • G) = c • Transfer.lift P G := by
  ext a b
  simp only [Transfer.lift, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem kShell_scale {L : ℕ} (P : PX.Partition L) (y : Config L) (B : Finset (Fin P.n)) {ι : Type}
    [Fintype ι] (bk : ι → Finset (Fin P.n)) (dv dv' : ι → Config L → ℝ) {t : ℝ} (ht : 0 < t)
    (hdv : ∀ j z, dv' j z = t * dv j z) {f f' : ℝ → ℝ} (hf : Sc 1 t f f') (G : Op L)
    (s : ShellIx ι) :
    QPMRPrimA.kShell P y B bk dv' f' ((t : ℂ) • G) s = QPMRPrimA.kShell P y B bk dv f G s := by
  unfold QPMRPrimA.kShell
  rw [lift_smul, pv_scale ht (QPMRPrimA.frD P y B bk dv) (QPMRPrimA.frD P y B bk dv') rfl rfl rfl
    (fun j u => by simp [QPMRPrimA.frD, QPMRPrimA.atomD, hdv]) hf]

end QRGLScl.PrimAux
