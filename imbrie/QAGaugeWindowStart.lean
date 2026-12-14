import imbrie.QAGaugeWindowMajor
import imbrie.QAPairRoster

/-! # One-point sizes on the actual geometric domain

The common mask at a geometric row controls the transverse variables
on nonnegative sites. It need not put the exterior bond data in a unit
box. Specialize the paired prefix estimates to a constant pair.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel ImbrieModel.CrowdedRun PX PX.FC
open ImbrieModel.Birth.Stage (Numerics)

namespace QAGauge

variable {D : Setup} {L : ℕ} {J : QAPair.Move D}
  {f : Disorder → Prefix.Regular L} {y : I1ZRoster.RT L} {c Γ : ℝ}

theorem prefix_size (h : QAPair.Reg J c f y) (h0 : 0 ≤ c) (hc : c ≤ 98)
    (hb : QAPair.base D ≤ Γ) :
    ‖(f J.x).value‖ ≤ |(y.wt : ℝ)| * Γ ^ y.deg := by
  have hm := J.mp
  have hk := J.kp
  have hK : 75 ≤ QAPair.K D :=
    (le_div_iff₀ hm).2 (by linarith [J.mu])
  have hg : 0 ≤ QAPair.base D := by unfold QAPair.base; positivity
  have hh : (QAPair.K D)⁻¹ * c / 2 ≤ 1 := by
    rw [inv_mul_eq_div,div_le_iff₀ (by norm_num : (0:ℝ) < 2),div_le_iff₀ hk]
    linarith
  apply GraphRotation.ConnectorGraded.TailBound.op_norm_le
  intro s
  have hw : 0 ≤ QAPair.wt D c y := (h.2.2 s).nonneg
  have ha : |(f J.x).row s| ≤ QAPair.cap D.o J.x y.visit * (QAPair.wt D c y / 2) :=
    (h.2.2 s).left
  calc
    _ ≤ QAPair.wt D c y / 2 := ha.trans (mul_le_of_le_one_left
      (div_nonneg hw (by norm_num)) (QAPair.cap_le _ _ _))
    _ = (QAPair.K D)⁻¹ * c / 2 * (y.wt : ℝ) * QAPair.base D ^ y.deg := by
      unfold QAPair.wt; ring
    _ ≤ (QAPair.K D)⁻¹ * c / 2 * |(y.wt : ℝ)| * QAPair.base D ^ y.deg := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
        (pow_nonneg hg _)
    _ ≤ 1 * |(y.wt : ℝ)| * Γ ^ y.deg :=
      mul_le_mul (mul_le_mul_of_nonneg_right hh (abs_nonneg _)) (pow_le_pow_left₀ hg hb _)
        (pow_nonneg hg _) (by positivity)
    _ = _ := by rw [one_mul]

theorem start_sizes {p : Params} {n : Numerics} {o : ℤ} (A : QAPair.Move (QUJetPref.setup p n o))
    (hb : QAPair.base (QUJetPref.setup p n o) ≤ Γ) (plus : Config L) (V : Finset (Fin L)) :
    Major V (fstartY p n A.mask A.x o L plus) Γ := by
  constructor
  · intro i _
    have h := prefix_size (J := A) (Γ := Γ) (c := 1) (L := L)
      (f := fun ω => ordTermYm p n A.mask ω o L i.1)
      (y := I1ZDefs.ordRT _ i.1) (QAPair.ord p n o L A i.1) (by norm_num) (by norm_num) hb
    exact h
  · intro q _
    have h := prefix_size (J := A) (Γ := Γ) (c := 98) (L := L)
      (f := fun ω => pendTermYm p n A.mask ω o L q.1)
      (y := I1ZDefs.pendRT _ q.1) (QAPair.pend p n o L A q.1) (by norm_num) (by norm_num) hb
    exact h

  · rintro (b|i) hp _
    · obtain ⟨p',x,α,I,hb'⟩ := hp
      change AtomKind.bare b = AtomKind.pos p' x α I at hb'
      cases hb'
    · have h := prefix_size (J := A) (Γ := Γ) (c := 1) (L := L)
        (f := fun ω => posTermYm p n A.mask ω o L i.1)
        (y := I1ZDefs.posRT _ i.1) (QAPair.pos p n o L A i.1) (by norm_num) (by norm_num) hb
      exact h

open ImbrieModel.Prefix.Inventory (growth)

theorem prefix_margin {ε τ : ℝ} (he : 0 < ε) (hu : ε ≤ 1) (ht : 0 < τ)
    (hpre : ε ≤ (τ / (8 * growth 1 ^ 40)) ^ 2) :
    150 * ε ≤ τ * ε ^ QPConstEx.κT := by
  have hg : 100 ≤ growth 1 := by
    unfold growth
    linarith [Real.add_one_le_exp (12 * 1)]
  have hp : 0 < growth 1 := by linarith
  have h1 : 150 ≤ 8 * growth 1 ^ 40 := by
    have hh := pow_le_pow_right₀ (show 1 ≤ growth 1 by linarith) (by norm_num : 1 ≤ 40)
    rw [pow_one] at hh
    linarith
  have h2 : 150 * Real.sqrt ε ≤ τ := by
    have hh := (Real.sqrt_le_iff.mpr ⟨by positivity,hpre⟩)
    have hk := (le_div_iff₀ (by positivity : 0 < 8 * growth 1 ^ 40)).mp hh
    rw [mul_comm] at hk
    exact (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans hk
  have h3 : Real.sqrt ε ≤ ε ^ QPConstEx.κT := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge he hu (by norm_num [QPConstEx.κT])
  calc
    _ = (150 * Real.sqrt ε) * Real.sqrt ε := by rw [mul_assoc,Real.mul_self_sqrt he.le]
    _ ≤ _ := mul_le_mul h2 h3 (Real.sqrt_nonneg _) ht.le

theorem prefix_base {p : Params} {n : Numerics} {o : ℤ} (hp : 0 < p.ε)
    (hm : 150 * p.ε ≤ n.τ0 * n.ε ^ n.κpre) :
    QAPair.base (QUJetPref.setup p n o) ≤ p.Γ := by
  have hg : 0 ≤ p.Γ := Real.rpow_nonneg hp.le _
  have ht : 0 < QAPair.m (QUJetPref.setup p n o) := lt_of_lt_of_le (show 0 < 150 * p.ε by positivity) hm
  change 2 * |p.γ| * (75 / QAPair.m (QUJetPref.setup p n o)) ≤ _
  rw [abs_of_nonneg (show 0 ≤ p.γ from Real.rpow_nonneg hp.le _),
    ← mul_div_assoc, div_le_iff₀ ht]
  have hh : p.γ = p.Γ * p.ε := by
    unfold Params.γ Params.Γ
    rw [Real.rpow_sub_one hp.ne']
    field_simp
  rw [hh]
  exact (show 2 * (p.Γ * p.ε) * 75 = p.Γ * (150 * p.ε) by ring).trans_le
    (mul_le_mul_of_nonneg_left hm hg)

end QAGauge
