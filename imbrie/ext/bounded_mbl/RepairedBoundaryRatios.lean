import imbrie.ext.bounded_mbl.RepairedBoundaryIncidence
import imbrie.ext.bounded_mbl.RepairedBlockCuts
import imbrie.ext.bounded_mbl.RepairedBlockFrame

/-! # Actual boundary ratios after simultaneous exact charge-preserving repairs -/

open MBL Matrix MBL.Imbrie MeasureTheory
open scoped ENNReal Classical Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.RepairedBlockSpectrum
variable {L m : ℕ} {ι : Type} [Fintype ι]

/-- The cost of reserving shift room e at M sites is exponential only in n
when e*M ≤ n. Sites from large blocks can be amortized over their visits. -/
theorem enlargement_le {e : ℝ} (he : 0<e) (M n : ℕ) (room : e*M≤n) :
    (ENNReal.ofReal (1+e))^M ≤ (ENNReal.ofReal (Real.exp 1))^n := by
  rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_pow (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (Real.exp e)^M := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp e]) M
    _ = Real.exp ((M:ℝ)*e) := (Real.exp_nat_mul ..).symm
    _ ≤ Real.exp ((n:ℝ)*1) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := Real.exp_nat_mul ..

theorem exchange_entry_bound (J : ℝ) (U : unitaryGroup (Config L) ℂ) (a b : Fin L) (s t : Config L) :
    ‖(J:ℂ)*inEigenbasis U (hop a b) s t‖ ≤ 2*|J| := by
  have pair (k : Fin 3) : ‖siteOp a (pauli k)*siteOp b (pauli k)‖≤1 :=
    (norm_mul_le _ _).trans ((mul_le_mul (Anderson.norm_siteOp_pauli_le _ k)
      (Anderson.norm_siteOp_pauli_le _ k) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hopNorm : ‖hop a b‖≤2 :=
    (norm_add_le _ _).trans ((add_le_add (pair 0) (pair 1)).trans_eq (by norm_num))
  have entry := (entry_le_norm (inEigenbasis U (hop a b)) s t).trans
    ((LightCone.norm_inEigenbasis ..).le.trans hopNorm)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm 2]
  exact mul_le_mul_of_nonneg_left entry (abs_nonneg _)

/-- Fixed-label products of the fully dressed entries for distinct block
boundaries. The estimate is uniform over all charge-preserving frame choices.
The gap is the exact difference for a common eigenframe when that frame is
chosen by measurable_common_frame. -/
theorem boundary_ratio_moment (P : Fin L → Fin (m+1)) (anchor : Fin (m+1) → Fin L)
    (right : Function.RightInverse anchor P) (J Δ : ℝ) (o : ℕ)
    (T : Finset (Fin (m+1))) (edge : ι ↪ Fin m)
    (a b : ι → Fin L) (s t : ι → Config L) (c : ι → ℝ)
    (U : Disorder → unitaryGroup (Config L) ℂ)
    (sector : ∀ ω u v, charge P u≠charge P v → (U ω : Op L) u v=0)
    (left : ∀ i,P (a i)=(edge i).castSucc) (rightSite : ∀ i,P (b i)=(edge i).succ)
    (inL : ∀ i,(edge i).castSucc∈T) (inR : ∀ i,(edge i).succ∈T)
    {e σ : ℝ} (he : 0<e) (hs : 0<σ) (small : σ<1)
    (room : e*((Finset.univ.filter (fun j => P j∈T)).card:ℝ) ≤ Fintype.card ι) :
    let E (ω : Disorder) := energy P anchor J Δ (fun j => ω (o+j.val))
    let V i ω := inEigenbasis (U ω) ((J:ℂ) • hop (a i) (b i)) (s i) (t i)
    (∫⁻ ω, ∏ i, ENNReal.ofReal ((‖V i ω‖*|E ω (s i)-E ω (t i)-c i|⁻¹)^σ) ∂law) ≤
      (ENNReal.ofReal (Real.exp 1)*ENNReal.ofReal ((2*|J|/e)^σ)*
        (2*max 1 (ENNReal.ofReal (((1/2:ℝ)^σ)/(1-σ)))))^Fintype.card ι := by
  intro E V
  let amp i ω := inEigenbasis (U ω) (hop (a i) (b i)) (s i) (t i)
  have lin (i ω) : V i ω=(J:ℂ)*amp i ω := by
    simp [V,amp,inEigenbasis]
  by_cases supported : ∃ ω, ∀ i, amp i ω≠0
  · obtain ⟨base,active⟩ := supported
    have den := boundary_exchange_density P T edge a b s t (U base) (sector base) left rightSite active inL inR
    have cost := physical_moment P anchor right J Δ o T s t c he (by norm_num : (0:ℝ)≤1) hs small den
    simp only [one_mul] at cost
    let f (ω : Disorder) (i : ι) := |E ω (s i)-E ω (t i)-c i|⁻¹
    have mf : Measurable fun ω => ∏ i, ENNReal.ofReal ((f ω i)^σ) := by
      have mx : Measurable (fun (ω : Disorder) (j : Fin L) => ω (o+j.val)) := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
      exact Finset.measurable_prod _ fun i _ =>
        ((((((measurable_energy P anchor J Δ (s i)).comp mx).sub ((measurable_energy P anchor J Δ (t i)).comp mx)).sub_const _).abs.inv).pow_const _).ennreal_ofReal
    have bound (i ω) : ‖V i ω‖≤2*|J| := by
      rw [lin]
      exact exchange_entry_bound J (U ω) (a i) (b i) (s i) (t i)
    have point (ω : Disorder) : (∏ i, ENNReal.ofReal ((‖V i ω‖*f ω i)^σ)) ≤
        (ENNReal.ofReal ((2*|J|)^σ))^Fintype.card ι*∏ i, ENNReal.ofReal ((f ω i)^σ) := by
      have row i : ENNReal.ofReal ((‖V i ω‖*f ω i)^σ) ≤
          ENNReal.ofReal ((2*|J|)^σ)*ENNReal.ofReal ((f ω i)^σ) := by
        have nn : 0≤f ω i := by dsimp [f]; positivity
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),← Real.mul_rpow (by positivity) nn]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (mul_nonneg (norm_nonneg _) nn)
          (mul_le_mul_of_nonneg_right (bound i ω) nn) hs.le)
      exact (Finset.prod_le_prod fun i _ => row i).trans_eq (by simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ])
    apply (lintegral_mono point).trans
    rw [lintegral_const_mul _ mf]
    apply (mul_le_mul_right cost _).trans
    refine (mul_le_mul_right (mul_le_mul_left (enlargement_le he _ _ room) _) _).trans_eq ?_
    rw [div_eq_mul_inv (2*|J|) e,Real.mul_rpow (by positivity : 0≤2*|J|) (inv_nonneg.mpr he.le),
      ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    simp only [mul_pow]
    ring
  · push Not at supported
    have vanish (ω : Disorder) : (∏ i, ENNReal.ofReal ((‖V i ω‖*|E ω (s i)-E ω (t i)-c i|⁻¹)^σ))=0 := by
      obtain ⟨i,zero⟩ := supported ω
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [lin,zero,Real.zero_rpow hs.ne'])
    simp only [vanish,lintegral_zero,zero_le]

end BoundedMBL.RepairedBlockSpectrum
