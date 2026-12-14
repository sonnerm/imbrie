import imbrie.ext.bounded_mbl.RepairedBlockSpectrum

/-! # Joint charged-gap moments of exact repaired blocks on the physical law -/

open MBL MeasureTheory Set
open scoped ENNReal Classical
noncomputable section
namespace BoundedMBL.RepairedBlockSpectrum

variable {L : ℕ} {τ ι : Type*} [Fintype τ] [Fintype ι] [DecidableEq τ]

/-- The response of a tested half-gap to the block shifts actually reserved. -/
def rows (P : Fin L → τ) (move : Finset τ) (s t : ι → Config L) : Matrix ι τ ℤ :=
  fun i k => if k∈move then transfer P (s i) (t i) k else 0

/-- Rank fraction for block-shift covariant energies, on the original iid disorder
at any offset. Every unchanged field has unit volume cost. Only the number
of sites in the shifted blocks enters the enlargement factor. -/
theorem covariant_weighted_moment {η : Type*} [Fintype η] (P : Fin L → τ) (G : (Fin L → ℝ) → Config L → ℝ)
    (mG : ∀ s, Measurable fun y => G y s)
    (shiftG : ∀ y (h : τ → ℝ) s, G (y+fun j => h (P j)) s=G y s+∑ k, h k*charge P s k) (o : ℕ) (move : Finset τ) (s t : η → ι → Config L) (c : η → ι → ℝ)
    (W : η → (Fin L → ℝ) → ℝ≥0∞) (mW : ∀ q, Measurable (W q))
    (invar : ∀ q y (h : τ → ℝ), W q (y+fun j => h (P j))=W q y)
    (B : ℝ≥0∞) (budget : ∀ y, ∑ q, W q y≤B)
    {e b u : ℝ} (he : 0<e) (hb : 0≤b) (hu : 0<u) (small : u<1)
    (density : ∀ q y, W q y≠0 → BareJointGaps.RankFraction (fun i j => (rows P move (s q) (t q) i j:ℝ)) b) :
    let E (ω : Disorder) := G (fun j => ω (o+j.val))
    (∫⁻ ω, ∑ q, W q (fun j => ω (o+j.val))*∏ i, ENNReal.ofReal ((|E ω (s q i)-E ω (t q i)-c q i|⁻¹)^(b*u)) ∂law) ≤
      (ENNReal.ofReal (1+e))^(Finset.univ.filter (fun j => P j∈move)).card*
        (B*(ENNReal.ofReal ((e⁻¹)^(b*u))*(2*max 1 (ENNReal.ofReal (((1/2:ℝ)^u)/(1-u)))))^Fintype.card ι) := by
  intro E
  let g (q : η) (y : Fin L → ℝ) (i : ι) := (G y (s q i)-G y (t q i)-c q i)/2
  let z (h : τ → ℝ) (k : τ) := if k∈move then e*h k else 0
  let v (h : τ → ℝ) (j : Fin L) := z h (P j)
  let w (j : Fin L) := if P j∈move then e else 0
  have mv : Measurable v := measurable_pi_iff.mpr (fun j => by
    by_cases h : P j∈move <;> simp [v,z,h]
    fun_prop)
  have inbox : ∀ᵐ h : τ → ℝ ∂Measure.pi (fun _ : τ => WeakLink.unif), ∀ k, |h k|≤1 := by
    apply ae_all_iff.mpr
    intro k
    have one : ∀ᵐ y ∂WeakLink.unif, y∈Icc (-1:ℝ) 1 := Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
    exact (measurePreserving_eval (fun _ : τ => WeakLink.unif) k).quasiMeasurePreserving.ae (one.mono fun y hy => abs_le.mpr hy)
  have size := inbox.mono (fun h hh j => show |v h j|≤w j by
    by_cases mem : P j∈move
    · simpa [v,w,z,mem,abs_mul,abs_of_pos he] using mul_le_mul_of_nonneg_left (hh (P j)) he.le
    · simp [v,w,z,mem])
  have mg q (i) : Measurable fun y => g q y i :=
    ((((mG (s q i)).sub (mG (t q i))).sub_const _).div_const _)
  have shift q (y h i) : g q (y+v h) i=g q y i+e*∑ k, (rows P move (s q) (t q) i k:ℝ)*h k := by
    dsimp only [g,v]
    rw [shiftG,shiftG]
    have sum : (∑ k, z h k*charge P (s q i) k)-(∑ k, z h k*charge P (t q i) k)=
        2*(e*∑ k, (rows P move (s q) (t q) i k:ℝ)*h k) := by
      rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      by_cases mem : k∈move
      · simp only [z,rows,mem,ite_true,← mul_sub,← transfer_twice]
        ring
      · simp [z,rows,mem]
    linarith only [sum]
  have out := BlockShiftRank.weighted_moment v mv w size (fun q _ => rows P move (s q) (t q)) g mg W mW
    (fun q y h => invar q y (z h)) B budget he hb hu small shift density
  have vol : (∏ j, ENNReal.ofReal (1+w j))=(ENNReal.ofReal (1+e))^(Finset.univ.filter (fun j => P j∈move)).card := by
    simp only [w,apply_ite (fun t : ℝ => 1+t),apply_ite ENNReal.ofReal,add_zero,ENNReal.ofReal_one,
      ← Finset.prod_filter,Finset.prod_const]
  rw [vol] at out
  let X (ω : Disorder) (j : Fin L) := ω (o+j.val)
  have mp : MeasurePreserving X law (Measure.pi fun _ => WeakLink.unif) :=
    ⟨measurable_pi_iff.mpr (fun _ => measurable_pi_apply _),box_fields_law o L⟩
  have mf q := Finset.measurable_prod (f:=fun i y => ENNReal.ofReal (((2*|g q y i|)⁻¹)^(b*u)))
    Finset.univ (fun i _ => ((((mg q i).abs.const_mul 2).inv).pow_const _).ennreal_ofReal)
  have eq (ω q i) : 2*|g q (X ω) i|=|E ω (s q i)-E ω (t q i)-c q i| := by
    simp only [g,E,X,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    ring
  have whole := (mp.lintegral_comp (Finset.measurable_sum _ fun q _ => (mW q).mul (mf q))).le.trans out
  simpa only [Function.comp_apply,Pi.mul_apply,eq] using whole

/-- Rank fraction for exact common-frame gaps, on the original iid disorder
at any offset. Every unchanged field has unit volume cost. Only the number
of sites in the shifted blocks enters the enlargement factor. -/
theorem physical_weighted_moment {η : Type*} [Fintype η] (P : Fin L → τ) (anchor : τ → Fin L) (right : Function.RightInverse anchor P)
    (J Δ : ℝ) (o : ℕ) (move : Finset τ) (s t : η → ι → Config L) (c : η → ι → ℝ)
    (W : η → (Fin L → ℝ) → ℝ≥0∞) (mW : ∀ q, Measurable (W q))
    (invar : ∀ q y (h : τ → ℝ), W q (y+fun j => h (P j))=W q y)
    (B : ℝ≥0∞) (budget : ∀ y, ∑ q, W q y≤B)
    {e b u : ℝ} (he : 0<e) (hb : 0≤b) (hu : 0<u) (small : u<1)
    (density : ∀ q y, W q y≠0 → BareJointGaps.RankFraction (fun i j => (rows P move (s q) (t q) i j:ℝ)) b) :
    let E (ω : Disorder) := energy P anchor J Δ (fun j => ω (o+j.val))
    (∫⁻ ω, ∑ q, W q (fun j => ω (o+j.val))*∏ i, ENNReal.ofReal ((|E ω (s q i)-E ω (t q i)-c q i|⁻¹)^(b*u)) ∂law) ≤
      (ENNReal.ofReal (1+e))^(Finset.univ.filter (fun j => P j∈move)).card*
        (B*(ENNReal.ofReal ((e⁻¹)^(b*u))*(2*max 1 (ENNReal.ofReal (((1/2:ℝ)^u)/(1-u)))))^Fintype.card ι) := by
  exact covariant_weighted_moment P (energy P anchor J Δ) (measurable_energy P anchor J Δ)
    (energy_shift P anchor right J Δ) o move s t c W mW invar B budget he hb hu small density

theorem physical_moment (P : Fin L → τ) (anchor : τ → Fin L) (right : Function.RightInverse anchor P)
    (J Δ : ℝ) (o : ℕ) (move : Finset τ) (s t : ι → Config L) (c : ι → ℝ)
    {e b u : ℝ} (he : 0<e) (hb : 0≤b) (hu : 0<u) (small : u<1)
    (density : BareJointGaps.RankFraction (fun i j => (rows P move s t i j:ℝ)) b) :
    let E (ω : Disorder) := energy P anchor J Δ (fun j => ω (o+j.val))
    (∫⁻ ω, ∏ i, ENNReal.ofReal ((|E ω (s i)-E ω (t i)-c i|⁻¹)^(b*u)) ∂law) ≤
      (ENNReal.ofReal (1+e))^(Finset.univ.filter (fun j => P j∈move)).card*
        (ENNReal.ofReal ((e⁻¹)^(b*u))*(2*max 1 (ENNReal.ofReal (((1/2:ℝ)^u)/(1-u)))))^Fintype.card ι := by
  simpa only [Finset.univ_unique,Finset.sum_singleton,one_mul] using
    physical_weighted_moment P anchor right J Δ o move (fun _ : Unit => s) (fun _ => t) (fun _ => c)
      (fun _ _ => 1) (fun _ => measurable_const) (fun _ _ _ => rfl) 1 (by simp)
      he hb hu small (fun _ _ _ => density)

end BoundedMBL.RepairedBlockSpectrum
