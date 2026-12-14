import imbrie.ClearGeneratorField
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import imbrie.ClearLiePrice
import imbrie.ext.bounded_mbl.SweptRepairCanonicalDiagonal

/-! # Field response of a clear Schrieffer–Wolff step

The uninstalled bank `R−V` is retained. The new diagonal takes the canonical
short part of the matrix entries of the nonlinear correction. Both the
increment and its value on a configuration are independent of term labels.
-/

noncomputable section
open MBL BoundedMBL BoundedMBL.Multiscale MeasureTheory Matrix NormedSpace
open scoped Matrix.Norms.L2Operator Classical
namespace ImbrieModel.Multiscale.ClearDiagonalField
open SweptPulledLie SweptRepairCanonicalDiagonal
variable {L : ℕ} {ι κ χ : Type} [Fintype ι] [Fintype κ] [Fintype χ]

/-- The cutoff acts on the diagonal function of the whole matrix. -/
def matrixShort (Q : Op L) (d : ℕ) (s : Config L) : ℝ :=
  short (fun z => (Q z z).re) d s

def increment (A : Interaction L ι) (R : Interaction L κ) (V : Interaction L χ)
    (d : ℕ) (s : Config L) : ℝ :=
  matrixShort (correction A R V).total d s

/-- The nonlinear correction is the exact conjugated matrix after removing
the original background and the retained linear bank. -/
theorem increment_eq_rotated (A : Interaction L ι) (R : Interaction L κ) (V : Interaction L χ)
    (D : Op L) (cancel : A.total*D-D*A.total = -V.total)
    (ia : A.Intervals) (ir : R.Intervals) (iv : V.Intervals)
    {a b v ν μ : ℝ} (hn : 0 ≤ ν) (hm : ν < μ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 ≤ v)
    (ga : A.Bounded μ a) (rb : R.Bounded μ b) (vb : V.Bounded μ v)
    (small : 4*Real.exp 1*a/(μ-ν) < 1) (d : ℕ) :
    increment A R V d =
      matrixShort (exp A.total*(D+R.total)*exp (-A.total) - D - (R.total-V.total)) d := by
  have form := (eliminate A R V D cancel ia ir iv hn hm ha hb hv ga rb vb small).1
  rw [form]
  have eq : D+(R.total-V.total)+(correction A R V).total-D-(R.total-V.total) =
      (correction A R V).total := by abel
  rw [eq]
  rfl

/-- Measurability passes through every canonical cutoff, with no condition on
how the matrices were represented by interactions. -/
theorem matrixShort_measurable {Ω : Type*} [MeasurableSpace Ω] (Q : Ω → Op L)
    (mq : ∀ s : Config L, Measurable fun ω => (Q ω s s).re) (d : ℕ) (s : Config L) :
    Measurable fun ω => matrixShort (Q ω) d s := by
  unfold matrixShort short long
  apply (mq s).sub
  apply Finset.measurable_sum
  intro a _
  apply Finset.measurable_sum
  intro b _
  split_ifs
  · unfold piece
    exact ((mq _).sub (mq _)).sub ((mq _).sub (mq _))
  · exact measurable_const

private theorem energy_total {η : Type} [Fintype η] (Q : Interaction L η) (s : Config L) :
    Q.energy s = (Q.total s s).re := by
  simp [Interaction.energy, Interaction.total, Matrix.sum_apply, Complex.re_sum]

/-- The grouped changes of the three input operators suffice. No difference
of individual equally labelled output terms appears in the estimate. -/
theorem increment_price (M : ℝ) (hm : 0<M) :
    ∃ z₀ C : ℝ, 0<z₀ ∧ 0<C ∧ ∀ {z h : ℝ}, 0<z → z≤z₀ → 0≤h →
    ∀ {L : ℕ} {ι κ χ : Type} [Fintype ι] [Fintype κ] [Fintype χ]
      (A A' : Interaction L ι) (R R' : Interaction L κ) (V V' : Interaction L χ),
      A.Bounded (1/256) (M*z) → A'.Bounded (1/256) (M*z) →
      R.Bounded (1/256) (M*z) → V.Bounded (1/256) (M*z) →
      responseMass (1/256) A A'≤M*h → responseMass (1/256) R R'≤M*h →
      responseMass (1/256) V V'≤M*h →
      ∀ d s, |increment A R V d s-increment A' R' V' d s|≤C*z*h := by
  obtain ⟨z₀,B,h₀,hB,feedback⟩ := ClearLiePrice.correction_price M hm
  let C := (1+loss (1/512) 0)*B
  have lossPos : 0<1+loss (1/512) 0 := by norm_num [loss]
  refine ⟨z₀,C,h₀,mul_pos lossPos hB,?_⟩
  intro z h hz small hh L ι κ χ _ _ _ A A' R R' V V' ga ga' rb vb da dr dv d s
  have price := feedback hz small hh A A' R R' V V' ga ga' rb vb da dr dv
  have shortBound := short_response (correction A R V) (correction A' R' V')
    (by norm_num : 0<(1/512:ℝ)) d s
  have eq (U : Interaction L ι) (Y : Interaction L κ) (W : Interaction L χ) :
      increment U Y W d s = short (correction U Y W).energy d s := by
    have eq : (fun z => ((correction U Y W).total z z).re) = (correction U Y W).energy :=
      funext fun z => (energy_total _ z).symm
    simp only [increment,matrixShort,eq]
  rw [eq,eq]
  exact shortBound.trans ((mul_le_mul_of_nonneg_left price lossPos.le).trans_eq (by dsimp [C]; ring))

/-- A two-endpoint test on clear field fibers. It only asks for local site
masses at the endpoints and grouped input responses, before exponentiation. -/
def ClearInputs (o : ℤ) (B : ImbrieModel.Disorder → Hulls L)
    (A : ImbrieModel.Disorder → Interaction L ι) (R : ImbrieModel.Disorder → Interaction L κ)
    (V : ImbrieModel.Disorder → Interaction L χ) (M z : ℝ) : Prop :=
  ∀ (ω : ImbrieModel.Disorder) (i : Fin L) (x y : ℝ),
    let f := vary ω (o+(i.val:ℤ))
    Clear (B (f x)) i → Clear (B (f y)) i →
    (A (f x)).Bounded (1/256) (M*z) ∧ (A (f y)).Bounded (1/256) (M*z) ∧
    (R (f x)).Bounded (1/256) (M*z) ∧ (V (f x)).Bounded (1/256) (M*z) ∧
    responseMass (1/256) (A (f x)) (A (f y))≤M*|x-y| ∧
    responseMass (1/256) (R (f x)) (R (f y))≤M*|x-y| ∧
    responseMass (1/256) (V (f x)) (V (f y))≤M*|x-y|

/-- The constants are uniform over the volume, cutoff, order and input
banks. With input mass `M z`, the installed gap response costs `C z`. -/
theorem clear_lie_gapResponse (M : ℝ) (hm : 0<M) :
    ∃ z₀ C : ℝ, 0<z₀ ∧ 0<C ∧ ∀ {L : ℕ} {o : ℤ} {B B' : ImbrieModel.Disorder → Hulls L}
      {E : ImbrieModel.Disorder → Config L → ℝ} {θ z b : ℝ}
      {ι κ χ : Type} [Fintype ι] [Fintype κ] [Fintype χ]
      (A : ImbrieModel.Disorder → Interaction L ι) (R : ImbrieModel.Disorder → Interaction L κ)
      (V : ImbrieModel.Disorder → Interaction L χ) (d : ℕ),
      GapResponse o B E θ → (∀ ω i, Clear (B' ω) i → Clear (B ω) i) →
      0<z → z≤z₀ → C*z≤b → ClearInputs o B' A R V M z →
      GapResponse o B' (fun ω s => E ω s+increment (A ω) (R ω) (V ω) d s) (θ+b) := by
  obtain ⟨z₀,J,h₀,hJ,priced⟩ := increment_price M hm
  refine ⟨z₀,2*J,h₀,by positivity,?_⟩
  intro L o B B' E θ z b ι κ χ _ _ _ A R V d old keep hz small budget inputs
  apply gapResponse_install old keep
  intro ω s u i _ x y f diff hx hy
  obtain ⟨ga,ga',rb,vb,da,dr,dv⟩ := inputs ω i x y hx hy
  have hit := priced hz small (abs_nonneg (x-y)) (A (f x)) (A (f y)) (R (f x)) (R (f y))
    (V (f x)) (V (f y)) ga ga' rb vb da dr dv d
  have hs := abs_le.mp (hit s)
  have hu := abs_le.mp (hit u)
  have pay := mul_le_mul_of_nonneg_right budget (abs_nonneg (x-y))
  dsimp only [diff]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- At arbitrary positive order, input mass `M exp(-2 c t k)` gives the
increment `exp(-c t k)` on top of the incoming response, uniformly in `k`. -/
theorem scheduled_gapResponse (M c : ℝ) (hM : 0<M) (hc : 0<c) :
    ∃ T : ℝ, ∀ {t : ℝ} {L k : ℕ} {o : ℤ} {B B' : ImbrieModel.Disorder → Hulls L}
      {E : ImbrieModel.Disorder → Config L → ℝ} {θ : ℝ},
      T≤t → 1≤k → ∀ {ι κ χ : Type} [Fintype ι] [Fintype κ] [Fintype χ]
      (A : ImbrieModel.Disorder → Interaction L ι) (R : ImbrieModel.Disorder → Interaction L κ)
      (V : ImbrieModel.Disorder → Interaction L χ) (d : ℕ),
      GapResponse o B E θ → (∀ ω i, Clear (B' ω) i → Clear (B ω) i) →
      ClearInputs o B' A R V M (Real.exp (-2*c*t*k)) →
      GapResponse o B' (fun ω s => E ω s+increment (A ω) (R ω) (V ω) d s)
        (θ + Real.exp (-c*t*k)) := by
  obtain ⟨z₀,C,h₀,hC,step⟩ := clear_lie_gapResponse M hM
  let η := min 1 (min z₀ (1/C))
  have pos : 0<η := lt_min zero_lt_one (lt_min h₀ (by positivity))
  have η1 : η≤1 := min_le_left _ _
  have ηz : η≤z₀ := (min_le_right _ _).trans (min_le_left _ _)
  have ηC : η≤1/C := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨-Real.log η/c,?_⟩
  intro t L k o B B' E θ high hk ι κ χ _ _ _ A R V d old keep inputs
  have logneg := Real.log_nonpos pos.le η1
  have ht := (div_le_iff₀ hc).mp high
  have ct : 0≤c*t := by linarith
  have kn : (1:ℝ)≤k := by exact_mod_cast hk
  let x := Real.exp (-c*t*k)
  have small : x≤η := by
    rw [← Real.exp_log pos]
    apply Real.exp_le_exp.mpr
    nlinarith only [ht,mul_le_mul_of_nonneg_left kn ct]
  have x0 : 0≤x := (Real.exp_pos _).le
  have sq : Real.exp (-2*c*t*k)=x*x := by
    dsimp [x]; rw [← Real.exp_add]; congr 1; ring
  have price : C*x ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (small.trans ηC)
  apply step A R V d old keep (Real.exp_pos _) _ _ inputs
  · rw [sq]
    exact (mul_le_of_le_one_right x0 (small.trans η1)).trans (small.trans ηz)
  · rw [sq, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right price x0).trans_eq (one_mul _)

/-- Specialization to the installed energy and response in a physical class. -/
theorem physical_gapResponse (M c : ℝ) (hM : 0<M) (hc : 0<c) :
    ∃ T : ℝ, ∀ {P γ t} {p : Prices t} {o L k} (y : ScaleClass P γ t p o L k),
      T≤t → 1≤k → ∀ {B' : ImbrieModel.Disorder → Hulls L}
      {ι κ χ : Type} [Fintype ι] [Fintype κ] [Fintype χ]
      (A : ImbrieModel.Disorder → Interaction L ι) (R : ImbrieModel.Disorder → Interaction L κ)
      (V : ImbrieModel.Disorder → Interaction L χ) (d : ℕ),
      (∀ ω i, Clear (B' ω) i → Clear (y.paid ω) i) →
      ClearInputs o B' A R V M (Real.exp (-2*c*t*k)) →
      GapResponse o B' (fun ω s => y.energy ω s+increment (A ω) (R ω) (V ω) d s)
        (p.slope k + Real.exp (-c*t*k)) := by
  obtain ⟨T, step⟩ := scheduled_gapResponse M c hM hc
  refine ⟨T, ?_⟩
  intro P γ t p o L k y ht hk B' ι κ χ _ _ _ A R V d keep clear
  exact step ht hk A R V d y.response keep clear

/-- Centering at the midpoint of the extremal configurations halves an
all-pair oscillation bound. This removes an unrestricted field-dependent scalar. -/
theorem centered_diagonal_norm (e : Config L → ℝ) {a : ℝ}
    (osc : ∀ s u, |e s-e u| ≤ 2*a) :
    ∃ z : ℝ, ‖diagonal (fun s => (e s : ℂ)) - (z:ℂ) • 1‖ ≤ a := by
  obtain ⟨s,_,bot⟩ := Finset.exists_min_image Finset.univ e Finset.univ_nonempty
  obtain ⟨u,_,top⟩ := Finset.exists_max_image Finset.univ e Finset.univ_nonempty
  let z := (e s+e u)/2
  have span := (abs_le.mp (osc u s)).2
  have ha : 0 ≤ a := by
    have h := osc s s
    simp only [sub_self,abs_zero] at h
    linarith
  have eq : diagonal (fun q => (e q : ℂ)) - (z:ℂ) • 1 =
      diagonal (fun q => ((e q-z:ℝ):ℂ)) := by
    ext b c
    by_cases h : b=c
    · subst c; simp
    · simp [h]
  refine ⟨z, ?_⟩
  rw [eq, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg ha).mpr
  intro q
  simp only [Complex.norm_real, Real.norm_eq_abs]
  have lo := bot q (Finset.mem_univ q)
  have hi := top q (Finset.mem_univ q)
  dsimp [z]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- On a clear fiber the complete incoming installed diagonal has the physical
unit field response, up to a scalar and an operator error of norm at most θ|u-v|. -/
theorem incoming_matrix_secant {o : ℤ} {B : ImbrieModel.Disorder → Hulls L}
    {E : ImbrieModel.Disorder → Config L → ℝ} {θ : ℝ} (response : GapResponse o B E θ)
    (hn : 0≤θ) (ω : ImbrieModel.Disorder) (i : Fin L) (u v : ℝ)
    (hu : Clear (B (vary ω (o+(i.val:ℤ)) u)) i) (hv : Clear (B (vary ω (o+(i.val:ℤ)) v)) i) :
    let f := vary ω (o+(i.val:ℤ))
    ∃ z : ℝ, ‖diagonal (fun s => (E (f u) s : ℂ)) - diagonal (fun s => (E (f v) s : ℂ))
      - ((u-v:ℝ):ℂ) • siteOp i (pauli 2) - (z:ℂ) • 1‖ ≤ θ*|u-v| := by
  intro f
  let C (s : Config L) := (E (f u) s-bareEnergy (f u) o s)-(E (f v) s-bareEnergy (f v) o s)
  have osc (s w : Config L) : |C s-C w| ≤ 2*(θ*|u-v|) := by
    simpa only [← mul_assoc] using response.correction_secant_all hn ω s w i u v hu hv
  obtain ⟨z,bound⟩ := centered_diagonal_norm C osc
  refine ⟨z, ?_⟩
  have eq : diagonal (fun s => (E (f u) s : ℂ)) - diagonal (fun s => (E (f v) s : ℂ))
      - ((u-v:ℝ):ℂ) • siteOp i (pauli 2) = diagonal (fun s => (C s:ℂ)) := by
    ext s w
    rw [Anderson.siteOp_pauli_two]
    by_cases sw : s=w
    · subst w
      have sign : Anderson.zsign (s i) = (spinSign (s i):ℂ) := by
        generalize s i = b
        fin_cases b <;> norm_num [Anderson.zsign, spinSign]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, sign]
      have val := bare_field_sub ω o s i u v
      change bareEnergy (f u) o s-bareEnergy (f v) o s = _ at val
      dsimp [C]
      exact_mod_cast (show E (f u) s-E (f v) s-(u-v)*spinSign (s i) =
        (E (f u) s-bareEnergy (f u) o s)-(E (f v) s-bareEnergy (f v) o s) by linarith)
    · simp [sw]
  rw [eq]
  exact bound

/-- Borel input matrices and supports. The supports may depend on the disorder. -/
structure MeasurableBank {Ω : Type*} [MeasurableSpace Ω] (A : Ω → Interaction L ι) : Prop where
  term : ∀ j, Measurable (fun ω => (A ω).term j)
  region : ∀ j S, MeasurableSet {ω | (A ω).region j = S}

namespace MeasurableBank
open Interaction
variable {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Interaction L ι} {V : Ω → Interaction L κ}

omit [Fintype ι] in
theorem of_entries (mt : ∀ j s w, Measurable fun ω => (A ω).term j s w)
    (regions : ∀ j S, MeasurableSet {ω | (A ω).region j = S}) : MeasurableBank A :=
  ⟨fun j => measurable_pi_iff.mpr (fun s => measurable_pi_iff.mpr (fun w => mt j s w)), regions⟩

omit [Fintype ι] [Fintype κ] in
private theorem bracket (a : MeasurableBank A) (v : MeasurableBank V) :
    MeasurableBank fun ω => (A ω).bracket (V ω) := by
  constructor
  · rintro ⟨i,j⟩
    exact ((a.term i).mul (v.term j)).sub ((v.term j).mul (a.term i))
  · rintro ⟨i,j⟩ S
    have eq : {ω | ((A ω).bracket (V ω)).region (i,j) = S} =
        ⋃ (I : Region L) (J : Region L), if I∪J=S then
          {ω | (A ω).region i=I} ∩ {ω | (V ω).region j=J} else ∅ := by
      ext ω
      simp only [Set.mem_iUnion]
      constructor
      · intro h
        refine ⟨(A ω).region i, (V ω).region j, ?_⟩
        rw [ite_eq_left (show (A ω).region i ∪ (V ω).region j = S from h)]
        exact ⟨rfl,rfl⟩
      · rintro ⟨I,J,h⟩
        split_ifs at h with eq
        · change (A ω).region i ∪ (V ω).region j = S
          rw [show (A ω).region i = I from h.1, show (V ω).region j = J from h.2, eq]
        · exact h.elim
    rw [eq]
    apply MeasurableSet.iUnion
    intro I
    apply MeasurableSet.iUnion
    intro J
    split_ifs
    · exact (a.region i I).inter (v.region j J)
    · exact MeasurableSet.empty

omit [Fintype ι] in
private theorem scaled (a : MeasurableBank A) (c : ℝ) :
    MeasurableBank fun ω => Interaction.scaled c (A ω) :=
  ⟨fun j => (measurable_const (a := (c:ℂ))).smul (a.term j), a.region⟩

omit [Fintype ι] [Fintype κ] in
private theorem append (a : MeasurableBank A) (v : MeasurableBank V) :
    MeasurableBank fun ω => (A ω).append (V ω) := by
  constructor
  · rintro (j|j)
    · exact a.term j
    · exact v.term j
  · rintro (j|j)
    · exact a.region j
    · exact v.region j

private theorem grouped (a : MeasurableBank A) (S : Region L) :
    Measurable fun ω => (A ω).piece S :=
  Finset.measurable_sum _ fun j _ => (a.term j).ite (a.region j S) measurable_const

/-- Each finite-support coefficient of the Lie tail is measurable as a
totalized sum, independently of the estimates used for its convergence. -/
theorem lieTail (a : MeasurableBank A) (v : MeasurableBank V) (c : ℕ → ℝ) :
    MeasurableBank fun ω => Interaction.lieTail (A ω) (V ω) c := by
  have nest (n : ℕ) : MeasurableBank fun ω => Interaction.nested (A ω) (V ω) n := by
    induction n with
    | zero => exact v
    | succ n ih => exact a.bracket ih
  constructor
  · intro S
    exact Measurable.tsum fun n => ((nest n).scaled (c n)).grouped S
  · intro j S
    by_cases eq : j=S <;> simp [Interaction.lieTail,eq]

/-- Every supportwise Lie sum is Borel as a totalized sum in the finite
matrix space. Convergence and smallness conditions can be almost sure. -/
theorem correction {R : Ω → Interaction L χ} (a : MeasurableBank A) (r : MeasurableBank R)
    (v : MeasurableBank V) : MeasurableBank fun ω => SweptPulledLie.correction (A ω) (R ω) (V ω) := by
  exact (a.lieTail v _).append (a.lieTail (r.append (v.scaled (-1))) _)

theorem total (a : MeasurableBank A) : Measurable fun ω => (A ω).total :=
  Finset.measurable_sum _ fun j _ => a.term j

theorem increment {R : Ω → Interaction L χ} (a : MeasurableBank A) (r : MeasurableBank R)
    (v : MeasurableBank V) (d : ℕ) (s : Config L) :
    Measurable fun ω => ClearDiagonalField.increment (A ω) (R ω) (V ω) d s := by
  apply matrixShort_measurable
  intro u
  have op := (a.correction r v).total
  exact Complex.measurable_re.comp ((measurable_pi_apply u).comp ((measurable_pi_apply u).comp op))

end MeasurableBank
end ImbrieModel.Multiscale.ClearDiagonalField
