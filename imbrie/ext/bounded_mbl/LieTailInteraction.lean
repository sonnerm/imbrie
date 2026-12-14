import imbrie.ext.bounded_mbl.LieFieldResponse

/-! # Canonical measurable support decomposition of a Lie tail -/

open MBL Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.Interaction
universe u
variable {L : ℕ} {ι κ : Type u} [Fintype ι] [Fintype κ]

def lieTail (A : Interaction L ι) (V : Interaction L κ) (c : ℕ → ℝ) : Interaction L (Finset (Fin L)) where
  region := id
  term S := ∑' n, (scaled (c n) (nested A V n)).piece S
  supported S j hj P := Commute.tsum_right _ (fun n =>
    (scaled (c n) (nested A V n)).bySupport.supported S j hj P)

theorem lieTail_piece (A : Interaction L ι) (V : Interaction L κ) (c : ℕ → ℝ) (S : Finset (Fin L)) :
    (lieTail A V c).piece S=(lieTail A V c).term S := by
  change (∑ w, if w=S then (lieTail A V c).term w else 0)=_
  rw [Finset.sum_eq_single S] <;> simp_all

/-- At positive order an empty union of supports gives a zero commutator. -/
theorem lieTail_cert_any (A : Interaction L ι) (V : Interaction L κ) (c : ℕ → ℝ) (c0 : c 0=0)
    (co : ∀ n, 0≤c n ∧ c n≤(n.factorial:ℝ)⁻¹)
    (ia : A.Intervals) (iv : V.Intervals) {μ ν a b : ℝ} (hν : 0≤ν) (h : ν<μ)
    (ha : 0≤a) (hb : 0≤b) (ga : A.Bounded μ a) (v : V.Bounded μ b)
    (small : 4*Real.exp 1*a/(μ-ν)<1) :
    let q := 4*Real.exp 1*a/(μ-ν)
    let R := lieTail A V c
    R.Intervals ∧ R.Bounded ν (b*q/(1-q)) ∧
    HasSum (fun n => (scaled (c n) (nested A V n)).total) R.total ∧
    ∀ S, HasSum (fun n => (scaled (c n) (nested A V n)).piece S) (R.term S) := by
  intro q R
  let P (n : ℕ) := scaled (c n) (nested A V n)
  have empty (n) (j) (eq : (P n).region j=∅) : (P n).term j=0 := by
    cases n with
    | zero => simp [P,scaled,c0]
    | succ n =>
      change A.region j.1 ∪ (nested A V n).region j.2=∅ at eq
      have both := Finset.union_eq_empty.mp eq
      have dis : Disjoint (A.region j.1) ((nested A V n).region j.2) := by simp [both.1]
      have comm := (commute_supported_disjoint (A.supported j.1) ((nested A V n).supported j.2) dis).eq
      change (c (n+1):ℂ) • (A.term j.1 * _ - _ * A.term j.1)=0
      rw [comm,sub_self,smul_zero]
  have bound (i) : Summable (fun n => siteMass (P n) ν i) ∧ (∑' n, siteMass (P n) ν i)≤b*q/(1-q) := by
    have hs := conjugation_tail_le A V hν h ha hb ga v small 1 i
    let f (n : ℕ) := siteMass (P n) ν i
    have z : f 0=0 := by simp [f,P,scaled_mass (co 0).1,c0]
    have leN (n : ℕ) : f (1+n) ≤ siteMass (nested A V (1+n)) ν i/(1+n).factorial := by
      dsimp only [f,P]; rw [scaled_mass (co _).1,div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (co _).2 (siteMass_nonneg ..)
    have sm := Summable.of_nonneg_of_le (fun n => siteMass_nonneg (P (1+n)) ν i) leN hs.1
    change Summable (fun n => f (1+n)) at sm
    have sum : HasSum f (∑' n, f (1+n)) := (hasSum_nat_add_iff' 1).mp
      (by simpa only [Finset.sum_range_one,z,sub_zero,Nat.add_comm 1] using sm.hasSum)
    exact ⟨sum.summable,sum.tsum_eq.le.trans ((sm.tsum_le_tsum leN hs.1).trans (by simpa only [siteMass,q,pow_one] using hs.2))⟩
  obtain ⟨T,tot,bd,reg,terms⟩ := resum_local P hν empty bound
  have tid : T=R := by
    cases T with
    | mk region term sup =>
      have rr : region=id := funext reg
      subst region
      have tt : term=R.term := funext fun S => (terms S).tsum_eq.symm
      subst term
      rfl
  subst T
  exact ⟨resum_intervals P (fun n => intervals_scaled (nested_intervals ia iv n) _) R (fun _ => rfl)
    (fun _ => rfl),bd,tot,terms⟩

theorem lieTail_cert_of_nonempty (A : Interaction L ι) (V : Interaction L κ) (c : ℕ → ℝ) (c0 : c 0=0)
    (co : ∀ n, 0≤c n ∧ c n≤(n.factorial:ℝ)⁻¹) (ne : (∀ j, (A.region j).Nonempty) ∨ (∀ j, (V.region j).Nonempty))
    (ia : A.Intervals) (iv : V.Intervals) {μ ν a b : ℝ} (hν : 0≤ν) (h : ν<μ)
    (ha : 0≤a) (hb : 0≤b) (ga : A.Bounded μ a) (v : V.Bounded μ b)
    (small : 4*Real.exp 1*a/(μ-ν)<1) :
    let q := 4*Real.exp 1*a/(μ-ν)
    let R := lieTail A V c
    R.Intervals ∧ R.Bounded ν (b*q/(1-q)) ∧
    HasSum (fun n => (scaled (c n) (nested A V n)).total) R.total ∧
    ∀ S, HasSum (fun n => (scaled (c n) (nested A V n)).piece S) (R.term S) :=
  by
    cases ne <;> exact lieTail_cert_any A V c c0 co ia iv hν h ha hb ga v small

theorem lieTail_cert (A : Interaction L ι) (V : Interaction L κ) (c : ℕ → ℝ) (c0 : c 0=0)
    (co : ∀ n, 0≤c n ∧ c n≤(n.factorial:ℝ)⁻¹) (ne : ∀ j, (V.region j).Nonempty)
    (ia : A.Intervals) (iv : V.Intervals) {μ ν a b : ℝ} (hν : 0≤ν) (h : ν<μ)
    (ha : 0≤a) (hb : 0≤b) (ga : A.Bounded μ a) (v : V.Bounded μ b)
    (small : 4*Real.exp 1*a/(μ-ν)<1) :
    let q := 4*Real.exp 1*a/(μ-ν)
    let R := lieTail A V c
    R.Intervals ∧ R.Bounded ν (b*q/(1-q)) ∧
    HasSum (fun n => (scaled (c n) (nested A V n)).total) R.total ∧
    ∀ S, HasSum (fun n => (scaled (c n) (nested A V n)).piece S) (R.term S) :=
  lieTail_cert_of_nonempty A V c c0 co (Or.inr ne) ia iv hν h ha hb ga v small

/-- Measurability term by term includes the full nonlinear tail. -/
theorem lieTail_measurable (A : Disorder → Interaction L ι) (V : Disorder → Interaction L κ)
    (c : ℕ → ℝ) (regA : ∀ ω, (A ω).region=(A 0).region) (regV : ∀ ω, (V ω).region=(V 0).region)
    (ma : ∀ j s t, Measurable fun ω => (A ω).term j s t)
    (mv : ∀ j s t, Measurable fun ω => (V ω).term j s t)
    (conv : ∀ ω S, HasSum (fun n => (scaled (c n) (nested (A ω) (V ω) n)).piece S)
      ((lieTail (A ω) (V ω) c).term S)) (S : Finset (Fin L)) (s t : Config L) :
    Measurable fun ω => (lieTail (A ω) (V ω) c).term S s t := by
  have m (n : ℕ) : ∀ j s t, Measurable fun ω => (nested (A ω) (V ω) n).term j s t := by
    induction n with
    | zero => exact mv
    | succ n ih =>
      rintro ⟨j,w⟩ s t
      simp only [nested,bracket,Matrix.sub_apply,Matrix.mul_apply]
      exact (Finset.measurable_sum _ (fun k _ => (ma j s k).mul (ih w k t))).sub
        (Finset.measurable_sum _ (fun k _ => (ih w s k).mul (ma j k t)))
  let P ω n := scaled (c n) (nested (A ω) (V ω) n)
  have pm (n : ℕ) : Measurable fun ω => (P ω n).piece S s t := by
    simp only [P,piece_scaled,Matrix.smul_apply,smul_eq_mul]
    apply measurable_const.mul
    simp only [piece,Matrix.sum_apply]
    apply Finset.measurable_sum; intro w _
    have eq (ω) := congrFun (nested_regions (regA ω) (regV ω) n) w
    by_cases yes : (nested (A 0) (V 0) n).region w=S
    · simpa only [eq,yes,ite_true] using m n w s t
    · simp only [eq,ite_eq_right yes]; exact measurable_const
  apply measurable_of_tendsto_metrizable (f := fun n ω => ∑ k ∈ Finset.range n, (P ω k).piece S s t)
    (fun n => Finset.measurable_sum _ fun k _ => pm k)
  apply tendsto_pi_nhds.mpr; intro ω
  have h := ((continuous_apply_apply s t).tendsto _).comp (conv ω S).tendsto_sum_nat
  change Filter.Tendsto (fun n => (∑ k ∈ Finset.range n, (P ω k).piece S) s t) _ _ at h
  simpa only [Matrix.sum_apply] using h

end BoundedMBL.Interaction
