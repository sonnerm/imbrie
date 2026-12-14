import imbrie.ext.bounded_mbl.LieTailInteraction
open MBL Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.Interaction
universe u
variable {L : ℕ} {ι κ : Type u} [Fintype ι] [Fintype κ]

theorem lieTail_cert_two (A : Interaction L ι) (V : Interaction L κ) (c : ℕ → ℝ) (c0 : c 0=0)
    (c1 : c 1=0) (co : ∀ n, 0≤c n ∧ c n≤(n.factorial:ℝ)⁻¹) (ne : ∀ j, (V.region j).Nonempty)
    (ia : A.Intervals) (iv : V.Intervals) {μ ν a b : ℝ} (hν : 0≤ν) (h : ν<μ)
    (ha : 0≤a) (hb : 0≤b) (ga : A.Bounded μ a) (v : V.Bounded μ b)
    (small : 4*Real.exp 1*a/(μ-ν)<1) :
    let q := 4*Real.exp 1*a/(μ-ν)
    let R := lieTail A V c
    R.Intervals ∧ R.Bounded ν (b*q^2/(1-q)) ∧
    HasSum (fun n => (scaled (c n) (nested A V n)).total) R.total ∧
    ∀ S, HasSum (fun n => (scaled (c n) (nested A V n)).piece S) (R.term S) := by
  intro q R
  let P (n : ℕ) := scaled (c n) (nested A V n)
  have wn (n : ℕ) : ∀ j, ((nested A V n).region j).Nonempty := by
    induction n with
    | zero => exact ne
    | succ n ih => exact fun j => (ih j.2).mono Finset.subset_union_right
  have bound (i) : Summable (fun n => siteMass (P n) ν i) ∧ (∑' n, siteMass (P n) ν i)≤b*q^2/(1-q) := by
    have hs := conjugation_tail_le A V hν h ha hb ga v small 2 i
    let f (n : ℕ) := siteMass (P n) ν i
    have z : f 0=0 := by simp [f,P,scaled_mass (co 0).1,c0]
    have z1 : f 1=0 := by simp [f,P,scaled_mass (co 1).1,c1]
    have leN (n : ℕ) : f (2+n) ≤ siteMass (nested A V (2+n)) ν i/(2+n).factorial := by
      dsimp only [f,P]; rw [scaled_mass (co _).1,div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (co _).2 (siteMass_nonneg ..)
    have sm := Summable.of_nonneg_of_le (fun n => siteMass_nonneg (P (2+n)) ν i) leN hs.1
    change Summable (fun n => f (2+n)) at sm
    have sum : HasSum f (∑' n, f (2+n)) := (hasSum_nat_add_iff' 2).mp
      (by simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,z,z1,add_zero,sub_zero,Nat.add_comm 2] using sm.hasSum)
    exact ⟨sum.summable,sum.tsum_eq.le.trans ((sm.tsum_le_tsum leN hs.1).trans (by simpa only [siteMass,q,pow_one] using hs.2))⟩
  obtain ⟨T,tot,bd,reg,terms⟩ := resum_local P hν (fun n j empty => ((wn n j).ne_empty empty).elim) bound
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

def fromTwo (c : ℕ → ℝ) (n : ℕ) := if 2≤n then c n else 0

theorem fromTwo_bounds {c : ℕ → ℝ} (co : ∀ n, 0≤c n ∧ c n≤(n.factorial:ℝ)⁻¹) (n : ℕ) :
    0≤fromTwo c n ∧ fromTwo c n≤(n.factorial:ℝ)⁻¹ := by
  unfold fromTwo
  split_ifs
  · exact co n
  · exact ⟨le_rfl, by positivity⟩

theorem lieTail_total_split {A : Interaction L ι} {V : Interaction L κ} {c : ℕ → ℝ} (c0 : c 0=0)
    (all : HasSum (fun n => (scaled (c n) (nested A V n)).total) (lieTail A V c).total)
    (tail : HasSum (fun n => (scaled (fromTwo c n) (nested A V n)).total) (lieTail A V (fromTwo c)).total) :
    (lieTail A V c).total = (scaled (c 1) (A.bracket V)).total + (lieTail A V (fromTwo c)).total := by
  have one : HasSum (fun n : ℕ => if n=1 then (scaled (c 1) (A.bracket V)).total else 0) _ := hasSum_ite_eq 1 _
  apply all.unique ((one.add tail).congr_fun ?_)
  intro n
  rcases n with _|n
  · simp [fromTwo,c0,scaled_total]
  rcases n with _|n
  · simp [fromTwo,nested,scaled_total]
    change (scaled (c 1) (A.bracket V)).total = _ + (scaled 0 (A.bracket V)).total
    simp [scaled_total]
  · simp [fromTwo]

end BoundedMBL.Interaction
