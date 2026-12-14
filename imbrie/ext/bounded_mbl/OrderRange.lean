import imbrie.ext.bounded_mbl.CubicLieTail
import imbrie.ext.bounded_mbl.RetainedInteraction

/-! # Perturbative degree and the range of exact Lie series

A nonzero word inherits the sum of the degrees of its letters. Bounds on the
support per unit of degree make low orders vanish on every sufficiently large
support. The resulting spatial tail is paid by powers of the Lie ratio.
-/

open MBL Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.Interaction
universe u
variable {L : ℕ} {ι κ : Type u} [Fintype ι] [Fintype κ]

/-- The support budget is imposed only on active terms. -/
def RangeByDegree (V : Interaction L ι) (degree : ι → ℕ) (sites : ℕ) : Prop :=
  ∀ j, V.term j ≠ 0 → (V.region j).card ≤ sites * degree j

omit [Fintype ι] [Fintype κ] in
theorem RangeByDegree.bracket {A : Interaction L ι} {V : Interaction L κ}
    {d : ι → ℕ} {e : κ → ℕ} {s : ℕ} (a : A.RangeByDegree d s)
    (v : V.RangeByDegree e s) :
    (A.bracket V).RangeByDegree (fun p => d p.1+e p.2) s := by
  rintro ⟨i,j⟩ nz
  have ai : A.term i ≠ 0 := fun h => nz (by simp [Interaction.bracket,h])
  have vj : V.term j ≠ 0 := fun h => nz (by simp [Interaction.bracket,h])
  exact (Finset.card_union_le ..).trans ((Nat.add_le_add (a i ai) (v j vj)).trans_eq
    (Nat.mul_add ..).symm)

def wordDegree (d : ι → ℕ) (e : κ → ℕ) : (n : ℕ) → Word ι κ n → ℕ
  | 0 => e
  | n+1 => fun p => d p.1 + wordDegree d e n p.2

omit [Fintype ι] [Fintype κ] in
theorem RangeByDegree.nested {A : Interaction L ι} {V : Interaction L κ}
    {d : ι → ℕ} {e : κ → ℕ} {s : ℕ} (a : A.RangeByDegree d s)
    (v : V.RangeByDegree e s) (n : ℕ) :
    (nested A V n).RangeByDegree (wordDegree d e n) s := by
  induction n with
  | zero => exact v
  | succ n ih => exact a.bracket ih

omit [Fintype ι] [Fintype κ] in
private theorem wordDegree_const (d e n : ℕ) (w : Word ι κ n) :
    wordDegree (fun _ => d) (fun _ => e) n w = n*d+e := by
  induction n with
  | zero => simp [wordDegree]
  | succ n ih => change d+wordDegree _ _ n w.2 = _
                 rw [ih,Nat.succ_mul]; omega

/-- For homogeneous letters, every low-order coefficient on a large physical
support vanishes separately, before any summation or norm inequality. -/
theorem nested_piece_zero {A : Interaction L ι} {V : Interaction L κ}
    {s d e : ℕ} (a : A.RangeByDegree (fun _ => d) s)
    (v : V.RangeByDegree (fun _ => e) s) (n : ℕ) (S : Finset (Fin L))
    (large : s*(n*d+e) < S.card) : (nested A V n).piece S = 0 := by
  unfold piece
  apply Finset.sum_eq_zero
  intro x _
  split_ifs with eq
  · by_contra nz
    have bound := a.nested v n x nz
    rw [wordDegree_const,eq] at bound
    omega
  · rfl

/-- The actual coefficient series with its first N orders set to zero. -/
def fromOrder (N : ℕ) (c : ℕ → ℝ) (n : ℕ) := if N ≤ n then c n else 0

theorem lieTail_bounded_fromOrder (A : Interaction L ι) (V : Interaction L κ)
    (N : ℕ) (c : ℕ → ℝ) (co : ∀ n, 0≤c n ∧ c n≤(n.factorial:ℝ)⁻¹)
    (ne : ∀ j, (V.region j).Nonempty)
    {μ ν a b : ℝ} (hν : 0≤ν) (h : ν<μ) (ha : 0≤a) (hb : 0≤b)
    (ga : A.Bounded μ a) (v : V.Bounded μ b) (small : 4*Real.exp 1*a/(μ-ν)<1) :
    let q := 4*Real.exp 1*a/(μ-ν)
    (lieTail A V (fromOrder N c)).Bounded ν (b*q^N/(1-q)) := by
  intro q
  let P (n : ℕ) := scaled (fromOrder N c n) (nested A V n)
  have wn (n : ℕ) : ∀ j, ((nested A V n).region j).Nonempty := by
    induction n with
    | zero => exact ne
    | succ n ih => exact fun j => (ih j.2).mono Finset.subset_union_right
  have bound (i) : Summable (fun n => siteMass (P n) ν i) ∧
      (∑' n, siteMass (P n) ν i)≤b*q^N/(1-q) := by
    have hs := conjugation_tail_le A V hν h ha hb ga v small N i
    let f (n : ℕ) := siteMass (P n) ν i
    have leN (n : ℕ) : f (N+n) ≤ siteMass (nested A V (N+n)) ν i/(N+n).factorial := by
      dsimp only [f,P,fromOrder]
      rw [ite_eq_left (by omega),scaled_mass (co _).1,div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (co _).2 (siteMass_nonneg ..)
    have sm := Summable.of_nonneg_of_le (fun n => siteMass_nonneg (P (N+n)) ν i) leN hs.1
    change Summable (fun n => f (N+n)) at sm
    have zero : ∑ i ∈ Finset.range N, f i = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have lt := Finset.mem_range.mp hn
      simp [f,P,fromOrder,not_le.mpr lt,scaled_mass]
    have sum : HasSum f (∑' n, f (N+n)) := (hasSum_nat_add_iff' N).mp
      (by simpa only [zero,sub_zero,Nat.add_comm N] using sm.hasSum)
    exact ⟨sum.summable,sum.tsum_eq.le.trans ((sm.tsum_le_tsum leN hs.1).trans hs.2)⟩
  obtain ⟨T,_,bd,reg,terms⟩ := resum_local P hν (fun n j eq => ((wn n j).ne_empty eq).elim) bound
  have eq : T=lieTail A V (fromOrder N c) := by
    cases T with
    | mk region term sup =>
      have rr : region=id := funext reg
      subst region
      have tt : term=(lieTail A V (fromOrder N c)).term := funext fun S => (terms S).tsum_eq.symm
      subst term
      rfl
  exact eq ▸ bd

/-- Physical range cutoff on the *untruncated* Lie series. Every order n < N
fits below R; the geometric factor comes from the actual nested generators. -/
theorem lieTail_long_by_degree {A : Interaction L ι} {V : Interaction L κ}
    {s d e : ℕ} (ra : A.RangeByDegree (fun _ => d) s)
    (rv : V.RangeByDegree (fun _ => e) s) (R N : ℕ)
    (fits : ∀ n < N, s*(n*d+e)<R)
    (c : ℕ → ℝ) (co : ∀ n, 0≤c n ∧ c n≤(n.factorial:ℝ)⁻¹)
    (ne : ∀ j, (V.region j).Nonempty)
    {μ ν a b : ℝ} (hν : 0≤ν) (h : ν<μ) (ha : 0≤a) (hb : 0≤b)
    (ga : A.Bounded μ a) (v : V.Bounded μ b) (small : 4*Real.exp 1*a/(μ-ν)<1) :
    let q := 4*Real.exp 1*a/(μ-ν)
    ((lieTail A V c).long R).Bounded ν (b*q^N/(1-q)) := by
  intro q
  have eq : (lieTail A V c).long R = (lieTail A V (fromOrder N c)).long R := by
    have ext {X Y : Interaction L (Finset (Fin L))} (hr : X.region=Y.region)
        (ht : X.term=Y.term) : X=Y := by cases X; cases Y; congr
    refine ext ?_ ?_
    · rfl
    funext S
    change (if R ≤ S.card then (lieTail A V c).term S else 0) =
      (if R ≤ S.card then (lieTail A V (fromOrder N c)).term S else 0)
    split_ifs with large
    · apply tsum_congr
      intro n
      by_cases keep : N ≤ n
      · simp [fromOrder,keep]
      · have z := nested_piece_zero ra rv n S ((fits n (Nat.lt_of_not_ge keep)).trans_le large)
        simp [piece_scaled,z]
    · rfl
  rw [eq]
  exact bounded_select _ (lieTail_bounded_fromOrder A V N c co ne hν h ha hb ga v small)

/-- Finite Taylor polynomial as a finite interaction indexed by physical supports. -/
def lieHead (A : Interaction L ι) (V : Interaction L κ) (c : ℕ → ℝ) (N : ℕ) :
    Interaction L (Finset (Fin L)) where
  region := id
  term S := ∑ n ∈ Finset.range N, (scaled (c n) (nested A V n)).piece S
  supported S j hj P := by
    apply Commute.sum_right
    intro n _
    exact (scaled (c n) (nested A V n)).bySupport.supported S j hj P

theorem lieHead_range {A : Interaction L ι} {V : Interaction L κ}
    {s d e : ℕ} (ra : A.RangeByDegree (fun _ => d) s)
    (rv : V.RangeByDegree (fun _ => e) s) (c : ℕ → ℝ) (N R : ℕ)
    (fits : ∀ n < N, s*(n*d+e) < R) (S : Finset (Fin L)) (long : R ≤ S.card) :
    (lieHead A V c N).term S = 0 := by
  change ∑ n ∈ Finset.range N, (scaled (c n) (nested A V n)).piece S = 0
  apply Finset.sum_eq_zero
  intro n hn
  rw [piece_scaled,nested_piece_zero ra rv n S ((fits n (Finset.mem_range.mp hn)).trans_le long),
    smul_zero]

/-- Exact supportwise reconstruction. The summability premise is provided by
the termwise HasSum in the existing Lie-tail certificates. -/
theorem lieHead_add_tail_term (A : Interaction L ι) (V : Interaction L κ) (c : ℕ → ℝ)
    (N : ℕ) (S : Finset (Fin L))
    (conv : Summable (fun n => (scaled (c n) (nested A V n)).piece S)) :
    (lieHead A V c N).term S + (lieTail A V (fromOrder N c)).term S =
      (lieTail A V c).term S := by
  let t (n : ℕ) := (scaled (fromOrder N c n) (nested A V n)).piece S
  have eq (k : ℕ) : t (k+N) = (scaled (c (k+N)) (nested A V (k+N))).piece S := by
    simp [t,fromOrder]
  have sm : Summable (fun k => t (k+N)) := by
    simpa only [eq] using (summable_nat_add_iff N).mpr conv
  have z : ∑ k ∈ Finset.range N, t k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [t,fromOrder,not_le.mpr (Finset.mem_range.mp hk),piece_scaled]
  have shift := ((summable_nat_add_iff N).mp sm).sum_add_tsum_nat_add N
  rw [z,zero_add] at shift
  change _ + ∑' n, t n = _
  rw [← shift]
  simpa only [lieHead,lieTail,eq] using conv.sum_add_tsum_nat_add N

end BoundedMBL.Interaction
