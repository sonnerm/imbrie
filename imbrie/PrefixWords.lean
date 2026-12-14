import imbrie.PrefixSector

/-! Fixed-depth word sums, the integral residual, and the exact positive-arity tail. -/
noncomputable section
open MBL Matrix NormedSpace BoundedMBL.Interaction
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Prefix
open GraphRotation.ConnectorGraded.Exact (bch_defect defectSum defect_summable)
variable {L : ℕ}

def total {b : Bool} (xs : List (Term L b)) : Op L := (xs.map Term.value).sum

@[simp] theorem total_nil {b : Bool} : total ([] : List (Term L b)) = 0 := rfl
@[simp] theorem total_cons {b : Bool} (x : Term L b) (xs : List (Term L b)) :
    total (x::xs) = x.value + total xs := rfl
@[simp] theorem total_append {b : Bool} (xs ys : List (Term L b)) :
    total (xs ++ ys) = total xs + total ys := by simp [total]

def children (g : Generator L) (xs : List (Regular L)) : List (Regular L) :=
  xs.flatMap fun x => if Joins g.visit x.visit then [bracket g x] else []

def layer (gs : List (Generator L)) (xs : List (Regular L)) : ℕ → List (Regular L)
  | 0 => xs
  | p+1 => gs.flatMap fun g => children g (layer gs xs p)

theorem children_total (g : Generator L) (xs : List (Regular L)) :
    total (children g xs) = ad g.value (total xs) := by
  induction xs with
  | nil => simp [children]
  | cons x xs ih =>
    change total ((if Joins g.visit x.visit then [bracket g x] else []) ++ children g xs) = _
    rw [total_append, ih, total_cons, map_add]
    by_cases h : Joins g.visit x.visit
    · simp [h,bracket_value]
    · simp [h, ← bracket_value, separated_zero g x h]

theorem attach_total (gs : List (Generator L)) (xs : List (Regular L)) :
    total (gs.flatMap fun g => children g xs) = ad (total gs) (total xs) := by
  induction gs with
  | nil => simp [ad_apply]
  | cons g gs ih =>
    rw [List.flatMap_cons, total_append, children_total, ih, total_cons]
    simp only [ad_apply,add_mul,mul_add]
    abel

theorem layer_total (gs : List (Generator L)) (xs : List (Regular L)) (p : ℕ) :
    total (layer gs xs p) = (ad (total gs)^p) (total xs) := by
  induction p with
  | zero => simp [layer]
  | succ p ih =>
    rw [layer, attach_total, ih, pow_succ']
    rfl

theorem layer_floor (gs : List (Generator L)) (xs : List (Regular L)) (j : ℕ)
    (hj : ∀ g ∈ gs, j ≤ g.degree) (p : ℕ) :
    ∀ x ∈ layer gs xs p, p*j+1 ≤ x.degree := by
  induction p with
  | zero => intro x _; have := x.positive; omega
  | succ p ih =>
    intro x hx
    obtain ⟨g,hg,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨y,hy,hx⟩ := List.mem_flatMap.mp hx
    split at hx
    · obtain rfl := List.mem_singleton.mp hx
      have := ih y hy
      have := hj g hg
      change _ ≤ g.degree+y.degree
      rw [Nat.succ_mul]
      omega
    · contradiction

theorem scaled_total (c : ℝ) (xs : List (Regular L)) :
    total (xs.map (scale c)) = (c : ℂ) • total xs := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,scale_value,smul_add]

/-- Index k represents positive commutator depth k+1. -/
def correction (gs : List (Generator L)) (off ordinary : List (Regular L)) (k : ℕ) :=
  ((layer gs off (k+1)).map (scale ((k+1 : ℕ) / ((k+2).factorial : ℝ)))) ++
    (layer gs ordinary (k+1)).map (scale ((k+1).factorial : ℝ)⁻¹)

theorem correction_floor (gs : List (Generator L)) (off ordinary : List (Regular L)) (j k : ℕ)
    (hg : ∀ g ∈ gs, j ≤ g.degree) :
    ∀ x ∈ correction gs off ordinary k, (k+1)*j+1 ≤ x.degree := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact layer_floor gs off j hg (k+1) y hy
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact layer_floor gs ordinary j hg (k+1) y hy

theorem correction_series (gs : List (Generator L)) (E : Op L) (off ordinary : List (Regular L)) :
    let A := total gs
    let P := total off
    let R := total ordinary
    HasSum (fun k => total (correction gs off ordinary k))
      (exp A * (E+P+R) * exp (-A) - (E+R) - defectSum A (ad A E+P)) := by
  intro A P R
  apply (bch_defect A E P R).congr_fun
  intro k
  simp [correction,scaled_total,layer_total,A,P,R]

def finiteWords (N : ℕ) (f : ℕ → List (Regular L)) := (List.range N).flatMap f

theorem finite_total (N : ℕ) (f : ℕ → List (Regular L)) :
    total (finiteWords N f) = ∑ k ∈ Finset.range N, total (f k) := by
  induction N with
  | zero => rfl
  | succ n ih => simp [finiteWords,List.range_succ,Finset.sum_range_succ,← ih,finiteWords]

/-- Each series node carries the lower grade of every word and convergence in operator norm.
Transport keeps previously excluded grades since each attached generator has positive degree. -/
inductive Tail (L N : ℕ) where
  | zero
  | series (words : ℕ → List (Regular L)) (above : ∀ k x, x ∈ words k → N < x.degree)
      (converges : Summable fun k => total (words k))
  | rotate (gs : List (Generator L)) (old : Tail L N)
  | add (left right : Tail L N)

def Tail.value {N : ℕ} : Tail L N → Op L
  | .zero => 0
  | .series words _ _ => ∑' k, total (words k)
  | .rotate gs old => exp (total gs) * old.value * exp (-total gs)
  | .add X Y => X.value + Y.value

def wordTail (N : ℕ) (gs : List (Generator L)) (off ordinary : List (Regular L)) : Tail L N :=
  .series (fun k => correction gs off ordinary (k+N))
    (fun k x hx => by
      have h := correction_floor gs off ordinary 1 (k+N) (fun g _ => g.positive) x hx
      omega)
    ((summable_nat_add_iff (f := fun k => total (correction gs off ordinary k)) N).mpr
      (correction_series gs (0 : Op L) off ordinary).summable)

theorem split_series (N : ℕ) (gs : List (Generator L)) (E : Op L) (off ordinary : List (Regular L)) :
    let A := total gs
    let P := total off
    let R := total ordinary
    total (finiteWords N (correction gs off ordinary)) + (wordTail N gs off ordinary).value =
      exp A * (E+P+R) * exp (-A) - (E+R) - defectSum A (ad A E+P) := by
  intro A P R
  rw [finite_total]
  exact ((correction_series gs E off ordinary).summable.sum_add_tsum_nat_add N).trans
    (correction_series gs E off ordinary).tsum_eq

theorem gen_total_skew (gs : List (Generator L)) : star (total gs) = -total gs := by
  induction gs with
  | nil => simp
  | cons g gs ih => simp [star_add, generator_skew,ih,add_comm]

def rotation (gs : List (Generator L)) : unitaryGroup (Config L) ℂ :=
  ⟨exp (total gs), GraphRotation.ConnectorGraded.Exact.exp_unitary (gen_total_skew gs)⟩

theorem rotation_star (gs : List (Generator L)) : star (rotation gs : Op L) = exp (-total gs) := by
  change star (exp _) = _
  rw [star_exp,gen_total_skew]

end ImbrieModel.Prefix
