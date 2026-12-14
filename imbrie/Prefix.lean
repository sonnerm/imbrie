import imbrie.BlockStageAlgebra

/-! The finite ordinary-spin prefix as a pointwise function, with exact untruncated tails. -/
noncomputable section
open MBL Matrix NormedSpace BoundedMBL.Interaction
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Prefix
open Birth.Stage (Numerics Cutoff)
open GraphRotation.ConnectorGraded.Exact (defectSum defect_summable)
variable {L N : ℕ}

/-- The origin and its current fully summed descendants. Step zero marks initial soft leaves. -/
structure Origin (L : ℕ) where
  born : ℕ
  source : Regular L
  residual : Op L
  current : Op L

def pendingTotal (xs : List (Origin L)) : Op L := (xs.map Origin.current).sum

def conjugate (A X : Op L) := exp A * X * exp (-A)

theorem conjugate_add (A X Y : Op L) :
    conjugate A (X+Y) = conjugate A X + conjugate A Y := by simp [conjugate,mul_add,add_mul]

theorem integral_add (A X Y : Op L) :
    defectSum A (X+Y) = defectSum A X + defectSum A Y := by
  unfold defectSum
  simp only [map_add,smul_add]
  exact (defect_summable A X).tsum_add (defect_summable A Y)

def transport (A : Op L) (p : Origin L) : Origin L := {p with current := conjugate A p.current}

theorem transport_sum (A : Op L) (xs : List (Origin L)) :
    pendingTotal (xs.map (transport A)) = conjugate A (pendingTotal xs) := by
  induction xs with
  | nil => simp [pendingTotal,conjugate]
  | cons p xs ih =>
    change conjugate A p.current + pendingTotal (xs.map _) = conjugate A (p.current + pendingTotal xs)
    rw [ih,conjugate_add]

def fresh (j : ℕ) (E A : Op L) (gen : Regular L → Generator L) (x : Regular L) : Origin L :=
  let R := ad (gen x).value E + x.value
  ⟨j,x,R,defectSum A R⟩

theorem fresh_sum (j : ℕ) (E A : Op L) (gen : Regular L → Generator L) (xs : List (Regular L)) :
    pendingTotal (xs.map (fresh j E A gen)) = defectSum A (ad (total (xs.map gen)) E + total xs) := by
  induction xs with
  | nil => simp [pendingTotal,ad_apply,GraphRotation.ConnectorGraded.Exact.defectSum_zero]
  | cons x xs ih =>
    change defectSum A (ad (gen x).value E + x.value) + pendingTotal (xs.map _) = _
    rw [ih, ← integral_add]
    congr 1
    simp only [List.map_cons,total_cons,ad_apply,add_mul,mul_add]
    abel

structure State (L N : ℕ) where
  U : unitaryGroup (Config L) ℂ
  diagonal : List (Regular L)
  regular : List (Regular L)
  tail : Tail L N
  pending : List (Origin L)

def State.regularValue (s : State L N) := total s.regular + s.tail.value

def State.Exact (s : State L N) (γ : ℝ) (ω : Disorder) (o : ℤ) : Prop :=
  (s.U : Op L) * boxHam γ ω o L * star (s.U : Op L) =
    bareDiagonal ω o L + total s.diagonal + s.regularValue + pendingTotal s.pending

def leaves (γ : ℝ) (ω : Disorder) (o : ℤ) (L : ℕ) := List.ofFn (leaf γ ω o : Fin L → Regular L)

def softOrigin (x : Regular L) : Origin L := ⟨0,x,x.value,x.value⟩

def initial (N : ℕ) (mask : ℤ → Bool) (γ : ℝ) (ω : Disorder) (o : ℤ) (L : ℕ) : State L N :=
  let xs := leaves γ ω o L
  let hard (x : Regular L) := mask (o+x.visit.lo)
  ⟨1,[],xs.filter hard,.zero,(xs.filter (fun x => !hard x)).map softOrigin⟩

theorem partition_total (xs : List (Regular L)) (p : Regular L → Bool) :
    total (xs.filter p) + total (xs.filter fun x => !p x) = total xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [h, ← ih,add_left_comm,add_assoc]

theorem initial_exact (N : ℕ) (mask : ℤ → Bool) (γ : ℝ) (ω : Disorder) (o : ℤ) (L : ℕ) :
    (initial N mask γ ω o L).Exact γ ω o := by
  have hsoft (xs : List (Regular L)) : pendingTotal (xs.map softOrigin) = total xs := by
    simp [pendingTotal,total,List.map_map,Function.comp_def,softOrigin]
  have hleaves : total (leaves γ ω o L) = ∑ i : Fin L, flipTerm γ ω o i := by
    simp [leaves,total,List.map_ofFn,List.sum_ofFn,Function.comp_def,leaf_value]
  simp only [State.Exact,initial,State.regularValue,Tail.value,total_nil,add_zero, hsoft]
  rw [add_assoc,partition_total,hleaves]
  simp [boxHam]

def select (j : ℕ) (x : Regular L) : Bool := decide (x.degree = j)

def generators (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (j : ℕ) (s : State L N) :=
  ((s.regular.filter (select j)).map offPart).map (invert χ n ω o)

def advance (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (j : ℕ) (s : State L N) : State L N :=
  let chosen := s.regular.filter (select j)
  let carry := s.regular.filter fun x => !select j x
  let ds := s.diagonal ++ chosen.map diagonalPart
  let off := chosen.map offPart
  let gen := invert χ n ω o
  let gs := generators χ n ω o j s
  let ordinary := ds ++ carry
  let A := total gs
  ⟨rotation gs * s.U, ds, carry ++ finiteWords N (correction gs off ordinary),
    .add (.rotate gs s.tail) (wordTail N gs off ordinary),
    s.pending.map (transport A) ++ off.map (fresh j (bareDiagonal ω o L) A gen)⟩

theorem split_total (xs : List (Regular L)) :
    total (xs.map diagonalPart) + total (xs.map offPart) = total xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,total_cons]
    rw [← ih, ← split_value x]
    abel

theorem advance_exact (χ : Cutoff) (n : Numerics) (γ : ℝ) (ω : Disorder) (o : ℤ)
    (j : ℕ) (s : State L N) (hs : s.Exact γ ω o) : (advance χ n ω o j s).Exact γ ω o := by
  let C := s.regular.filter (select j)
  let K := s.regular.filter fun x => !select j x
  let D := s.diagonal ++ C.map diagonalPart
  let P := C.map offPart
  let G := P.map (invert χ n ω o)
  let A := total G
  let E := bareDiagonal ω o L
  let R := D ++ K
  have hsplit : total s.diagonal + total s.regular = total P + total R := by
    change _ = total (C.map offPart) + total ((s.diagonal ++ C.map diagonalPart) ++ K)
    rw [total_append,total_append, ← partition_total s.regular (select j)]
    change total s.diagonal + (total C + total K) = _
    rw [← split_total C]
    abel
  have init : (s.U : Op L)*boxHam γ ω o L*star (s.U : Op L) =
      E+total P+total R+s.tail.value+pendingTotal s.pending := by
    rw [hs]
    change E+total s.diagonal+(total s.regular+s.tail.value)+pendingTotal s.pending = _
    calc _ = E+(total s.diagonal+total s.regular)+s.tail.value+pendingTotal s.pending := by abel
         _ = _ := by rw [hsplit]; abel
  have hstate := BlockStage.transported_step A E (total P) (total R) s.tail.value (pendingTotal s.pending)
    _ _ init (split_series N G E P R)
  change ((rotation G * s.U : unitaryGroup _ ℂ) : Op L) * boxHam γ ω o L * star _ =
    E + total D + (total (K ++ finiteWords N (correction G P R)) +
      (conjugate A s.tail.value + (wordTail N G P R).value)) +
      pendingTotal (s.pending.map (transport A) ++ P.map (fresh j E A (invert χ n ω o)))
  have hp (xs ys : List (Origin L)) : pendingTotal (xs++ys) = pendingTotal xs + pendingTotal ys := by
    simp [pendingTotal]
  change ((rotation G : Op L) * (s.U : Op L)) * _ * star ((rotation G : Op L) * (s.U : Op L)) = _
  rw [star_mul,rotation_star,total_append K _,hp,transport_sum,fresh_sum]
  change exp A * _ * _ * (_ * exp (-A)) = _
  rw [show exp A * (s.U : Op L) * boxHam γ ω o L * (star (s.U : Op L) * exp (-A)) =
    conjugate A ((s.U : Op L) * boxHam γ ω o L * star (s.U : Op L)) by simp [conjugate,mul_assoc]]
  change conjugate A _ = _ at hstate
  rw [hstate,show total R = total D + total K from total_append D K]
  change _ = _ + (_ + defectSum A (ad A E + total P))
  abel

/-- Number of prefix choices made is the recursion index. The cutoff and mask are fixed across steps. -/
def run (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ)
    (ω : Disorder) (o : ℤ) (L : ℕ) : ℕ → State L N
  | 0 => initial N mask γ ω o L
  | k+1 => advance χ n ω o (k+1) (run χ n N mask γ ω o L k)

theorem run_exact (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ)
    (ω : Disorder) (o : ℤ) (L k : ℕ) : (run χ n N mask γ ω o L k).Exact γ ω o := by
  induction k with
  | zero => exact initial_exact ..
  | succ k ih => exact advance_exact _ _ _ _ _ _ _ ih

def prefixState (n : Numerics) (a₀ : ℕ) (γ : ℝ) (ω : Disorder) (o : ℤ) (L : ℕ) : State L (a₀-1) :=
  run Cutoff.witness n (a₀-1) (Birth.Stage.hardMask n.τ0 ω) γ ω o L (a₀-1)

theorem advance_floor (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ)
    (j : ℕ) (s : State L N) (floor : ∀ x ∈ s.regular, j ≤ x.degree) :
    ∀ x ∈ (advance χ n ω o j s).regular, j < x.degree := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨hm,hn⟩ := List.mem_filter.mp h
    have hj := floor x hm
    simp [select] at hn
    omega
  · obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp h
    apply Nat.lt_of_lt_of_le _ (correction_floor _ _ _ j k ?_ x hk)
    · exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ (by omega))
    · intro g hg
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hg
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      exact floor z (List.mem_filter.mp hz).1

theorem run_floor (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ)
    (ω : Disorder) (o : ℤ) (L k : ℕ) :
    ∀ x ∈ (run χ n N mask γ ω o L k).regular, k < x.degree := by
  induction k with
  | zero => exact fun x _ => x.positive
  | succ k ih => exact advance_floor _ _ _ _ _ _ ih

theorem run_diagonal (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ)
    (ω : Disorder) (o : ℤ) (L k : ℕ) :
    ∀ x ∈ (run χ n N mask γ ω o L k).diagonal, x.value.IsDiag ∧ x.degree ≤ k := by
  induction k with
  | zero => simp [run,initial]
  | succ k ih =>
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact ⟨(ih x h).1,(ih x h).2.trans (Nat.le_succ _)⟩
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      have hd := (List.mem_filter.mp hy).2
      simp only [select,decide_eq_true_eq] at hd
      exact ⟨pinch_value y ▸ Matrix.isDiag_diagonal _, hd.le⟩

/-- Display 6, with powers of the physical coupling already included in each sector. -/
theorem prefix_exact (n : Numerics) (a₀ : ℕ) (γ : ℝ) (ω : Disorder) (o : ℤ) (L : ℕ) :
    let s := prefixState n a₀ γ ω o L
    s.Exact γ ω o ∧ (∀ x ∈ s.diagonal, x.value.IsDiag ∧ x.degree ≤ a₀-1) ∧
      ∀ x ∈ s.regular, a₀ ≤ x.degree := by
  intro s
  refine ⟨run_exact ..,fun x hx => run_diagonal _ _ _ _ _ _ _ _ _ x hx,?_⟩
  intro x hx
  have h := run_floor Cutoff.witness n (a₀-1) (Birth.Stage.hardMask n.τ0 ω) γ ω o L (a₀-1) x hx
  omega

end ImbrieModel.Prefix
