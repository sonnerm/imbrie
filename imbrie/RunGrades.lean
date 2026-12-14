import imbrie.RunFirstBirth

/-! Grade floors and commutation for the one-site first regular window. -/
noncomputable section
open MBL Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.RegularRun
open Prefix
open Birth.Stage (Cutoff Numerics hardMask)
variable {L N : ℕ}

private theorem layer_bound (G : List (Generator L)) (X : List (Regular L)) (j a : ℕ)
    (hg : ∀ g ∈ G, j ≤ g.degree) (hx : ∀ x ∈ X, a ≤ x.degree) (k : ℕ) :
    ∀ x ∈ layer G X k, a+k*j ≤ x.degree := by
  induction k with
  | zero => simpa [layer] using hx
  | succ k ih =>
    intro x hm
    obtain ⟨g,gm,h⟩ := List.mem_flatMap.mp hm
    obtain ⟨y,ym,h⟩ := List.mem_flatMap.mp h
    split at h
    · obtain rfl := List.mem_singleton.mp h
      have := ih y ym
      have := hg g gm
      change _ ≤ g.degree+y.degree
      rw [Nat.succ_mul]
      omega
    · contradiction

theorem weak_grade (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (β : ℝ) (a b : ℕ)
    (room : b ≤ a + max 1 ⌊β*a⌋₊) (s : State 1 N) (floor : ∀ x ∈ s.regular, a ≤ x.degree) :
    ∀ x ∈ (weak χ n ω o β a b s).regular, b ≤ x.degree := by
  let C := s.regular.filter (selected a b)
  let K := s.regular.filter fun x => !selected a b x
  let P := C.map Prefix.offPart
  let D := C.map diagonalPart
  let G := P.map (generator χ n ω o β a s)
  have c : ∀ x ∈ C, a ≤ x.degree := fun x hx => floor x (List.mem_filter.mp hx).1
  have carry : ∀ x ∈ K, b ≤ x.degree := by
    intro x hx
    obtain ⟨hm,hn⟩ := List.mem_filter.mp hx
    have f := floor x hm
    simp [selected,f] at hn
    exact hn
  have g : ∀ x ∈ G, max 1 ⌊β*a⌋₊ ≤ x.degree := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact le_rfl
  have bnd (X : List (Regular 1)) (f : ∀ x ∈ X, a ≤ x.degree) (k : ℕ) (q : ℝ) :
      ∀ x ∈ (layer G X (k+1)).map (scale q), b ≤ x.degree := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have hh := layer_bound G X _ a g f (k+1) y hy
    change b ≤ y.degree
    rw [Nat.succ_mul] at hh
    omega
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact carry _ h
  · obtain ⟨k,_,h⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp h with h | h
    · exact bnd P (by intro z hz; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz; exact c y hy) k _ x h
    · apply bnd (D++K) _ k _ x h
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        exact c y hy
      · exact floor z (List.mem_filter.mp hz).1

theorem first_floor (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (γ β : ℝ) (a b : ℕ)
    (room : b ≤ a + max 1 ⌊β*a⌋₊) :
    (∀ x ∈ (afterPrefix χ n ω o γ β a b).regular, b ≤ x.degree) ∧
    ∀ x, (afterPrefix χ n ω o γ β a b).tail.Occurs x → b ≤ x.degree := by
  constructor
  · apply weak_grade _ _ _ _ _ _ _ room
    intro x hx
    have f := run_floor χ n (b-1) (hardMask n.τ0 ω) γ ω o 1 (a-1) x hx
    omega
  · intro x hx
    have := tail_floor hx
    omega

theorem promoted_diagonal (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (γ β : ℝ) (a b : ℕ) :
    ∀ x ∈ (afterPrefix χ n ω o γ β a b).diagonal, x.value.IsDiag := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact (run_diagonal χ n (b-1) (hardMask n.τ0 ω) γ ω o 1 (a-1) x hx).1
  · obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact pinch_value y ▸ Matrix.isDiag_diagonal _

def Reference.commutes (ω : Disorder) (o : ℤ) : Reference → Prop
  | .strong K => Commute K K
  | .ordinary ds => ∀ A ∈ (bareDiagonal ω o 1 :: ds.map Term.value),
      ∀ B ∈ (bareDiagonal ω o 1 :: ds.map Term.value), Commute A B

theorem run_commutes (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (γ β Cdim : ℝ) (a b : ℕ) :
    (run χ n ω o γ β Cdim a b).ref.commutes ω o := by
  let t := trial χ n ω o γ β Cdim a b
  change (finish ω o b t).ref.commutes ω o
  by_cases hb : t.decision ω o b = .born
  · simp [finish,hb,Reference.commutes]
  · simp only [finish,hb,↓reduceIte,Reference.commutes]
    have diag (M : Op 1) (hm : M ∈ bareDiagonal ω o 1 :: t.state.diagonal.map Term.value) : M.IsDiag := by
      rcases List.mem_cons.mp hm with rfl | h
      · exact Matrix.isDiag_diagonal _
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
        exact promoted_diagonal χ n ω o γ β a b x hx
    intro A ha B hb'
    have a := diag A ha
    have b' := diag B hb'
    rw [← a.diagonal_diag,← b'.diagonal_diag]
    change diagonal _ * diagonal _ = diagonal _ * diagonal _
    simp [Matrix.diagonal_mul_diagonal,mul_comm]

theorem output_floor (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (γ β Cdim : ℝ) (a b : ℕ)
    (room : b ≤ a + max 1 ⌊β*a⌋₊) :
    let v := (run χ n ω o γ β Cdim a b).regular
    (∀ x ∈ v.listed, b ≤ x.degree) ∧ ∀ x, v.tail.Occurs x → b ≤ x.degree := by
  intro v
  let t := trial χ n ω o γ β Cdim a b
  have weakFloor := (first_floor χ n ω o γ β a b room).1
  change ∀ x ∈ t.state.regular, b ≤ x.degree at weakFloor
  constructor
  · change ∀ x ∈ (finish ω o b t).regular.listed, b ≤ x.degree
    by_cases hb : t.decision ω o b = .born
    · simp only [finish,hb,↓reduceIte,List.mem_append]
      intro x hx
      exact hx.elim (weakFloor x) ((release_grade b t.origins).1 x)
    · simpa only [finish,hb,↓reduceIte] using weakFloor
  · intro x hx
    have := tail_floor hx
    omega

open Birth.Geometry (Ival)

/-- A successful birth in the one-cell physical box. Coordinates are absolute. -/
structure BirthEntry where
  scale : ℕ
  base : Ival
  quantum : Ival
  guard : Ival
  deriving DecidableEq

structure History where
  hard : Bool
  births : List BirthEntry
  deriving DecidableEq

/-- The restriction of the prescribed history to this box and its first window. -/
def history (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (γ β Cdim : ℝ) (a b : ℕ) : History :=
  let t := trial χ n ω o γ β Cdim a b
  let p := Ival.point o
  ⟨hardMask n.τ0 ω o, if t.decision ω o b = .born then [⟨a,p,p,p⟩] else []⟩

end ImbrieModel.RegularRun
