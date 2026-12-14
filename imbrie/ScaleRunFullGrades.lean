import imbrie.ScaleRunVolume
import imbrie.ScaleRunGrades

noncomputable section
open MBL Matrix
open scoped Classical
namespace ImbrieModel.ScaleRun.FullBox
open Prefix
open Birth.Stage (Cutoff Numerics)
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
    (room : b ≤ a + max 1 (paid L β a)) (s : State L N) (floor : ∀ x ∈ s.regular, a ≤ x.degree) :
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
  have g : ∀ x ∈ G, max 1 (paid L β a) ≤ x.degree := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact le_rfl
  have bnd (X : List (Regular L)) (f : ∀ x ∈ X, a ≤ x.degree) (k : ℕ) (q : ℝ) :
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

theorem generator_span (d : Data) (a : ℕ) (s : State L N) (x : Regular L) :
    L ≤ 3 * (generator d.χ d.n d.ω d.o d.β a s x).degree := by
  change L ≤ 3*max 1 (max ((L+2)/3) _)
  omega

theorem promotion (d : Data) (a b : ℕ) (s : Archive L N) :
    (rotate d.χ d.n d.ω d.o d.β a b s).state.diagonal =
      s.state.diagonal ++ (s.state.regular.filter (selected a b)).map diagonalPart := rfl

theorem supported_two (d : Data) (x : Regular 2) (h : ∃ i : Fin 2, x.visit.Mem i.val)
    (crowded : 1 ≤ ⌊d.β*x.degree⌋₊) : Volume.supported d x :=
  ⟨Volume.two_site_footprint d.o x.visit h,by omega⟩

end ImbrieModel.ScaleRun.FullBox
