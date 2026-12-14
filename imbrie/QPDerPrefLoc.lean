import imbrie.QPDerFam
import imbrie.QUPreLine

/-! # QPDerPrefLoc · locality of the run families along a pivot line (package DER-PREF)

`QUPreLine.Good.still` says a family of the prefix run is constant along a line moving only the
field of a *soft* site. Here the same for a *hard* site `y₀` outside the visit: `Loc`. Together with
`Good` it is carried through `fRun` (`gl_fRun`). This is what makes the derivative of every record
that does not visit the pivot vanish. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace QPDerPref
open ImbrieModel ImbrieModel.Prefix QUPreLine QPDerFam
open Birth.Stage (Cutoff Numerics)
open Birth.Geometry (Ival)
variable {L : ℕ} {ω : ℝ → Disorder} {o : ℤ} {μ : ℤ → Bool} {y₀ : ℤ}

/-- A family whose visit does not contain the site `y₀` is constant along a line moving only the
field of `y₀`. -/
def Loc (o y₀ : ℤ) {b : Bool} (f : ℝ → Term L b) : Prop :=
  ¬ (f 0).visit.Mem (y₀ - o) → ∀ u s, (f u).row s = (f 0).row s

/-- `Good` and `Loc` together. -/
def GoodL (ω : ℝ → Disorder) (o : ℤ) (μ : ℤ → Bool) (y₀ : ℤ) {b : Bool} (f : ℝ → Term L b) : Prop :=
  Good ω o μ f ∧ Loc o y₀ f

theorem loc_leaf (hω : Line ω) (γ : ℝ) (o y₀ : ℤ) (i : Fin L) :
    Loc o y₀ (fun u => leaf γ (ω u) o i) := by
  intro _ u s
  show γ * transverse (ω u) (o + i.val) = γ * transverse (ω 0) (o + i.val)
  rw [hω.tr]

theorem loc_scale (c : ℝ) {f : ℝ → Regular L} (hf : Loc o y₀ f) :
    Loc o y₀ (fun u => scale c (f u)) := by
  intro h u s
  show c * (f u).row s = c * (f 0).row s
  rw [hf h u s]

theorem loc_bracket {g : ℝ → Generator L} {x : ℝ → Regular L} (hg : Good ω o μ g)
    (hx : Good ω o μ x) (lg : Loc o y₀ g) (lx : Loc o y₀ x) :
    Loc o y₀ (fun u => bracket (g u) (x u)) := by
  intro h u s
  have h1 : ¬ (g 0).visit.Mem (y₀ - o) := fun hm => h (mem_of_le (Ival.left_le_hull _ _) hm)
  have h2 : ¬ (x 0).visit.Mem (y₀ - o) := fun hm => h (mem_of_le (Ival.right_le_hull _ _) hm)
  show (g u).row s * (x u).row (s + (g u).flip) - (x u).row s * (g u).row (s + (x u).flip) =
    (g 0).row s * (x 0).row (s + (g 0).flip) - (x 0).row s * (g 0).row (s + (x 0).flip)
  rw [hg.flip u, hx.flip u, lg h1 u s, lg h1 u (s + (x 0).flip), lx h2 u s,
    lx h2 u (s + (g 0).flip)]

theorem loc_invert (hω : Line ω) (hf : OnlyField ω y₀) (χ : Cutoff) (n : Numerics)
    {x : ℝ → Regular L} (hx : Good ω o μ x) (lx : Loc o y₀ x) :
    Loc o y₀ (fun u => invert χ n (ω u) o (x u)) := by
  intro h u s
  show χ.fδ (cutoff n (ω u) o (x u).visit)
      (bareEnergy (ω u) o s - bareEnergy (ω u) o (s + (x u).flip)) * (x u).row s =
    χ.fδ (cutoff n (ω 0) o (x 0).visit)
      (bareEnergy (ω 0) o s - bareEnergy (ω 0) o (s + (x 0).flip)) * (x 0).row s
  have h' : ¬ (x 0).visit.Mem (y₀ - o) := h
  have hsoft : ∀ i : ℤ, (x 0).visit.Mem i → o + i ≠ y₀ := by
    intro i hi he
    apply h'
    rw [← eq_sub_of_add_eq' he]; exact hi
  have hQ : y₀ ∉ (⟨o + (x 0).visit.lo, (x 0).visit.span⟩ : Ival).sites := by
    intro hm
    have := hsoft (y₀ - o) (mem_visit_of_sites hm)
    exact this (add_sub_cancel o y₀)
  have hfl : ∀ i : Fin L, o + (i.val : ℤ) = y₀ → (x 0).flip i = 0 := by
    intro i hi
    by_contra hne
    have hm : (x 0).visit.Mem i.val := by
      by_contra hm
      exact hne ((x 0).inside i hm)
    exact hsoft i.val hm hi
  rw [hx.visit u, hx.flip u, lx h' u s, gap_still hf o _ hfl s u]
  unfold cutoff
  rw [radius_eq, radius_eq, rad2_still hω hf hQ u]

/-! ## Constructors for `GoodL` -/

theorem gl_leaf (hω : Line ω) (γ : ℝ) (o : ℤ) (y₀ : ℤ) (i : Fin L)
    (hm : μ (o + (i.val : ℤ)) = true) : GoodL ω o μ y₀ (fun u => leaf γ (ω u) o i) :=
  ⟨good_leaf hω γ o i hm, loc_leaf hω γ o y₀ i⟩

theorem gl_scale (c : ℝ) {f : ℝ → Regular L} (hf : GoodL ω o μ y₀ f) :
    GoodL ω o μ y₀ (fun u => scale c (f u)) := ⟨good_scale c hf.1, loc_scale c hf.2⟩

theorem gl_diag {f : ℝ → Regular L} (hf : GoodL ω o μ y₀ f) :
    GoodL ω o μ y₀ (fun u => diagonalPart (f u)) := by
  have e : (fun u => diagonalPart (f u)) =
      fun u => scale (if (f 0).flip = 0 then 1 else 0) (f u) := by
    funext u
    show scale (if (f u).flip = 0 then 1 else 0) (f u) = _
    rw [hf.1.flip u]
  rw [e]
  exact gl_scale _ hf

theorem gl_off {f : ℝ → Regular L} (hf : GoodL ω o μ y₀ f) :
    GoodL ω o μ y₀ (fun u => offPart (f u)) := by
  have e : (fun u => offPart (f u)) =
      fun u => scale (if (f 0).flip = 0 then 0 else 1) (f u) := by
    funext u
    show scale (if (f u).flip = 0 then 0 else 1) (f u) = _
    rw [hf.1.flip u]
  rw [e]
  exact gl_scale _ hf

theorem gl_bracket {g : ℝ → Generator L} {x : ℝ → Regular L} (hg : GoodL ω o μ y₀ g)
    (hx : GoodL ω o μ y₀ x) (hj : Joins (g 0).visit (x 0).visit) :
    GoodL ω o μ y₀ (fun u => bracket (g u) (x u)) :=
  ⟨good_bracket hg.1 hx.1 hj, loc_bracket hg.1 hx.1 hg.2 hx.2⟩

theorem gl_invert (hω : Line ω) (hf : OnlyField ω y₀) (χ : Cutoff) (n : Numerics)
    {x : ℝ → Regular L} (hx : GoodL ω o μ y₀ x) :
    GoodL ω o μ y₀ (fun u => invert χ n (ω u) o (x u)) :=
  ⟨good_invert hω χ n o hx.1, loc_invert hω hf χ n hx.1 hx.2⟩

/-! ## The run -/

theorem gl_fChildren {g : ℝ → Generator L} (hg : GoodL ω o μ y₀ g) {xs : List (ℝ → Regular L)}
    (hx : ∀ x ∈ xs, GoodL ω o μ y₀ x) : ∀ f ∈ fChildren g xs, GoodL ω o μ y₀ f := by
  intro f hf
  unfold fChildren at hf
  obtain ⟨x, hx', hf⟩ := List.mem_flatMap.mp hf
  by_cases hj : Joins (g 0).visit (x 0).visit
  · rw [ite_eq_left hj] at hf
    rw [List.mem_singleton.mp hf]
    exact gl_bracket hg (hx x hx') hj
  · rw [ite_eq_right hj] at hf
    exact absurd hf List.not_mem_nil

theorem gl_fLayer {gs : List (ℝ → Generator L)} (hgs : ∀ g ∈ gs, GoodL ω o μ y₀ g)
    {xs : List (ℝ → Regular L)} (hx : ∀ x ∈ xs, GoodL ω o μ y₀ x) (p : ℕ) :
    ∀ f ∈ fLayer gs xs p, GoodL ω o μ y₀ f := by
  induction p with
  | zero => exact hx
  | succ p ih =>
    intro f hf
    obtain ⟨g, hg, hf⟩ := List.mem_flatMap.mp hf
    exact gl_fChildren (hgs g hg) ih f hf

theorem gl_fCorrection {gs : List (ℝ → Generator L)} (hgs : ∀ g ∈ gs, GoodL ω o μ y₀ g)
    {off ord : List (ℝ → Regular L)} (hoff : ∀ x ∈ off, GoodL ω o μ y₀ x)
    (hord : ∀ x ∈ ord, GoodL ω o μ y₀ x) (k : ℕ) : ∀ f ∈ fCorrection gs off ord k, GoodL ω o μ y₀ f := by
  intro f hf
  rcases List.mem_append.mp hf with h | h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact gl_scale _ (gl_fLayer hgs hoff _ x hx)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact gl_scale _ (gl_fLayer hgs hord _ x hx)

theorem gl_fFiniteWords (N : ℕ) {f : ℕ → List (ℝ → Regular L)}
    (hf : ∀ k, ∀ x ∈ f k, GoodL ω o μ y₀ x) : ∀ x ∈ fFiniteWords N f, GoodL ω o μ y₀ x := by
  intro x hx
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hx
  exact hf k x hk

theorem gl_fAdvance (hω : Line ω) (hof : OnlyField ω y₀) (χ : Cutoff) (n : Numerics) (N : ℕ)
    (j : ℕ) (s : FState L)
    (hr : ∀ f ∈ s.regular, GoodL ω o μ y₀ f) (hd : ∀ f ∈ s.diagonal, GoodL ω o μ y₀ f) :
    (∀ f ∈ (fAdvance χ n N ω o j s).regular, GoodL ω o μ y₀ f) ∧
      ∀ f ∈ (fAdvance χ n N ω o j s).diagonal, GoodL ω o μ y₀ f := by
  have hch : ∀ f ∈ s.regular.filter (fSelect j), GoodL ω o μ y₀ f := fun f hf =>
    hr f (List.mem_filter.mp hf).1
  have hca : ∀ f ∈ s.regular.filter (fun x => !fSelect j x), GoodL ω o μ y₀ f := fun f hf =>
    hr f (List.mem_filter.mp hf).1
  have hds : ∀ f ∈ s.diagonal ++ (s.regular.filter (fSelect j)).map fDiag, GoodL ω o μ y₀ f := by
    intro f hf
    rcases List.mem_append.mp hf with h | h
    · exact hd f h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact gl_diag (hch x hx)
  have hoff : ∀ f ∈ (s.regular.filter (fSelect j)).map fOff, GoodL ω o μ y₀ f := by
    intro f hf
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
    exact gl_off (hch x hx)
  have hgs : ∀ f ∈ ((s.regular.filter (fSelect j)).map fOff).map (fInvert χ n ω o),
      GoodL ω o μ y₀ f := by
    intro f hf
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
    exact gl_invert hω hof χ n (hoff x hx)
  refine ⟨?_, hds⟩
  intro f hf
  rcases List.mem_append.mp hf with h | h
  · exact hca f h
  · exact gl_fFiniteWords N (fun k => gl_fCorrection hgs hoff
      (fun f hf => by
        rcases List.mem_append.mp hf with h | h
        · exact hds f h
        · exact hca f h) k) f h

theorem gl_fRun (hω : Line ω) (hf : OnlyField ω y₀) (χ : Cutoff) (n : Numerics) (N : ℕ)
    (mask : ℤ → Bool) (γ : ℝ) (o : ℤ) (L k : ℕ) :
    (∀ f ∈ (fRun χ n N mask γ ω o L k).regular, GoodL ω o mask y₀ f) ∧
      ∀ f ∈ (fRun χ n N mask γ ω o L k).diagonal, GoodL ω o mask y₀ f := by
  induction k with
  | zero =>
    refine ⟨fun f hf' => ?_, fun f hf' => absurd hf' List.not_mem_nil⟩
    obtain ⟨hf1, hf2⟩ := List.mem_filter.mp hf'
    rw [List.mem_ofFn] at hf1
    obtain ⟨i, rfl⟩ := hf1
    exact gl_leaf hω γ o y₀ i hf2
  | succ k ih => exact gl_fAdvance hω hf χ n N (k+1) _ ih.1 ih.2

end QPDerPref
