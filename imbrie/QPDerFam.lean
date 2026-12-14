import imbrie.QUPreLine

/-! # QPDerFam · the family run: the explicit families behind `QUPreLine.lift_run`

`QUPreLine.lift_run` proves existentially that every list of `Prefix.run` along a line
`ω : ℝ → Disorder` is the evaluation of a fixed list of `Good` families. Here the same run is
written explicitly on lists of families `ℝ → Term L b` (`fRun`), with an evaluation theorem
(`fRun_eval`) and the invariant (`fRun_good`). This is used to carry derivative (jet) bounds
family by family. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace QPDerFam
open ImbrieModel ImbrieModel.Prefix QUPreLine
open Birth.Stage (Cutoff Numerics)
variable {L : ℕ}

/-- evaluation of a list of families at a point of the line -/
def ev {b : Bool} (F : List (ℝ → Term L b)) (u : ℝ) : List (Term L b) := F.map (fun f => f u)

def fBracket (g : ℝ → Generator L) (x : ℝ → Regular L) : ℝ → Regular L := fun u => bracket (g u) (x u)
def fScale (c : ℝ) (x : ℝ → Regular L) : ℝ → Regular L := fun u => scale c (x u)
def fDiag (x : ℝ → Regular L) : ℝ → Regular L := fun u => diagonalPart (x u)
def fOff (x : ℝ → Regular L) : ℝ → Regular L := fun u => offPart (x u)
def fInvert (χ : Cutoff) (n : Numerics) (ω : ℝ → Disorder) (o : ℤ) (x : ℝ → Regular L) :
    ℝ → Generator L := fun u => invert χ n (ω u) o (x u)

def fChildren (g : ℝ → Generator L) (xs : List (ℝ → Regular L)) : List (ℝ → Regular L) :=
  xs.flatMap fun x => if Joins (g 0).visit (x 0).visit then [fBracket g x] else []

def fLayer (gs : List (ℝ → Generator L)) (xs : List (ℝ → Regular L)) : ℕ → List (ℝ → Regular L)
  | 0 => xs
  | p+1 => gs.flatMap fun g => fChildren g (fLayer gs xs p)

def fCorrection (gs : List (ℝ → Generator L)) (off ord : List (ℝ → Regular L)) (k : ℕ) :=
  ((fLayer gs off (k+1)).map (fScale ((k+1 : ℕ) / ((k+2).factorial : ℝ)))) ++
    (fLayer gs ord (k+1)).map (fScale ((k+1).factorial : ℝ)⁻¹)

def fFiniteWords (N : ℕ) (f : ℕ → List (ℝ → Regular L)) := (List.range N).flatMap f

/-- the two lists of a prefix state that the reference energy reads -/
structure FState (L : ℕ) where
  regular : List (ℝ → Regular L)
  diagonal : List (ℝ → Regular L)

def fSelect (j : ℕ) (x : ℝ → Regular L) : Bool := select j (x 0)

def fAdvance (χ : Cutoff) (n : Numerics) (N : ℕ) (ω : ℝ → Disorder) (o : ℤ) (j : ℕ) (s : FState L) :
    FState L :=
  let chosen := s.regular.filter (fSelect j)
  let carry := s.regular.filter fun x => !fSelect j x
  let ds := s.diagonal ++ chosen.map fDiag
  let off := chosen.map fOff
  let gs := off.map (fInvert χ n ω o)
  ⟨carry ++ fFiniteWords N (fCorrection gs off (ds ++ carry)), ds⟩

def fInitial (mask : ℤ → Bool) (γ : ℝ) (ω : ℝ → Disorder) (o : ℤ) (L : ℕ) : FState L :=
  ⟨(List.ofFn (fun i : Fin L => fun u => leaf γ (ω u) o i)).filter (fun f => mask (o + (f 0).visit.lo)), []⟩

def fRun (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ) (ω : ℝ → Disorder) (o : ℤ)
    (L : ℕ) : ℕ → FState L
  | 0 => fInitial mask γ ω o L
  | k+1 => fAdvance χ n N ω o (k+1) (fRun χ n N mask γ ω o L k)

variable {ω : ℝ → Disorder} {o : ℤ} {μ : ℤ → Bool}

/-! ## Generic list lemmas -/

theorem ev_append {b : Bool} (F G : List (ℝ → Term L b)) (u : ℝ) :
    ev (F ++ G) u = ev F u ++ ev G u := List.map_append

theorem ev_map {b b' : Bool} (F : List (ℝ → Term L b)) (T : (ℝ → Term L b) → ℝ → Term L b')
    (G : Term L b → Term L b') (u : ℝ) (h : ∀ f ∈ F, T f u = G (f u)) :
    ev (F.map T) u = (ev F u).map G := by
  unfold ev
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun f hf => h f hf

theorem ev_filter {b : Bool} (F : List (ℝ → Term L b)) (p : Term L b → Bool)
    (q : (ℝ → Term L b) → Bool) (u : ℝ) (h : ∀ f ∈ F, q f = p (f u)) :
    ev (F.filter q) u = (ev F u).filter p := by
  unfold ev
  rw [List.filter_map]
  congr 1
  exact List.filter_congr fun f hf => by simpa using h f hf

theorem ev_flatMap {b' : Bool} {α : Type} (A : List α) (h : α → List (ℝ → Term L b'))
    (h' : α → List (Term L b')) (u : ℝ) (hh : ∀ a ∈ A, ev (h a) u = h' a) :
    ev (A.flatMap h) u = A.flatMap h' := by
  unfold ev
  rw [List.map_flatMap]
  exact List.flatMap_congr fun a ha => hh a ha

/-! ## Evaluation and invariants of the constructors -/

theorem ev_fChildren {g : ℝ → Generator L} (hg : Good ω o μ g) {xs : List (ℝ → Regular L)}
    (hx : ∀ x ∈ xs, Good ω o μ x) (u : ℝ) :
    ev (fChildren g xs) u = children (g u) (ev xs u) := by
  unfold fChildren children ev
  rw [List.map_flatMap, List.flatMap_map]
  refine List.flatMap_congr fun x hx' => ?_
  have hv : Joins (g u).visit (x u).visit ↔ Joins (g 0).visit (x 0).visit := by
    rw [hg.visit u, (hx x hx').visit u]
  by_cases hj : Joins (g 0).visit (x 0).visit
  · rw [ite_eq_left hj, ite_eq_left (hv.2 hj)]; rfl
  · rw [ite_eq_right hj, ite_eq_right (fun h => hj (hv.1 h))]; rfl

theorem good_fChildren {g : ℝ → Generator L} (hg : Good ω o μ g) {xs : List (ℝ → Regular L)}
    (hx : ∀ x ∈ xs, Good ω o μ x) : ∀ f ∈ fChildren g xs, Good ω o μ f := by
  intro f hf
  unfold fChildren at hf
  obtain ⟨x, hx', hf⟩ := List.mem_flatMap.mp hf
  by_cases hj : Joins (g 0).visit (x 0).visit
  · rw [ite_eq_left hj] at hf
    rw [List.mem_singleton.mp hf]
    exact good_bracket hg (hx x hx') hj
  · rw [ite_eq_right hj] at hf
    exact absurd hf List.not_mem_nil

theorem good_fLayer {gs : List (ℝ → Generator L)} (hgs : ∀ g ∈ gs, Good ω o μ g)
    {xs : List (ℝ → Regular L)} (hx : ∀ x ∈ xs, Good ω o μ x) (p : ℕ) :
    ∀ f ∈ fLayer gs xs p, Good ω o μ f := by
  induction p with
  | zero => exact hx
  | succ p ih =>
    intro f hf
    obtain ⟨g, hg, hf⟩ := List.mem_flatMap.mp hf
    exact good_fChildren (hgs g hg) ih f hf

theorem ev_fLayer {gs : List (ℝ → Generator L)} (hgs : ∀ g ∈ gs, Good ω o μ g)
    {xs : List (ℝ → Regular L)} (hx : ∀ x ∈ xs, Good ω o μ x) (p : ℕ) (u : ℝ) :
    ev (fLayer gs xs p) u = layer (ev gs u) (ev xs u) p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    show ev (gs.flatMap fun g => fChildren g (fLayer gs xs p)) u =
      (ev gs u).flatMap fun g => children g (layer (ev gs u) (ev xs u) p)
    refine (ev_flatMap gs _ (fun g => children (g u) (layer (ev gs u) (ev xs u) p)) u
      fun g hg => ?_).trans ?_
    · rw [ev_fChildren (hgs g hg) (good_fLayer hgs hx p) u, ih]
    · show (gs.flatMap _) = (gs.map (fun f => f u)).flatMap _
      rw [List.flatMap_map]

theorem good_fCorrection {gs : List (ℝ → Generator L)} (hgs : ∀ g ∈ gs, Good ω o μ g)
    {off ord : List (ℝ → Regular L)} (hoff : ∀ x ∈ off, Good ω o μ x)
    (hord : ∀ x ∈ ord, Good ω o μ x) (k : ℕ) : ∀ f ∈ fCorrection gs off ord k, Good ω o μ f := by
  intro f hf
  rcases List.mem_append.mp hf with h | h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact good_scale _ (good_fLayer hgs hoff _ x hx)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact good_scale _ (good_fLayer hgs hord _ x hx)

theorem ev_fCorrection {gs : List (ℝ → Generator L)} (hgs : ∀ g ∈ gs, Good ω o μ g)
    {off ord : List (ℝ → Regular L)} (hoff : ∀ x ∈ off, Good ω o μ x)
    (hord : ∀ x ∈ ord, Good ω o μ x) (k : ℕ) (u : ℝ) :
    ev (fCorrection gs off ord k) u = correction (ev gs u) (ev off u) (ev ord u) k := by
  unfold fCorrection correction
  rw [ev_append, ev_map _ _ (scale _) u (fun f _ => rfl), ev_map _ _ (scale _) u (fun f _ => rfl),
    ev_fLayer hgs hoff, ev_fLayer hgs hord]

theorem good_fFiniteWords (N : ℕ) {f : ℕ → List (ℝ → Regular L)}
    (hf : ∀ k, ∀ x ∈ f k, Good ω o μ x) : ∀ x ∈ fFiniteWords N f, Good ω o μ x := by
  intro x hx
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hx
  exact hf k x hk

theorem ev_fFiniteWords (N : ℕ) (f : ℕ → List (ℝ → Regular L)) (g : ℕ → List (Regular L))
    (u : ℝ) (h : ∀ k, ev (f k) u = g k) : ev (fFiniteWords N f) u = finiteWords N g :=
  ev_flatMap _ _ _ u fun k _ => h k

theorem good_fInvert (hω : Line ω) (χ : Cutoff) (n : Numerics) {x : ℝ → Regular L}
    (hx : Good ω o μ x) : Good ω o μ (fInvert χ n ω o x) := good_invert hω χ n o hx

theorem good_fSelect_eval {x : ℝ → Regular L} (hx : Good ω o μ x) (j : ℕ) (u : ℝ) :
    fSelect j x = select j (x u) := by
  simp only [fSelect, select, hx.deg u]

/-! ## The run -/

theorem fAdvance_good (hω : Line ω) (χ : Cutoff) (n : Numerics) (N : ℕ) (j : ℕ) (s : FState L)
    (hr : ∀ f ∈ s.regular, Good ω o μ f) (hd : ∀ f ∈ s.diagonal, Good ω o μ f) :
    (∀ f ∈ (fAdvance χ n N ω o j s).regular, Good ω o μ f) ∧
      ∀ f ∈ (fAdvance χ n N ω o j s).diagonal, Good ω o μ f := by
  have hch : ∀ f ∈ s.regular.filter (fSelect j), Good ω o μ f := fun f hf =>
    hr f (List.mem_filter.mp hf).1
  have hca : ∀ f ∈ s.regular.filter (fun x => !fSelect j x), Good ω o μ f := fun f hf =>
    hr f (List.mem_filter.mp hf).1
  have hds : ∀ f ∈ s.diagonal ++ (s.regular.filter (fSelect j)).map fDiag, Good ω o μ f := by
    intro f hf
    rcases List.mem_append.mp hf with h | h
    · exact hd f h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact good_diag (hch x hx)
  have hoff : ∀ f ∈ (s.regular.filter (fSelect j)).map fOff, Good ω o μ f := by
    intro f hf
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
    exact good_off (hch x hx)
  have hgs : ∀ f ∈ ((s.regular.filter (fSelect j)).map fOff).map (fInvert χ n ω o),
      Good ω o μ f := by
    intro f hf
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
    exact good_fInvert hω χ n (hoff x hx)
  refine ⟨?_, hds⟩
  intro f hf
  rcases List.mem_append.mp hf with h | h
  · exact hca f h
  · exact good_fFiniteWords N (fun k => good_fCorrection hgs hoff
      (fun f hf => by
        rcases List.mem_append.mp hf with h | h
        · exact hds f h
        · exact hca f h) k) f h

theorem fAdvance_eval (hω : Line ω) (χ : Cutoff) (n : Numerics) (N : ℕ) (j : ℕ) (s : FState L)
    (S : State L N) (hr : ∀ f ∈ s.regular, Good ω o μ f) (hd : ∀ f ∈ s.diagonal, Good ω o μ f)
    (u : ℝ) (h1 : ev s.regular u = S.regular) (h2 : ev s.diagonal u = S.diagonal) :
    ev (fAdvance χ n N ω o j s).regular u = (advance χ n (ω u) o j S).regular ∧
      ev (fAdvance χ n N ω o j s).diagonal u = (advance χ n (ω u) o j S).diagonal := by
  have hch : ∀ f ∈ s.regular.filter (fSelect j), Good ω o μ f := fun f hf =>
    hr f (List.mem_filter.mp hf).1
  have hca : ∀ f ∈ s.regular.filter (fun x => !fSelect j x), Good ω o μ f := fun f hf =>
    hr f (List.mem_filter.mp hf).1
  have ech : ev (s.regular.filter (fSelect j)) u = S.regular.filter (select j) := by
    rw [← h1]
    exact ev_filter _ _ _ u fun f hf => good_fSelect_eval (hr f hf) j u
  have eca : ev (s.regular.filter (fun x => !fSelect j x)) u =
      S.regular.filter (fun x => !select j x) := by
    rw [← h1]
    exact ev_filter _ (fun x => !select j x) _ u fun f hf => by
      simp only [good_fSelect_eval (hr f hf) j u]
  have eds : ev (s.diagonal ++ (s.regular.filter (fSelect j)).map fDiag) u =
      S.diagonal ++ (S.regular.filter (select j)).map diagonalPart := by
    rw [ev_append, h2, ← ech, ev_map _ _ diagonalPart u (fun f _ => rfl)]
  have hds : ∀ f ∈ s.diagonal ++ (s.regular.filter (fSelect j)).map fDiag, Good ω o μ f := by
    intro f hf
    rcases List.mem_append.mp hf with h | h
    · exact hd f h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact good_diag (hch x hx)
  have hoff : ∀ f ∈ (s.regular.filter (fSelect j)).map fOff, Good ω o μ f := by
    intro f hf
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
    exact good_off (hch x hx)
  have eoff : ev ((s.regular.filter (fSelect j)).map fOff) u =
      ((S.regular.filter (select j)).map offPart) := by
    rw [← ech, ev_map _ _ offPart u (fun f _ => rfl)]
  have hgs : ∀ f ∈ ((s.regular.filter (fSelect j)).map fOff).map (fInvert χ n ω o),
      Good ω o μ f := by
    intro f hf
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
    exact good_fInvert hω χ n (hoff x hx)
  have egs : ev (((s.regular.filter (fSelect j)).map fOff).map (fInvert χ n ω o)) u =
      generators χ n (ω u) o j S := by
    rw [ev_map _ _ (invert χ n (ω u) o) u (fun f _ => rfl), eoff]
    rfl
  have hord : ∀ f ∈ (s.diagonal ++ (s.regular.filter (fSelect j)).map fDiag) ++
      s.regular.filter (fun x => !fSelect j x), Good ω o μ f := by
    intro f hf
    rcases List.mem_append.mp hf with h | h
    · exact hds f h
    · exact hca f h
  refine ⟨?_, eds⟩
  show ev (s.regular.filter (fun x => !fSelect j x) ++ fFiniteWords N (fCorrection _ _ _)) u = _
  rw [ev_append, eca, ev_fFiniteWords N _ (fun k => correction (generators χ n (ω u) o j S)
    ((S.regular.filter (select j)).map offPart)
    ((S.diagonal ++ (S.regular.filter (select j)).map diagonalPart) ++
      S.regular.filter (fun x => !select j x)) k) u (fun k => by
      rw [ev_fCorrection hgs hoff hord k u, egs, eoff, ev_append, eds, eca])]
  rfl

theorem fRun_good {ω : ℝ → Disorder} (hω : Line ω) (χ : Cutoff) (n : Numerics) (N : ℕ)
    (mask : ℤ → Bool) (γ : ℝ) (o : ℤ) (L k : ℕ) :
    (∀ f ∈ (fRun χ n N mask γ ω o L k).regular, Good ω o mask f) ∧
      ∀ f ∈ (fRun χ n N mask γ ω o L k).diagonal, Good ω o mask f := by
  induction k with
  | zero =>
    refine ⟨fun f hf => ?_, fun f hf => absurd hf List.not_mem_nil⟩
    obtain ⟨hf1, hf2⟩ := List.mem_filter.mp hf
    rw [List.mem_ofFn] at hf1
    obtain ⟨i, rfl⟩ := hf1
    exact good_leaf hω γ o i hf2
  | succ k ih => exact fAdvance_good hω χ n N (k+1) _ ih.1 ih.2

theorem fRun_eval {ω : ℝ → Disorder} (hω : Line ω) (χ : Cutoff) (n : Numerics) (N : ℕ)
    (mask : ℤ → Bool) (γ : ℝ) (o : ℤ) (L k : ℕ) (u : ℝ) :
    ev (fRun χ n N mask γ ω o L k).regular u = (run χ n N mask γ (ω u) o L k).regular ∧
      ev (fRun χ n N mask γ ω o L k).diagonal u = (run χ n N mask γ (ω u) o L k).diagonal := by
  induction k with
  | zero =>
    refine ⟨?_, rfl⟩
    show ev ((List.ofFn (fun i : Fin L => fun u => leaf γ (ω u) o i)).filter
      (fun f => mask (o + (f 0).visit.lo))) u = (leaves γ (ω u) o L).filter (fun x => mask (o + x.visit.lo))
    have e : leaves γ (ω u) o L =
        ev (List.ofFn (fun i : Fin L => fun u => leaf γ (ω u) o i)) u := by
      simp only [leaves, ev, List.map_ofFn]
      rfl
    rw [e]
    refine ev_filter _ _ _ u fun f hf => ?_
    rw [List.mem_ofFn] at hf
    obtain ⟨i, rfl⟩ := hf
    rfl
  | succ k ih =>
    exact fAdvance_eval (μ := mask) hω χ n N (k+1) _ _ (fRun_good hω χ n N mask γ o L k).1
      (fRun_good hω χ n N mask γ o L k).2 u ih.1 ih.2

end QPDerFam
