import imbrie.ext.bounded_mbl.SecondIslandLaw

/-! # Local dependence of the energy denominators after the island rotations -/

open MBL Matrix MBL.Imbrie MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL

variable {L : ℕ}

/-- For a transition confined to F, the energy difference is invariant under
a common replacement of all spectators outside W. -/
def LocalEnergyDifferences (e : Config L → ℝ) (F W : Finset (Fin L)) : Prop :=
  ∀ s t, (∀ j ∉ F, s j = t j) → ∀ z : Config L,
    e s-e t = e (splice W s z)-e (splice W t z)

/-- It suffices that every summand reading the flip region reads only sites
in the window. Disjoint summands cancel on both sides. -/
theorem local_differences_of_sum {κ : Type*} [Fintype κ] (e : Config L → ℝ) (d : κ → Config L → ℝ)
    (T : κ → Finset (Fin L)) (hsum : ∀ s, e s = ∑ k, d k s)
    (reads : ∀ k s t, (∀ j ∈ T k, s j = t j) → d k s = d k t)
    (F W : Finset (Fin L)) (hcover : ∀ k, ¬ Disjoint (T k) F → T k ⊆ W) :
    LocalEnergyDifferences e F W := by
  intro s t outside z
  simp only [hsum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : Disjoint (T k) F
  · have same : d k s = d k t := reads k s t fun j hj => outside j (Finset.disjoint_left.mp h hj)
    have same' : d k (splice W s z) = d k (splice W t z) := by
      apply reads
      intro j hj
      simp [splice,outside j (Finset.disjoint_left.mp h hj)]
    rw [same,same',sub_self,sub_self]
  · have restrict (u : Config L) : d k u = d k (splice W u z) :=
      reads k _ _ fun j hj => by simp [splice,hcover k h hj]
    rw [restrict s,restrict t]

theorem closure_meeting_flip_ball (c : Composition L) (i : Fin L) (b r : ℕ)
    (inner : islandClosure c (ball i b) ⊆ ball i (r+b))
    (outer : islandClosure c (ball i (r+b+54)) ⊆ ball i (r+(r+b+54))) :
    ∀ k, ¬ Disjoint (islandClosure c (ball k 27)) (ball i b) →
      islandClosure c (ball k 27) ⊆ ball i (r+(r+b+54)) := by
  intro k meet x hx
  obtain ⟨y,hy,hyb⟩ := Finset.not_disjoint_iff.mp meet
  obtain ⟨p,hp,hpy⟩ := (Finset.mem_filter.mp hy).2
  have hp' := inner (show p ∈ islandClosure c (ball i b) from
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hyb,hpy.symm⟩)
  obtain ⟨q,hq,hqx⟩ := (Finset.mem_filter.mp hx).2
  apply outer
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,q,?_,hqx⟩
  simp [ball] at hp hp' hq ⊢
  omega

/-- The quartic normal form has local energy differences, uniformly in box
length. For flips in radius b, the window needs two island enlargements and
54 extra sites of radius. The bound concerns the dependence on spin labels. -/
theorem LLA.second_island_local_denominators {J Δ ν C : ℝ} (lla : LLA J Δ ν C) (hν : 0 < ν)
    (hJ : |J| ≤ secondHopping (secondHistoryGap ν C) (secondHistoryGap ν C)) (o L : ℕ) :
    let g := secondHistoryGap ν C
    let c ω := guardPartition (Finset.univ \ secondGood J Δ ω o L g g) 81
    ∃ (W : Disorder → unitaryGroup (Config L) ℂ) (e : Disorder → Config L → ℝ)
      (R : Disorder → Fin L → Op L),
      (∀ ω, inEigenbasis (W ω) (boxHam J Δ ω o L) = diagonal (fun s => (e ω s : ℂ)) + ∑ k, R ω k) ∧
      (∀ ω k, MFI.SupportedOn (islandClosure (c ω) (ball k 2629)) (R ω k) ∧
        ‖R ω k‖ ≤ secondError J g g ∧ (R ω k).IsHermitian) ∧
      ∀ i b m, law {ω | ¬ LocalEnergyDifferences (e ω) (ball i b) (ball i (163*m+(163*m+b+54)))} ≤
        ((2*b+1 : ℕ) + (2*(163*m+b+54)+1 : ℕ) : ℝ≥0∞) * (2*(ENNReal.ofReal (163/512))^m) := by
  classical
  let g := secondHistoryGap ν C
  have hg : 0 < g := by dsimp [g,secondHistoryGap]; positivity
  let c ω := guardPartition (Finset.univ \ secondGood J Δ ω o L g g) 81
  choose W D R he hd hh hener hr _ using fun ω =>
    physical_second_island_form_with_energies (Δ := Δ) hg hg hJ ω o L
  let e (ω : Disorder) (s : Config L) := ((D ω) s s).re
  refine ⟨W,e,R,?_,hr,?_⟩
  · intro ω
    have hd' : diagonal (fun s => (e ω s : ℂ)) = D ω :=
      (congrArg diagonal (funext fun s => (hh ω).coe_re_apply_self s)).trans (hd ω).diagonal_diag
    rw [hd',he]
  · intro i b m
    let r := 163*m
    let bad (w : ℕ) := {ω | ¬ islandClosure (c ω) (ball i w) ⊆ ball i (r+w)}
    have bound (w : ℕ) := law_closure_radius c i w r _ (fun j => lla.law_secondIsland_radius hν o L j m)
    refine (measure_mono (t := bad b ∪ bad (r+b+54)) ?_).trans
      ((measure_union_le ..).trans ((add_le_add (bound b) (bound (r+b+54))).trans_eq (by rw [add_mul])))
    intro ω miss
    by_cases h : ω ∈ bad b
    · exact Or.inl h
    · right
      intro outer
      obtain ⟨d,hsum,reads⟩ := hener ω
      exact miss (local_differences_of_sum (e ω) d _ hsum reads _ _
        (closure_meeting_flip_ball (c ω) i b r (by simpa [bad] using h) outer))

/-- For the actual quartic term, the same window event controls both its flip
support and the spatial dependence of all the energy differences it uses. -/
theorem LLA.quartic_transition_windows {J Δ ν C : ℝ} (lla : LLA J Δ ν C) (hν : 0 < ν)
    (hJ : |J| ≤ secondHopping (secondHistoryGap ν C) (secondHistoryGap ν C)) (o L : ℕ) :
    let g := secondHistoryGap ν C
    ∃ (W : Disorder → unitaryGroup (Config L) ℂ) (e : Disorder → Config L → ℝ)
      (R : Disorder → Fin L → Op L),
      (∀ ω, inEigenbasis (W ω) (boxHam J Δ ω o L) = diagonal (fun s => (e ω s : ℂ)) + ∑ k, R ω k) ∧
      (∀ ω k, ‖R ω k‖ ≤ secondError J g g ∧ (R ω k).IsHermitian) ∧
      ∀ i m, let r := 163*m
             let b := r+2629
             law {ω | ¬ MFI.SupportedOn (ball i b) (R ω i) ∨
               ¬ LocalEnergyDifferences (e ω) (ball i b) (ball i (r+(r+b+54)))} ≤
               ((5259:ℝ≥0∞) + (2*b+1 : ℕ) + (2*(r+b+54)+1 : ℕ)) * (2*(ENNReal.ofReal (163/512))^m) := by
  classical
  let g := secondHistoryGap ν C
  let c ω := guardPartition (Finset.univ \ secondGood J Δ ω o L g g) 81
  obtain ⟨W,e,R,he,hr,hden⟩ := lla.second_island_local_denominators hν hJ o L
  refine ⟨W,e,R,he,fun ω k => (hr ω k).2,?_⟩
  intro i m
  let r := 163*m
  let b := r+2629
  have range := law_closure_radius c i 2629 r _ (fun j => lla.law_secondIsland_radius hν o L j m)
  have supp : law {ω | ¬ MFI.SupportedOn (ball i b) (R ω i)} ≤ 5259*(2*(ENNReal.ofReal (163/512))^m) :=
    (measure_mono fun ω (h : ¬ MFI.SupportedOn (ball i b) (R ω i)) hin => h ((hr ω i).1.mono hin)).trans range
  exact (measure_union_le {ω | ¬ MFI.SupportedOn (ball i b) (R ω i)} _).trans
    ((add_le_add supp (hden i b m)).trans_eq (by dsimp [b,r]; push_cast; ring))

end BoundedMBL
