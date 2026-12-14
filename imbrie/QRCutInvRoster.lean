import imbrie.BirthGeometry
import imbrie.I1YRoster
import imbrie.I1ZRoster

set_option autoImplicit false

noncomputable section

namespace QRCSD
namespace Tgt

open I1ZRoster I1YRoster
open ImbrieModel.Birth.Geometry (Ival)

variable {L : ℕ}

/-- every site of the visit satisfies `P` -/
def HP (P : ℤ → Prop) (x : RT L) : Prop := ∀ z : ℤ, x.visit.lo ≤ z → z ≤ x.visit.hi → P z

theorem HP.mono {P Q : ℤ → Prop} (h : ∀ z, P z → Q z) {x : RT L} (hx : HP P x) : HP Q x :=
  fun z h1 h2 => h z (hx z h1 h2)

theorem HP_rScale (P : ℤ → Prop) (c : ℚ) (x : RT L) : HP P (rScale c x) ↔ HP P x := Iff.rfl

theorem HP_bracket {P : ℤ → Prop} {g x : RT L} (hj : rJoins g.visit x.visit = true)
    (hg : HP P g) (hx : HP P x) : HP P (rBracket g x) := by
  unfold rJoins at hj
  have hj := of_decide_eq_true hj
  intro z h1 h2
  simp only [rBracket, Ival.hull, Ival.ofEnds, Ival.hi] at h1 h2
  by_cases a : g.visit.lo ≤ z ∧ z ≤ g.visit.hi
  · exact hg z a.1 a.2
  by_cases b : x.visit.lo ≤ z ∧ z ≤ x.visit.hi
  · exact hx z b.1 b.2
  exfalso
  simp only [Ival.hi] at a b hj
  omega

/-- list version -/
def HPL (P : ℤ → Prop) (xs : List (RT L)) : Prop := ∀ x ∈ xs, HP P x

theorem HPL.mono {P Q : ℤ → Prop} (h : ∀ z, P z → Q z) {xs : List (RT L)} (hx : HPL P xs) :
    HPL Q xs := fun x hm => (hx x hm).mono h

theorem hpl_append {P : ℤ → Prop} {xs ys : List (RT L)} (hx : HPL P xs) (hy : HPL P ys) :
    HPL P (xs ++ ys) := by
  intro z hz
  rcases List.mem_append.mp hz with h | h
  · exact hx z h
  · exact hy z h

theorem hpl_filter {P : ℤ → Prop} {xs : List (RT L)} (p : RT L → Bool) (hx : HPL P xs) :
    HPL P (xs.filter p) := fun z hz => hx z (List.mem_filter.mp hz).1

theorem hpl_scale {P : ℤ → Prop} {xs : List (RT L)} (c : ℚ) (hx : HPL P xs) :
    HPL P (xs.map (rScale c)) := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  exact hx y hy

theorem hpl_diag {P : ℤ → Prop} {xs : List (RT L)} (hx : HPL P xs) : HPL P (xs.map yDiag) := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  exact hx y hy

theorem hpl_off {P : ℤ → Prop} {xs : List (RT L)} (hx : HPL P xs) : HPL P (xs.map yOff) := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  exact hx y hy

theorem hpl_children {P : ℤ → Prop} {g : RT L} {xs : List (RT L)} (hg : HP P g)
    (hx : HPL P xs) : HPL P (rChildren g xs) := by
  intro z hz
  obtain ⟨y, hy, hz⟩ := List.mem_flatMap.mp hz
  split at hz
  · rename_i hj
    obtain rfl := List.mem_singleton.mp hz
    exact HP_bracket hj hg (hx y hy)
  · simp at hz

theorem hpl_layer {P : ℤ → Prop} {gs xs : List (RT L)} (hg : HPL P gs) (hx : HPL P xs) (p : ℕ) :
    HPL P (rLayer gs xs p) := by
  induction p with
  | zero => exact hx
  | succ p ih =>
    intro z hz
    obtain ⟨g, hgm, hz⟩ := List.mem_flatMap.mp hz
    exact hpl_children (hg g hgm) ih z hz

theorem hpl_correction {P : ℤ → Prop} {gs off ord : List (RT L)} (hg : HPL P gs) (ho : HPL P off)
    (hr : HPL P ord) (k : ℕ) : HPL P (rCorrection gs off ord k) :=
  hpl_append (hpl_scale _ (hpl_layer hg ho _)) (hpl_scale _ (hpl_layer hg hr _))

/-- tail version -/
def THP (P : ℤ → Prop) : RTail L → Prop
  | .zero => True
  | .series w => ∀ k, HPL P (w k)
  | .rotate gs t => HPL P gs ∧ THP P t
  | .add t u => THP P t ∧ THP P u

def FHP (P : ℤ → Prop) (F : RFam L) : Prop := ∀ i, HP P (F.term i)

theorem hpl_single {P : ℤ → Prop} {x : RT L} (hx : HP P x) : HPL P [x] := by
  intro z hz
  rw [List.mem_singleton] at hz
  rw [hz]; exact hx

theorem fhp_rotate {P : ℤ → Prop} {gs : List (RT L)} {F : RFam L} (hg : HPL P gs)
    (hF : FHP P F) : FHP P (F.rotate gs) := by
  rintro ⟨i, m, j⟩
  show HP P (rScale _ _)
  exact (HP_rScale _ _ _).2 (hpl_layer hg (hpl_single (hF i)) m _ (List.get_mem _ j))

theorem fhp_integral {P : ℤ → Prop} {gs : List (RT L)} {x : RT L} (hg : HPL P gs)
    (hx : HP P x) : FHP P (RFam.integral gs x) := by
  rintro ⟨m, j⟩
  show HP P (rScale _ _)
  exact (HP_rScale _ _ _).2 (hpl_layer hg (hpl_single hx) m _ (List.get_mem _ j))

theorem fhp_tail {P : ℤ → Prop} {t : RTail L} (ht : THP P t) : FHP P (rTailFam t) := by
  induction t with
  | zero => exact fun e => e.elim
  | series w => exact fun x => ht x.1 _ (List.get_mem _ _)
  | rotate gs t ih => exact fhp_rotate ht.1 (ih ht.2)
  | add t u iht ihu =>
    rintro (i | i)
    · exact iht ht.1 i
    · exact ihu ht.2 i

theorem rLeaf_HP {i : Fin L} {P : ℤ → Prop} (h : P (i.val : ℤ)) : HP P (rLeaf i) := by
  intro z h1 h2
  simp only [rLeaf, Ival.point, Ival.hi] at h1 h2
  have : z = (i.val : ℤ) := by omega
  rw [this]; exact h

theorem rLeaves_visit (x : RT L) (hx : x ∈ rLeaves L) : ∃ i : Fin L, x = rLeaf i := by
  unfold rLeaves at hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact ⟨i, rfl⟩

theorem yRun_hard (N : ℕ) (mask : ℤ → Bool) (o : ℤ) (k : ℕ) :
    (∀ x ∈ (yRun N mask o L k).diagonal, HP (fun z => mask (o + z) = true) x) ∧
    (∀ x ∈ (yRun N mask o L k).regular, HP (fun z => mask (o + z) = true) x) ∧
    (∀ i, HP (fun z => mask (o + z) = true) ((rTailFam (yRun N mask o L k).tail).term i)) := by
  have key : ∀ k, HPL (fun z => mask (o + z) = true) (yRun N mask o L k).diagonal ∧
      HPL (fun z => mask (o + z) = true) (yRun N mask o L k).regular ∧
      THP (fun z => mask (o + z) = true) (yRun N mask o L k).tail := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun x hx => by simp [yRun, rInitial] at hx, ?_, trivial⟩
      intro x hx
      obtain ⟨hm, hf⟩ := List.mem_filter.mp hx
      obtain ⟨i, rfl⟩ := rLeaves_visit x hm
      refine rLeaf_HP ?_
      simpa [rLeaf, Ival.point] using hf
    | succ k ih =>
      obtain ⟨hd, hr, ht⟩ := ih
      have hc := hpl_filter (rSelect (k + 1)) hr
      have hn := hpl_filter (fun x => !rSelect (k + 1) x) hr
      have hds := hpl_append hd (hpl_diag hc)
      have hord := hpl_append hds hn
      have hg : HPL (fun z => mask (o + z) = true)
          (yGens (k + 1) (yRun N mask o L k)) := hpl_off hc
      refine ⟨hds, hpl_append hn ?_, ⟨hg, ht⟩,
        fun m => hpl_correction hg (hpl_off hc) hord _⟩
      intro z hz
      obtain ⟨m, -, hz⟩ := List.mem_flatMap.mp hz
      exact hpl_correction hg (hpl_off hc) hord m z hz
  obtain ⟨a, b, c⟩ := key k
  exact ⟨a, b, fhp_tail c⟩

theorem yPrun_hard (N : ℕ) (mask : ℤ → Bool) (o : ℤ) (k : ℕ) :
    ∀ p ∈ yPrun N mask o L k,
      (HP (fun z => mask (o + z) = true) p.seed ∨ ∃ i : Fin L, p.seed.visit = Ival.point (i.val : ℤ)) ∧
      ∀ i, HP (fun z => mask (o + z) = true ∨ (p.seed.visit.lo ≤ z ∧ z ≤ p.seed.visit.hi)) (p.fam.term i) := by
  induction k with
  | zero =>
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    obtain ⟨i, rfl⟩ := rLeaves_visit x (List.mem_filter.mp hx).1
    refine ⟨Or.inr ⟨i, rfl⟩, ?_⟩
    rintro ⟨j, hj⟩
    have : j = 0 := by simpa [RFam.ofList] using hj
    subst this
    intro z h1 h2
    exact Or.inr ⟨h1, h2⟩
  | succ k ih =>
    intro p hp
    have hr := (yRun_hard N mask o k (L := L)).2.1
    have hg : HPL (fun z => mask (o + z) = true) (yGens (k + 1) (yRun N mask o L k)) :=
      hpl_off (hpl_filter _ hr)
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp h
      obtain ⟨h1, h2⟩ := ih p0 hp0
      refine ⟨h1, ?_⟩
      exact fhp_rotate (hg.mono fun z hz => Or.inl hz) h2
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      have h1 : HP (fun z => mask (o + z) = true) x := hpl_off (hpl_filter _ hr) x hx
      exact ⟨Or.inl h1, fhp_integral (hg.mono fun z hz => Or.inl hz) (h1.mono fun z hz => Or.inl hz)⟩

end Tgt
end QRCSD
