import imbrie.PrefixDisorderLocality
import imbrie.ScaleRunFullBox

noncomputable section
open MBL Matrix
open scoped Classical
namespace ImbrieModel.CrowdedRun
open Birth.Geometry (Ival)
open Birth.Records (Record)
open Birth.Stage (Numerics Cutoff)
open Prefix
variable {L : ℕ}

/-- Choice left open in the manuscript: each ordinary inverse is budgeted at C/τ₀.
The split, commutator and exact series factors are accounted for at their own nodes. -/
def prefixInverseWeight (C : ℝ) (n : Numerics) (α : ℝ) := (C/n.τ0)*α

structure Setup where
  χ : Cutoff
  n : Numerics
  γ : ℝ
  o : ℤ
  C : ℝ

/-- A prefix occurrence retains the existing sector evaluator at all disorder points. -/
structure Occ (d : Setup) (L : ℕ) (b : Bool) where
  term : Disorder → Term L b
  localAt : ∀ u v, Inventory.Local d.o u v (term u) (term v)
  insideVisit : ∀ w, ∃ i : Fin L, (term w).visit.Mem i.val
  anchor : ℤ
  α : ℝ
  t : Birth.Records.Clock

namespace Occ
variable {d : Setup} {b : Bool}
def leaf (d : Setup) (i : Fin L) : Occ d L false :=
  ⟨fun w => Prefix.leaf d.γ w d.o i,fun _ _ => Inventory.local_leaf ..,
    fun _ => ⟨i, by simp [Prefix.leaf, Ival.Mem, Ival.point, Ival.hi]⟩,
    d.o+i.val,1,⟨⊥,.freeze,0⟩⟩

def split (x : Occ d L false) (off : Bool) (j : ℕ) : Occ d L false :=
  let f := if off then offPart else diagonalPart
  ⟨fun w => f (x.term w),fun u v => by
    cases off <;> exact Inventory.local_map (x.localAt u v) _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
   fun w => by cases off <;> exact x.insideVisit w,
   x.anchor,if off then 2*x.α else x.α,⟨⊥,.select,j⟩⟩

def inv (x : Occ d L false) (j : ℕ) : Occ d L true :=
  ⟨fun w => invert d.χ d.n w d.o (x.term w),fun u v => Inventory.local_invert (x.localAt u v) ..,
   fun w => by simpa [invert] using x.insideVisit w,
   x.anchor,prefixInverseWeight d.C d.n x.α,⟨⊥,.shells,j⟩⟩

def comm (g : Occ d L true) (x : Occ d L false) (j : ℕ) : Occ d L false :=
  ⟨fun w => bracket (g.term w) (x.term w),fun u v => Inventory.local_bracket (g.localAt u v) (x.localAt u v),
   fun w => by
     obtain ⟨i, hi⟩ := x.insideVisit w
     refine ⟨i, ?_⟩
     have hh := Ival.right_le_hull (g.term w).visit (x.term w).visit
     change ((g.term w).visit.hull (x.term w).visit).Mem i.val
     exact ⟨hh.1.trans hi.1, hi.2.trans hh.2⟩,
   x.anchor,2*g.α*x.α,⟨⊥,.bch,j⟩⟩

def weighted (c : ℝ) (x : Occ d L false) : Occ d L false :=
  ⟨fun w => scale c (x.term w),fun u v => Inventory.local_map (x.localAt u v) _ (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl),fun w => by simpa [scale] using x.insideVisit w,
    x.anchor,|c| * x.α,x.t⟩

/-- Geometry is read from a fixed occurrence. All visited primitive sites can be
ordinary flip ports; their one-site neighbours are the buffered controls. -/
def record (x : Occ d L b) (u : Disorder) : Record L :=
  let y := x.term u
  let J := ScaleRun.FullBox.footprint d.o L y.visit
  let Q := Inventory.box d.o y.visit
  { expr := fun w => (x.term w).value
    status := .regular
    paid := y.degree
    bare := y.degree
    weight := x.α
    supp := ⟨J,Q.sites,J.sites,Q.sites⟩
    box := Q
    clock := x.t
    anchor := x.anchor
    origin := none
    owner := none
    crowded := false }

theorem box_local (x : Occ d L b) (u : Disorder) : (x.record u).DependsOnBox := by
  intro v w h
  have same := (x.localAt u v).visit
  change Birth.Records.AgreeOn (Inventory.box d.o (x.term u).visit) v w at h
  rw [same] at h
  exact congrArg Term.value ((x.localAt v w).eq_of_agree h)
end Occ

namespace Producer
variable {d : Setup}
abbrev R (d : Setup) (L : ℕ) := Occ d L false
abbrev G (d : Setup) (L : ℕ) := Occ d L true
def evalAt {b} (w : Disorder) (xs : List (Occ d L b)) := xs.map fun x => x.term w

def layer (u : Disorder) (j : ℕ) (gs : List (G d L)) (xs : List (R d L)) : ℕ → List (R d L)
  | 0 => xs
  | m+1 => gs.flatMap fun g => (layer u j gs xs m).flatMap fun x =>
    if Joins (g.term u).visit (x.term u).visit then [g.comm x j] else []

theorem layer_eval (u w : Disorder) (j : ℕ) (gs : List (G d L)) (xs : List (R d L)) (m : ℕ) :
    evalAt w (layer u j gs xs m) = Prefix.layer (evalAt w gs) (evalAt w xs) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [layer,Prefix.layer,evalAt,List.map_flatMap,List.flatMap_map,children]
    unfold evalAt at ih
    rw [← ih]
    simp only [List.flatMap_map]
    congr 1
    funext g
    congr 1
    funext x
    rw [(g.localAt u w).visit,(x.localAt u w).visit]
    split <;> rfl

def correction (u : Disorder) (j : ℕ) (gs : List (G d L)) (P T : List (R d L)) (m : ℕ) :=
  ((layer u j gs P (m+1)).map (Occ.weighted ((m+1 : ℕ)/((m+2).factorial : ℝ)))) ++
    (layer u j gs T (m+1)).map (Occ.weighted ((m+1).factorial : ℝ)⁻¹)

theorem correction_eval (u w : Disorder) (j : ℕ) (gs : List (G d L)) (P T : List (R d L)) (m : ℕ) :
    evalAt w (correction u j gs P T m) =
    Prefix.correction (evalAt w gs) (evalAt w P) (evalAt w T) m := by
  simp only [correction,Prefix.correction,evalAt,List.map_append,List.map_map,Function.comp_def]
  have eq (xs : List (R d L)) (c : ℝ) :
      ((layer u j gs xs (m+1)).map fun x => (x.weighted c).term w) =
      (Prefix.layer (evalAt w gs) (evalAt w xs) (m+1)).map (scale c) := by
    rw [← layer_eval u w j]; simp [evalAt,Occ.weighted,List.map_map,Function.comp_def]
  exact congrArg₂ List.append (eq ..) (eq ..)

structure Bank (d : Setup) (L : ℕ) where
  diagonal : List (R d L)
  regular : List (R d L)

def first (d : Setup) (mask : ℤ → Bool) (L : ℕ) : Bank d L :=
  ⟨[],(List.ofFn (Occ.leaf d : Fin L → R d L)).filter fun x => mask x.anchor⟩

structure Inputs (d : Setup) (L : ℕ) where
  diagonal : List (R d L)
  carry : List (R d L)
  off : List (R d L)
  gs : List (G d L)

def inputs (u : Disorder) (j : ℕ) (s : Bank d L) : Inputs d L :=
  let C := s.regular.filter fun x => select j (x.term u)
  let K := s.regular.filter fun x => !select j (x.term u)
  let D := s.diagonal ++ C.map (fun x => x.split false j)
  let O := C.map (fun x => x.split true j)
  ⟨D,K,O,O.map (fun x => x.inv j)⟩

def step (u : Disorder) (j N : ℕ) (s : Bank d L) : Bank d L :=
  let i := inputs u j s
  ⟨i.diagonal,i.carry ++ (List.range N).flatMap (correction u j i.gs i.off (i.diagonal++i.carry))⟩

def run (d : Setup) (mask : ℤ → Bool) (u : Disorder) (L N : ℕ) : ℕ → Bank d L
  | 0 => first d mask L
  | j+1 => step u (j+1) N (run d mask u L N j)

theorem inputs_eval (u w : Disorder) (j : ℕ) (v : Bank d L) (s : Prefix.State L N)
    (hd : evalAt w v.diagonal = s.diagonal) (hv : evalAt w v.regular = s.regular) :
    let i := inputs u j v
    let c := s.regular.filter (select j)
    (s.diagonal ++ c.map diagonalPart = evalAt w i.diagonal) ∧
    ((s.regular.filter fun x => !select j x) = evalAt w i.carry) ∧
    (c.map offPart = evalAt w i.off) ∧ (generators d.χ d.n w d.o j s = evalAt w i.gs) := by
  let C := v.regular.filter fun x => select j (x.term u)
  let K := v.regular.filter fun x => !select j (x.term u)
  have sel (x : R d L) : select j (x.term w) = select j (x.term u) := by
    simp only [select,(x.localAt w u).degree]
  have cs : s.regular.filter (select j) = evalAt w C := by
    rw [← hv]; simp [evalAt,List.filter_map,Function.comp_def,sel,C]
  have ks : (s.regular.filter fun x => !select j x) = evalAt w K := by
    rw [← hv]; simp [evalAt,List.filter_map,Function.comp_def,sel,K]
  let D := v.diagonal ++ C.map fun x => x.split false j
  let O := C.map fun x => x.split true j
  let gs := O.map fun x => x.inv j
  have di : s.diagonal ++ (s.regular.filter (select j)).map diagonalPart = evalAt w D := by
    rw [← hd,cs]; simp [D,evalAt,List.map_map,Function.comp_def,Occ.split]
  have of' : (s.regular.filter (select j)).map offPart = evalAt w O := by
    rw [cs]; simp [O,evalAt,List.map_map,Function.comp_def,Occ.split]
  have ge : generators d.χ d.n w d.o j s = evalAt w gs := by
    unfold generators; rw [of']; simp [gs,evalAt,List.map_map,Function.comp_def,Occ.inv]
  exact ⟨di,ks,of',ge⟩

theorem run_eval (d : Setup) (mask : ℤ → Bool) (u w : Disorder) (L N k : ℕ) :
    let p := run d mask u L N k
    let s := Prefix.run d.χ d.n N mask d.γ w d.o L k
    evalAt w p.diagonal = s.diagonal ∧ evalAt w p.regular = s.regular := by
  induction k with
  | zero =>
    refine ⟨rfl,?_⟩
    simp only [run,first,Prefix.run,initial,leaves,evalAt,List.ofFn_eq_map,
      List.filter_map,List.map_map,Function.comp_def]
    rfl
  | succ j ih =>
    obtain ⟨hd,hv⟩ := ih
    let v := run d mask u L N j
    let s := Prefix.run d.χ d.n N mask d.γ w d.o L j
    change evalAt w v.diagonal = s.diagonal at hd
    change evalAt w v.regular = s.regular at hv
    let i := inputs u (j+1) v
    obtain ⟨di,ks,of',ge⟩ := inputs_eval u w (j+1) v s hd hv
    refine ⟨di.symm,?_⟩
    change evalAt w (i.carry++(List.range N).flatMap (correction u (j+1) i.gs i.off (i.diagonal++i.carry))) = _
    change _ = _ ++ finiteWords N (Prefix.correction (generators _ _ _ _ (j+1) s) _ _)
    rw [ge,of',di,ks]
    simp only [finiteWords,evalAt,List.map_append,List.map_flatMap]
    congr 1
    congr 1
    funext m
    exact (correction_eval u w (j+1) i.gs i.off (i.diagonal++i.carry) m).trans (by simp [evalAt,i])

end Producer
end ImbrieModel.CrowdedRun
