import imbrie.ScaleRunArchive
import imbrie.ScaleRunReads

/-! The crowded ordinary stage whose selected footprints cover the physical box. -/
noncomputable section
open MBL Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.ScaleRun.FullBox
open Prefix Birth.Geometry
open Birth.Stage (Cutoff Numerics)
open BoundedMBL.Interaction (ad ad_apply)
variable {L N : ℕ}

def box (o : ℤ) (L : ℕ) : Ival := ⟨o,L-1⟩

def footprint (o : ℤ) (L : ℕ) (I : Ival) : Ival := ((⟨o+I.lo,I.span⟩ : Ival).pad 1).clip o L

theorem entire (i : Fin L) : (box 0 L).Mem i.val := by
  have := i.isLt
  simp only [box,Ival.Mem,Ival.hi,zero_add]; omega

theorem entire_buffer (i : Fin L) : InBuffer (box 0 L) i := by
  obtain ⟨a,b⟩ := entire i
  exact ⟨by omega,by omega⟩

theorem total_diagonal (ds : List (Regular L)) (hd : ∀ x ∈ ds, x.value.IsDiag) :
    total ds = diagonal (fun s => (((total ds s s).re : ℝ) : ℂ)) := by
  induction ds with
  | nil => simp
  | cons x xs ih =>
    have hx := hd x (by simp)
    have hr := ih fun y hy => hd y (by simp [hy])
    have self (s : Config L) : (x.value s s).im = 0 := by
      have h := congrFun (congrFun (regular_hermitian x).eq s) s
      have e := congrArg Complex.im h
      simp [Matrix.conjTranspose_apply] at e
      linarith
    ext s t
    by_cases e : s = t
    · subst t
      have hi := congrArg Complex.im (congrFun (congrFun hr s) s)
      simp at hi
      apply Complex.ext <;> simp [self,hi]
    · have zero := congrFun (congrFun hr s) t
      simp [e] at zero
      simp [e,hx e,zero]

theorem frozen_reference (ω : Disorder) (o : ℤ) (ds : List (Regular L)) (hd : ∀ x ∈ ds, x.value.IsDiag) :
    diagonal (fun s => (bankEnergy ω o ds s : ℂ)) = bareDiagonal ω o L + total ds := by
  unfold bankEnergy bareDiagonal
  rw [total_diagonal ds hd]
  ext s t
  by_cases h : s = t <;> simp [h]

def δ (n : Numerics) (ω : Disorder) (o : ℤ) (L grade : ℕ) :=
  Birth.Records.radius (box o L) ω * n.ε ^ (n.κ * grade)

def paid (L : ℕ) (β : ℝ) (a : ℕ) := max ((L+2)/3) ⌊β*a⌋₊

def fullInverse (χ : Cutoff) (r : ℝ) (e : Config L → ℝ) (paid : ℕ) (x : Regular L) : Generator L where
  degree := max 1 paid
  positive := by omega
  visit := box 0 L
  flip := x.flip
  row s := χ.fδ r (e s - e (s+x.flip)) * x.row s
  inside i h := False.elim (h (entire i))
  reads s t h := by rw [show s = t from funext fun i => h i (entire_buffer i)]
  paired s := by
    rw [GraphRecursion.add_cancel_right,x.paired,show e (s+x.flip)-e s = -(e s-e (s+x.flip)) by ring]
    simp only [Cutoff.fδ,neg_div,div_neg,χ.even, Bool.false_eq_true,↓reduceIte,neg_mul]

theorem fullInverse_value (χ : Cutoff) (r : ℝ) (e : Config L → ℝ) (p : ℕ) (x : Regular L) :
    (fullInverse χ r e p x).value = Birth.Construction.diagonalInverse χ r e x.value := by
  ext s t
  by_cases h : t = s+x.flip
  · subst t
    simp [fullInverse,Term.value,GraphRotation.op,Birth.Construction.diagonalInverse]
  · simp [fullInverse,Term.value,GraphRotation.op,Birth.Construction.diagonalInverse,h]

theorem low_frequency (χ : Cutoff) (r : ℝ) (e : Config L → ℝ) (p : ℕ) (x : Regular L) (s t : Config L) :
    (ad (fullInverse χ r e p x).value (diagonal fun u => (e u : ℂ)) + x.value) s t =
      ((1 - χ.χ ((e s-e t)/r) : ℝ) : ℂ) * x.value s t := by
  rw [fullInverse_value]
  simp only [ad_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  change (χ.fδ r (e s-e t) : ℂ)*_ * _ - _*((χ.fδ r (e s-e t) : ℂ)*_) + _ = _
  by_cases h : e s = e t
  · simp [h,Cutoff.fδ,χ.zero 0 (by norm_num)]
  · have diff : (e s : ℂ) - e t ≠ 0 := by exact_mod_cast sub_ne_zero.mpr h
    unfold Cutoff.fδ
    push_cast
    field_simp
    ring

def selected (a b : ℕ) (x : Regular L) := decide (a ≤ x.degree ∧ x.degree < b)

def generator (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (β : ℝ) (a : ℕ)
    (s : State L N) (x : Regular L) :=
  fullInverse χ (δ n ω o L x.degree) (bankEnergy ω o s.diagonal) (paid L β a) x

def weak (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (β : ℝ) (a b : ℕ) (s : State L N) : State L N :=
  let C := s.regular.filter (selected a b)
  let K := s.regular.filter fun x => !selected a b x
  let D := C.map diagonalPart
  let O := C.map offPart
  let gen := generator χ n ω o β a s
  let G := O.map gen
  let E := bareDiagonal ω o L + total s.diagonal
  let words := correction G O (D++K)
  ⟨rotation G * s.U,s.diagonal ++ D,K ++ finiteWords N words,
    .add (.rotate G s.tail) (wordTail N G O (D++K)),
    s.pending.map (transport (total G)) ++ O.map (fresh a E (total G) gen)⟩

theorem weak_exact (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (β : ℝ) (a b : ℕ)
    (s : State L N) (γ : ℝ) (hs : s.Exact γ ω o) : (weak χ n ω o β a b s).Exact γ ω o := by
  let C := s.regular.filter (selected a b)
  let K := s.regular.filter fun x => !selected a b x
  let D := C.map diagonalPart
  let O := C.map offPart
  let gen := generator χ n ω o β a s
  let G := O.map gen
  let A := total G
  let E := bareDiagonal ω o L + total s.diagonal
  let R := D++K
  have old : total s.regular = total O + total R := by
    rw [← partition_total s.regular (selected a b)]
    change total C + total K = total O + total (D++K)
    rw [← split_total C,total_append]
    change (total D + total O) + total K = _
    abel
  have init : (s.U : Op L)*boxHam γ ω o L*star (s.U : Op L) =
      E+total O+total R+s.tail.value+pendingTotal s.pending := by
    rw [hs]
    change E+(total s.regular+s.tail.value)+pendingTotal s.pending = _
    rw [old]; abel
  have rotated := BlockStage.transported_step A E (total O) (total R) s.tail.value (pendingTotal s.pending)
    _ _ init (split_series N G E O R)
  change conjugate A _ = _ at rotated
  have hp (xs ys : List (Origin L)) : pendingTotal (xs++ys) = pendingTotal xs + pendingTotal ys := by
    simp [pendingTotal]
  change (((rotation G : Op L)*(s.U : Op L))*boxHam γ ω o L)*star ((rotation G : Op L)*(s.U : Op L)) =
    bareDiagonal ω o L + total (s.diagonal++D) +
    (total (K++finiteWords N (correction G O R)) + (conjugate A s.tail.value+(wordTail N G O R).value)) +
    pendingTotal (s.pending.map (transport A) ++ O.map (fresh a E A gen))
  rw [star_mul,rotation_star,show ((rotation G : Op L)*(s.U : Op L))*boxHam γ ω o L*
    (star (s.U : Op L)*exp (-(total G))) = conjugate A ((s.U : Op L)*boxHam γ ω o L*star (s.U : Op L))
    by simp [A,conjugate,mul_assoc]; rfl]
  rw [rotated,total_append s.diagonal D,total_append K _,hp,transport_sum,fresh_sum]
  rw [show total R = total D + total K from total_append ..]
  unfold E A G
  abel

def rawRegular (χ : Cutoff) (r : ℝ) (e : Config L → ℝ) (x : Regular L) : Regular L :=
  let g := fullInverse χ r e 1 x
  {x with visit := box 0 L
          row := fun s => x.row s - (e s - e (s+x.flip))*g.row s
          inside := g.inside
          reads := fun s t h => by
            rw [show s = t from funext fun i => h i (entire_buffer i)]
          paired := fun s => by
            have hp : g.row (s+x.flip) = -g.row s := g.paired s
            rw [GraphRecursion.add_cancel_right,hp,x.paired]
            simp only [Bool.false_eq_true,↓reduceIte]
            ring}

theorem rawRegular_value (χ : Cutoff) (r : ℝ) (e : Config L → ℝ) (p : ℕ) (x : Regular L) :
    (rawRegular χ r e x).value = ad (fullInverse χ r e p x).value (diagonal fun s => (e s : ℂ)) + x.value := by
  ext s t
  simp only [rawRegular,Term.value,ad_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.mul_diagonal,
    Matrix.diagonal_mul,GraphRotation.op,fullInverse]
  by_cases h : t = s+x.flip
  · subst t
    simp
    ring
  · simp [h]

def principals (s : State L N) (a b : ℕ) := (s.regular.filter (selected a b)).map Prefix.offPart

def shellList (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (β : ℝ) (a b : ℕ) (s : State L N) :=
  (principals s a b).map (generator χ n ω o β a s)

def newRaw (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (s : State L N) (x : Regular L) :=
  rawRegular χ (δ n ω o L x.degree) (bankEnergy ω o s.diagonal) x

open RegularRun (oldPacket newPacket Packet forget_old forget_new)
open BlockStage (indexed_words indexed_deep)
def rotate (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (β : ℝ) (a b : ℕ)
    (s : Archive L N) : Archive L N :=
  let G := shellList χ n ω o β a b s.state
  let O := principals s.state a b
  let ps := s.packets.map (oldPacket G) ++ O.map (newPacket N a G (newRaw χ n ω o s.state))
  ⟨weak χ n ω o β a b s.state,ps,by
    have h (x : Regular L) : (newRaw χ n ω o s.state x).value =
        BoundedMBL.Interaction.ad (generator χ n ω o β a s.state x).value
          (bareDiagonal ω o L + total s.state.diagonal) + x.value := by
      rw [← frozen_reference ω o s.state.diagonal s.diag]
      exact rawRegular_value ..
    simp only [ps,List.map_append,List.map_map,Function.comp_def,forget_old,
      forget_new _ _ _ _ _ _ h,weak,← s.agree]
    simp [G,O,shellList,principals,List.map_map,Function.comp_def],
    ⟨s.indexed,indexed_words _ _ _⟩,by
      intro p hp
      rcases List.mem_append.mp hp with hm | hm
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
        exact ⟨indexed_deep _ _ _,s.originsIndexed q hq⟩
      · obtain ⟨q,_,rfl⟩ := List.mem_map.mp hm
        exact indexed_deep _ _ _,by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact s.diag x h
      · obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
        exact pinch_value q ▸ Matrix.isDiag_diagonal _⟩

end ImbrieModel.ScaleRun.FullBox
