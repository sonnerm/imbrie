import imbrie.PrefixResidual

/-! First regular window on one ordinary spin. The buffered principal fills the box,
so the sole inverse shell has no endpoint connectors. In the crowded branch it is uncapped. -/
noncomputable section
open MBL Matrix NormedSpace
open BoundedMBL.Interaction (ad ad_apply)
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.RegularRun
open Prefix
open Birth.Stage (Numerics Cutoff)
open Birth.Geometry (Ival)
variable {N : ℕ}

def energy (ω : Disorder) (o : ℤ) (ds : List (Regular 1)) (s : Config 1) : ℝ :=
  bareEnergy ω o s + ((total ds) s s).re

theorem total_diagonal (ds : List (Regular 1)) (hd : ∀ x ∈ ds, x.value.IsDiag) :
    total ds = diagonal (fun s => (((total ds s s).re : ℝ) : ℂ)) := by
  induction ds with
  | nil => simp
  | cons x xs ih =>
    have hx := hd x (by simp)
    have hr := ih fun y hy => hd y (by simp [hy])
    have self (s : Config 1) : (x.value s s).im = 0 := by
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

theorem frozen_reference (ω : Disorder) (o : ℤ) (ds : List (Regular 1)) (hd : ∀ x ∈ ds, x.value.IsDiag) :
    diagonal (fun s => (energy ω o ds s : ℂ)) = bareDiagonal ω o 1 + total ds := by
  unfold energy bareDiagonal
  rw [total_diagonal ds hd]
  ext s t
  by_cases h : s = t <;> simp [h]

def δ (n : Numerics) (ω : Disorder) (o : ℤ) (grade : ℕ) :=
  Birth.Records.radius (Ival.point o) ω * n.ε ^ (n.κ * grade)

def fullInverse (χ : Cutoff) (r : ℝ) (e : Config 1 → ℝ) (paid : ℕ) (x : Regular 1) : Generator 1 where
  degree := max 1 paid
  positive := by omega
  visit := Ival.point 0
  flip := x.flip
  row s := χ.fδ r (e s - e (s+x.flip)) * x.row s
  inside i h := False.elim (h (by have : i = 0 := Subsingleton.elim ..; subst i; simp [Ival.point,Ival.Mem,Ival.hi]))
  reads s t h := by
    have eq : s = t := funext fun i => h i (by have : i = 0 := Subsingleton.elim ..; subst i; simp [InBuffer,Ival.point,Ival.hi])
    rw [eq]
  paired s := by
    rw [GraphRecursion.add_cancel_right,x.paired,show e (s+x.flip)-e s = -(e s-e (s+x.flip)) by ring]
    simp only [Cutoff.fδ,neg_div,div_neg,χ.even, Bool.false_eq_true,↓reduceIte,neg_mul]

theorem fullInverse_value (χ : Cutoff) (r : ℝ) (e : Config 1 → ℝ) (p : ℕ) (x : Regular 1) :
    (fullInverse χ r e p x).value = Birth.Construction.diagonalInverse χ r e x.value := by
  ext s t
  by_cases h : t = s+x.flip
  · subst t
    simp [fullInverse,Term.value,GraphRotation.op,Birth.Construction.diagonalInverse]
  · simp [fullInverse,Term.value,GraphRotation.op,Birth.Construction.diagonalInverse,h]

theorem low_frequency (χ : Cutoff) (r : ℝ) (e : Config 1 → ℝ) (p : ℕ) (x : Regular 1) (s t : Config 1) :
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

def selected (a b : ℕ) (x : Regular 1) := decide (a ≤ x.degree ∧ x.degree < b)

def generator (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (β : ℝ) (a : ℕ)
    (s : State 1 N) (x : Regular 1) :=
  fullInverse χ (δ n ω o x.degree) (energy ω o s.diagonal) ⌊β*a⌋₊ x

def weak (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (β : ℝ) (a b : ℕ) (s : State 1 N) : State 1 N :=
  let C := s.regular.filter (selected a b)
  let K := s.regular.filter fun x => !selected a b x
  let D := C.map diagonalPart
  let O := C.map offPart
  let gen := generator χ n ω o β a s
  let G := O.map gen
  let E := bareDiagonal ω o 1 + total s.diagonal
  let words := correction G O (D++K)
  ⟨rotation G * s.U,s.diagonal ++ D,K ++ finiteWords N words,
    .add (.rotate G s.tail) (wordTail N G O (D++K)),
    s.pending.map (transport (total G)) ++ O.map (fresh a E (total G) gen)⟩

theorem weak_exact (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (β : ℝ) (a b : ℕ)
    (s : State 1 N) (γ : ℝ) (hs : s.Exact γ ω o) : (weak χ n ω o β a b s).Exact γ ω o := by
  let C := s.regular.filter (selected a b)
  let K := s.regular.filter fun x => !selected a b x
  let D := C.map diagonalPart
  let O := C.map offPart
  let gen := generator χ n ω o β a s
  let G := O.map gen
  let A := total G
  let E := bareDiagonal ω o 1 + total s.diagonal
  let R := D++K
  have old : total s.regular = total O + total R := by
    rw [← partition_total s.regular (selected a b)]
    change total C + total K = total O + total (D++K)
    rw [← split_total C,total_append]
    change (total D + total O) + total K = _
    abel
  have init : (s.U : Op 1)*boxHam γ ω o 1*star (s.U : Op 1) =
      E+total O+total R+s.tail.value+pendingTotal s.pending := by
    rw [hs]
    change E+(total s.regular+s.tail.value)+pendingTotal s.pending = _
    rw [old]; abel
  have rotated := BlockStage.transported_step A E (total O) (total R) s.tail.value (pendingTotal s.pending)
    _ _ init (split_series N G E O R)
  change conjugate A _ = _ at rotated
  have hp (xs ys : List (Origin 1)) : pendingTotal (xs++ys) = pendingTotal xs + pendingTotal ys := by
    simp [pendingTotal]
  change (((rotation G : Op 1)*(s.U : Op 1))*boxHam γ ω o 1)*star ((rotation G : Op 1)*(s.U : Op 1)) =
    bareDiagonal ω o 1 + total (s.diagonal++D) +
    (total (K++finiteWords N (correction G O R)) + (conjugate A s.tail.value+(wordTail N G O R).value)) +
    pendingTotal (s.pending.map (transport A) ++ O.map (fresh a E A gen))
  rw [star_mul,rotation_star,show ((rotation G : Op 1)*(s.U : Op 1))*boxHam γ ω o 1*
    (star (s.U : Op 1)*exp (-(total G))) = conjugate A ((s.U : Op 1)*boxHam γ ω o 1*star (s.U : Op 1))
    by simp [A,conjugate,mul_assoc]; rfl]
  rw [rotated,total_append s.diagonal D,total_append K _,hp,transport_sum,fresh_sum]
  rw [show total R = total D + total K from total_append ..]
  unfold E A G
  abel

def afterPrefix (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (γ β : ℝ) (a b : ℕ) :=
  weak χ n ω o β a b (Prefix.run χ n (b-1) (Birth.Stage.hardMask n.τ0 ω) γ ω o 1 (a-1))

theorem display_eleven (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (γ β : ℝ) (a b : ℕ) :
    (afterPrefix χ n ω o γ β a b).Exact γ ω o :=
  weak_exact _ _ _ _ _ _ _ _ _ (Prefix.run_exact ..)

end ImbrieModel.RegularRun
