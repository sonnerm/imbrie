import imbrie.RunFrozenSpin

/-! Reopen the pending words of the actual prefix and its first full-box crowded weak map.
Each origin keeps its finite exposed layers and all higher layers as a structured tail. -/
noncomputable section
open MBL Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.RegularRun
open Prefix
open Birth.Stage (Cutoff Numerics)
open BoundedMBL.Interaction (ad ad_apply)
open GraphRotation.ConnectorGraded.Exact (defectSum)
variable {L N : ℕ}

def factorialWeight (integral : Bool) (k : ℕ) : ℝ :=
  if integral then ((k+1).factorial : ℝ)⁻¹ else (k.factorial : ℝ)⁻¹

def expansion (integral : Bool) (gs : List (Generator L)) (xs : List (Regular L)) (k : ℕ) :=
  (layer gs xs k).map (scale (factorialWeight integral k))

def kernel (integral : Bool) (A X : Op L) := if integral then defectSum A X else conjugate A X

theorem expansion_sum (integral : Bool) (gs : List (Generator L)) (xs : List (Regular L)) :
    HasSum (fun k => total (expansion integral gs xs k)) (kernel integral (total gs) (total xs)) := by
  cases integral
  · exact full_words gs xs
  · apply (GraphRotation.ConnectorGraded.Exact.defectSum_hasSum _ _).congr_fun
    intro k
    simp [expansion,factorialWeight,scaled_total,layer_total]

def deep (N : ℕ) (integral : Bool) (gs : List (Generator L)) (xs : List (Regular L)) : Tail L N :=
  .series (fun k => expansion integral gs xs (k+N))
    (fun k x hx => by
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      have f := layer_floor gs xs 1 (fun g _ => g.positive) (k+N) y hy
      change N < y.degree
      omega)
    ((summable_nat_add_iff (f := fun k => total (expansion integral gs xs k)) N).mpr
      (expansion_sum integral gs xs).summable)

theorem expansion_split (N : ℕ) (integral : Bool) (gs : List (Generator L)) (xs : List (Regular L)) :
    total (finiteWords N (expansion integral gs xs)) + (deep N integral gs xs).value =
      kernel integral (total gs) (total xs) := by
  rw [finite_total]
  exact ((expansion_sum integral gs xs).summable.sum_add_tsum_nat_add N).trans (expansion_sum ..).tsum_eq

structure Packet (L N : ℕ) where
  born : ℕ
  source : Regular L
  raw : Regular L
  listed : List (Regular L)
  tail : Tail L N

def Packet.forget (p : Packet L N) : Origin L :=
  ⟨p.born,p.source,p.raw.value,total p.listed+p.tail.value⟩

def oldPacket (gs : List (Generator L)) (p : Packet L N) : Packet L N :=
  {p with listed := finiteWords N (expansion false gs p.listed)
          tail := .add (deep N false gs p.listed) (.rotate gs p.tail)}

def newPacket (N j : ℕ) (gs : List (Generator L)) (raw : Regular L → Regular L) (x : Regular L) : Packet L N :=
  ⟨j,x,raw x,finiteWords N (expansion true gs [raw x]),deep N true gs [raw x]⟩

def leafPacket (N : ℕ) (x : Regular L) : Packet L N := ⟨0,x,x,[x],.zero⟩

theorem forget_old (gs : List (Generator L)) (p : Packet L N) :
    (oldPacket gs p).forget = transport (total gs) p.forget := by
  unfold Packet.forget oldPacket transport
  congr 1
  change _ + ((deep N false gs p.listed).value + conjugate _ _) = conjugate _ (_ + _)
  rw [← add_assoc,expansion_split,conjugate_add]
  rfl

theorem forget_new (N j : ℕ) (gs : List (Generator L)) (raw : Regular L → Regular L)
    (E : Op L) (gen : Regular L → Generator L)
    (h : ∀ x, (raw x).value = ad (gen x).value E + x.value) (x : Regular L) :
    (newPacket N j gs raw x).forget = fresh j E (total gs) gen x := by
  simp [Packet.forget,newPacket,expansion_split,kernel,h,fresh]

def packets (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ) (ω : Disorder) (o : ℤ) (L : ℕ) :
    ℕ → List (Packet L N)
  | 0 => ((leaves γ ω o L).filter (fun x => !mask (o+x.visit.lo))).map (leafPacket N)
  | k+1 =>
    let s := Prefix.run χ n N mask γ ω o L k
    let C := s.regular.filter (select (k+1))
    let gs := generators χ n ω o (k+1) s
    (packets χ n N mask γ ω o L k).map (oldPacket gs) ++
      (C.map Prefix.offPart).map (newPacket N (k+1) gs (residual χ n ω o))

theorem packets_agree (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ)
    (ω : Disorder) (o : ℤ) (L k : ℕ) :
    (packets χ n N mask γ ω o L k).map Packet.forget = (Prefix.run χ n N mask γ ω o L k).pending := by
  induction k with
  | zero =>
    simp [packets,Prefix.run,initial,List.map_map,Function.comp_def,Packet.forget,leafPacket,softOrigin,Tail.value]
  | succ k ih =>
    simp only [Prefix.run,advance,packets,List.map_append,List.map_map,Function.comp_def,forget_old,
      forget_new _ _ _ _ _ _ (residual_value χ n ω o)]
    rw [← ih,List.map_map,Function.comp_def]

def rawRegular (χ : Cutoff) (r : ℝ) (e : Config 1 → ℝ) (x : Regular 1) : Regular 1 :=
  let g := fullInverse χ r e 1 x
  {x with visit := Birth.Geometry.Ival.point 0
          row := fun s => x.row s - (e s - e (s+x.flip))*g.row s
          inside := g.inside
          reads := fun s t h => by
            have eq : s = t := funext fun i => h i (by have : i = 0 := Subsingleton.elim ..; subst i; simp [InBuffer,Birth.Geometry.Ival.point,Birth.Geometry.Ival.hi])
            rw [eq]
          paired := fun s => by
            have hp : g.row (s+x.flip) = -g.row s := g.paired s
            rw [GraphRecursion.add_cancel_right,hp,x.paired]
            simp only [Bool.false_eq_true,↓reduceIte]
            ring}

theorem rawRegular_value (χ : Cutoff) (r : ℝ) (e : Config 1 → ℝ) (p : ℕ) (x : Regular 1) :
    (rawRegular χ r e x).value = ad (fullInverse χ r e p x).value (diagonal fun s => (e s : ℂ)) + x.value := by
  ext s t
  simp only [rawRegular,Term.value,ad_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.mul_diagonal,
    Matrix.diagonal_mul,GraphRotation.op,fullInverse]
  by_cases h : t = s+x.flip
  · subst t
    simp
    ring
  · simp [h]

end ImbrieModel.RegularRun
