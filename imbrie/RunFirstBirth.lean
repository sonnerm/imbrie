import imbrie.RunOriginWords
import imbrie.PrefixChecks

/-! The post-promotion transfer, seed test, and first possible birth on a one-site volume. -/
noncomputable section
open MBL Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.RegularRun
open Prefix
open Birth.Stage (Numerics Cutoff hardMask)
variable {N : ℕ}

def input (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (γ : ℝ) (a b : ℕ) :=
  Prefix.run χ n (b-1) (hardMask n.τ0 ω) γ ω o 1 (a-1)

def old (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (γ : ℝ) (a b : ℕ) :=
  packets χ n (b-1) (hardMask n.τ0 ω) γ ω o 1 (a-1)

def principals (s : State 1 N) (a b : ℕ) := (s.regular.filter (selected a b)).map Prefix.offPart

def shellList (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (β : ℝ) (a b : ℕ) (s : State 1 N) :=
  (principals s a b).map (generator χ n ω o β a s)

def newRaw (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (s : State 1 N) (x : Regular 1) :=
  rawRegular χ (δ n ω o x.degree) (energy ω o s.diagonal) x

def afterPackets (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (γ β : ℝ) (a b : ℕ) :=
  let s := input χ n ω o γ a b
  let G := shellList χ n ω o β a b s
  (old χ n ω o γ a b).map (oldPacket G) ++ (principals s a b).map (newPacket (b-1) a G (newRaw χ n ω o s))

theorem afterPackets_agree (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (γ β : ℝ) (a b : ℕ) :
    (afterPackets χ n ω o γ β a b).map Packet.forget = (afterPrefix χ n ω o γ β a b).pending := by
  let s := input χ n ω o γ a b
  have hd : ∀ x ∈ s.diagonal, x.value.IsDiag := fun x hx => (run_diagonal χ n (b-1) (hardMask n.τ0 ω) γ ω o 1 (a-1) x hx).1
  have h (x : Regular 1) : (newRaw χ n ω o s x).value =
      BoundedMBL.Interaction.ad (generator χ n ω o β a s x).value
        (bareDiagonal ω o 1 + total s.diagonal) + x.value := by
    rw [← frozen_reference ω o s.diagonal hd]
    exact rawRegular_value ..
  change List.map Packet.forget ((old χ n ω o γ a b).map (oldPacket (shellList χ n ω o β a b s)) ++
    (principals s a b).map (newPacket (b-1) a (shellList χ n ω o β a b s) (newRaw χ n ω o s))) = (weak χ n ω o β a b s).pending
  simp only [List.map_append,List.map_map,Function.comp_def,forget_old,
    forget_new _ _ _ _ _ _ h,weak]
  have ih := packets_agree χ n (b-1) (hardMask n.τ0 ω) γ ω o 1 (a-1)
  change (old χ n ω o γ a b).map Packet.forget = s.pending at ih
  rw [← ih,List.map_map,Function.comp_def]
  simp [shellList,principals,List.map_map,Function.comp_def]

def low (b : ℕ) (p : Packet 1 N) := p.listed.filter fun x => decide (x.degree < b)
def high (b : ℕ) (p : Packet 1 N) := p.listed.filter fun x => !decide (x.degree < b)

structure Released (N : ℕ) where
  listed : List (Regular 1)
  tail : Tail 1 N

def Released.value (v : Released N) := total v.listed + v.tail.value

def release (b : ℕ) (ps : List (Packet 1 N)) : Released N :=
  ⟨ps.flatMap (high b),ps.foldr (fun p t => .add p.tail t) .zero⟩

def absorbed (b : ℕ) (ps : List (Packet 1 N)) := total (ps.flatMap (low b))

theorem transfer_sum (b : ℕ) (ps : List (Packet 1 N)) :
    absorbed b ps + (release b ps).value = pendingTotal (ps.map Packet.forget) := by
  induction ps with
  | nil => simp [absorbed,release,Released.value,Tail.value,pendingTotal]
  | cons p ps ih =>
    have split := partition_total p.listed (fun x => decide (x.degree < b))
    change total (low b p) + total (high b p) = total p.listed at split
    change total (_ ++ _) + (total (_ ++ _) + (_ + _)) = (total p.listed+p.tail.value) + pendingTotal (ps.map _)
    rw [total_append,total_append,← ih,← split]
    unfold release Released.value absorbed
    simp only [List.flatMap_def]
    abel

theorem release_grade (b : ℕ) (ps : List (Packet 1 (b-1))) :
    (∀ x ∈ (release b ps).listed, b ≤ x.degree) ∧
      ∀ x, (release b ps).tail.Occurs x → b ≤ x.degree := by
  constructor
  · intro x hx
    obtain ⟨p,_,hm⟩ := List.mem_flatMap.mp hx
    have h := (List.mem_filter.mp hm).2
    simpa using h
  · intro x hx
    have := tail_floor hx
    omega

/-- Separation of the two eigenvalues of a Hermitian two-by-two matrix in spin coordinates. -/
def gap₂ (M : Op 1) : ℝ :=
  let A := spinMatrix M
  Real.sqrt ((A 0 0 - A 1 1).re ^ 2 + 4 * Complex.normSq (A 0 1))

structure Trial (N : ℕ) where
  state : State 1 N
  origins : List (Packet 1 N)
  oldSeed : Bool
  freshSeed : Bool
  originalEvent : Bool
  birthThreshold : ℝ

def trial (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (γ β Cdim : ℝ) (a b : ℕ) : Trial (b-1) :=
  let s := input χ n ω o γ a b
  let t := n.ε ^ (n.κB * a)
  ⟨afterPrefix χ n ω o γ β a b, afterPackets χ n ω o γ β a b,
    (old χ n ω o γ a b).any fun p => decide (p.born = 0 ∨ p.raw.value ≠ 0),
    (principals s a b).any fun x => decide ((newRaw χ n ω o s x).value ≠ 0),
    decide (gap₂ (boxHam γ ω o 1) < (Real.sqrt (Cdim*a)+1)*t),
    Birth.Records.radius (Birth.Geometry.Ival.point o) ω * t⟩

def Trial.block (t : Trial N) (ω : Disorder) (o : ℤ) (b : ℕ) :=
  bareDiagonal ω o 1 + total t.state.diagonal + absorbed b t.origins

inductive Decision where
  | idle | deferred | failedGap | born
  deriving DecidableEq

/-- One clipped waiting interval, no older core, and a collar covering the sole site.
A new seed raises the requirement to b before the candidate test. -/
def Trial.decision (t : Trial N) (ω : Disorder) (o : ℤ) (b : ℕ) : Decision :=
  if t.freshSeed || t.originalEvent then .deferred else if !t.oldSeed then .idle
  else if gap₂ (t.block ω o b) < t.birthThreshold then .failedGap else .born

inductive Reference where
  | ordinary (atoms : List (Regular 1))
  | strong (K : Op 1)

def Reference.value (ω : Disorder) (o : ℤ) : Reference → Op 1
  | .ordinary ds => bareDiagonal ω o 1 + total ds
  | .strong K => K

structure Output (N : ℕ) where
  U : unitaryGroup (Config 1) ℂ
  ref : Reference
  regular : Released N
  pending : List (Packet 1 N)
  decision : Decision
  birthThreshold : ℝ

def finish (ω : Disorder) (o : ℤ) (b : ℕ) (t : Trial N) : Output N :=
  let d := t.decision ω o b
  if d = .born then
    let V := release b t.origins
    ⟨t.state.U,.strong (t.block ω o b),⟨t.state.regular ++ V.listed,.add t.state.tail V.tail⟩,[],d,t.birthThreshold⟩
  else ⟨t.state.U,.ordinary t.state.diagonal,⟨t.state.regular,t.state.tail⟩,t.origins,d,t.birthThreshold⟩

def run (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (γ β Cdim : ℝ) (a b : ℕ) :=
  finish ω o b (trial χ n ω o γ β Cdim a b)

theorem run_exact (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (γ β Cdim : ℝ) (a b : ℕ) :
    let s := run χ n ω o γ β Cdim a b
    (s.U : Op 1) * boxHam γ ω o 1 * star (s.U : Op 1) =
      s.ref.value ω o + s.regular.value + pendingTotal (s.pending.map Packet.forget) := by
  intro s
  let t := trial χ n ω o γ β Cdim a b
  have oldEq := display_eleven χ n ω o γ β a b
  have origins := afterPackets_agree χ n ω o γ β a b
  change t.origins.map Packet.forget = t.state.pending at origins
  change (t.state.U : Op 1)*boxHam γ ω o 1 * star (t.state.U : Op 1) = bareDiagonal ω o 1 + total t.state.diagonal +
    (total t.state.regular + t.state.tail.value) + pendingTotal t.state.pending at oldEq
  change ((finish ω o b t).U : Op 1)*_ * star ((finish ω o b t).U : Op 1) =
    (finish ω o b t).ref.value ω o + (finish ω o b t).regular.value +
      pendingTotal ((finish ω o b t).pending.map Packet.forget)
  by_cases born : t.decision ω o b = .born
  · simp only [finish,born,↓reduceIte,Reference.value,Released.value,Trial.block,Tail.value,total_append,List.map_nil]
    rw [oldEq,← origins,← transfer_sum b]
    change _ = _ + 0
    unfold Released.value
    abel
  · simpa only [finish,born,↓reduceIte,Reference.value,Released.value,origins] using oldEq

end ImbrieModel.RegularRun
