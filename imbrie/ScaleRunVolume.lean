import imbrie.ScaleRunFullBox
import imbrie.ScaleRunScan

/-! First-birth recursion while every selected principal uses the crowded full-box inverse.
A proper shell or proper candidate returns the actual data at that boundary. -/
noncomputable section
open MBL Matrix
open scoped Classical
namespace ImbrieModel.ScaleRun.Volume
open Prefix Birth.Geometry
open RegularRun (Packet)
variable {L N : ℕ}

structure Params extends Data where
  geo : Geo
  Ccmp : ℝ

structure Live (L N : ℕ) where
  bank : Archive L N
  waiting : Finset Waiting

def base (o : ℤ) (p : Packet L N) := FullBox.footprint o L p.raw.visit

def first (d : Params) (L a b : ℕ) : Live L (b-1) :=
  let v := start d.χ d.n d.γ d.ω d.o L (b-1) (a-1)
  let seeds := (v.packets.filter (fun p => decide (p.born = 0 ∨ p.raw.value ≠ 0))).map (base d.o)
  ⟨v,Scan.stabilize d.geo (insertSeeds GeoState.empty seeds.toFinset a).waiting⟩

def supported (d : Data) (x : Regular L) :=
  FullBox.footprint d.o L x.visit = FullBox.box d.o L ∧ L ≤ 3*⌊d.β*x.degree⌋₊

theorem two_site_footprint (o : ℤ) (I : Ival) (h : ∃ i : Fin 2, I.Mem i.val) :
    FullBox.footprint o 2 I = FullBox.box o 2 := by
  obtain ⟨i,hi⟩ := h
  have lt := i.isLt
  rcases I with ⟨z,n⟩
  simp only [Ival.Mem,Ival.hi] at hi
  unfold FullBox.footprint FullBox.box Ival.pad Ival.clip Ival.ofEnds Ival.hi
  congr 1 <;> simp only [Nat.cast_add,Nat.cast_ofNat] <;> omega

def freshBases (d : Data) (a b : ℕ) (s : Archive L N) : Finset Ival :=
  let O := FullBox.principals s.state a b
  let raws := O.map (FullBox.newRaw d.χ d.n d.ω d.o s.state)
  ((raws.filter fun y => decide (y.value ≠ 0)).map fun y => FullBox.footprint d.o L y.visit).toFinset

def candidateBlock (d : Data) (b : ℕ) (s : Archive L N) (w : Waiting) : Op L :=
  let retired := s.packets.filter fun p => decide (base d.o p ≤ w.ival)
  let low := retired.flatMap fun p => p.listed.filter fun x => decide (x.degree < b)
  bareDiagonal d.ω d.o L + total s.state.diagonal + total low

inductive Reason (L : ℕ)
  | shell (principal : Regular L)
  | size (w : Waiting)
  | localCandidate (roster : List (Waiting × Ival))
  | failedGap (w : Waiting) (B : Ival) (K : Op L) (threshold : ℝ)
  | born (w : Waiting) (B : Ival) (K : Op L) (threshold : ℝ)

structure Stop (L : ℕ) where
  horizon : ℕ
  bank : Archive L horizon
  waiting : Finset Waiting
  index : ℕ
  scale : ℕ
  reason : Reason L

inductive Status (L N : ℕ)
  | live (s : Live L N)
  | stopped (s : Stop L)

def step (d : Params) (k a b M : ℕ) (s : Live L (b-1)) : Status L M :=
  let O := FullBox.principals s.bank.state a b
  match O.find? (fun x => decide (¬supported d.toData x)) with
  | some x => .stopped ⟨_,s.bank,s.waiting,k,a,.shell x⟩
  | none =>
    let t := FullBox.rotate d.χ d.n d.ω d.o d.β a b s.bank
    let W := Scan.phase d.toData d.geo d.Ccmp L a b s.waiting (freshBases d.toData a b s.bank)
    match W with
    | .oversized waits w => .stopped ⟨_,t,waits,k,a,.size w⟩
    | .ready waits [] => .live ⟨raise M t,waits⟩
    | .ready waits ((w,B)::others) =>
      if B = FullBox.box d.o L ∧ others = [] then
        let K := candidateBlock d.toData b t w
        let r := Birth.Records.radius B d.ω * d.n.ε ^ (d.n.κB*a)
        if HeavyTail.HasGap K r then .stopped ⟨_,t,waits,k,a,.born w B K r⟩
        else .stopped ⟨_,t,waits,k,a,.failedGap w B K r⟩
      else .stopped ⟨_,t,waits,k,a,.localCandidate ((w,B)::others)⟩

def run (d : Params) (L : ℕ) : (k : ℕ) → Status L (d.scale (k+1)-1)
  | 0 => .live (first d L (d.scale 0) (d.scale 1))
  | k+1 => match run d L k with
    | .live s => step d k (d.scale k) (d.scale (k+1)) (d.scale (k+2)-1) s
    | .stopped s => .stopped s

def Status.Exact (v : Status L N) (d : Data) : Prop :=
  match v with
  | .live s => s.bank.state.Exact d.γ d.ω d.o
  | .stopped s => s.bank.state.Exact d.γ d.ω d.o

theorem step_exact (d : Params) (k a b M : ℕ) (s : Live L (b-1)) (h : s.bank.state.Exact d.γ d.ω d.o) :
    (step d k a b M s).Exact d.toData := by
  have post := FullBox.weak_exact d.χ d.n d.ω d.o d.β a b s.bank.state d.γ h
  have lifted := raise_exact M (FullBox.rotate d.χ d.n d.ω d.o d.β a b s.bank) d.γ d.ω d.o post
  unfold step
  dsimp only
  split
  · exact h
  · split
    · exact post
    · exact lifted
    · split
      · split <;> exact post
      · exact post

theorem run_exact (d : Params) (L k : ℕ) : (run d L k).Exact d.toData := by
  induction k with
  | zero => exact Prefix.run_exact ..
  | succ k ih =>
    rw [run]
    split
    next s hh => rw [hh] at ih; exact step_exact _ _ _ _ _ _ ih
    next s hh => rw [hh] at ih; exact ih

end ImbrieModel.ScaleRun.Volume
