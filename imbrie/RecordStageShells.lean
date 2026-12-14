import imbrie.RecordStageDifferences
import imbrie.ScaleRunFullBox

/-! Proper endpoint cells, evaluated in the ordinary diagonal reference. Intervals
use absolute coordinates. Bank indices refer to occurrences, including duplicates. -/
noncomputable section
open MBL Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.RecordStage
open Birth.Geometry (Ival)
open Birth.Records (Record Support Clock)
open Birth.Stage (Cutoff Numerics)
variable {L : ℕ}

structure Principal (L : ℕ) where
  o : ℤ
  k : ℕ
  a : ℕ
  β : ℝ
  χ : Cutoff
  n : Numerics
  γ : ℝ
  source : Record L
  bank : List (Record L)

namespace Principal

def stamp (p : Principal L) (phase : Birth.Records.Phase) : Clock := ⟨p.k,phase,0⟩
def inner (p : Principal L) := p.source.supp.ival
def near (p : Principal L) := p.bank.filter fun C => decide (C.supp.ival.Meets p.inner)
abbrev Idx (p : Principal L) := Fin p.near.length
def atom (p : Principal L) (i : p.Idx) := p.near.get i
def span (p : Principal L) := p.near.foldl (fun I C => I.hull C.supp.ival) p.inner
def residualBank (p : Principal L) := p.bank.filter fun C => decide (C.supp.ival.Meets p.span)
/-- Bare fields and nearest-neighbour bonds meeting a shell may also occur in its residual. -/
def barePorts (p : Principal L) : Support :=
  let I := (p.span.pad 1).clip p.o L
  ⟨I,∅,I.sites,∅⟩
def rawSupport (p : Principal L) := p.residualBank.foldl (fun S C => S.join C.supp)
  (p.source.supp.join p.barePorts)
def rawBox (p : Principal L) := p.residualBank.foldl (fun I C => I.hull C.box)
  (p.source.box.hull p.rawSupport.ival)
def radius (p : Principal L) (ω : Disorder) := Birth.Records.radius p.rawBox ω
def δ (p : Principal L) (ω : Disorder) := p.radius ω * p.n.ε ^ (p.n.κ * p.source.paid)
def f (p : Principal L) (ω : Disorder) := p.χ.fδ (p.δ ω)
def crowded (p : Principal L) := decide (p.inner.len ≤ 3*⌊p.β*p.source.paid⌋₊)
def paid (p : Principal L) := if p.crowded then max ((p.inner.len+2)/3) ⌊p.β*p.a⌋₊ else p.source.paid
def D (p : Principal L) := p.source.diagPart (fun _ W => diagonal W.diag) p.source.box (p.stamp .select)
def O (p : Principal L) := p.source.offPart (fun _ W => diagonal W.diag) p.source.box (p.stamp .select)

def labels (p : Principal L) (l r : ℕ) (s : Config L) : Config L :=
  ScaleRun.plusReset (fun i => p.inner.lo-l ≤ p.o+i.val ∧ p.o+i.val ≤ p.inner.hi+r) s

def gap (p : Principal L) (ω : Disorder) (s t : Config L) (j : p.Idx) (l r : ℕ) :=
  let C := (p.atom j).expr ω
  let u := p.labels l r s
  let v := p.labels l r t
  (C u u).re - (C v v).re

def bare (p : Principal L) (ω : Disorder) (s t : Config L) :=
  bareEnergy ω p.o (p.labels 0 0 s) - bareEnergy ω p.o (p.labels 0 0 t)

def corners (p : Principal L) (ω : Disorder) (s t : Config L) (l r : ℕ) (j : p.Idx) : Four :=
  let h := p.gap ω s t j
  ⟨h (l-1) (r-1), h l (r-1), h (l-1) r, h l r⟩

def energyGap (p : Principal L) (ω : Disorder) (s t : Config L) (l r : ℕ) :=
  p.bare ω s t + ∑ j, p.gap ω s t j l r

inductive Key (ι : Type)
  | base
  | left (i : ι)
  | right (i : ι)
  | both (i : ι)
  | pair (i j : ι)

/-- The two three-resolvent terms carrying the same ordered pair are grouped. -/
def multiplier (p : Principal L) (ω : Disorder) (s t : Config L) (l r : ℕ) (key : Key p.Idx) : ℝ :=
  let u := p.corners ω s t l r
  let x := contexts (p.bare ω s t) Finset.univ u
  let f := p.f ω
  match key with
  | .base => f x.inner
  | .left i => oneEnd f x.inner x.left (u i).e
  | .right i => oneEnd f x.inner x.right (u i).b
  | .both i => single f x (u i)
  | .pair i j => double f x (u i) (u j)

theorem mixed_entries (p : Principal L) (ω : Disorder) (s t : Config L) (l r : ℕ) :
    (∑ j, p.multiplier ω s t (l+1) (r+1) (.both j)) +
      (∑ j, ∑ k, p.multiplier ω s t (l+1) (r+1) (.pair j k)) =
      p.f ω (p.energyGap ω s t (l+1) (r+1)) - p.f ω (p.energyGap ω s t (l+1) r) -
      p.f ω (p.energyGap ω s t l (r+1)) + p.f ω (p.energyGap ω s t l r) := by
  simpa only [multiplier,contexts,corners,energyGap,Nat.add_sub_cancel] using
    indexed_mixed (p.f ω) (p.bare ω s t) Finset.univ (p.corners ω s t (l+1) (r+1))

theorem left_entries (p : Principal L) (ω : Disorder) (s t : Config L) (l : ℕ) :
    (∑ j, p.multiplier ω s t (l+1) 0 (.left j)) =
      p.f ω (p.energyGap ω s t (l+1) 0) - p.f ω (p.energyGap ω s t l 0) := by
  simpa only [multiplier,contexts,corners,energyGap,Nat.add_sub_cancel,Nat.zero_sub] using
    indexed_end (p.f ω) (p.bare ω s t) Finset.univ (p.corners ω s t (l+1) 0)

theorem right_entries (p : Principal L) (ω : Disorder) (s t : Config L) (r : ℕ) :
    (∑ j, p.multiplier ω s t 0 (r+1) (.right j)) =
      p.f ω (p.energyGap ω s t 0 (r+1)) - p.f ω (p.energyGap ω s t 0 r) := by
  unfold multiplier oneEnd Four.b
  rw [← Finset.sum_mul]
  have h : ∑ j, ((p.corners ω s t 0 (r+1) j).right - (p.corners ω s t 0 (r+1) j).inner) =
      p.energyGap ω s t 0 (r+1)-p.energyGap ω s t 0 r := by
    simp [corners,energyGap,Finset.sum_sub_distrib]
  rw [h]
  exact first_sub ..

def skewPart (A : Op L) : Op L := (2:ℂ)⁻¹ • (A-star A)

def raw (p : Principal L) (l r : ℕ) (key : Key p.Idx) (ω : Disorder) : Op L :=
  fun s t => (p.multiplier ω s t l r key : ℂ) * (p.O.expr ω) s t

def inputs (p : Principal L) : Key p.Idx → Option (Record L) × Option (Record L)
  | .base => (none,none)
  | .left i | .right i | .both i => (some (p.atom i),none)
  | .pair i j => (some (p.atom i),some (p.atom j))

def triad (p : Principal L) (l r : ℕ) (key : Key p.Idx) : Record L :=
  let cs := p.inputs key
  p.O.shell cs.1 cs.2 p.paid p.crowded p.n.Ksh p.rawBox (p.stamp .shells)
    (fun ω => skewPart (p.raw l r key ω))

def capped (p : Principal L) (l r : ℕ) (key : Key p.Idx) : Record L :=
  let v := p.triad l r key
  if p.crowded then v else
    {v with expr := fun ω => Birth.Stage.capOp (v.M p.n.δaux (p.n.Γ p.γ)) (v.expr ω)}

theorem triad_grades (p : Principal L) (l r : ℕ) (k : Key p.Idx) :
    let cs := p.inputs k
    let v := p.triad l r k
    v.paid = p.paid + Record.optPaid cs.1 + Record.optPaid cs.2 ∧
    v.bare = p.source.bare + Record.optBare cs.1 + Record.optBare cs.2 ∧
    v.weight = p.n.Ksh*(2*p.source.weight)*Record.optWeight cs.1*Record.optWeight cs.2 :=
  ⟨rfl,rfl,rfl⟩

end Principal
end ImbrieModel.RecordStage
