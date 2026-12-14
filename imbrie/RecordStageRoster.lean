import imbrie.RecordStageShells

noncomputable section
open MBL Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.RecordStage.Principal
open Birth.Records (Record)
open Birth.Geometry (Ival)
variable {L : ℕ}

def leftDist (p : Principal L) := (p.inner.lo-p.span.lo).toNat
def rightDist (p : Principal L) := (p.span.hi-p.inner.hi).toNat

def allKeys (ι : Type) [Fintype ι] (l r : ℕ) : List (Key ι) :=
  let js := Finset.univ.toList (α := ι)
  match l,r with
  | 0,0 => [.base]
  | _+1,0 => js.map .left
  | 0,_+1 => js.map .right
  | _+1,_+1 => js.map .both ++ js.flatMap fun i => js.map (.pair i)

def included (p : Principal L) (l r : ℕ) (key : Key p.Idx) : Prop :=
  let left (j : p.Idx) := (p.atom j).supp.ival.Mem (p.inner.lo-l)
  let right (j : p.Idx) := (p.atom j).supp.ival.Mem (p.inner.hi+r)
  match key with
  | .base => True
  | .left j => left j
  | .right j => right j
  | .both j => left j ∧ right j
  | .pair i j => right i ∧ left j

def keys (p : Principal L) (l r : ℕ) := (allKeys p.Idx l r).filter (fun j => decide (p.included l r j))

def roster (p : Principal L) :=
  (List.range (p.leftDist+1)).flatMap fun l => (List.range (p.rightDist+1)).flatMap fun r =>
    (p.keys l r).map fun k => (l,r,k)

def generators (p : Principal L) := p.roster.map fun ⟨l,r,k⟩ => p.capped l r k
def A (p : Principal L) (ω : Disorder) := (p.generators.map (fun v => v.expr ω)).sum
def reference (p : Principal L) (ω : Disorder) :=
  bareDiagonal ω p.o L + (p.bank.map fun C => C.expr ω).sum

def R (p : Principal L) (ω : Disorder) := p.O.expr ω +
  BoundedMBL.Interaction.ad (p.A ω) (p.reference ω)

/-- Failure is read per paired triad, before summing the residual. -/
def capFailure (p : Principal L) (ω : Disorder) := (!p.crowded) && p.roster.any fun ⟨l,r,k⟩ =>
  let v := p.triad l r k
  decide (v.M p.n.δaux (p.n.Γ p.γ) < ‖v.expr ω‖)

def whole (p : Principal L) (ω : Disorder) : Op L :=
  Birth.Construction.diagonalInverse p.χ (p.δ ω) (fun s => ((p.reference ω) s s).re) (p.O.expr ω)

def low (p : Principal L) (ω : Disorder) := p.O.expr ω +
  BoundedMBL.Interaction.ad (p.whole ω) (p.reference ω)

def seed (p : Principal L) (ω : Disorder) :=
  decide (p.R ω ≠ 0) || p.capFailure ω || decide (p.low ω ≠ 0)

def origin (p : Principal L) (ω₀ : Disorder) (serial : ℕ) :=
  p.O.residual p.n.Cres p.rawSupport.ival p.rawSupport p.rawBox {p.stamp .origins with sub := serial}
    (if p.seed ω₀ then some p.rawSupport.ival else none) p.R

theorem origin_spec (p : Principal L) (ω₀ ω : Disorder) (serial : ℕ) :
    let v := p.origin ω₀ serial
    v.expr ω = p.O.expr ω + BoundedMBL.Interaction.ad (p.A ω) (p.reference ω) ∧
    v.paid = p.source.paid ∧ v.bare = p.source.bare ∧
    v.weight = p.n.Cres*(1+(p.source.paid:ℝ))^5*(2*p.source.weight) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem capped_residual (p : Principal L) (ω : Disorder) :
    p.R ω = p.low ω +
      BoundedMBL.Interaction.ad (p.A ω - p.whole ω) (p.reference ω) := by
  simp only [R,low,BoundedMBL.Interaction.ad_apply,sub_mul,mul_sub]; abel

theorem empty_ends (p : Principal L) (hl : p.leftDist = 0) (hr : p.rightDist = 0) :
    p.roster = [(0,0,.base)] := by
  simp [roster,hl,hr,keys,allKeys,included,List.range_succ]

/-- The finite sums include all occurrences, even for equal numerical rows. -/
theorem key_sum (p : Principal L) (ω : Disorder) (s t : Config L) (l r : ℕ) :
    ((allKeys p.Idx l r).map (p.multiplier ω s t l r)).sum =
      let g (l r : ℕ) := p.f ω (p.energyGap ω s t l r)
      match l,r with
      | 0,0 => g 0 0
      | i+1,0 => g (i+1) 0 - g i 0
      | 0,j+1 => g 0 (j+1) - g 0 j
      | i+1,j+1 => g (i+1) (j+1)-g (i+1) j-g i (j+1)+g i j := by
  cases l <;> cases r
  · simp [allKeys,multiplier,contexts,corners,energyGap]
  · simpa [allKeys,List.map_map,Function.comp_def] using p.right_entries ω s t _
  · simpa [allKeys,List.map_map,Function.comp_def] using p.left_entries ω s t _
  · simpa [allKeys,List.map_map,List.map_flatMap,List.flatMap_def,List.sum_flatten,Function.comp_def] using
      p.mixed_entries ω s t _ _

end ImbrieModel.RecordStage.Principal
