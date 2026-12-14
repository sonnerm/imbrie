import imbrie.CrowdedTail
import imbrie.CrowdedShellSupport

noncomputable section
open MBL Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.CrowdedRun
open RecordStage RecordStage.Words
open Birth.Geometry (Waiting Ival)
open Birth.Records (Record Clock)
open GraphRotation.ConnectorGraded.Exact (defectSum exp_unitary)
open BoundedMBL.Interaction (ad ad_apply)
variable {d : Setup} {L : ℕ}

inductive Pending (L : ℕ) where
  | prefix (origins : Disorder → List (Prefix.Origin L))
  | advance (old : Pending L) (A : Disorder → Op L) (fresh : List (Record L))

def Pending.value (w : Disorder) : Pending L → Op L
  | .prefix f => Prefix.pendingTotal (f w)
  | .advance old A fresh => BlockStage.act (A w) (old.value w) +
    (fresh.map fun x => defectSum (A w) (x.expr w)).sum

structure State (d : Setup) (L : ℕ) where
  regular : List (Word d.o L)
  bank : List (Word d.o L)
  tail : Tail d L
  pending : Pending L
  U : Disorder → unitaryGroup (Config L) ℂ

def State.ref (s : State d L) (w : Disorder) := bareDiagonal w d.o L + total w s.bank
def State.Exact (s : State d L) (u w : Disorder) :=
  (s.U w : Op L)*boxHam d.γ w d.o L*star (s.U w : Op L) =
    s.ref w + total w s.regular + s.tail.value u w + s.pending.value w

def State.raise (s : State d L) (u : Disorder) (M : ℕ) : State d L :=
  let v := s.tail.expose u M
  {s with regular := s.regular++v.1, tail := v.2}

theorem raise_exact (s : State d L) (u w : Disorder) (M : ℕ)
    (h : s.Exact u w) (hc : s.tail.Converges w) : (s.raise u M).Exact u w := by
  let v := s.tail.expose u M
  change (s.U w : Op L)*boxHam d.γ w d.o L*star (s.U w : Op L) = s.ref w + total w (s.regular++v.1) + v.2.value u w + s.pending.value w
  unfold State.Exact at h
  rw [h,Series.append,← Tail.expose_exact u w M s.tail hc]
  change _ + _ + (total w v.1 + v.2.value u w) + _ = _
  abel

def initial (d : Setup) (mask : ℤ → Bool) (u : Disorder) (L N j : ℕ) : State d L :=
  let v := Producer.run d mask u L N j
  let s := fun w => Prefix.run d.χ d.n N mask d.γ w d.o L j
  ⟨v.regular.map (fun x => x.word u), v.diagonal.map (fun x =>
      { x.word u with data := {(x.record u) with status := .atom} }),
    .prefix (Producer.deferred d mask u L N j),.prefix (fun w => (s w).pending),fun w => (s w).U⟩

theorem initial_exact (d : Setup) (mask : ℤ → Bool) (u w : Disorder) (L N j : ℕ) :
    (initial d mask u L N j).Exact u w := by
  obtain ⟨D,V⟩ := Producer.run_eval d mask u w L N j
  obtain ⟨_,T⟩ := Producer.deferred_spec d mask u w L N j
  have h := Prefix.run_exact d.χ d.n N mask d.γ w d.o L j
  unfold Prefix.State.Exact Prefix.State.regularValue at h
  rw [← D,← V,← T] at h
  change _ = (_ + _) + _ + _ + _
  simpa only [add_assoc,initial,Producer.evalAt,Prefix.total,total,List.map_map,Function.comp_def,
    Occ.word,Occ.record,State.ref,Tail.value,Pending.value] using h

namespace Stage
variable (s : State d L) (β : ℝ) (k a b : ℕ)
def selected (a b : ℕ) (x : Word d.o L) := decide (a ≤ x.data.paid ∧ x.data.paid < b)
def chosen := s.regular.filter (selected a b)
def carry := s.regular.filter fun x => !selected a b x

def principal (x : Word d.o L) : Principal L :=
  ⟨d.o,k,a,β,d.χ,d.n,d.γ,x.data,s.bank.map Word.data⟩
def diag (x : Word d.o L) : Word d.o L :=
  let p := principal s β k a x
  ⟨p.D,fun w => diagonal_supported (x.support w)⟩
def off (x : Word d.o L) : Word d.o L :=
  ⟨(principal s β k a x).O,fun w => (x.support w).sub (diagonal_supported (x.support w))⟩

def gen (x : Word d.o L) : List (Word d.o L) :=
  let p := principal s β k a x
  p.roster.attach.map fun z =>
    ⟨p.triad z.val.1 z.val.2.1 z.val.2.2,fun w => shell_support p w z.property (x.support w)⟩

def gs := (chosen s a b).flatMap (gen s β k a)
def ds := (chosen s a b).map (diag s β k a)
def os := (chosen s a b).map (off s β k a)
def promote (x : Word d.o L) : Word d.o L := ⟨x.data.promote,x.support⟩
def atoms := (ds s β k a b).map promote
theorem atoms_sum (w : Disorder) : total w (atoms s β k a b) = total w (ds s β k a b) := by
  simp [atoms,total,List.map_map,Function.comp_def,promote,Birth.Records.Record.promote]
def ordinary := ds s β k a b ++ carry s a b
def allCrowded := ∀ x ∈ chosen s a b, (principal s β k a x).crowded = true

theorem gen_eq (x : Word d.o L) (h : (principal s β k a x).crowded = true) (w : Disorder) :
    total w (gen s β k a x) = (principal s β k a x).A w := by
  let p := principal s β k a x
  change _ = p.A w
  simp only [gen,total,Principal.A,Principal.generators,List.map_map,Function.comp_def,
    Principal.capped,h,↓reduceIte,p]
  exact congrArg List.sum (List.attach_map_val (l := p.roster) (f := fun (z : ℕ × ℕ × Principal.Key p.Idx) => (p.triad z.1 z.2.1 z.2.2).expr w))

def fresh (u : Disorder) := ((chosen s a b).zipIdx).map fun z => (principal s β k a z.1).origin u z.2
def seeds (u : Disorder) : Finset Ival :=
  (((chosen s a b).filter fun x => (principal s β k a x).seed u).map fun x =>
    (principal s β k a x).rawSupport.ival).toFinset

theorem skew (w : Disorder) : star (total w (gs s β k a b)) = -total w (gs s β k a b) := by
  have each (x : Word d.o L) (h : x ∈ gs s β k a b) : star (x.data.expr w) = -x.data.expr w := by
    obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
    change star ((2:ℂ)⁻¹ • (_-star _)) = -((2:ℂ)⁻¹ • (_-star _))
    simp [star_smul,star_sub,← smul_neg,neg_sub]
  have sum (xs : List (Word d.o L)) (h : ∀ x ∈ xs, star (x.data.expr w) = -x.data.expr w) :
      star (total w xs) = -total w xs := by
    induction xs with
    | nil => simp [total]
    | cons x xs ih =>
      change star (x.data.expr w + total w xs) = -(_+_)
      rw [star_add,h x List.mem_cons_self,ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),neg_add]
      rfl
  exact sum _ each

def rotation (w : Disorder) : unitaryGroup (Config L) ℂ := ⟨exp (total w (gs s β k a b)),exp_unitary (skew ..)⟩

def weak (u : Disorder) (N : ℕ) : State d L :=
  let G := gs s β k a b
  let t : Clock := ⟨k,.bch,0⟩
  let f := Series.correction G (os s β k a b) (ordinary s β k a b) t
  ⟨carry s a b ++ (List.range N).flatMap f,s.bank++atoms s β k a b,
    .add (.rotate G t s.tail) (.series f N),
    .advance s.pending (fun w => total w G) (fresh s β k a b u),
    fun w => rotation s β k a b w * s.U w⟩

end Stage
end ImbrieModel.CrowdedRun
