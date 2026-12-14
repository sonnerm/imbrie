import imbrie.CrowdedRunInvariant
import imbrie.CrowdedBox

noncomputable section
open MBL Matrix
open scoped Classical
namespace ImbrieModel.CrowdedRun
open RecordStage RecordStage.Words
open Birth.Geometry (Ival)
open Birth.Records (Record Support AgreeOn)
variable {L : ℕ}

private theorem restrictAgree {I J : Ival} (h : I ≤ J) {u v : Disorder} (eq : AgreeOn J u v) : AgreeOn I u v :=
  ⟨fun i hi => eq.1 i ⟨h.1.trans hi.1,hi.2.trans h.2⟩,fun j lo hi => eq.2 j (by have := h.1; omega) (hi.trans h.2)⟩

private theorem joinFold (xs : List (Record L)) (S : Support) :
    S.ival ≤ (xs.foldl (fun s C => s.join C.supp) S).ival := by
  induction xs generalizing S with
  | nil => exact Ival.le_rfl' _
  | cons x xs ih => exact Ival.le_trans' (Ival.left_le_hull ..) (ih _)

theorem rawBox_inner (p : Principal L) : p.inner ≤ p.rawBox := by
  have h : p.inner ≤ p.rawSupport.ival := Ival.le_trans' (Ival.left_le_hull ..) (joinFold ..)
  have z : p.rawSupport.ival ≤ p.source.box.hull p.rawSupport.ival := Ival.right_le_hull ..
  have f (xs : List (Record L)) (I : Ival) : I ≤ xs.foldl (fun J C => J.hull C.box) I := by
    induction xs generalizing I with
    | nil => exact I.le_rfl'
    | cons x xs ih => exact Ival.le_trans' (Ival.left_le_hull ..) (ih _)
  exact Ival.le_trans' h (Ival.le_trans' z (f ..))

/-- Express a reset pair as a flip sector on the inner interval. The existing
coordinate-agreement theorem then cancels every exterior field and bond. -/
theorem bare_agrees (p : Principal L) {u v : Disorder} (eq : AgreeOn p.rawBox u v) (s t : Config L) :
    p.bare u s t = p.bare v s t := by
  let I : Ival := ⟨p.inner.lo-p.o,p.inner.span⟩
  let a := p.labels 0 0 s
  let b := p.labels 0 0 t
  let x : Prefix.Regular L := {
    degree := 1, positive := by decide, visit := I, flip := b-a, row := fun _ => 0,
    inside := by
      intro i hi
      have out : ¬ (p.inner.lo ≤ p.o+i.val ∧ p.o+i.val ≤ p.inner.hi) := by
        simp only [I,Ival.Mem,Ival.hi] at *; omega
      simp [a,b,Principal.labels,ScaleRun.plusReset,out]
    reads := fun _ _ _ => rfl, paired := fun _ => rfl }
  have box : Prefix.Inventory.box p.o I = p.inner := by
    rcases e : p.inner with ⟨m,n⟩
    simp [Prefix.Inventory.box,I,e]
  have h := Prefix.Inventory.gap_agrees p.o u v x (by
    change AgreeOn (Prefix.Inventory.box p.o I) u v
    rw [box]; exact restrictAgree (rawBox_inner p) eq) a
  have flip : a+x.flip = b := by change a+(b-a) = b; abel
  change bareEnergy u p.o a-bareEnergy u p.o b = bareEnergy v p.o a-bareEnergy v p.o b
  simpa only [Prefix.gap,flip] using h

theorem triad_box (p : Principal L) (l r : ℕ) (key : Principal.Key p.Idx)
    (src : p.source.DependsOnBox) (bank : ∀ C ∈ p.bank, C.DependsOnBox) :
    (p.triad l r key).DependsOnBox := by
  apply Principal.triad_dependsOnBox_of_raw
  intro u v eq
  have opt (I : Ival) (c : Option (Record L)) : I ≤ Record.optHull I c := by
    cases c with
    | none => exact I.le_rfl'
    | some x => exact Ival.left_le_hull ..
  have rawInc : p.rawBox ≤ (p.triad l r key).box := Ival.le_trans' (opt _ _) (opt _ _)
  have h := restrictAgree rawInc eq
  have radius := Prefix.Inventory.radius_agrees p.rawBox h
  have coeff : p.f u = p.f v := by simp only [Principal.f,Principal.δ,Principal.radius,radius]
  have off := src u v (restrictAgree (Principal.rawBox_source p) h)
  have atoms (j : p.Idx) : (p.atom j).expr u = (p.atom j).expr v :=
    bank _ (List.mem_filter.mp (List.get_mem p.near j)).1 u v (restrictAgree (Principal.rawBox_atom p j) h)
  ext s t
  have cs : p.corners u s t l r = p.corners v s t l r := by
    funext i; simp only [Principal.corners,Principal.gap,atoms]
  simp only [Principal.raw,Principal.multiplier,cs,bare_agrees p h s t,coeff,Principal.O,Record.offPart,off]

def boxRules (d : Setup) (L : ℕ) (u : Disorder) : Rules d L u where
  reg x := x.data.DependsOnBox
  generator x := x.data.DependsOnBox
  pre _ := True
  exposed _ _ _ := ⟨fun x _ => x.box_local u,trivial⟩
  promoted _ h := h
  scaled x c hx := fun w v eq => congrArg (fun A : Op L => (c:ℂ) • A) (hx w v eq)
  attached g x c w t _ hg hx := by
    intro u v eq
    have gEq := hg u v (restrictAgree (Ival.right_le_hull ..) eq)
    have xEq := hx u v (restrictAgree (Ival.left_le_hull ..) eq)
    change (c:ℂ) • (g.data.expr u*x.data.expr u-x.data.expr u*g.data.expr u) = _
    simp only [bracket,Record.comm,gEq,xEq]
  split s β k a x h := by
    constructor <;> intro u v eq
    · exact congrArg (fun A : Op L => diagonal A.diag) (h u v eq)
    · exact congrArg (fun A : Op L => A-diagonal A.diag) (h u v eq)
  shells s β k a x _ hx hb z hz := by
    obtain ⟨⟨⟨l,r,key⟩,_⟩,_,rfl⟩ := List.mem_map.mp hz
    apply triad_box _ _ _ _ hx
    intro C hm; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm; exact hb q hq

theorem Volume.run_box (d : ScaleRun.Volume.Params) (C : ℝ) (L k : ℕ) :
    (boxRules (setup d C) L d.ω).Holds (state (run d C L k)) := by
  apply Rules.run
  refine ⟨?_,?_,trivial⟩
  all_goals
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact y.box_local d.ω

end ImbrieModel.CrowdedRun
