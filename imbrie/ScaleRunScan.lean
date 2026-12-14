import imbrie.ScaleRun
import imbrie.BlockStageSample

/-! No-core specialization of the deterministic geometric scan. -/
noncomputable section
open MBL
open scoped Classical
namespace ImbrieModel.ScaleRun.Scan
open Birth.Geometry

def intervals (o : ℤ) (L : ℕ) : List Ival :=
  (List.range L).flatMap fun i => (List.range (L-i)).map fun span => ⟨o+i,span⟩

theorem mem_intervals (o : ℤ) (L : ℕ) (I : Ival) :
    I ∈ intervals o L ↔ o ≤ I.lo ∧ I.hi < o+L := by
  rcases I with ⟨z,n⟩
  simp only [intervals,List.mem_flatMap,List.mem_range,List.mem_map,Ival.mk.injEq,Ival.hi]
  constructor
  · rintro ⟨i,hi,k,hk,e,rfl⟩; omega
  · intro h
    refine ⟨(z-o).toNat,by omega,n,by omega,by omega,rfl⟩

def anchors (d : Data) (Ccmp : ℝ) (L a : ℕ) : Finset Ival :=
  ((intervals d.o L).filter (fun J => decide ((J.len : ℝ) ≤ Ccmp*a ∧
    ¬HeavyTail.HasGap (boxHam d.γ d.ω J.lo J.len) ((Real.sqrt (d.Cdim*a)+1)*d.n.ε^(d.n.κB*a))))).toFinset.image
      fun J => Ival.point J.lo

theorem anchor_iff (d : Data) (Ccmp : ℝ) (L a : ℕ) (I : Ival) :
    I ∈ anchors d Ccmp L a ↔ ∃ J : Ival, (d.o ≤ J.lo ∧ J.hi < d.o+L) ∧
      ((J.len : ℝ) ≤ Ccmp*a ∧ ¬HeavyTail.HasGap (boxHam d.γ d.ω J.lo J.len)
        ((Real.sqrt (d.Cdim*a)+1)*d.n.ε^(d.n.κB*a))) ∧ Ival.point J.lo = I := by
  simp [anchors,mem_intervals,and_assoc]

theorem singleton_gap (M : Op 1) (h : M.IsHermitian) (t : ℝ) :
    HeavyTail.HasGap M t ↔ t ≤ RegularRun.gap₂ M := by
  constructor
  · rintro ⟨herm,sep⟩
    have ne : RegularRun.Spin.up ≠ RegularRun.Spin.down := by decide
    simpa only [BlockStage.label_gap herm ne] using sep _ _ ne
  · intro gap
    exact ⟨h,fun _ _ ne => (BlockStage.label_gap h ne).symm ▸ gap⟩

theorem singleton_anchor (d : Data) (Ccmp : ℝ) (a b : ℕ) {N} (s : Live N)
    (size : 1 ≤ Ccmp*a) :
    Ival.point d.o ∈ anchors d Ccmp 1 a ↔ (observe d a b s).originalEvent = true := by
  rw [anchor_iff]
  have spec : ∀ J : Ival, (d.o ≤ J.lo ∧ J.hi < d.o+(1:ℕ)) → J = Ival.point d.o := by
    rintro ⟨z,n⟩ h
    simp only [Ival.hi,Nat.cast_one] at h
    have hz : z = d.o := by omega
    have hn : n = 0 := by omega
    subst z; subst n; rfl
  let t := (Real.sqrt (d.Cdim*a)+1)*d.n.ε^(d.n.κB*a)
  have hH := boxHam_isHermitian d.γ d.ω d.o 1
  change _ ↔ decide (RegularRun.gap₂ _ < t) = true
  rw [decide_eq_true_eq,← not_le,← singleton_gap _ hH]
  constructor
  · rintro ⟨J,h,⟨_,hgap⟩,_⟩
    rw [spec J h] at hgap
    exact hgap
  · intro h
    exact ⟨Ival.point d.o,⟨le_rfl,by simp [Ival.point,Ival.hi]⟩,⟨by simpa [Ival.len,Ival.point] using size,h⟩,rfl⟩

def geoState (W : Finset Waiting) : GeoState := ⟨W,∅,∅⟩
abbrev Member (W : Finset Waiting) := {w : Waiting // w ∈ W}

structure Pair (W : Finset Waiting) where
  c : Member W
  d : Member W
  distinct : c.val ≠ d.val

def pairs (W : Finset Waiting) : List (Pair W) :=
  W.attach.toList.flatMap fun c =>
    (W.erase c.val).attach.toList.map fun d =>
      ⟨c,⟨d.val,(Finset.mem_erase.mp d.property).2⟩,(Finset.mem_erase.mp d.property).1.symm⟩

def orderBy {α κ} [LinearOrder κ] (xs : List α) (key : α → κ) :=
  xs.mergeSort fun x y => decide (key x ≤ key y)

theorem orderBy_nil {α κ} [LinearOrder κ] (key : α → κ) :
    orderBy [] key = [] := by simp [orderBy]

theorem orderBy_singleton {α κ} [LinearOrder κ] (x : α) (key : α → κ) :
    orderBy [x] key = [x] := by simp [orderBy]

def collar (g : Geo) (o : ℤ) (L a : ℕ) (w : Waiting) :=
  (w.ival.pad ⌈g.K0*a⌉₊).clip o L

inductive Action (W : Finset Waiting)
  | merge (p : Pair W)
  | oversized (c : Waiting)
  | settled (roster : List (Waiting × Ival))

def stablePair (g : Geo) (W : Finset Waiting) : Option (Pair W) :=
  let stable := (pairs W).filter fun p => decide (MergeEligible g (geoState W) (.wait p.c) (.wait p.d))
  (orderBy stable fun p => pairKey (geoState W) (.wait p.c) (.wait p.d)).head?

def next (g : Geo) (o : ℤ) (L a : ℕ) (W : Finset Waiting) : Action W := Id.run do
  let candidates := orderBy (W.attach.toList.filter fun w => decide (Eligible a w.val)) (fun w => w.val.ival.key)
  let all := pairs W
  if let some p := stablePair g W then
    return .merge p
  for c in candidates do
    let B := collar g o L a c
    let others := orderBy (all.filter fun p => p.c.val == c.val) fun p => p.d.val.ival.key
    if let some p := others.find? (fun p => decide (p.d.val.ival.Meets B)) then return .merge p
    if g.D0*a < B.len then return .oversized c
    if let some p := others.find? (fun p => decide (Near g B p.d.val.ival a)) then return .merge p
  let collisions := all.filter fun p => decide (Eligible a p.c ∧ Eligible a p.d ∧
    p.c.val.ival.key < p.d.val.ival.key ∧ Near g (collar g o L a p.c) (collar g o L a p.d) a)
  if let some p := (orderBy collisions fun p => endKey p.c.val.ival p.d.val.ival).head? then return .merge p
  return .settled (candidates.map fun (c : Member W) => (c.val,collar g o L a c.val))

theorem next_singleton_inactive (g : Geo) (o : ℤ) (L a : ℕ) (w : Waiting)
    (h : ¬ Eligible a w) : next g o L a {w} = .settled [] := by
  have hp (xs : List (Pair {w})) : xs = [] := by
    cases xs with
    | nil => rfl
    | cons p _ => exact False.elim (p.distinct ((Finset.mem_singleton.mp p.c.property).trans
        (Finset.mem_singleton.mp p.d.property).symm))
  have hm : ({w} : Finset Waiting).attach.toList.filter (fun v => decide (Eligible a v.val)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v _
    simpa only [Finset.mem_singleton.mp v.property,decide_eq_true_eq] using h
  simp only [next,stablePair,hp,hm,orderBy,List.mergeSort_nil,List.head?_nil,List.map_nil]
  rfl

def fuse {W} (p : Pair W) := (mergeObjs (geoState W) (.wait p.c) (.wait p.d)).waiting

theorem fuse_decreases {W} (p : Pair W) : (fuse p).card < W.card := by
  let C := p.c.val
  let D := p.d.val
  let rest := W.filter fun w => ¬ w.ival ≤ C.ival.hull D.ival
  have sub : rest ⊆ (W.erase C).erase D := by
    intro w hw
    obtain ⟨hw,h⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_erase.mpr ⟨fun e => h (e ▸ Ival.right_le_hull ..),
      Finset.mem_erase.mpr ⟨fun e => h (e ▸ Ival.left_le_hull ..),hw⟩⟩
  have h₁ := Finset.card_le_card sub
  have hc : C ∈ W := p.c.property
  have hd : D ∈ W.erase C := Finset.mem_erase.mpr ⟨p.distinct.symm,p.d.property⟩
  have h₂ := Finset.card_erase_of_mem hc
  have h₃ := Finset.card_erase_of_mem hd
  have h₄ := Finset.card_pos.mpr ⟨D,hd⟩
  unfold fuse mergeObjs
  exact lt_of_le_of_lt (Finset.card_insert_le _ rest) (by omega)

def stabilize (g : Geo) (W : Finset Waiting) : Finset Waiting :=
  match stablePair g W with
  | none => W
  | some p => stabilize g (fuse p)
termination_by W.card
decreasing_by exact fuse_decreases _

private theorem all_pairs {W} (p : Pair W) : p ∈ pairs W := by
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩,ne⟩ := p
  apply List.mem_flatMap.mpr
  refine ⟨⟨c,hc⟩,by simp,?_⟩
  apply List.mem_map.mpr
  exact ⟨⟨d,Finset.mem_erase.mpr ⟨ne.symm,hd⟩⟩,by simp,rfl⟩

private theorem of_eligible {W g C D} (h : MergeEligible g (geoState W) C D) :
    ∃ p : Pair W, C = .wait p.c ∧ D = .wait p.d := by
  have objs (X : Obj) (hx : X ∈ (geoState W).objs) : ∃ w ∈ W, X = .wait w := by
    rcases Finset.mem_union.mp hx with hw | hcore
    · obtain ⟨w,hin,heq⟩ := Finset.mem_image.mp hw
      exact ⟨w,hin,heq.symm⟩
    · obtain ⟨c,hc,_⟩ := Finset.mem_image.mp hcore
      exact (Finset.notMem_empty c (Finset.mem_filter.mp hc).1).elim
  obtain ⟨c,hc,rfl⟩ := objs C h.1
  obtain ⟨d,hd,rfl⟩ := objs D h.2.1
  have ne : c ≠ d := by
    rintro rfl
    exact (lt_irrefl _ h.2.2.1)
  exact ⟨⟨⟨c,hc⟩,⟨d,hd⟩,ne⟩,rfl,rfl⟩

private def eligibleList (g : Geo) (W : Finset Waiting) :=
  (pairs W).filter fun p => decide (MergeEligible g (geoState W) (.wait p.c) (.wait p.d))

theorem no_pair {g W} (h : stablePair g W = none) : Stable g (geoState W) := by
  intro C D he
  obtain ⟨p,rfl,rfl⟩ := of_eligible he
  let xs := eligibleList g W
  let key (p : Pair W) := pairKey (geoState W) (.wait p.c) (.wait p.d)
  have hp : p ∈ xs := List.mem_filter.mpr ⟨all_pairs _,decide_eq_true he⟩
  have hm := (List.mergeSort_perm xs (fun x y => decide (key x ≤ key y))).mem_iff.mpr hp
  change (orderBy xs key).head? = none at h
  change p ∈ orderBy xs key at hm
  rw [List.head?_eq_none_iff.mp h] at hm
  contradiction

private theorem sorted_keys {α κ} [LinearOrder κ] (xs : List α) (key : α → κ) :
    (orderBy xs key).Pairwise (fun x y => key x ≤ key y) := by
  simpa only [orderBy,decide_eq_true_eq] using (List.pairwise_mergeSort
      (le := fun x y => decide (key x ≤ key y))
      (fun x y z => by simp only [decide_eq_true_eq]; exact le_trans)
      (fun x y => by simpa only [Bool.or_eq_true,decide_eq_true_eq] using le_total (key x) (key y)) xs)

theorem chosen_pair {g W p} (h : stablePair g W = some p) :
    IsChosenPair g (geoState W) (.wait p.c) (.wait p.d) := by
  let xs := eligibleList g W
  let key (p : Pair W) := pairKey (geoState W) (.wait p.c) (.wait p.d)
  let ys := orderBy xs key
  have perm : ys.Perm xs := List.mergeSort_perm ..
  have sort := sorted_keys xs key
  change ys.Pairwise _ at sort
  change ys.head? = some p at h
  obtain ⟨tl,hh⟩ := List.head?_eq_some_iff.mp h
  rw [hh] at sort perm
  have hp := perm.mem_iff.mp (List.mem_cons_self (a := p) (l := tl))
  refine ⟨of_decide_eq_true (List.mem_filter.mp hp).2,?_⟩
  intro C D he
  obtain ⟨q,rfl,rfl⟩ := of_eligible he
  have hq : q ∈ xs := List.mem_filter.mpr ⟨all_pairs _,decide_eq_true he⟩
  rcases List.mem_cons.mp (perm.mem_iff.mpr hq) with rfl | hq
  · exact le_rfl
  · exact (List.pairwise_cons.mp sort).1 _ hq

theorem stabilize_spec (g : Geo) (W : Finset Waiting) :
    Coalesces g (geoState W) (geoState (stabilize g W)) := by
  fun_induction stabilize
  next W h =>
    exact ⟨.refl,no_pair h⟩
  next W p h ih =>
    have step : CoalStep g (geoState W) (geoState (fuse p)) :=
      ⟨_,_,chosen_pair h,rfl⟩
    exact ⟨ih.1.head step,ih.2⟩

inductive Result
  | ready (waiting : Finset Waiting) (roster : List (Waiting × Ival))
  | oversized (waiting : Finset Waiting) (object : Waiting)

def settle (g : Geo) (o : ℤ) (L a : ℕ) (W : Finset Waiting) : Result :=
  match next g o L a W with
  | .merge p => settle g o L a (fuse p)
  | .oversized c => .oversized W c
  | .settled ls => .ready W ls
termination_by W.card
decreasing_by exact fuse_decreases _

/-- Raw seeds supply immutable operator bases. Original comparison anchors are recomputed. -/
def phase (d : Data) (g : Geo) (Ccmp : ℝ) (L a b : ℕ) (W : Finset Waiting)
    (rawSeeds : Finset Ival) : Result :=
  settle g d.o L a (insertSeeds (geoState W) (rawSeeds ∪ anchors d Ccmp L a) b).waiting

end ImbrieModel.ScaleRun.Scan
