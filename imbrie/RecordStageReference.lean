import imbrie.RecordStagePhysical

noncomputable section
open MBL Matrix
open scoped Classical
namespace ImbrieModel.RecordStage.Principal
open Birth.Geometry (Ival)
open Birth.Records (Record)
variable {L : ℕ}

/-- The off-diagonal port and original-neighbour clauses of the ordinary-buffer invariant. -/
structure Ports (p : Principal L) (ω : Disorder) : Prop where
  reads : ∀ C ∈ p.bank, ReadsIn p.o C.supp.ival (fun s => ((C.expr ω) s s).re)
  changes : ∀ s t, p.O.expr ω s t ≠ 0 → ∀ i : Fin L, s i ≠ t i → p.o+i.val ∈ p.source.supp.flips
  buffer : ∀ i : Fin L, p.o+i.val ∈ p.source.supp.flips →
    ball i 1 ⊆ p.inner.chainSites p.o L

theorem Ports.locality {p : Principal L} {ω} (h : p.Ports ω) : p.BankLocal ω := by
  intro j
  exact h.reads _ (List.mem_filter.mp (List.get_mem p.near j)).1

theorem covers_fold (xs : List (Record L)) (I : Ival) :
    I ≤ xs.foldl (fun J C => J.hull C.supp.ival) I ∧
      ∀ C ∈ xs, C.supp.ival ≤ xs.foldl (fun J C => J.hull C.supp.ival) I := by
  induction xs generalizing I with
  | nil => exact ⟨I.le_rfl',by simp⟩
  | cons C cs ih =>
    obtain ⟨head,tail⟩ := ih (I.hull C.supp.ival)
    refine ⟨Ival.le_trans' (Ival.left_le_hull ..) head,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Ival.le_trans' (Ival.right_le_hull ..) head
    · exact tail _ hy

theorem labels_cover (p : Principal L) (s : Config L) (i : Fin L) (hi : p.span.Mem (p.o+i.val)) :
    p.labels p.leftDist p.rightDist s i = s i := by
  have h := (covers_fold p.near p.inner).1
  change p.inner ≤ p.span at h
  rw [Ival.le_def] at h
  unfold Ival.Mem at hi
  have bounds : p.inner.lo-(p.leftDist : ℤ) ≤ p.o+i.val ∧ p.o+i.val ≤ p.inner.hi+p.rightDist := by
    unfold leftDist rightDist; omega
  simp [labels,ScaleRun.plusReset,bounds]

private def diagEntry (s : Config L) : Op L →+ ℝ where
  toFun M := (M s s).re
  map_zero' := rfl
  map_add' _ _ := rfl

theorem Ports.correct {p : Principal L} {ω} (h : p.Ports ω) : p.CorrectGap ω := by
  intro s t hn
  let S := Finset.univ.filter fun i : Fin L => p.o+i.val ∈ p.source.supp.flips
  have outside : ∀ i ∉ S, s i = t i := by
    intro i hi
    by_contra ne
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.changes s t hn i ne⟩)
  have bg := Multiscale.FirstRemainderTrial.bare_gap_local ω p.o S (p.inner.chainSites p.o L)
    (fun i hi => h.buffer i (Finset.mem_filter.mp hi).2) s t outside
  have lab (v : Config L) : splice (p.inner.chainSites p.o L) v 0 = p.labels 0 0 v := by
    funext i
    by_cases hi : i ∈ p.inner.chainSites p.o L
    · have hm := (Finset.mem_filter.mp hi).2
      simp [splice,hi,labels,ScaleRun.plusReset,hm.1,hm.2]
    · have hm : ¬p.inner.Mem (p.o+i.val) := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      change ¬(_ ∧ _) at hm
      simp [splice,hi,labels,ScaleRun.plusReset,hm]
  rw [lab,lab] at bg
  let val (C : Record L) := ((C.expr ω) s s).re-((C.expr ω) t t).re
  have gm (j : p.Idx) : p.gap ω s t j p.leftDist p.rightDist = val (p.atom j) := by
    have cov := (covers_fold p.near p.inner).2 _ (List.get_mem p.near j)
    change (p.atom j).supp.ival ≤ p.span at cov
    have eq (v : Config L) := h.locality j (p.labels p.leftDist p.rightDist v) v (fun i hi =>
      p.labels_cover v i ⟨cov.1.trans hi.1,hi.2.trans cov.2⟩)
    exact congrArg₂ (· - ·) (eq s) (eq t)
  have omitted (C : Record L) (hc : C ∈ p.bank) (disj : ¬C.supp.ival.Meets p.inner) : val C = 0 := by
    apply sub_eq_zero.mpr
    apply h.reads C hc
    intro i hi
    by_contra ne
    have hb := h.buffer i (h.changes s t hn i ne) (show i ∈ ball i 1 by simp [ball])
    have mem := (Finset.mem_filter.mp hb).2
    exact disj ⟨hi.1.trans mem.2,mem.1.trans hi.2⟩
  have same (xs : List (Record L)) (sub : ∀ C ∈ xs, C ∈ p.bank) :
      ((xs.filter fun C => decide (C.supp.ival.Meets p.inner)).map val).sum = (xs.map val).sum := by
    induction xs with
    | nil => rfl
    | cons C cs ih =>
      have tail := ih (fun y hy => sub y (List.mem_cons_of_mem _ hy))
      by_cases meet : C.supp.ival.Meets p.inner
      · simp [meet,tail]
      · simp [meet,tail,omitted C (sub C List.mem_cons_self) meet]
  have sum (xs : List (Record L)) :
      (xs.map val).sum = diagEntry s ((xs.map fun C => C.expr ω).sum) -
        diagEntry t ((xs.map fun C => C.expr ω).sum) := by
    induction xs with
    | nil => simp
    | cons C cs ih => simp only [List.map_cons,List.sum_cons,map_add,ih]; change ((diagEntry s) (C.expr ω) - (diagEntry t) (C.expr ω)) + (_ - _) = (_ + _) - (_ + _); ring
  have idx : ∑ j : p.Idx,val (p.atom j) = (p.near.map val).sum := by
    rw [← List.sum_ofFn]; congr 1
    apply List.ext_getElem <;> simp [atom]
  rw [energyGap,Finset.sum_congr rfl (fun j _ => gm j),idx]
  rw [show (p.near.map val).sum = _ from same p.bank (fun _ hc => hc),sum]
  change _ + (_ - _) = ((bareDiagonal ω p.o L + _) s s).re - ((bareDiagonal ω p.o L + _) t t).re
  simp only [bareDiagonal,Matrix.add_apply,Complex.add_re,Matrix.diagonal_apply_eq,Complex.ofReal_re]
  unfold bare
  rw [← bg]
  change _ + (((List.map (fun C => C.expr ω) p.bank).sum s s).re-((List.map (fun C => C.expr ω) p.bank).sum t t).re) = _
  ring

end ImbrieModel.RecordStage.Principal
