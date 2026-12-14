import imbrie.RecordStageReference

noncomputable section
open MBL Matrix
open scoped Classical

namespace ImbrieModel.CrowdedRun
open RecordStage RecordStage.Principal
open Birth.Geometry (Ival)
open Birth.Records (AgreeOn Record)

variable {L : ℕ}

namespace Principal

private theorem hull_fold_covers (xs : List (Record L)) (I : Ival) :
    I ≤ xs.foldl (fun J C => J.hull C.box) I ∧
      ∀ C ∈ xs, C.box ≤ xs.foldl (fun J C => J.hull C.box) I := by
  induction xs generalizing I with
  | nil => exact ⟨I.le_rfl', by simp⟩
  | cons C xs ih =>
    obtain ⟨head,tail⟩ := ih (I.hull C.box)
    refine ⟨Ival.le_trans' (Ival.left_le_hull ..) head, ?_⟩
    intro D hD
    rcases List.mem_cons.mp hD with rfl | hD
    · exact Ival.le_trans' (Ival.right_le_hull ..) head
    · exact tail D hD

theorem rawBox_source (p : Principal L) : p.source.box ≤ p.rawBox := by
  unfold rawBox
  exact Ival.le_trans' (Ival.left_le_hull ..)
    (hull_fold_covers p.residualBank (p.source.box.hull p.rawSupport.ival)).1

theorem rawBox_atom (p : Principal L) (i : p.Idx) : (p.atom i).box ≤ p.rawBox := by
  unfold rawBox
  have hc := (hull_fold_covers p.residualBank (p.source.box.hull p.rawSupport.ival)).2
  apply hc
  have hi := List.mem_filter.mp (List.get_mem p.near i)
  refine List.mem_filter.mpr ⟨hi.1, decide_eq_true ?_⟩
  obtain ⟨a,b⟩ := of_decide_eq_true hi.2
  have hs := (covers_fold p.near p.inner).1
  exact ⟨a.trans hs.2, hs.1.trans b⟩

end Principal


/-! Locality closure for the record constructors used by crowded shells.

The scalar part of a shell (in particular the resolvent multiplier) is deliberately
passed as an agreement hypothesis.  This keeps the geometric closure independent of
the particular proof that the multiplier reads only the principal raw box.
-/
theorem Record.shell_dependsOnBox
    (O : Record L) (c₁ c₂ : Option (Record L)) (principalPaid : ℕ)
    (crowded : Bool) (Ksh : ℝ) (box : Ival) (t : Birth.Records.Clock)
    (f : Disorder → Op L)
    (hf : ∀ ω ω', AgreeOn (Record.optHull (Record.optHull box c₁) c₂) ω ω' →
      f ω = f ω') :
    (Record.shell O c₁ c₂ principalPaid crowded Ksh box t f).DependsOnBox := by
  intro ω ω' h
  exact hf ω ω' h

theorem Principal.triad_dependsOnBox_of_raw
    (p : Principal L) (l r : ℕ) (k : Key p.Idx)
    (hraw : ∀ ω ω', AgreeOn (p.triad l r k).box ω ω' →
      p.raw l r k ω = p.raw l r k ω') :
    (p.triad l r k).DependsOnBox := by
  intro ω ω' h
  change Principal.skewPart (p.raw l r k ω) = Principal.skewPart (p.raw l r k ω')
  exact congrArg Principal.skewPart (hraw ω ω' h)

theorem Principal.capped_dependsOnBox_of_triad
    (p : Principal L) (l r : ℕ) (k : Key p.Idx)
    (htriad : (p.triad l r k).DependsOnBox) :
    (p.capped l r k).DependsOnBox := by
  intro ω ω' h
  by_cases hc : p.crowded = true
  · have h' : AgreeOn (p.triad l r k).box ω ω' := by
      simpa [Principal.capped, hc] using h
    simpa [Principal.capped, hc] using htriad ω ω' h'
  · have h' : AgreeOn (p.triad l r k).box ω ω' := by
      simpa [Principal.capped, hc] using h
    have he : (p.triad l r k).expr ω = (p.triad l r k).expr ω' := htriad ω ω' h'
    simp only [Principal.capped, hc] at *
    simp [Birth.Stage.capOp, he]

end ImbrieModel.CrowdedRun
