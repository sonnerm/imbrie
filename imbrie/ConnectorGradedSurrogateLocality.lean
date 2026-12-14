import imbrie.ConnectorGradedSurrogate

/-! # Longitudinal disorder read by connector-graded surrogate rows

A reset restricts the spins read by a divisor. Its contributing atoms can
extend past the reset interval. Each atom has degree below the current
cutoff, and both a new seed and its principal have degree at least that
cutoff. This pays for an extra three sites per degree on each side.
-/
noncomputable section
open MBL Finset BoundedMBL.Interaction
namespace ImbrieModel.GraphRotation.ConnectorGraded.Surrogate
open ImbrieModel.GraphRotation.ConnectorGraded.Positive
open ImbrieModel.GraphRotation.ConnectorGraded.Count
open GraphPhysicalClasses
attribute [local instance] Classical.propDecidable
variable {L : ℕ}

/-- Agreement on the box sites in the interval padded by R at each end. -/
def FieldAgree (L : ℕ) (o : ℤ) (h h' : Stream) (l r R : ℕ) : Prop :=
  ∀ j : Fin L, l ≤ j.val + R → j.val ≤ r + R → h (o + j.val) = h' (o + j.val)

private theorem FieldAgree.restrict {o : ℤ} {h h' : Stream} {l r R l' r' R' : ℕ}
    (agree : FieldAgree L o h h' l r R) (hl : l ≤ l') (hr : r' ≤ r) (hR : R' ≤ R) :
    FieldAgree L o h h' l' r' R' := fun j hj hj' => agree j (by omega) (by omega)

theorem bare_gap_fields (o : ℤ) (h h' : Stream) (aux : Stream × Stream) (a s : Config L)
    (agree : ∀ i ∈ maskSites a, h (o+i.val) = h' (o+i.val)) :
    gap (bareEnergy (h,aux) o) a s = gap (bareEnergy (h',aux) o) a s := by
  unfold gap bareEnergy
  simp only [field,bond]
  rw [show ∀ A B C D : ℝ, A+B-(C+D) = (A-C)+(B-D) by intros; ring,
      show ∀ A B C D : ℝ, A+B-(C+D) = (A-C)+(B-D) by intros; ring]
  congr 1
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases mem : i ∈ maskSites a
  · rw [agree i mem]
  · have hz : a i = 0 := by simpa [maskSites] using mem
    simp [hz]

private theorem shell_eq_of_dc {F : CFamily L} {N : ℕ} (ε κ α : ℝ) (hi : ℕ) (X X' : CState F N)
    (q : (shells F hi).Label) (t : Config L) (hn : X.rows q.1.val t = X'.rows q.1.val t)
    (hd : ∀ c l r, dc X.con (F.flip q.1.val) t c l r = dc X'.con (F.flip q.1.val) t c l r) :
    cappedShell ε κ α F hi X q t = cappedShell ε κ α F hi X' q t := by
  have hw (l r : ℕ) : dw X.con (F.flip q.1.val) t l r = dw X'.con (F.flip q.1.val) t l r := by
    simp only [dw_eq,hd]
  obtain ⟨i,idx⟩ := q
  unfold cappedShell
  rw [hn]
  congr 2
  rcases idx with _ | ⟨u,Y⟩ | ⟨v,Y⟩ | ⟨u,v,Y⟩ | ⟨u,v,Y,Z⟩ | ⟨u,v,Y,Z⟩ <;>
    simp only [coefWith,lch,rch,hd,hw]

theorem field_locality {ε : ℝ} (he : 0 < ε) (κ α γ : ℝ) (o : ℤ) (L N : ℕ)
    (h h' : Stream) (aux : Stream × Stream) (k : ℕ) :
    let F := cfamily L N k
    let X := snap ε κ α γ (h,aux) o L N k
    let X' := snap ε κ α γ (h',aux) o L N k
    (∀ i, FieldAgree L o h h' (F.left i) (F.right i) (3*F.degree i) → X.rows i = X'.rows i) ∧
    (∀ Y, FieldAgree L o h h' (F.atomLeft Y) (F.atomRight Y) (3*F.atoms.degree Y) →
      X.atomRows Y = X'.atomRows Y) := by
  induction k with
  | zero => exact ⟨fun _ _ => rfl, fun Y => Empty.elim Y⟩
  | succ k ih =>
    let F := cfamily L N k
    let X := snap ε κ α γ (h,aux) o L N k
    let X' := snap ε κ α γ (h',aux) o L N k
    let hi := cut (k+1)
    let G := shells F hi
    have g1 := snap_good he κ α γ (h,aux) o L N k
    have g2 := snap_good he κ α γ (h',aux) o L N k
    refine ⟨?_, ?_⟩
    · rintro (i | ⟨j,c⟩) agree
      · exact ih.1 i.val agree
      · let l := keyLeft F G (shellLeft F hi) (j.val+1) c
        let r := keyRight F G (shellRight F hi) (j.val+1) c
        let D := F.degree c.val.1 + (c.val.2.map G.degree).sum
        change FieldAgree L o h h' l r (3*D) at agree
        have seed : X.rows c.val.1 = X'.rows c.val.1 := ih.1 _ (agree.restrict
          (min'_le _ _ (mem_insert_self _ _)) (le_max' _ _ (mem_insert_self _ _))
          (by change 3*F.degree c.val.1 ≤ 3*D; dsimp [D]; omega))
        have cols (q : G.Label) (hq : q ∈ c.val.2) :
            cappedShell ε κ α F hi X q = cappedShell ε κ α F hi X' q := by
          have w := window_in (r₀ := F.right q.1.val) q.2 le_rfl
          have lo : l ≤ F.left q.1.val := (show l ≤ shellLeft F hi q from
            min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (Multiset.mem_toFinset.mpr hq)))).trans w.1
          have up : F.right q.1.val ≤ r := w.2.trans (show shellRight F hi q ≤ r from
            le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ (Multiset.mem_toFinset.mpr hq))))
          have deg : F.degree q.1.val ≤ (c.val.2.map G.degree).sum :=
            (Nat.le_add_right _ _).trans (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem G.degree hq))
          have pr := ih.1 q.1.val (agree.restrict lo up (by change 3*F.degree q.1.val ≤ 3*D; dsimp [D]; omega))
          have mask (m : Fin L) (hm : m ∈ maskSites (F.flip q.1.val)) :
              l ≤ m.val ∧ m.val ≤ r := by
            have incl := (sub_pad _ 1).trans (g1.buffer q.1.val)
            exact ⟨lo.trans (mem_seg.mp (incl hm)).1, (mem_seg.mp (incl hm)).2.trans up⟩
          funext t
          refine shell_eq_of_dc ε κ α hi X X' q t (congrFun pr t) ?_
          rintro (_ | Y) a b
          · change gap X.bare _ _ = gap X'.bare _ _
            rw [show X.bare = _ from g1.bare, show X'.bare = _ from g2.bare]
            exact bare_gap_fields o h h' aux _ _ fun m hm =>
              agree m (by have := (mask m hm).1; omega) (by have := (mask m hm).2; omega)
          · by_cases live : LiveAtom L N k Y
            · by_cases meet : ∃ m ∈ maskSites (F.flip q.1.val),
                    m ∈ (seg (F.atomLeft Y) (F.atomRight Y) : BoundedMBL.Multiscale.Region L)
              · obtain ⟨m,hm,hm'⟩ := meet
                have ⟨ml,mr⟩ := mem_seg.mp hm'
                have ⟨kl,kr⟩ := mask m hm
                have span : F.atomRight Y + 1 ≤ F.atomLeft Y + 3*F.atoms.degree Y :=
                  liveAtom_span L N k Y live
                have small : F.atoms.degree Y < cut k := atom_degree_lt L N k Y
                have seedD : cut k ≤ F.degree c.val.1 := clower L N k _
                have prD : cut k ≤ F.degree q.1.val := clower L N k _
                have eq := ih.2 Y (show FieldAgree L o h h' (F.atomLeft Y) (F.atomRight Y)
                    (3*F.atoms.degree Y) from fun n hn hn' => agree n (by dsimp [D]; omega)
                      (by dsimp [D]; omega))
                change gap (X.atomRows Y) _ _ = gap (X'.atomRows Y) _ _
                rw [show X.atomRows Y = X'.atomRows Y from eq]
              · have dis : Disjoint (seg (F.atomLeft Y) (F.atomRight Y)) (maskSites (F.flip q.1.val)) :=
                  disjoint_left.mpr (fun m hm hm' => meet ⟨m,hm',hm⟩)
                exact (gap_zero (g1.atomReads Y) dis _).trans (gap_zero (g2.atomReads Y) dis _).symm
            · have zero (v : Stream) (s : Config L) : (snap ε κ α γ (v,aux) o L N k).atomRows Y s = 0 := by
                by_contra ne
                exact live ((snap_live he κ α γ (v,aux) o L N k).2 Y ⟨s,ne⟩)
              change gap (X.atomRows Y) _ _ = gap (X'.atomRows Y) _ _
              simp only [gap,X,X',zero]
        funext s
        change layerRows G F.toFamily _ (fun i t => weight _ (j.val+1) * X.rows i t) _ c s =
          layerRows G F.toFamily _ (fun i t => weight _ (j.val+1) * X'.rows i t) _ c s
        simp_rw [layerRows_eq_ordered]
        apply sum_congr rfl
        intro w hw
        have eq : ((unpack _ w).2 : Multiset G.Label) = c.val.2 :=
          congrArg Prod.snd (mem_filter.mp hw).2
        rw [seed]
        congr 2
        apply List.map_congr_left
        intro q hq
        rw [cols q (eq ▸ Multiset.mem_coe.mpr hq)]
    · rintro (Y | i) agree
      · exact ih.2 Y agree
      · exact ih.1 i.val agree

end ImbrieModel.GraphRotation.ConnectorGraded.Surrogate
