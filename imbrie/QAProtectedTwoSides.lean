import imbrie.QAProtectedExterior
import imbrie.QAProtectedRun

/-! # Patching the two exterior correspondences into a match on the whole chain -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL PX.PW

namespace QAProtected
variable {L : ℕ} {Z Z' : GState L} {K K' S : Finset (Fin L)}

theorem zero_of_sides (hx : Physical Z) (hy : Physical Z') (E : I1RLDefs.LocIso (QUNear.UL L) Z Z')
    (hl : QLRun.LocEq K Z Z') (hr : QLRun.LocEq K' Z Z')
    (cover : ∀ j : Z.st.aIdx, I1RLDefs.aSupp Z j ⊆ S ∨ I1RLDefs.aSupp Z j ⊆ K ∨ I1RLDefs.aSupp Z j ⊆ K') :
    ∃ (A : I1RLDefs.LocIso (QUNear.UL L) Z Z') (D : Op L), Covers S D 0 A := by
  obtain ⟨l,vl⟩ := hl
  obtain ⟨r,vr⟩ := hr
  let A := exteriorIso (exteriorIso E l) r
  obtain ⟨D,hd⟩ := chosen hx hy A S
  have he : residual S A = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : I1RLDefs.aSupp Z j ⊆ K'
    · exact exterior_zero _ vr hj
    rcases (cover j).imp_right (fun h => h.resolve_right hj) with hs|hk
    · exact booked hx hy A j (Finset.subset_union_left.trans hs)
    · rw [show delta A j = _ from exterior_eq (exteriorIso E l) r hj]
      exact exterior_zero _ vl hk
  rw [he] at hd
  exact ⟨A,D,hd⟩

theorem at_zero {T : QUNv.TwoRun L} {N i : ℕ} (ok : T.OK N) (hs : Safe T S i N) (hi : i ≤ N)
    (hx : Physical (T.rA i).Y) (hy : Physical (T.rB i).Y)
    (hl : K.Nonempty → QLRun.LocEq K (T.rA i).Y (T.rB i).Y)
    (hr : K'.Nonempty → QLRun.LocEq K' (T.rA i).Y (T.rB i).Y)
    (cover : ∀ j : (T.rA i).Y.st.aIdx, I1RLDefs.aSupp (T.rA i).Y j ⊆ S ∨
      I1RLDefs.aSupp (T.rA i).Y j ⊆ K ∨ I1RLDefs.aSupp (T.rA i).Y j ⊆ K') :
    ∃ D, At T i S D 0 := by
  obtain ⟨e⟩ := hs.start
  obtain ⟨E, _, _⟩ := QUNv.TwoRun.run_inv ok (fun _ {_ _} _ => True) (fun _ {_ _} _ => True)
    e trivial (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) i hi
  have aux : ∀ U V : Finset (Fin L), QLRun.LocEq U (T.rA i).Y (T.rB i).Y →
      QLRun.LocEq V (T.rA i).Y (T.rB i).Y →
      (∀ j : (T.rA i).Y.st.aIdx, I1RLDefs.aSupp (T.rA i).Y j ⊆ S ∨
        I1RLDefs.aSupp (T.rA i).Y j ⊆ U ∨ I1RLDefs.aSupp (T.rA i).Y j ⊆ V) → ∃ D, At T i S D 0 := by
    intro U V hu hv hc
    obtain ⟨A,D,h⟩ := zero_of_sides hx hy E hu hv hc
    exact ⟨D,A,h⟩
  by_cases l : K.Nonempty
  · by_cases r : K'.Nonempty
    · exact aux K K' (hl l) (hr r) cover
    refine aux K K (hl l) (hl l) fun j => ?_
    rcases cover j with a|a|a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inl (a.trans fun z hz => (r ⟨z,hz⟩).elim)
  by_cases r : K'.Nonempty
  · refine aux K' K' (hr r) (hr r) fun j => ?_
    rcases cover j with a|a|a
    · exact Or.inl a
    · exact Or.inl (a.trans fun z hz => (l ⟨z,hz⟩).elim)
    · exact Or.inr (Or.inr a)
  obtain ⟨D,hd⟩ := chosen hx hy E S
  have he : residual S E = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    apply booked hx hy E j
    suffices h : I1RLDefs.aSupp (T.rA i).Y j ⊆ S from Finset.subset_union_left.trans h
    rcases cover j with a|a|a
    · exact a
    · exact a.trans fun z hz => (l ⟨z,hz⟩).elim
    · exact a.trans fun z hz => (r ⟨z,hz⟩).elim
  rw [he] at hd
  exact ⟨D,E,hd⟩

end QAProtected
