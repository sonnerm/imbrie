import imbrie.I1TCover
import imbrie.I1FRun
import imbrie.I1VModel
import imbrie.I1WPass
import imbrie.I1WPrim

/-!
# I1TPass: the pass step of the cover of `𝔚` (worker T5, A-1)

Source: T3's pass step `I1VModel.coversX_cpassZ` / `I1VCompose.coversRefS_cpassZ` (the producibility
lemmas `prod_list`, `prod_ord_after`, `prod_pend_after`, `rot_skew` are reused as they are). Log:
`imbrie/I1T_log.md` §4.

T3's caveat (`I1V_log.md` §4): its promoted interface atoms have support `Λ` and tag `0`, which makes
(b6) fail at a later birth. Here a promoted atom gets the support `I(Σ_g)` of the booking of its record
(the interval `I⁰` of `PX.AtomKind.pos`) and a fresh tag (larger than every tag of the run before).
The interface's `promote` then needs that the physical record acts on `I(Σ_g)` (`PassH.loc`: (J2) with
(F-a)) and that every current guard lies in one cell (`PassH.gcell`: (G1)).

* **`covT_cpassZ`**: `CovT` before the completed weak pass gives `CovT` after it (same register, same
  gates), under the split agreement `SplitAgree` (T6's input), (X2) and `PassH`.
* `coreList_cpassZ`, **`tabCoh_cpassZ`**: the pass changes no table.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical

namespace I1TPass

open MBL ImbrieModel PX.PW PX.RS I1WPass I1WPrim I1FRun I1TCover I1VModel

variable {L : ℕ}

/-- **The hypotheses of the pass step** at the state `Y` before the completed pass. -/
structure PassH (P : PX.Params) (Y : GState L) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ) : Prop where
  /-- (J2) with (F-a): a short principal acts, in physical values, on the cells of its booking -/
  loc : ∀ i ∈ I1WPass.short P Y.st (compPrim P (coreUnits F gt) Y.st),
    I1FTens.Loc (Y.st.part.phys (Y.st.ord.entry i).book) (I1OpPhys.phys Y.st (Y.st.ord.entry i).op)
  /-- (G1): the guard of a current core lies in one cell -/
  gcell : ∀ Pc ∈ F.cores, (clip L Pc.iv).Nonempty → ∃ c, clip L Pc.guard ⊆ Y.st.part.cell c

/-! ## Promotions with given supports and tags -/

/-- The promoted atom of a record `W` with support `X` and tag `t`. -/
def atomOf (par : I1FRun.Params) (s : St L) (x : Op L × Finset (Fin L) × ℕ) : I1FRun.Atom L :=
  ⟨Tmap par s x.1, x.2.1, false, x.2.2⟩

theorem Tmap_append (par : I1FRun.Params) (s : St L) (a : I1FRun.Atom L) :
    Tmap par { s with ref := s.ref ++ [.atom a] } = Tmap par s := by
  funext W
  unfold Tmap free
  rw [cores_append_atom]

/-- **Promotion of a list of records with their supports and tags** (the interface's `promote`, in
list order). -/
theorem promote_listT {par : I1FRun.Params} : ∀ (l : List (Op L × Finset (Fin L) × ℕ)) (s : St L),
    I1FRun.Run par s →
    (∀ x ∈ l, x.1 ∈ s.recs ∧ I1FTens.Loc x.2.1 x.1 ∧ ∀ P ∈ cores s, P.S ⊆ x.2.1 ∨ Disjoint P.S x.2.1) →
    ∃ s', I1FRun.Run par s' ∧ s'.ref = s.ref ++ (l.map (atomOf par s)).map Item.atom ∧
      s'.recs = s.recs ∧ s'.gens = s.gens ∧ s'.U = s.U := by
  intro l
  induction l with
  | nil => exact fun s h _ => ⟨s, h, by simp, rfl, rfl, rfl⟩
  | cons x l ih =>
    intro s h hl
    obtain ⟨hx1, hx2, hx3⟩ := hl x List.mem_cons_self
    have h1 := Run.promote h hx1 x.2.1 hx2 hx3 x.2.2
    obtain ⟨s', h', href, hrecs, hgens, hU⟩ := ih _ h1 (fun y hy => by
      obtain ⟨hy1, hy2, hy3⟩ := hl y (List.mem_cons_of_mem _ hy)
      refine ⟨hy1, hy2, fun P hP => hy3 P ?_⟩
      rw [cores_append_atom] at hP
      exact hP)
    refine ⟨s', h', ?_, hrecs, hgens, hU⟩
    rw [href]
    have hp : atomOf par { s with ref := s.ref ++ [Item.atom ⟨Tmap par s x.1, x.2.1, false, x.2.2⟩] } =
        atomOf par s := by
      funext y
      unfold atomOf
      rw [Tmap_append]
    rw [hp, List.append_assoc]
    rfl

/-! ## The pass changes no table -/

theorem not_isTabOf_inr {P : PX.Params} {Y : GState L} {π : Prim Y.st}
    (i : {i // i ∈ I1WPass.short P Y.st π}) (K : Finset (Fin L)) :
    ¬ IsTabOf (cpassZ P Y π).st (Sum.inr i) K := by
  rintro ⟨ρ, hρ⟩
  cases hρ

theorem tabSum_cpassZ (P : PX.Params) (Y : GState L) (π : Prim Y.st) (K : Finset (Fin L)) :
    tabSum (cpassZ P Y π).st K = tabSum Y.st K := by
  unfold tabSum
  rw [Finset.sum_filter, Finset.sum_filter]
  have e : (∑ x : Y.st.aIdx ⊕ {i // i ∈ I1WPass.short P Y.st π},
      if IsTabOf (cpassZ P Y π).st x K then
        I1OpPhys.phys (cpassZ P Y π).st ((cpassZ P Y π).st.atom x).op else 0) =
      ∑ j : Y.st.aIdx, if IsTabOf Y.st j K then I1OpPhys.phys Y.st (Y.st.atom j).op else 0 := by
    rw [Fintype.sum_sum_type]
    have h0 : (∑ i : {i // i ∈ I1WPass.short P Y.st π},
        if IsTabOf (cpassZ P Y π).st (Sum.inr i) K then
          I1OpPhys.phys (cpassZ P Y π).st ((cpassZ P Y π).st.atom (Sum.inr i)).op else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp only [not_isTabOf_inr i K, ↓reduceIte]
    rw [h0, add_zero]
    rfl
  exact e

theorem coreList_cpassZ (P : PX.Params) (Y : GState L) (π : Prim Y.st) (F : PP.Reg)
    (gt : PP.Iv → ℝ × ℝ) : coreList (cpassZ P Y π).st F gt = coreList Y.st F gt := by
  unfold coreList
  congr 1
  funext Pc
  unfold coreOfReg
  rw [tabSum_cpassZ]

/-- **(X2) for `𝔚` through the completed pass.** -/
theorem tabCoh_cpassZ (P : PX.Params) {Y : GState L} (π : Prim Y.st) {F : PP.Reg}
    (h : TabCoh Y.st F) : TabCoh (cpassZ P Y π).st F := by
  refine ⟨?_, ?_, ?_⟩
  · intro x K ρ hx
    rcases x with j | i
    · exact h.reg j K ρ hx
    · exact absurd ⟨ρ, hx⟩ (not_isTabOf_inr i K)
  · intro Pc hPc hne
    obtain ⟨j, hj⟩ := h.ex Pc hPc hne
    exact ⟨Sum.inl j, hj⟩
  · intro x x' K hx hx'
    rcases x with j | i
    · rcases x' with j' | i'
      · rw [h.uniq j j' K hx hx']
      · exact absurd hx' (not_isTabOf_inr i' K)
    · exact absurd hx (not_isTabOf_inr i K)

/-! ## The pass step -/

section PassStep
variable {par : I1FRun.Params}

/-- The tag offset of a run: larger than every tag of its atoms. -/
def tagOff (s : St L) : ℕ := 1 + ((atoms s).map I1FRun.Atom.tag).sum

theorem tag_lt (s : St L) {a : I1FRun.Atom L} (ha : a ∈ atoms s) : a.tag < tagOff s := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := I1FRun.Atom.tag) ha)
  unfold tagOff
  omega

/-- **The pass step of the cover of `𝔚`** (A-1): `CovT` before the completed weak pass (with the units
`coreUnits F gt` of the register and the stored gates) gives `CovT` after it. -/
theorem covT_cpassZ (P : PX.Params) {Y : GState L} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ}
    (hC : CovT par Y F gt) (hS : SplitAgree par Y F gt) (hT : TabCoh Y.st F) (hR : RegDisj F)
    (hP : PassH P Y F gt) : CovT par (cpassZ P Y (compPrim P (coreUnits F gt) Y.st)) F gt := by
  set cs : I1WPrim.Units L := coreUnits F gt with hcs
  set π := compPrim P cs Y.st with hπ
  intro I' Q'
  obtain ⟨s, ordA, imgA, hcov⟩ := hC
    (I'.image (ordNeed P Y.st π) ∪ Q'.biUnion (pendNeedO P Y.st π) ∪ I1WPass.short P Y.st π)
    (Q'.biUnion (pendNeedP P Y.st π))
  have hD : I1FRun.D s = I1OpPhys.phys Y.st Y.st.D := D_of_covD hcov hT hR
  have hSs : ∀ W, Tmap par s (I1OpPhys.phys Y.st W) = I1OpPhys.phys Y.st (smear cs W) :=
    split_of_covD hcov hS
  have hI := hcov.recO
  have hQ := hcov.recP
  -- the records asked for, producible from `s`
  have hT' : ∀ A ∈ I'.toList.map (fun i' => I1OpPhys.phys Y.st ((wstateZ P Y.st π).ord.entry i').op) ++
      Q'.toList.map (fun q' => I1OpPhys.phys Y.st ((wstateZ P Y.st π).pend.entry q').op),
      Prod par s A := by
    intro A hA
    rcases List.mem_append.1 hA with hA | hA
    · obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hA
      refine prod_ord_after hD hSs hI i' ?_
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ?_))
      exact Finset.mem_toList.1 hi'
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hA
      have hq'' := Finset.mem_toList.1 hq'
      refine prod_pend_after hD hSs hI hQ q' ?_ ?_
      · intro i hi
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨q', hq'', hi⟩))
      · intro q hq
        exact Finset.mem_biUnion.2 ⟨q', hq'', hq⟩
  obtain ⟨s2, h2, he2, hmem2⟩ := prod_list _ hT' s hcov.run (Ext.rfl' s)
  -- promote every short principal with the support of its booking and a fresh tag
  let m := tagOff s
  let ι : {i // i ∈ I1WPass.short P Y.st π} → ℕ := fun i => (Fintype.equivFin _ i : ℕ)
  let pr : {i // i ∈ I1WPass.short P Y.st π} → Op L × Finset (Fin L) × ℕ := fun i =>
    (I1OpPhys.phys Y.st (Y.st.ord.entry i.1).op, Y.st.part.phys (Y.st.ord.entry i.1).book, m + ι i)
  let lsh := (I1WPass.short P Y.st π).attach.toList
  have hl : ∀ x ∈ lsh.map pr, x.1 ∈ s2.recs ∧ I1FTens.Loc x.2.1 x.1 ∧
      ∀ Pq ∈ cores s2, Pq.S ⊆ x.2.1 ∨ Disjoint Pq.S x.2.1 := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    refine ⟨he2.recs (hI i.1 (Finset.mem_union_right _ i.2)), hP.loc i.1 i.2, ?_⟩
    intro Pq hPq
    rw [he2.cores_eq, hcov.cores] at hPq
    unfold coreList at hPq
    obtain ⟨Pc, hPc, rfl⟩ := List.mem_map.mp hPq
    obtain ⟨hPcF, hne⟩ := mem_regIn.mp hPc
    obtain ⟨c, hc⟩ := hP.gcell Pc hPcF hne
    show clip L Pc.guard ⊆ Y.st.part.phys (Y.st.ord.entry i.1).book ∨
      Disjoint (clip L Pc.guard) (Y.st.part.phys (Y.st.ord.entry i.1).book)
    by_cases hcb : c ∈ (Y.st.ord.entry i.1).book
    · left
      intro x hxS
      exact Finset.mem_biUnion.mpr ⟨c, hcb, hc hxS⟩
    · right
      refine Finset.disjoint_of_subset_left hc ?_
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨c', hc', hx3⟩ := Finset.mem_biUnion.mp hx2
      have hne' : c ≠ c' := fun e => hcb (e ▸ hc')
      exact Finset.disjoint_left.mp (Y.st.part.cell_disjoint hne') hx1 hx3
  obtain ⟨s3, h3, href3, hrecs3, -, hU3⟩ := promote_listT _ s2 h2 hl
  -- the frame update
  obtain ⟨s5, h5, href5, hrecs5, hU5⟩ := rot_skew h3 (I1VPhys.phys_Ahat_tot_skew P Y.st π)
  have hatoms : atoms s5 = atoms s ++ (lsh.map pr).map (atomOf par s2) := by
    rw [← he2.atoms_eq]
    unfold atoms
    rw [href5, href3]
    exact atoms_append_map s2 _
  have hcores : cores s5 = cores s := by
    rw [← he2.cores_eq]
    unfold cores
    rw [href5, href3]
    exact cores_append_map s2 _
  have hTm2 : Tmap par s2 = Tmap par s := he2.Tmap_eq par
  -- the new images
  let imgA' : Y.st.aIdx ⊕ {i // i ∈ I1WPass.short P Y.st π} → I1FRun.Atom L :=
    Sum.elim imgA (fun i => atomOf par s2 (pr i))
  let ordA' : List (Y.st.aIdx ⊕ {i // i ∈ I1WPass.short P Y.st π}) :=
    ordA.map Sum.inl ++ lsh.map Sum.inr
  have hord : ordA'.map imgA' = atoms s ++ (lsh.map pr).map (atomOf par s2) := by
    simp only [ordA', imgA', List.map_append, List.map_map, hcov.atoms]
    rfl
  have hval_new : ∀ i : {i // i ∈ I1WPass.short P Y.st π}, (atomOf par s2 (pr i)).val =
      I1OpPhys.phys Y.st (smear cs (Y.st.ord.entry i.1).op) := by
    intro i
    show Tmap par s2 (I1OpPhys.phys Y.st (Y.st.ord.entry i.1).op) = _
    rw [hTm2, hSs]
  refine ⟨s5, ordA', imgA', ⟨h5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- atoms
    rw [hatoms]
    exact hord.symm
  · -- nodup
    refine List.nodup_append.2 ⟨hcov.nodup.map Sum.inl_injective,
      (Finset.nodup_toList _).map Sum.inr_injective, ?_⟩
    intro a ha b hb hab
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
    cases hab
  · -- the atoms are the non-table atoms
    intro x
    rcases x with j | i
    · constructor
      · intro hx
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨j', hj', he⟩ := List.mem_map.1 hx
          cases he
          exact (hcov.memA _).mp hj'
        · obtain ⟨i, -, he⟩ := List.mem_map.1 hx
          cases he
      · intro ht
        exact List.mem_append_left _ (List.mem_map_of_mem ((hcov.memA j).mpr ht))
    · constructor
      · rintro - ⟨K, ρ, hK⟩
        cases hK
      · intro _
        exact List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_attach _ i)))
  · -- values
    intro x hx
    rcases x with j | i
    · have hj : j ∈ ordA := by
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨j', hj', he⟩ := List.mem_map.1 hx
          cases he
          exact hj'
        · obtain ⟨i, -, he⟩ := List.mem_map.1 hx
          cases he
      exact hcov.val j hj
    · exact hval_new i
  · -- supports
    intro x hx
    rcases x with j | i
    · have hj : j ∈ ordA := by
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨j', hj', he⟩ := List.mem_map.1 hx
          cases he
          exact hj'
        · obtain ⟨i, -, he⟩ := List.mem_map.1 hx
          cases he
      exact hcov.supp j hj
    · exact subset_rfl
  · -- equal images, equal bookings
    intro x hx x' hx' he
    have hmem : ∀ j, Sum.inl j ∈ ordA' → j ∈ ordA := by
      intro j hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨j', hj', he⟩ := List.mem_map.1 hx
        cases he
        exact hj'
      · obtain ⟨i, -, he⟩ := List.mem_map.1 hx
        cases he
    have hold : ∀ j, j ∈ ordA → (imgA j).tag < m := fun j hj =>
      tag_lt s (by rw [hcov.atoms]; exact List.mem_map_of_mem hj)
    rcases x with j | i <;> rcases x' with j' | i'
    · exact hcov.inj j (hmem j hx) j' (hmem j' hx') he
    · exfalso
      have h1 : (imgA j).tag = m + ι i' := congrArg I1FRun.Atom.tag he
      have := hold j (hmem j hx)
      omega
    · exfalso
      have h1 : m + ι i = (imgA j').tag := congrArg I1FRun.Atom.tag he
      have := hold j' (hmem j' hx')
      omega
    · have h1 : m + ι i = m + ι i' := congrArg I1FRun.Atom.tag he
      have h2 : ι i = ι i' := by omega
      have h3 : i = i' := (Fintype.equivFin _).injective (Fin.ext h2)
      subst h3
      rfl
  · -- cores
    rw [hcores, hcov.cores]
    exact (coreList_cpassZ P Y π F gt).symm
  · intro i' hi'
    have h0 := hmem2 _ (List.mem_append_left _ (List.mem_map.2 ⟨i', Finset.mem_toList.2 hi', rfl⟩))
    exact hrecs5 (by rw [hrecs3]; exact h0)
  · intro q' hq'
    have h0 := hmem2 _ (List.mem_append_right _ (List.mem_map.2 ⟨q', Finset.mem_toList.2 hq', rfl⟩))
    exact hrecs5 (by rw [hrecs3]; exact h0)
  · rw [hU5, hU3, he2.U, hcov.U]
    exact (I1VPhys.newU_eq P Y.st π).symm

end PassStep

end I1TPass
