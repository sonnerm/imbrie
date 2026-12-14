import imbrie.QPCodexCellRule
import imbrie.QPBXEncFPort
import imbrie.QPBXRec
import imbrie.QPBXEncF
import imbrie.QPBXEncFChkFix
import imbrie.QPBXEncFNest
import imbrie.QPBXEncFRec

/-! # The cell runs kept at one rotation
The number of selected connected runs equals `runsCnt`. The cost paid by
`runsMeet` is the number of sites in those runs. A port of the restricted
guide occupies one group of `ndS T` inside them. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPBXT QPBXEncF QPBXEncFChk QPBXEncFNest
open QPBXEncFRec

namespace QPCodex.CellRule
variable {L : ℕ}

private theorem img_card (S : Finset (Fin L)) : (img S).card = S.card := by
  have he : img S = S.image (fun i : Fin L => (i.val : ℤ)) := by
    ext x
    exact QPBXBitsGeo.mem_img'.trans Finset.mem_image.symm
  rw [he]
  refine Finset.card_image_of_injective S (f := fun i : Fin L => (i.val : ℤ)) ?_
  intro a b h
  change (a.val : ℤ) = (b.val : ℤ) at h
  exact Fin.ext (by exact_mod_cast h)

/-- A site is retained precisely when one connected run joins it to a reach site. -/
theorem mem_keptSites_iff (N : Finset (Fin L)) (R : Finset ℤ) (x : ℤ) :
    x ∈ keptSites N R ↔ ∃ y ∈ R, sameRun (img N) x y := by
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := QPBXBitsGeo.mem_img'.mp hx
    obtain ⟨_, j, hj, hij⟩ := Finset.mem_filter.mp hi
    exact ⟨_, (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2, hij⟩
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨i, hi, rfl⟩ := QPBXBitsGeo.mem_img'.mp
      (hxy x (min_le_left x y) (le_max_left x y))
    obtain ⟨j, hj, rfl⟩ := QPBXBitsGeo.mem_img'.mp
      (hxy y (min_le_right _ y) (le_max_right _ y))
    exact QPBXBitsGeo.mem_img'.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, j,
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, hj⟩, hxy⟩, rfl⟩

private theorem fullGroups (A W K : Finset ℤ) (hWK : W ⊆ K) (hKA : K ⊆ A)
    (htouch : ∀ x ∈ K, ∃ y ∈ W, sameRun A x y) :
    (grp A K).card = (grp A W).card := by
  apply le_antisymm _ (QPBXEncFOps.card_grp_le A W K hWK)
  let extend := fun G : Finset ℤ => K.filter fun x => ∃ y ∈ G, sameRun A x y
  have h : grp A K ⊆ (grp A W).image extend := by
    intro G hG
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨y, hy, hxy⟩ := htouch x hx
    refine Finset.mem_image.mpr ⟨W.filter (sameRun A y), Finset.mem_image_of_mem _ hy, ?_⟩
    ext z
    simp only [extend, Finset.mem_filter]
    constructor
    · rintro ⟨hz, w, ⟨_, hyw⟩, hzw⟩
      exact ⟨hz, sameRun_trans (sameRun_trans hxy hyw) (sameRun_symm hzw)⟩
    · rintro ⟨hz, hxz⟩
      exact ⟨hz, y, ⟨hy, sameRun_refl (hKA (hWK hy))⟩, sameRun_trans (sameRun_symm hxz) hxy⟩
  exact (Finset.card_le_card h).trans Finset.card_image_le

/-- Count the full kept runs, even when their intersections with the reach are disconnected. -/
theorem keptGroups_eq_runsCnt (N : Finset (Fin L)) (R : Finset ℤ) :
    (grp (img N) (keptSites N R)).card = runsCnt N (sites L R) := by
  apply fullGroups
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := QPBXBitsGeo.mem_img'.mp hx
    exact QPBXBitsGeo.mem_img'.mpr ⟨i, inter_sub_runsMeet _ _ hi, rfl⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := QPBXBitsGeo.mem_img'.mp hx
    exact QPBXBitsGeo.mem_img'.mpr ⟨i, (Finset.mem_filter.mp hi).1, rfl⟩
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := QPBXBitsGeo.mem_img'.mp hx
    obtain ⟨_, t, ht, hst⟩ := Finset.mem_filter.mp hs
    exact ⟨_, QPBXBitsGeo.mem_img'.mpr ⟨t, ht, rfl⟩, hst⟩

/-- The guide-independent number of possible emitted groups per rotation side. -/
def portGroups (T : Op L) (N : Finset (Fin L)) (U R : Finset ℤ) : ℕ :=
  (grp (ndS T) (mask T N U R)).card

/-- For either guide charge, count the ports actually emitted by the rotation. -/
theorem ports_le_portGroups (c : ℤ) (T : Op L) (N : Finset (Fin L)) (U R ch : Finset ℤ) :
    (portsG c (ndS T) (ch ∩ mask T N U R)).length ≤ portGroups T N U R := by
  simpa only [portsG, List.length_map, Finset.length_toList, portGroups] using
    QPBXEncFOps.card_grp_le (ndS T) _ _ (Finset.inter_subset_right (s₁ := ch) (s₂ := mask T N U R))

/-- The whole-run *site* charge pays all the port groups of one side. -/
theorem portGroups_le_runsMeet (T : Op L) (N : Finset (Fin L)) (U R : Finset ℤ) :
    portGroups T N U R ≤ (runsMeet N (sites L R)).card := by
  calc
    _ ≤ (mask T N U R).card := Finset.card_image_le
    _ ≤ (keptSites N R).card := Finset.card_le_card Finset.inter_subset_right
    _ = _ := img_card _

private theorem all_kept_from_zero {n : ℕ} (hn : 0 < n) :
    runsMeet (Finset.univ : Finset (Fin n)) (sites n {0}) = Finset.univ := by
  ext i
  simp only [Finset.mem_univ, iff_true]
  let z : Fin n := ⟨0, hn⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, ?_, ?_⟩
  · simp [sites, z]
  · intro w hwlo hwhi
    change min (i.val : ℤ) 0 ≤ w at hwlo
    change w ≤ max (i.val : ℤ) 0 at hwhi
    have hi := i.isLt
    refine QPBXBitsGeo.mem_img'.mpr ⟨⟨w.toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    change (w.toNat : ℤ) = w
    omega

/-- One physical run can produce arbitrarily many ports on one side of the
unchanged port writer. This is a term-side example with a prescribed cell union. -/
theorem oneRun_manyPorts (m : ℕ) (hm : 0 < m) (c : ℤ) :
    let N := (Finset.univ : Finset (Fin (2 * m)))
    let U := QPBXEncFPort.evZ m
    let T := QPBXEncFPort.Tpar (2 * m)
    (grp (img N) (keptSites N {0})).card = 1 ∧
      m ≤ (portsG c (ndS T) (U ∩ mask T N U {0})).length := by
  dsimp only
  let z : Fin (2 * m) := ⟨0, by omega⟩
  have hS : sites (2 * m) {0} = {z} := by
    ext i
    simp [sites, z, Fin.ext_iff]
  have hrun := all_kept_from_zero (n := 2 * m) (by omega)
  constructor
  · rw [keptGroups_eq_runsCnt, hS]
    simp [runsCnt, img, grp]
  · have hU := QPBXEncFPort.evZ_sub_ndS m
    have hN := hU.trans (ndS_sub _)
    have hmask : mask (QPBXEncFPort.Tpar (2 * m)) Finset.univ (QPBXEncFPort.evZ m) {0} =
        QPBXEncFPort.evZ m := by
      rw [mask, keptSites, hrun, Finset.inter_eq_left.mpr hU, Finset.inter_eq_left.mpr hN]
    have hgrp := QPBXEncFPort.card_grp_cexP m
    rw [QPBXEncFPort.usubF_cexP, Finset.inter_eq_left.mpr hU] at hgrp
    simpa only [portsG, hmask, Finset.inter_self, List.length_map, Finset.length_toList] using hgrp

end QPCodex.CellRule
