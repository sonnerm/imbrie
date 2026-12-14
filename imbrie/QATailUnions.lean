import imbrie.QATailSlots
import imbrie.QATailFold

/-! # Cell identities at the two different child addressing schemes -/
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace QATail
variable {L : ℕ} {p : List ℕ}

def port (p : List ℕ) (k : ℕ) := p ++ 1 :: (List.replicate k 1 ++ [0])

theorem join_first {m : ℕ} (D : Fin (m+1) → Finset ℕ) :
    Finset.univ.biUnion D = D 0 ∪ Finset.univ.biUnion (fun k : Fin m => D k.succ) := by
  simpa [aggregate] using aggregate_cons ∅ D

variable {U T : QUBxTree.AT} {ρ : ℕ → ℕ} {R : Seed.Rel L} {n : ℕ} {xs : Fin n → QPBXTC.CEx L}

theorem chain_cells (hp : QUY1Tree.sub T p = some U) (h : Seed.TFG R U (List.ofFn xs)) :
    (QUTreeCover.lsites U).image ρ =
      Finset.univ.biUnion (fun k : Fin n => QRL6V2C.nodeCells T ρ (p ++ List.replicate k.val 2)) := by
  induction n generalizing U p with
  | zero =>
    rw [List.ofFn_zero] at h
    cases h
    simp [QUTreeCover.lsites]
  | succ m ih =>
    rw [List.ofFn_succ] at h
    generalize xs 0 = a at h
    cases h with
    | cons _ _ rest =>
      have hh := ih (QRL6V2CLink.sub_snoc (i := 2) hp rfl) rest
      rw [join_first,QUTreeCover.lsites,Finset.image_union,hh]
      simp only [Fin.val_zero,List.replicate_zero,List.append_nil,QRL6V2C.nodeCells_gcons hp,
        Fin.val_succ,List.replicate_succ,List.append_assoc,List.singleton_append]

theorem connector_cells (hp : QUY1Tree.sub T p = some U) (h : Seed.TFC R U (List.ofFn xs)) :
    (QUTreeCover.lsites U).image ρ =
      Finset.univ.biUnion (fun k : Fin n =>
        (QUY1Tree.below T (p ++ (List.replicate k.val 1 ++ [0]))).biUnion (QUY1Tree.leafCells T ρ)) := by
  induction n generalizing U p with
  | zero =>
    rw [List.ofFn_zero] at h
    cases h
    simp [QUTreeCover.lsites]
  | succ m ih =>
    rw [List.ofFn_succ] at h
    cases h with
    | cons _ rest =>
      have hh := ih (QRL6V2CLink.sub_snoc (i := 1) hp rfl) rest
      have hp0 := QRL6V2CLink.sub_snoc (i := 0) hp rfl
      rw [join_first,QUTreeCover.lsites,Finset.image_union,hh]
      simp only [Fin.val_zero,List.replicate_zero,List.nil_append,QPBXTCCover.below_cells _ _ _ hp0,
        Fin.val_succ,List.replicate_succ,List.append_assoc,List.cons_append]

theorem split_cells {d x : ℕ} {sk : QUBxTree.SK} {iv : Finset ℕ} {ys gs : QUBxTree.AT}
    (hp : QUY1Tree.sub T p = some (.word d sk iv x ys gs)) (h : Seed.TFG R gs (List.ofFn xs)) :
    (QUY1Tree.below T p).biUnion (QUY1Tree.leafCells T ρ) =
      aggregate ((QUY1Tree.below T (p ++ [0])).biUnion (QUY1Tree.leafCells T ρ))
        (fun k : Fin n => QRL6V2C.nodeCells T ρ (slot p k.val)) := by
  rw [QPBXTCCover.below_cells _ _ _ hp, QUTreeCover.lsites, Finset.image_union,
    QPBXTCCover.below_cells _ _ _ (QRL6V2CLink.sub_snoc (i := 0) hp rfl),
    chain_cells (QRL6V2CLink.sub_snoc (i := 1) hp rfl) h]
  simp only [aggregate,slot,List.append_assoc,List.singleton_append]

theorem fork_cells {d x : ℕ} {iv : Finset ℕ} {pr cs r : QUBxTree.AT}
    (hp : QUY1Tree.sub T p = some (.gcons d iv x pr cs r)) (h : Seed.TFC R cs (List.ofFn xs)) :
    QRL6V2C.nodeCells T ρ p = (QUY1Tree.below T (p ++ [0])).biUnion (QUY1Tree.leafCells T ρ) ∪
      Finset.univ.biUnion (fun k : Fin n => (QUY1Tree.below T (port p k.val)).biUnion (QUY1Tree.leafCells T ρ)) := by
  rw [QRL6V2C.nodeCells_gcons hp,Finset.image_union,
    QPBXTCCover.below_cells _ _ _ (QRL6V2CLink.sub_snoc (i := 0) hp rfl),
    connector_cells (QRL6V2CLink.sub_snoc (i := 1) hp rfl) h]
  simp only [port,List.append_assoc,List.singleton_append]

end QATail
