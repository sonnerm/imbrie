import imbrie.CDCode
import Mathlib.Data.List.GetD

/-! # Leaves per anchor site (paper D.4)

In a witness at most three leaves have a given anchor: processed terminals are pairwise
disjoint (one per site), fresh leaves have distinct owners whose boxes contain the anchor
(two colours, so at most two). -/

noncomputable section
namespace ImbrieModel.CD
open Finset

theorem Tree.Valid.tipList_nodup {g : Geometry} {t : Tree ID} (v : t.Valid g) :
    t.tipList.Nodup := by
  induction v with
  | tip t _ _ => simp [Tree.tipList]
  | @join a b va vb dj _ iha ihb =>
    simp only [Tree.tipList, List.nodup_append]
    refine ⟨iha, ihb, fun x hx y hy hxy => ?_⟩
    subst hxy
    have m1 : x.id ∈ a.ids := by
      rw [Tree.ids_eq_tips]; exact mem_image_of_mem Tip.id (Tree.mem_tipList.mp hx)
    have m2 : x.id ∈ b.ids := by
      rw [Tree.ids_eq_tips]; exact mem_image_of_mem Tip.id (Tree.mem_tipList.mp hy)
    exact disjoint_left.mp dj m1 m2
  | birth _ _ _ _ _ _ _ ih => simpa [Tree.tipList] using ih

theorem Tree.Valid.tipList_length {g : Geometry} {t : Tree ID} (v : t.Valid g) :
    t.tipList.length ≤ t.weight := by
  induction v with
  | tip t p _ => simpa [Tree.tipList, Tree.weight] using p
  | join _ _ _ _ iha ihb => simp only [Tree.tipList, List.length_append, Tree.weight]; omega
  | birth _ _ _ _ _ _ _ ih => simpa [Tree.tipList, Tree.weight] using ih

theorem ancList_length (w : Tree ID) : (ancList w).length = w.tipList.length := by
  simp [ancList]

theorem ancList_getD (w : Tree ID) {i : ℕ} (hi : i < w.tipList.length) :
    (ancList w).getD i 0 = tipAnchor w.tipList[i] - w.obj.lo := by
  rw [List.getD_eq_getElem _ _ (by simpa [ancList_length] using hi)]
  simp [ancList]

theorem mult_processed {M : Params} {w : Tree ID} (h : Wit M w) (y : ℤ) :
    (w.tips.filter (fun tp => tp.obj.wait = false ∧ tipAnchor tp = y)).card ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  simp only [mem_filter] at ha hb
  by_contra hne
  have ap := h.term_apart a ha.1 b hb.1 ha.2.1 hb.2.1 hne
  have ea : tipAnchor a = a.obj.lo := by simp [tipAnchor, ha.2.1]
  have eb : tipAnchor b = b.obj.lo := by simp [tipAnchor, hb.2.1]
  have := a.obj.ordered
  have := b.obj.ordered
  unfold Apart at ap
  omega

theorem mult_fresh {M : Params} {w : Tree ID} (h : Wit M w) (y : ℤ) :
    (w.tips.filter (fun tp => tp.obj.wait = true ∧ tipAnchor tp = y)).card ≤ 2 := by
  obtain ⟨col, hcol⟩ := h.colour
  let O := (owners w.tips).filter (fun e => lo e ≤ y ∧ y ≤ hi e)
  have hO : O.card ≤ 2 := by
    have inj : Set.InjOn col (O : Set Key) := by
      intro i hiS j hjS eq
      obtain ⟨hiS, hx⟩ := mem_filter.mp hiS
      obtain ⟨hjS, hy⟩ := mem_filter.mp hjS
      by_contra ne
      exact disjoint_left.mp (hcol i hiS j hjS ne eq) (mem_Icc.mpr hx) (mem_Icc.mpr hy)
    calc
      O.card = (O.image col).card := (card_image_of_injOn inj).symm
      _ ≤ Fintype.card Bool := card_le_univ _
      _ = 2 := rfl
  refine le_trans (card_le_card_of_injOn (fun tp => tp.id.1) ?_ ?_) hO
  · intro tp htp
    simp only [coe_filter, Set.mem_ofPred_eq] at htp
    obtain ⟨hm, hw, ha⟩ := htp
    have ft := h.tips tp hm
    obtain ⟨_, _, h1, h2⟩ := ft.fresh hw
    obtain ⟨j, hj⟩ := ft.key
    have ord := hj.ordered
    have ord' := tp.obj.ordered
    have eA : tipAnchor tp = max tp.obj.lo (lo tp.id.1) := by simp [tipAnchor, hw]
    simp only [coe_filter, Set.mem_ofPred_eq, O]
    refine ⟨mem_image_of_mem _ hm, ?_, ?_⟩ <;> omega
  · intro a ha b hb e
    simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
    have fa := (h.tips a ha.1).fresh ha.2.1
    have fb := (h.tips b hb.1).fresh hb.2.1
    exact h.valid.tip_unique ha.1 hb.1 (Prod.ext e (fa.1.trans fb.1.symm))

/-- **At most three leaves per anchor site.** -/
theorem mult_anc {M : Params} {w : Tree ID} (h : Wit M w) (z : ℤ) :
    (univ.filter (fun i : Fin (ancList w).length => (ancList w).getD i 0 = z)).card ≤ 3 := by
  have hnd := h.valid.tipList_nodup
  have hlen : ∀ i : Fin (ancList w).length, i.1 < w.tipList.length := fun i => by
    simpa [ancList_length] using i.2
  let f : Fin (ancList w).length → Tip ID := fun i => w.tipList[i.1]'(hlen i)
  let T := w.tips.filter (fun tp => tp.obj.wait = false ∧ tipAnchor tp = z + w.obj.lo)
  let F := w.tips.filter (fun tp => tp.obj.wait = true ∧ tipAnchor tp = z + w.obj.lo)
  have hsub : (univ.filter (fun i : Fin (ancList w).length => (ancList w).getD i 0 = z)).card
      ≤ (T ∪ F).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro i hi
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
      rw [ancList_getD w (hlen i)] at hi
      have hm : f i ∈ w.tips := Tree.mem_tipList.mp (List.getElem_mem _)
      simp only [coe_union, Set.mem_union, coe_filter, Set.mem_ofPred_eq, T, F]
      cases hw : (f i).obj.wait
      · left; exact ⟨hm, rfl, by simp only [f] at hw ⊢; omega⟩
      · right; exact ⟨hm, rfl, by simp only [f] at hw ⊢; omega⟩
    · intro i _ j _ e
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp e)
  have h1 : T.card ≤ 1 := mult_processed h (z + w.obj.lo)
  have h2 : F.card ≤ 2 := mult_fresh h (z + w.obj.lo)
  have := card_union_le T F
  omega

end ImbrieModel.CD
