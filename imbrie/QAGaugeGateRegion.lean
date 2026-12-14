import imbrie.QAGaugeGateReserve
import imbrie.QPConstExGeom
import imbrie.QULocShell
import imbrie.LR4Aux
import imbrie.QLPass

/-! # The read region and the writing guard

Each atom meeting the principal booking extends it by at most 617
clock units. A writing guard meeting the read region costs at most
216 more. The distances here are measured on clipped intervals.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX PX.PW QPConstEx QULocShell

namespace QAGauge.Triangle

variable {L j n : ℕ} {B V : Finset (Fin L)} {Y : GState L}
    {i : Y.st.ord.idx} {s x : Fin L}

def within (s x : Fin L) (r : ℕ) := x.val ≤ s.val + r ∧ s.val ≤ x.val + r

theorem within.abs {r : ℕ} (h : within s x r) :
    |(((s.val : ℤ) - (x.val : ℤ) : ℤ) : ℝ)| ≤ (r:ℝ) := by
  have hh : |(s.val : ℤ) - (x.val : ℤ)| ≤ (r:ℤ) := by
    unfold within at h
    rw [abs_le]
    omega
  exact_mod_cast hh

theorem rec_reach (hd : QLPass.AllDiam (617 * aT (j+1)) Y)
    (hb : I1RPShell.Book Y) (hx : x ∈ recClos Y i) :
    ∃ z ∈ Y.st.part.phys (Y.st.ord.entry i).book, within z x (617 * aT (j+1)) := by
  rcases Finset.mem_union.1 hx with h|h
  · refine ⟨x,?_,Nat.le_add_right _ _,Nat.le_add_right _ _⟩
    exact (Finset.insert_subset (hb.anchor i) (Finset.Subset.refl _)) h
  obtain ⟨a,ha,ha'⟩ := Finset.mem_biUnion.1 h
  obtain ⟨z,hz⟩ := (Finset.mem_filter.1 ha).2
  obtain ⟨hz1,hz2⟩ := Finset.mem_inter.1 hz
  have hz3 : z ∈ I1RLDefs.aSupp Y a := Finset.mem_union_left _ hz1
  exact ⟨z,hz2,hd a z hz3 x ha',hd a x ha' z hz3⟩

structure Region (B V K : Finset (Fin L)) (s : Fin L) (j n : ℕ) : Prop where
  close : ∀ x ∈ K, within s x (800*n)
  reach : ∀ x ∈ K, ∀ z : Fin L, within x z (216 * aT (j+1)) → z ∈ B
  inside : K ⊆ B
  post : s ∈ V
  size : K.card ≤ 1729 * n

theorem region (hd : QLPass.AllDiam (617 * aT (j+1)) Y)
    (hb : I1RPShell.Book Y) (hv : Y.st.part.phys (Y.st.ord.entry i).book ⊆ V)
    (hn : aT (j+1) ≤ n) (hc : (Y.st.part.phys (Y.st.ord.entry i).book).card ≤ 183*n)
    (hr : ∀ u ∈ V, ∀ z : Fin L, within u z (833 * aT (j+1)) → z ∈ B) :
    Region B V (recClos Y i) (Y.st.ord.entry i).anchor j n := by
  have ha := hb.anchor i
  have h1 : ∀ x ∈ recClos Y i, within (Y.st.ord.entry i).anchor x (800*n) := by
    intro x hx
    obtain ⟨u,hu,hw⟩ := rec_reach hd hb hx
    have hi := Partition.phys_interval _ (hb.ord i)
    have h2 := PX.LR.span_le_card hi ha hu
    have h3 := PX.LR.span_le_card hi hu ha
    unfold within at hw ⊢
    omega
  have h2 : ∀ x ∈ recClos Y i, ∀ z : Fin L, within x z (216 * aT (j+1)) → z ∈ B := by
    intro x hx z hz
    obtain ⟨u,hu,hw⟩ := rec_reach hd hb hx
    apply hr u (hv hu) z
    unfold within at hw hz ⊢
    omega
  refine ⟨h1,h2,fun x hx => h2 x hx x ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩,hv ha,?_⟩
  refine (guard_card (n := 8*n) ?_).trans ?_
  · intro x hx y hy
    obtain ⟨_,h⟩ := h1 x hx
    obtain ⟨h',_⟩ := h1 y hy
    omega
  · have h0 := (aT_pos _).trans_le hn
    omega

end QAGauge.Triangle
