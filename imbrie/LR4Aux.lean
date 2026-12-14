import imbrie.LRDefs

set_option autoImplicit false

noncomputable section

namespace PX.LR

open ImbrieModel PX PX.PW

variable {L : ℕ}

theorem span_le_card {S : Finset (Fin L)} (hS : PKOutputs.IsInterval S) {a b : Fin L} (ha : a ∈ S)
    (hb : b ∈ S) : b.val ≤ a.val + S.card := by
  rcases le_total a b with h | h
  · have hsub : Finset.Icc a b ⊆ S := fun z hz =>
      hS a b z ha hb (Finset.mem_Icc.1 hz).1 (Finset.mem_Icc.1 hz).2
    have := Finset.card_le_card hsub
    rw [Fin.card_Icc] at this
    omega
  · have : b.val ≤ a.val := h
    omega

theorem cell_span {Pt : Partition L} (c : Fin Pt.n) {a b : Fin L} (ha : a ∈ Pt.cell c)
    (hb : b ∈ Pt.cell c) : b.val ≤ a.val + (Pt.cell c).card := by
  refine span_le_card ?_ ha hb
  intro x y z hx hy hxz hzy
  simp only [Partition.cell, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
  have h1 : x.val ≤ z.val := hxz
  have h2 : z.val ≤ y.val := hzy
  omega

theorem posDiam_aux {P : Params} {g m : ℕ} {Y : GState L} (h : MInv P g Y)
    (hm : ∀ c, (Y.st.part.cell c).card ≤ m) :
    I1RPRun.PosDiam (⌈P.Cph * (g : ℝ)⌉₊ + 2 * m) Y := by
  intro j ⟨p, x, α, I0, hk⟩ s hs t ht
  obtain ⟨hx, hcell⟩ := h.posCell j p x α I0 hk
  have hiv := h.posIv j p x α I0 hk
  have hlen := h.posLen j p x α I0 hk
  have hpg : p < g := h.posGrade j p x α I0 hk
  have hI0c : I0.card ≤ ⌈P.Cph * (g : ℝ)⌉₊ := by
    have hpos : 0 < I0.card := Finset.card_pos.2 ⟨x, hx⟩
    have hCph : 0 < P.Cph := by
      by_contra hneg
      replace hneg := not_lt.1 hneg
      have : P.Cph * (p : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg (Nat.cast_nonneg _)
      have h2 : (0 : ℝ) < I0.card := by exact_mod_cast hpos
      linarith
    have h3 : P.Cph * (p : ℝ) ≤ P.Cph * (g : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hpg.le) hCph.le
    exact_mod_cast (hlen.trans h3).trans (Nat.le_ceil _)
  -- every site of the support is within `m` of a site of `I0`
  have key : ∀ u ∈ I1RLDefs.aSupp Y j, ∃ z ∈ I0, z.val ≤ u.val + m ∧ u.val ≤ z.val + m := by
    intro u hu
    simp only [I1RLDefs.aSupp, Finset.mem_union, I1RLDefs.kindSupp, hk, Finset.mem_insert] at hu
    rcases hu with hu | hu | hu
    · rw [Partition.mem_phys] at hu
      obtain ⟨z, hz⟩ := hcell _ hu
      rw [Finset.mem_inter] at hz
      have hcm := hm (Y.st.part.cellOf u)
      have h1 := cell_span _ hz.1 (Y.st.part.mem_cellOf u)
      have h2 := cell_span _ (Y.st.part.mem_cellOf u) hz.1
      exact ⟨z, hz.2, by omega, by omega⟩
    · rw [hu]; exact ⟨x, hx, by omega, by omega⟩
    · exact ⟨u, hu, by omega, by omega⟩
  obtain ⟨zs, hzs, hs1, hs2⟩ := key s hs
  obtain ⟨zt, hzt, ht1, ht2⟩ := key t ht
  have := span_le_card hiv hzs hzt
  omega

end PX.LR
