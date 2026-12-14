import imbrie.QRM7W10S

set_option autoImplicit false

noncomputable section
open scoped Classical
open PX

namespace QRM7

theorem w10c_projC_lip (O : Finset ℕ) (c c' : ℕ) :
    projC O c' ≤ projC O c + (c' - c) := by
  unfold projC
  have hsub : (Finset.range c').filter (fun d => d ∉ O) ⊆
      (Finset.range c).filter (fun d => d ∉ O) ∪ Finset.Ico c c' := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hd ⊢
    by_cases hdc : d < c
    · exact Or.inl ⟨hdc, hd.2⟩
    · exact Or.inr ⟨by omega, hd.1⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ = _ := by rw [Nat.card_Ico]

theorem w10c_step {L : ℕ} (X : State L) (y : ℕ) (hy : y + 1 < L) :
    QUY1Tree.rootCell X (y + 1) ≤ QUY1Tree.rootCell X y + 1 := by
  have hy0 : y < L := by omega
  unfold QUY1Tree.rootCell
  simp only [hy, hy0, ↓reduceDIte]
  by_contra hc
  set P := X.part
  have hlt : (P.cellOf ⟨y, hy0⟩ : ℕ) + 1 < P.n := by
    have := (P.cellOf ⟨y + 1, hy⟩).isLt
    omega
  obtain ⟨j, hj⟩ := P.cell_nonempty ⟨(P.cellOf ⟨y, hy0⟩ : ℕ) + 1, hlt⟩
  have hcj : P.cellOf j = ⟨(P.cellOf ⟨y, hy0⟩ : ℕ) + 1, hlt⟩ := P.cellOf_eq hj
  by_cases hjy : j ≤ ⟨y, hy0⟩
  · have := I1RPCell.cellOf_mono P hjy
    rw [hcj] at this
    simp only [Fin.le_def] at this
    omega
  · have hjy' : (⟨y + 1, hy⟩ : Fin L) ≤ j := by
      simp only [Fin.le_def, not_le] at hjy ⊢
      omega
    have := I1RPCell.cellOf_mono P hjy'
    rw [hcj] at this
    simp only [Fin.le_def] at this
    omega

theorem w10c_lip {L : ℕ} (X : State L) (x : ℕ) :
    ∀ k : ℕ, x + k < L → QUY1Tree.rootCell X (x + k) ≤ QUY1Tree.rootCell X x + k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro h
    have := ih (by omega)
    have := w10c_step X (x + k) (by omega)
    rw [← Nat.add_assoc]
    omega

theorem piLip : PiLipStmt := by
  intro L X O x x' h0 hxx hL
  unfold piS
  have hle : x.toNat ≤ x'.toNat := Int.toNat_le_toNat hxx
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  have hk' : (x' - x).toNat = k := by omega
  rw [hk']
  have h1 := w10c_lip X x.toNat k (by omega)
  rw [← hk] at h1
  have h2 := w10c_projC_lip O (QUY1Tree.rootCell X x.toNat) (QUY1Tree.rootCell X x'.toNat)
  have h3 := projC_mono O h1
  have h4 := w10c_projC_lip O (QUY1Tree.rootCell X x.toNat) (QUY1Tree.rootCell X x.toNat + k)
  have h5 : projC O (QUY1Tree.rootCell X x'.toNat) ≤ projC O (QUY1Tree.rootCell X x.toNat + k) := h3
  omega

end QRM7
