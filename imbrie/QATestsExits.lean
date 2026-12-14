import imbrie.PVTelescope

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

variable {L : ℕ} {I G A : Finset (Fin L)} {R : ℕ}

def LeftExit (I G A : Finset (Fin L)) (R : ℕ) : Prop :=
  ∃ y ∈ A, y ∉ G ∧ ∀ x ∈ I, y.val + R ≤ x.val

def RightExit (I G A : Finset (Fin L)) (R : ℕ) : Prop :=
  ∃ y ∈ A, y ∉ G ∧ ∀ x ∈ I, x.val + R ≤ y.val

def Margin (I G : Finset (Fin L)) (R : ℕ) : Prop :=
  ∀ y ∉ G, (∀ x ∈ I, y.val + R ≤ x.val) ∨ (∀ x ∈ I, x.val + R ≤ y.val)

theorem left_exit_span (hi : I.Nonempty) (h : I ⊆ A) (ha : PV.IsIval A)
    (hexit : LeftExit I G A R) :
    ∃ S ⊆ A \ I, R ≤ S.card ∧ ∀ y ∈ S, ∀ x ∈ I, y < x := by
  obtain ⟨y,hy,-,hm⟩ := hexit
  let x := I.min' hi
  have hx : x ∈ I := Finset.min'_mem _ _
  have hs : ∀ z ∈ Finset.Ico y x, ∀ v ∈ I, z < v := by
    intro z hz v hv
    exact lt_of_lt_of_le (Finset.mem_Ico.mp hz).2 (Finset.min'_le _ _ hv)
  refine ⟨Finset.Ico y x,?_,?_,hs⟩
  · intro z hz
    obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hz
    exact Finset.mem_sdiff.mpr ⟨ha _ _ _ hy (h hx) hl hr.le,fun h => lt_irrefl _ (hs z hz z h)⟩
  rw [Fin.card_Ico]
  have := hm _ hx
  omega

theorem right_exit_span (hi : I.Nonempty) (h : I ⊆ A) (ha : PV.IsIval A)
    (hexit : RightExit I G A R) :
    ∃ S ⊆ A \ I, R ≤ S.card ∧ ∀ y ∈ S, ∀ x ∈ I, x < y := by
  obtain ⟨y,hy,-,hm⟩ := hexit
  let x := I.max' hi
  have hx : x ∈ I := Finset.max'_mem _ _
  have hs : ∀ z ∈ Finset.Ioc x y, ∀ v ∈ I, v < z := by
    intro z hz v hv
    exact lt_of_le_of_lt (Finset.le_max' _ _ hv) (Finset.mem_Ioc.mp hz).1
  refine ⟨Finset.Ioc x y,?_,?_,hs⟩
  · intro z hz
    obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hz
    exact Finset.mem_sdiff.mpr ⟨ha _ _ _ (h hx) hy hl.le hr,fun h => lt_irrefl _ (hs z hz z h)⟩
  rw [Fin.card_Ioc]
  have := hm _ hx
  omega

theorem exit_span (hi : I.Nonempty) (h : I ⊆ A) (ha : PV.IsIval A)
    (hm : Margin I G R) (hexit : ¬ A ⊆ G) : R ≤ (A \ I).card := by
  obtain ⟨y,hy,hy'⟩ := Finset.not_subset.mp hexit
  rcases hm y hy' with hL | hR
  · obtain ⟨S,hs,hn,-⟩ := left_exit_span (G := G) (R := R) hi h ha ⟨y,hy,hy',hL⟩
    exact hn.trans (Finset.card_le_card hs)
  obtain ⟨S,hs,hn,-⟩ := right_exit_span (G := G) (R := R) hi h ha ⟨y,hy,hy',hR⟩
  exact hn.trans (Finset.card_le_card hs)

end QATests
