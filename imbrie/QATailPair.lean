import imbrie.QCurrentTailFrontier
import imbrie.QRM7W9R

/-! # Two consecutive unique cells at the left of a principal booking -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QATail
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {Kc : Count.Consts} {L : ℕ}
  {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx}
local notation "T₀" => QPBXY.rootT F γ L ω j i
local notation "ρ₀" => QUY1Tree.rootCell (QPT2Cover.St F γ ω L j)
variable {O R : Finset ℕ} {a b : ℕ}

structure Next (O : Finset ℕ) (b a : ℕ) : Prop where
  lt : b < a
  left : b ∉ O
  right : a ∉ O
  gap : ∀ c, b < c → c < a → c ∈ O

theorem Next.constant (d : Next O b a) {c : ℕ} (hl : b < c) (hr : c ≤ a) :
    QRM7.projC O c = QRM7.projC O a :=
  QRM7.QCurrentTail.projC_eq_of_between_repeated hr fun r h1 h2 => d.gap r (hl.trans_le h1) h2

theorem previous (hi : QUPortLen.IvN R) (ha : a ∈ R) (hu : a ∉ O)
    {x : ℕ} (hx : x ∈ R) (hl : QRM7.projC O x < QRM7.projC O a) :
    ∃ b ∈ R, Next O b a := by
  have hxa : x < a := lt_of_not_ge fun h => (not_le_of_gt hl) (QRM7.projC_mono O h)
  let B := (Finset.Ico x a).filter fun c => c ∉ O
  have hne : B.Nonempty := by
    by_contra hn
    apply ne_of_lt hl
    exact QRM7.QCurrentTail.projC_eq_of_between_repeated hxa.le fun c h1 h2 =>
      Classical.byContradiction fun hc => hn ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1,h2⟩,hc⟩⟩
  obtain ⟨hba,hb⟩ := Finset.mem_filter.mp (Finset.max'_mem B hne)
  obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hba
  refine ⟨_,hi x hx a ha _ h1 h2.le, h2,hb,hu,?_⟩
  intro c hbc hca
  by_contra h
  exact (not_le_of_gt hbc) (Finset.le_max' B c (Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨h1.trans hbc.le,hca⟩,h⟩))

theorem root_interval (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hω : AJGood.UnitBox ω) : QUPortLen.IvN (QUY1Tree.rootCells T₀ ρ₀) := by
  have hb := ((QPFacts.run_inv h hω L j).1.wf.j2.ord i).2.2.2
  rw [QRM7.rootCells_eq_book h hω]
  intro a ha b hb' c h1 h2
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb'
  exact Finset.mem_image.mpr ⟨⟨c,h2.trans_lt y.isLt⟩,hb _ _ _ hx hy h1 h2,rfl⟩

end QATail
