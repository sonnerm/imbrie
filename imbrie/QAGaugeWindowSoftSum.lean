import imbrie.QAGaugeWindowLetters

/-! # The shell charge can be checked one visible letter at a time -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX PX.PW

namespace QAGauge

variable {L : ℕ} {κ : Type} {W W' ε r Γ θ : ℝ}
  {S : Finset κ} {φ : κ → Fin L → ℝ}
  {Y : GState L} {P : Params} {V : Finset (Fin L)}
  {cr μ : κ → QULocNF.AccN P Y.st (QUNv.lF P Y) → ℝ}

/-- Geometric suppression is needed once per letter, even if a letter
costs many grades. This permits a clock-dependent shrink factor near one. -/
theorem word_suppression {m : ℕ} {ℓ θ : ℝ} (t : Fin m → ℕ) (p : ℕ)
    (h0 : 0 ≤ ℓ) (hu : ℓ ≤ 1) (hθ : 0 ≤ θ) (h : ∀ i, ℓ ^ t i ≤ 1/2) :
    ∑ i, θ * ℓ ^ (p + ∑ j, t j - t i) ≤ θ := by
  have hb : ∀ i, ℓ ^ (p + ∑ j, t j - t i) ≤ (1/2 : ℝ) ^ (m-1) := by
    intro i
    have ht : p + ∑ j, t j - t i = p + ∑ j ∈ Finset.univ.erase i, t j := by
      have hm := Finset.add_sum_erase Finset.univ t (Finset.mem_univ i)
      omega
    rw [ht,pow_add,← Finset.prod_pow_eq_pow_sum]
    refine (mul_le_of_le_one_left (Finset.prod_nonneg (fun _ _ => pow_nonneg h0 _))
      (pow_le_one₀ h0 hu)).trans ?_
    refine (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg h0 _) (fun i _ => h i)).trans_eq ?_
    rw [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
  refine (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hb i) hθ)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm]
  exact mul_le_of_le_one_right hθ (QPS2.m_pow_le_one (by norm_num) le_rfl _)

structure SoftSum (P : Params) (Y : GState L) (V : Finset (Fin L))
    (W ε r Γ θ : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ)
    (cr μ : κ → QULocNF.AccN P Y.st (QUNv.lF P Y) → ℝ) : Prop where
  size : ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ℓ ≤ 1 ∧ Γ ≤ ℓ * ε ^ r ∧
    ∀ a, ℓ ^ QULocNF.tgN P Y.st (QUNv.lF P Y) a ≤ 1/2
  ext : ∀ c ∈ S, QFEcMod.WExt P Y (φ c) (μ c)
  cost : ∀ c ∈ S, ∀ a, Y.st.part.phys (QULocNF.tbN P Y.st (QUNv.lF P Y) a) ⊆ V →
    Γ ^ QULocNF.tgN P Y.st (QUNv.lF P Y) a * cr c a ≤
      θ * W * QPS2.flr ε r 0 (μ c a) (QULocNF.tgN P Y.st (QUNv.lF P Y) a)

theorem SoftSum.word (h : WordRates W W' ε r Γ θ)
    (hc : ∀ c a, 0 ≤ cr c a) (hm : SoftSum P Y V W ε r Γ θ S φ cr μ)
    {B : Type} {K : B → Finset (Fin Y.st.part.n)}
    (v : I1QWord.WordT B (QULocNF.AccN P Y.st (QUNv.lF P Y)) K (QULocNF.tbN P Y.st (QUNv.lF P Y)))
    (sg : B → ℕ) (s : Fin L)
    (hv : Y.st.part.phys (I1QWord.WordT.book v) ⊆ V)
    (he : ∀ c ∈ S, ∀ i : Fin v.1, φ c s + (QULocNF.tgN P Y.st (QUNv.lF P Y) (v.2.1.2 i) : ℝ) ≤
      μ c (v.2.1.2 i) + (I1QWord.WordT.grade sg (QULocNF.tgN P Y.st (QUNv.lF P Y)) v : ℝ)) :
    shellSum W ε r Γ θ S φ cr (I1QWord.WordT.grade sg (QULocNF.tgN P Y.st (QUNv.lF P Y)) v)
      s v.2.1.2 := by
  intro c hc'
  obtain ⟨ℓ,hℓ,h1,hΓ,hl⟩ := hm.size
  refine QFEcMod.shell_sum_of_amp (a := fun _ => θ) (m := v.1) (cr := fun i => cr c (v.2.1.2 i))
    (φs := fun i => μ c (v.2.1.2 i)) (tg := fun i => QULocNF.tgN P Y.st (QUNv.lF P Y) (v.2.1.2 i))
    (ps := sg v.2.1.1) (Pb := 0) (φ := φ c s) h.pos h.eps h.rate h.mag hℓ hΓ
    (fun _ => hc _ _) (fun _ => h.margin) ?_ (he c hc')
    (word_suppression _ _ hℓ h1 h.margin (fun _ => hl _)) h.price
  intro i
  refine hm.cost c hc' _ (Finset.Subset.trans (Y.st.part.phys_mono ?_) hv)
  exact fun _ ha => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i,Finset.mem_univ _,ha⟩)

theorem SoftSum.words (h : WordRates W W' ε r Γ θ)
    (hc : ∀ c a, 0 ≤ cr c a) (hm : SoftSum P Y V W ε r Γ θ S φ cr μ) :
    WordSums P Y V W ε r Γ θ S φ cr := by
  refine ⟨fun v hv => ?_,fun v hv => ?_,fun v hv => ?_⟩
  · exact hm.word h hc v (fun s => (Y.st.ord.entry s.1.1).grade)
      (Y.st.ord.entry v.2.1.1.1.1).anchor ((Finset.subset_insert _ _).trans hv)
      (fun c h' => (hm.ext c h').1 v)
  · have hvi := pword_inside hv
    exact hm.word h hc v (fun q => (Y.st.pend.entry q).grade)
      (Y.st.pend.entry v.2.1.1).anchor hvi (fun c h' => (hm.ext c h').2.1 v)
  · have hvi := pword_inside hv
    exact hm.word h hc v (fun s => (Y.st.ord.entry s.1).grade)
      (Y.st.ord.entry v.2.1.1.1).anchor hvi (fun c h' => (hm.ext c h').2.2 v)

end QAGauge
