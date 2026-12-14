import imbrie.QAEncoderProtectedCarry
import imbrie.QAEncoderProtectedWeight
import imbrie.QAEncoderProtectedFrame
import imbrie.QALocalInventory

/-! # The retained price at one clock -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX PX.PW

namespace QAProtected

namespace Prices

variable {L : ℕ} {C D r ε B : ℝ} {x : Fin L → ℝ} {Y : GState L} {V : Finset (Fin L)}
    {i j : ℕ}


def price (r : ℝ) (x : Fin L → ℝ) (i : ℕ) (V : Finset (Fin L)) (Y : GState L) :
    Record Y → ℝ
  | .inl u => if I1RLDefs.oSupp Y u ⊆ V ∧ threshold i ≤ (Y.st.ord.entry u).grade then
      fee r x (Y.st.ord.entry u).grade (Y.st.ord.entry u).anchor (Y.st.ord.entry u).weight
    else 0
  | .inr q => if I1RLDefs.pSupp Y q ⊆ V ∧ threshold i ≤ (Y.st.pend.entry q).grade then
      fee r x (Y.st.pend.entry q).grade (Y.st.pend.entry q).anchor (Y.st.pend.entry q).weight
    else 0

theorem price_nn (h : 0 ≤ r) (hp : Profile x B) (v : Record Y) : 0 ≤ price r x i V Y v := by
  cases v <;> simp only [price,fee]
  all_goals
    apply ite_nonneg _ le_rfl
    exact mul_nonneg (hp.nn _) (mul_nonneg (pow_nonneg h _) (abs_nonneg _))

theorem price_under (h : Decay C D r ε) (hp : Profile x B)
    (inv : Inventory Y V C D) : Under (price r x j V Y) (rate ε j / 4 * B) := by
  intro s
  rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight,
    show rate ε j / 4 * B = rate ε j / 8 * B + rate ε j / 8 * B by ring]
  refine add_le_add ?_ ?_
  · simp only [price]
    rw [← Finset.sum_filter]
    refine h.amount hp _ (fun i => (Y.st.ord.entry i).grade)
      (fun i => (Y.st.ord.entry i).anchor) (fun i => (Y.st.ord.entry i).weight)
      (fun i hi => (Finset.mem_filter.mp hi).2.2) ?_
    exact fun z p t ht he => inv.ord z p t fun i hi => ⟨(Finset.mem_filter.mp (ht hi)).2.1,he i hi⟩
  · simp only [price]
    rw [← Finset.sum_filter]
    refine h.amount hp _ (fun q => (Y.st.pend.entry q).grade)
      (fun q => (Y.st.pend.entry q).anchor) (fun q => (Y.st.pend.entry q).weight)
      (fun q hq => (Finset.mem_filter.mp hq).2.2) ?_
    exact fun z p t ht he => inv.pend z p t fun q hq => ⟨(Finset.mem_filter.mp (ht hq)).2.1,he q hq⟩

theorem reuse_nn {α β : Type} {f : β → Option α} {a : α → ℝ} (h : ∀ v, 0 ≤ a v)
    (w : β) : 0 ≤ reuse f a w := by
  unfold reuse
  cases f w with
  | none => exact le_rfl
  | some v => exact h v

theorem ord_floor {P : Params} (hP : P.Valid) (hm : QPConstEx.aT j ≤ P.ashell Y.st.k)
    (ho : ∀ u, QPConstEx.aT j ≤ (Y.st.ord.entry u).grade) (π : I1WPass.Prim Y.st) :
    let Z := FC.cpassC P Y π (QUNv.lF P Y)
    ∀ u, QPConstEx.aT j ≤ (Z.st.ord.entry u).grade := by
  dsimp only
  intro u
  rw [QULocNF.grade_ordE]
  generalize QULocNF.ordE P Y (QUNv.lF P Y) π u = v
  cases v with
  | inl u => exact ho u.1
  | inr w =>
    exact first_letter (fun s : QULocNF.OSeedN P Y.st (QUNv.lF P Y) => (Y.st.ord.entry s.1.1).grade) _ (letters_min hP hm) w

theorem charge_pass (h : 0 ≤ r) (hp : Profile x B)
    {P : Params} (hP : P.Valid) (hm : QPConstEx.aT j ≤ P.ashell Y.st.k)
    (ho : ∀ u, QPConstEx.aT j ≤ (Y.st.ord.entry u).grade) (π : I1WPass.Prim Y.st) :
    let Z := FC.cpassC P Y π (QUNv.lF P Y)
    ∀ w, price r x i V Z w ≤
      reuse (prePass P Y π) (price r x i V Y) w + price r x j V Z w := by
  intro Z w
  have hold : 0 ≤ reuse (prePass P Y π) (price r x i V Y) w :=
    reuse_nn (price_nn h hp) w
  have hnew := price_nn (i := j) (V := V) h hp w
  rcases w with u|q
  · apply le_add_of_nonneg_of_le hold
    rw [price,price]
    split_ifs with h1 h2 h3
    · exact le_rfl
    · exact (h2 ⟨h1.1,(threshold_le _).trans (ord_floor hP hm ho π u)⟩).elim
    · exact mul_nonneg (hp.nn _) (mul_nonneg (pow_nonneg h _) (abs_nonneg _))
    · exact le_rfl
  · by_cases hl : (Z.st.pend.entry q).grade < QPConstEx.aT j
    · obtain ⟨z,rfl⟩ := old_index hP hm ho π q hl
      apply le_add_of_le_of_nonneg _ hnew
      dsimp only [reuse,prePass,Function.comp,Equiv.sumCongr_apply,Sum.map_inr,previous,Option.elim]
      exact le_rfl
    apply le_add_of_nonneg_of_le hold
    rw [price,price]
    split_ifs with h1 h2 h3
    · exact le_rfl
    · exact (h2 ⟨h1.1,(threshold_le _).trans (Nat.le_of_not_lt hl)⟩).elim
    · exact mul_nonneg (hp.nn _) (mul_nonneg (pow_nonneg h _) (abs_nonneg _))
    · exact le_rfl

end Prices
end QAProtected
