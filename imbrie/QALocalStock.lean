import imbrie.QALocalInventory
import imbrie.QAGaugeInventory

/-! # Both inventory estimates transfer by the names in a local isomorphism -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW

namespace QAProtected.Local
variable {L : ℕ} {Y Z : GState L} {V : Finset (Fin L)} {X : State L}
    {ω : Disorder} {P : Params}

structure Stock (X : State L) : Prop where
  ord : ∀ (z : Fin L) (m : ℕ) (s : Finset X.ord.idx),
    (∀ i ∈ s, (X.ord.entry i).anchor = z ∧ (X.ord.entry i).grade = m) →
    ∑ i ∈ s, |(X.ord.entry i).weight| ≤ QPConstEx.CresT * (32 * QPConstExCI.DsT) ^ m
  pend : ∀ (z : Fin L) (m : ℕ) (s : Finset X.pend.idx),
    (∀ i ∈ s, (X.pend.entry i).anchor = z ∧ (X.pend.entry i).grade = m) →
    ∑ i ∈ s, |(X.pend.entry i).weight| ≤ QPConstEx.CresT * (32 * QPConstExCI.DsT) ^ m

theorem transfer (E : I1RLDefs.LocIso V Y Z) (hn : ∀ q, (Y.ori q).I.Nonempty)
    (h : Stock Z.st) : Inventory Y V QPConstEx.CresT (32 * QPConstExCI.DsT) := by
  constructor
  · intro z p s hs
    let a : s → I1RLDefs.OSub V Y := fun i => ⟨i.1,(hs _ i.2).1⟩
    let f : s → Z.st.ord.idx := fun i => (E.eo (a i)).1
    have hinj : Function.Injective f := fun i j he => Subtype.ext (congrArg (fun z : I1RLDefs.OSub V Y => z.1)
      (E.eo.injective (Subtype.ext he) : a i = a j))
    refine le_trans ?_ (h.ord z p (Finset.univ.image f) ?_)
    · rw [Finset.sum_image hinj.injOn,← Finset.sum_coe_sort s]
      exact le_of_eq (Finset.sum_congr rfl fun i _ => congrArg abs (E.eo_weight (a i)).symm)
    intro i hi
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hi
    unfold f
    rw [E.eo_anchor,E.eo_grade]
    exact (hs _ q.2).2
  · intro z p s hs
    let a : s → I1RLDefs.PSub V Y := fun i => ⟨i.1,(hs _ i.2).1,hn _⟩
    let f : s → Z.st.pend.idx := fun i => (E.ep (a i)).1
    have hinj : Function.Injective f := fun i j he => Subtype.ext (congrArg (fun z : I1RLDefs.PSub V Y => z.1)
      (E.ep.injective (Subtype.ext he) : a i = a j))
    refine le_trans ?_ (h.pend z p (Finset.univ.image f) ?_)
    · rw [Finset.sum_image hinj.injOn,← Finset.sum_coe_sort s]
      exact le_of_eq (Finset.sum_congr rfl fun i _ => congrArg abs (E.ep_weight (a i)).symm)
    intro i hi
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hi
    unfold f
    rw [E.ep_anchor,E.ep_grade]
    exact (hs _ q.2).2

theorem stock (h0 : J0 ω 0 X) (hH : GHist P ω 0 X) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ QPConstExCI.DsT)
    (hO : ∀ z p (s : Finset X.ord.idx),
      (∀ i ∈ s, (X.ord.entry i).anchor = z ∧ (X.ord.entry i).grade = p) →
      ∑ i ∈ s, (X.ord.entry i).weight ≤ d ^ (p : ℕ))
    (hQ : ∀ z p, X.Nres z p ≤ QPConstEx.CresT * (1+p)^5 * d ^ p) : Stock X := by
  have hC := QPConstEx.CresT_ge_two
  have hD := QPConstExCI.one_le_DsT
  constructor
  · intro z p s hs
    rw [Finset.sum_congr (s₁ := s) rfl (g := fun i => (X.ord.entry i).weight)
      (fun i _ => abs_of_nonneg (h0.ord i).2.2.le)]
    exact (hO z p s hs).trans ((pow_le_pow_left₀ hd (hd'.trans (by linarith : QPConstExCI.DsT ≤ 32 * QPConstExCI.DsT)) _).trans
      (le_mul_of_one_le_left (by positivity) (by linarith)))
  · intro z p s hs
    refine (QAGauge.pending_register h0 hH z p s hs).trans ((hQ z p).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (QAGauge.raw_pow_le hd hd' hD le_rfl) (by linarith)

end QAProtected.Local
