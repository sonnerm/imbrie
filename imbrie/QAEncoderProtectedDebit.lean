import imbrie.QAEncoderProtectedCarry
import imbrie.QALocalPay
import imbrie.QAEncoderProtectedReindex
import imbrie.QAPairMatch

/-! # Assignments, releases and promotions remove disjoint charges -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL PX PX.PW PX.RS

namespace QAProtected

section Step
variable {L : ℕ} {Z : GState L} (g : GData Z)

abbrev Remain := (Z.st.ord.idx ⊕ g.Rel) ⊕ g.Stay

def preStep : Remain g → Option (Record Z)
  | .inl (.inl i) => some (.inl i)
  | .inl (.inr q) => some (.inr q.1)
  | .inr q => some (.inr q.1)

theorem preStep_inj (u v : Remain g) (i : Record Z)
    (hu : preStep g u = some i) (hv : preStep g v = some i) : u = v := by
  have he := hu.trans hv.symm
  rcases u with ((u|u)|u) <;> rcases v with ((v|v)|v) <;>
    simp only [preStep,Option.some.injEq,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at he ⊢
  · exact he
  · exact Subtype.ext he
  · have : true = false := u.2.2.symm.trans ((congrArg g.rel he).trans v.2.2)
    contradiction
  · have : false = true := u.2.2.symm.trans ((congrArg g.rel he).trans v.2.2)
    contradiction
  · exact Subtype.ext he

end Step

section Stock
variable {L : ℕ} (P : Params) (Z : GState L) (R : PP.Reg) (bs : List QUO2aRun.Trip)
  (t : Fin bs.length → Matrix.unitaryGroup (Config L) ℂ)
local notation "G" => QUO2aRun.stepDataT P Z R bs t

def spent : Finset (Record Z) :=
  (Finset.univ.biUnion (QFEcFrz.stockC P Z R bs t)).image Sum.inr

theorem preStep_fresh (hf : QFEcFrz.AsgFin P Z R bs t) (u : Remain G) (i : Record Z)
    (hu : preStep G u = some i) : i ∉ spent P Z R bs t := by
  intro hi
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨τ,_,hq⟩ := Finset.mem_biUnion.mp hq
  have he := (QAExcess.mem_stock R bs t hf τ q).mp hq
  rcases u with ((u|u)|u) <;> simp only [preStep,Option.some.injEq,Sum.inr.injEq,
    reduceCtorEq] at hu
  all_goals
    rw [← hu, u.2.1] at he
    contradiction

end Stock

section Matching
variable {L : ℕ} (T : QUNv.TwoRun L) (j : ℕ)

def promotedHere (V : Finset (Fin L)) : Finset (Record (T.rA j).Y) :=
  ((Finset.univ : Finset (QAExcess.Short T.W.P (T.rA j).Y)).filter fun i =>
    (T.rA j).Y.st.part.phys ((T.rA j).Y.st.ord.entry i.1).book ⊆ V).image fun i => Sum.inl i.1

theorem promotedHere_sub (V : Finset (Fin L)) :
    promotedHere T j V ⊆ promotedRecords T.W.P (T.rA j).Y := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_image_of_mem _ i.2

def contactBirths (U : Finset (Fin L)) : Finset (I1OpStep.TIx L (T.bs j)) :=
  Finset.univ.filter fun τ => (clip L (I1VCompose.tS τ) ∩ U).Nonempty

def spentHere (U : Finset (Fin L)) : Finset (Record (T.zA j)) :=
  ((contactBirths T j U).biUnion
    (QFEcFrz.stockC T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j))).image Sum.inr

theorem spentHere_sub (U : Finset (Fin L)) :
    spentHere T j U ⊆ spent T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) := by
  intro z hz
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨τ,_,hq⟩ := Finset.mem_biUnion.mp hq
  exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨τ,Finset.mem_univ _,hq⟩)

/-- A separate phase is allowed on each short booking. -/
def SplitBound (V : Finset (Fin L)) (E : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y)
    (a : Record (T.rA j).Y → ℝ) : Prop :=
  ∀ i : QAExcess.Short T.W.P (T.rA j).Y, (T.rA j).Y.st.part.phys
      ((T.rA j).Y.st.ord.entry i.1).book ⊆ V →
    let i' := QUNear.eoU E i.1
    (T.πA j).gd i.1 = PX.pinch (((T.rA j).Y.st.ord.entry i.1).op) ∧
    (T.πB j).gd i' = PX.pinch (((T.rB j).Y.st.ord.entry i').op) ∧
    ∃ p : QPGauge.Phase (Config L), ‖QPGauge.cj p.U (((T.rB j).Y.st.ord.entry i').op) -
      ((T.rA j).Y.st.ord.entry i.1).op‖ ≤ a (.inl i.1)

theorem debit_match {V : Finset (Fin L)} (E : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y)
    {a : Record (T.rA j).Y → ℝ} (ha : SplitBound T j V E a) :
    LocalMatches T j V (∑ i ∈ promotedHere T j V, a i) := by
  refine ⟨E,?_⟩
  unfold localAmount promotedHere
  rw [← Finset.sum_filter,Finset.sum_image (fun _ _ _ _ h => Subtype.ext (Sum.inl.inj h))]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨hx,hy,p,h⟩ := ha i (Finset.mem_filter.mp hi).2
  rw [hy,hx,← QPGauge.pinch_cj p]
  exact (QAPair.pinch_move _ _).trans h

variable {T} {N : ℕ} (ok : T.OK N) (hj : j < N)
def StockBound (U : Finset (Fin L)) (E : I1RLDefs.LocIso (QUNear.UL L) (T.zA j) (T.zB j)) (Ψ : QAExcess.Frames T)
    (a : Record (T.zA j) → ℝ) : Prop :=
  ∃ f : Reorder (T.zB j), ∀ τ ∈ contactBirths T j U, ∀ q ∈
    QFEcFrz.stockC T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) τ,
    ‖QPGauge.cj (Ψ j τ).U ((T.zB j).st.pend.entry (f.perm (QUNear.epU E (ok.nePA j hj) (ok.nePB j hj) q))).op -
      ((T.zA j).st.pend.entry q).op‖ ≤ a (.inr q)

theorem debit_bill {U : Finset (Fin L)} (E : I1RLDefs.LocIso (QUNear.UL L) (T.zA j) (T.zB j)) {Ψ : QAExcess.Frames T}
    {a : Record (T.zA j) → ℝ} (ha : StockBound j ok hj U E Ψ a)
    (hf : QFEcFrz.AsgFin T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)) :
    localBill T Ψ j U ≤ ∑ i ∈ spentHere T j U, a i := by
  obtain ⟨f,hfibre⟩ := ha
  have hd : ((contactBirths T j U) : Set (I1OpStep.TIx L (T.bs j))).PairwiseDisjoint
      (QFEcFrz.stockC T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)) :=
    fun _ _ _ _ h => QAExcess.disjoint_stock (T.reg j) (T.bs j) (T.tA j) hf h
  unfold localBill spentHere
  rw [← Finset.sum_filter,Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h),Finset.sum_biUnion hd]
  refine Finset.sum_le_sum fun τ hτ => ?_
  exact (reordered_fibre T.hm E (ok.nePA j hj) (ok.nePB j hj) (T.reg j) (T.bs j)
    (T.tA j) (T.tB j) f hf (Ψ j) τ).trans (Finset.sum_le_sum (hfibre τ hτ))
end Matching
end QAProtected
