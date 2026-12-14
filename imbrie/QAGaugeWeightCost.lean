import imbrie.QAGaugeStock
import imbrie.QAGaugeWeightRows

/-! # Charging table norms and envelope sums to disjoint assignments

Only tables carried from older passes pay a cumulative price. The charge
for each new pass is bounded by the before and after weighted inventories.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL Matrix PX PX.PW

namespace QAGauge.Budget

variable {L : ℕ} {V : Finset (Fin L)} {C ε : ℝ} {Y : GState L}

def aCost (C ε : ℝ) (Y : GState L) (m : Y.st.aIdx → ℝ) (i : Y.st.aIdx) : ℝ :=
  if (Y.st.atom i).IsTable then |m i| else
    |(Y.st.atom i).weight| * (16 * ε) ^ (Y.st.atom i).grade * C

def pCost (C ε : ℝ) (Y : GState L) (q : Y.st.pend.idx) : ℝ :=
  |(Y.st.pend.entry q).weight| * ε ^ (Y.st.pend.entry q).grade * C

def fresh (C ε : ℝ) (V : Finset (Fin L)) (Y : GState L) (i : Y.st.aIdx) : ℝ :=
  if ¬ (Y.st.atom i).IsTable ∧ I1RLDefs.aSupp Y i ⊆ V then
    |(Y.st.atom i).weight| * (16 * ε) ^ (Y.st.atom i).grade * C else 0

def charge (C ε : ℝ) (V : Finset (Fin L)) (Y : GState L) (m : Y.st.aIdx → ℝ) (i : Y.st.aIdx) : ℝ :=
  tcost V Y m i + fresh C ε V Y i

theorem charge_nn (hc : 0 ≤ C) (he : 0 ≤ ε) (m : Y.st.aIdx → ℝ) (i : Y.st.aIdx) :
    0 ≤ charge C ε V Y m i := by
  refine add_nonneg (tcost_nonneg ..) ?_
  unfold fresh
  split <;> positivity

theorem charge_eq {i : Y.st.aIdx} (h : I1RLDefs.aSupp Y i ⊆ V) (m : Y.st.aIdx → ℝ) :
    charge C ε V Y m i = aCost C ε Y m i := by
  by_cases ht : (Y.st.atom i).IsTable <;> simp [charge,tcost,fresh,aCost,h,ht]

theorem fresh_sum (hc : 0 ≤ C) (h : Atoms Y V ε) :
    ∑ i, fresh C ε V Y i ≤ 4 * V.card * C := by
  unfold fresh
  rw [← Finset.sum_filter,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (h _ fun _ hi => (Finset.mem_filter.1 hi).2) hc

section Step

variable (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List QUO2aRun.Trip)
    (tr : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : I1OpStep.TIx L bs → Bool)

local notation "Δ" => QUO2aRun.stepDataT P Z R' bs tr
local notation "X" => QUO2aRun.outR Δ cn

def Step (V : Finset (Fin L)) (C ε : ℝ) (m : Z.st.aIdx → ℝ) (m' : (X).st.aIdx → ℝ) : Prop :=
  (∀ i : {i // (Δ).asgA i = none}, |m' (.inl i)| ≤ |m i.1|) ∧
    ∀ τ : I1OpStep.TIx L bs, I1RLDefs.aSupp X (.inr τ) ⊆ V →
      |m' (.inr τ)| ≤
        (∑ i ∈ Finset.univ.filter fun i => (Δ).asgA i = some τ, aCost C ε Z m i) +
        ∑ q ∈ QFEcFrz.stockC P Z R' bs tr τ, pCost C ε Z q

theorem feed_price (hc : 0 ≤ C) (h : Pending Z V ε)
    (hf : ∀ τ : I1OpStep.TIx L bs, I1RLDefs.aSupp X (.inr τ) ⊆ V → FloorAt P Z R' bs tr cn τ) :
    ∑ τ, ∑ q ∈ feed P Z R' bs tr cn V τ, pCost C ε Z q ≤ (V.card:ℝ) * C := by
  have hd : ((Finset.univ : Finset (I1OpStep.TIx L bs)) : Set _).PairwiseDisjoint (feed P Z R' bs tr cn V) := by
    intro τ _ σ _ hne
    refine Finset.disjoint_left.2 fun q hq hq' => hne ?_
    exact Option.some_injective _ ((feed_mem P Z R' bs tr cn hq).2.2.symm.trans
      (feed_mem P Z R' bs tr cn hq').2.2)
  unfold pCost
  rw [← Finset.sum_biUnion hd,← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right (h _ ?_) hc
  intro q hq
  obtain ⟨τ,_,hq⟩ := Finset.mem_biUnion.1 hq
  obtain ⟨hs,hm,_⟩ := feed_mem P Z R' bs tr cn hq
  obtain ⟨hp,ho,_⟩ := (hf τ hs).2 q hm
  exact ⟨hp.trans hs,ho⟩

theorem table_price {m : Z.st.aIdx → ℝ} {m' : (X).st.aIdx → ℝ}
    (hc : 0 ≤ C) (he : 0 ≤ ε) (hs : Step P Z R' bs tr cn V C ε m m')
    (hf : ∀ τ : I1OpStep.TIx L bs, I1RLDefs.aSupp X (.inr τ) ⊆ V → FloorAt P Z R' bs tr cn τ) (τ : I1OpStep.TIx L bs) :
    tcost V X m' (.inr τ) ≤
      (∑ i, if (Δ).asgA i = some τ then charge C ε V Z m i else 0) +
        ∑ q ∈ feed P Z R' bs tr cn V τ, pCost C ε Z q := by
  unfold tcost
  split
  next h =>
    rw [feed,ite_eq_left h.2]
    erw [← Finset.sum_filter (fun i => (Δ).asgA i = some τ) (charge C ε V Z m)]
    refine (hs.2 τ h.2).trans ?_
    exact add_le_add (le_of_eq (Finset.sum_congr rfl fun i hi =>
      (charge_eq (((hf τ h.2).1 i (Finset.mem_filter.1 hi).2).2.trans h.2) m).symm)) le_rfl
  next =>
    exact add_nonneg (Finset.sum_nonneg fun _ _ => by split; exact charge_nn hc he ..; exact le_rfl)
      (Finset.sum_nonneg fun _ _ => by unfold pCost; positivity)

theorem cost_step {m : Z.st.aIdx → ℝ} {m' : (X).st.aIdx → ℝ}
    (hc : 0 ≤ C) (he : 0 ≤ ε) (hs : Step P Z R' bs tr cn V C ε m m')
    (hw : After Z V ε)
    (hf : ∀ τ : I1OpStep.TIx L bs, I1RLDefs.aSupp X (.inr τ) ⊆ V → FloorAt P Z R' bs tr cn τ) :
    ∑ i, tcost V X m' i ≤ (∑ i, tcost V Z m i) + 5 * V.card * C := by
  have hcar : ∀ i : {i // (Δ).asgA i = none}, tcost V X m' (.inl i) ≤ charge C ε V Z m i.1 := by
    intro i
    unfold tcost
    split
    next hi =>
      rw [charge_eq ((QRS4C.aSupp_out_inl (cn := cn) (P := P) (tr := tr) (R' := R') i).1.trans hi.2) m]
      unfold aCost
      rw [ite_eq_left (show (Z.st.atom i.1).IsTable from hi.1)]
      exact hs.1 i
    next => exact charge_nn hc he ..
  refine (Fintype.sum_sum_type _).trans_le ?_
  refine le_trans (add_le_add (Finset.sum_le_sum fun i _ => hcar i)
    (Finset.sum_le_sum fun τ _ => table_price P Z R' bs tr cn hc he hs hf τ)) ?_
  conv_lhs => rhs; rw [Finset.sum_add_distrib]
  erw [← add_assoc,QUNv.sum_asg (Δ).asgA (charge C ε V Z m)]
  change (∑ i, (tcost V Z m i + fresh C ε V Z i)) + _ ≤ _
  rw [Finset.sum_add_distrib,add_assoc]
  exact add_le_add le_rfl ((add_le_add (fresh_sum hc hw.atoms)
    (feed_price P Z R' bs tr cn hc hw.pending hf)).trans_eq (by ring))

end Step

variable {T : QUNv.TwoRun L} {j : ℕ}

theorem table_pass {P : PX.Params} (V : Finset (Fin L)) (π : I1WPass.Prim Y.st)
    (lng : Y.st.ord.idx → Prop) (m : Y.st.aIdx → ℝ)
    (m' : (FC.cpassC P Y π lng).st.aIdx → ℝ) (h : ∀ i, m' (.inl i) = m i) :
    ∑ i, tcost V (FC.cpassC P Y π lng) m' i = ∑ i, tcost V Y m i := by
  refine (Fintype.sum_sum_type _).trans ?_
  have h0 : ∀ i : {i // i ∈ FC.short P Y.st π lng},
      tcost V (FC.cpassC P Y π lng) m' (Sum.inr i) = 0 := by
    intro i
    unfold tcost
    split
    next h => obtain ⟨_,_,he⟩ := h.1; cases he
    next => rfl
  erw [Finset.sum_eq_zero (fun i _ => h0 i),add_zero]
  exact Finset.sum_congr rfl fun i _ => by unfold tcost; rw [h i]; rfl

theorem table_bound (hc : 0 ≤ C) (he : 0 ≤ ε) (hf : LocalFloor T V j)
    (hw : ∀ k < j, After (T.zA k) V ε)
    (a : ∀ k, (T.rA k).Y.st.aIdx → ℝ) (z : ∀ k, (T.zA k).st.aIdx → ℝ)
    (h0 : ∀ i, tcost V (T.rA 0).Y (a 0) i = 0)
    (hpass : ∀ k < j, ∀ i, z k (.inl i) = a k i)
    (hstep : ∀ k < j, Step T.W.P (T.zA k) (T.reg k) (T.bs k) (T.tA k) (T.cnj k) V C ε
      (z k) (a (k+1))) :
    ∑ i, tcost V (T.rA j).Y (a j) i ≤ j * (5 * V.card * C) := by
  induction j with
  | zero => rw [Nat.cast_zero,zero_mul,Finset.sum_eq_zero (fun i _ => h0 i)]
  | succ j ih =>
    have hprev := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)) (fun i hi => hw i (Nat.lt_succ_of_lt hi))
      (fun i hi => hpass i (Nat.lt_succ_of_lt hi)) (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hp : ∑ i, tcost V (T.zA j) (z j) i = ∑ i, tcost V (T.rA j).Y (a j) i :=
      table_pass (P := T.W.P) V (T.πA j) (I1JPass.IsLongF T.W.P (T.rA j).Y.st)
        (a j) (z j) (hpass j (Nat.lt_succ_self _))
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (cost_step T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) (T.cnj j)
      hc he (hstep j (Nat.lt_succ_self _)) (hw j (Nat.lt_succ_self _))
      (hf j (Nat.lt_succ_self _))).trans (add_le_add (hp.trans_le hprev) le_rfl)

theorem charge_total (hc : 0 ≤ C) (he : 0 ≤ ε) (hw : Atoms Y V ε)
    (m : Y.st.aIdx → ℝ) (ht : ∑ i, tcost V Y m i ≤ j * (5 * V.card * C))
    (s : Finset Y.st.aIdx) (hs : ∀ i ∈ s, I1RLDefs.aSupp Y i ⊆ V) :
    ∑ i ∈ s, aCost C ε Y m i ≤ (5 * j + 4) * V.card * C := by
  refine le_trans (b := ∑ i, charge C ε V Y m i) ?_ ?_
  · refine le_trans (b := ∑ i ∈ s, charge C ε V Y m i)
      (le_of_eq (Finset.sum_congr rfl fun i hi => (charge_eq (hs i hi) m).symm)) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => charge_nn hc he m i)
  unfold charge
  rw [Finset.sum_add_distrib]
  exact (add_le_add ht (fresh_sum hc hw)).trans_eq (by ring)

end QAGauge.Budget
