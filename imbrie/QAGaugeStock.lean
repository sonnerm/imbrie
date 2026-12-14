import imbrie.QAGaugeMass
import imbrie.QAGaugeInventory
import imbrie.QUO2aRun
import imbrie.I1RLDefs
import imbrie.I1OpStep

/-! # A conservation estimate for the scalar table recursion

Within a fixed guard, a step can increase the mass carried by tables
by at most the weight of the old non-table atoms and of the low-grade
pending stock. Each input has at most one destination. At a pass the
table mass is unchanged.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL Matrix PX PX.PW QUO2aRun I1RLDefs I1OpStep

namespace QAGauge

variable {L : ℕ} {V : Finset (Fin L)} {C D : ℝ} {A : ℕ}

def tcost (V : Finset (Fin L)) (Y : GState L) (m : Y.st.aIdx → ℝ) (i : Y.st.aIdx) : ℝ :=
  if (Y.st.atom i).IsTable ∧ aSupp Y i ⊆ V then |m i| else 0

def ncost (V : Finset (Fin L)) (Y : GState L) (i : Y.st.aIdx) : ℝ :=
  if ¬ (Y.st.atom i).IsTable ∧ aSupp Y i ⊆ V then |(Y.st.atom i).weight| else 0

def localCost (V : Finset (Fin L)) (Y : GState L) (m : Y.st.aIdx → ℝ) (i : Y.st.aIdx) : ℝ :=
  tcost V Y m i + ncost V Y i

theorem tcost_nonneg (V : Finset (Fin L)) (Y : GState L) (m : Y.st.aIdx → ℝ) (i : Y.st.aIdx) :
    0 ≤ tcost V Y m i := by unfold tcost; split <;> simp

theorem ncost_nonneg (V : Finset (Fin L)) (Y : GState L) (i : Y.st.aIdx) :
    0 ≤ ncost V Y i := by unfold ncost; split <;> simp

theorem localCost_nonneg (V : Finset (Fin L)) (Y : GState L) (m : Y.st.aIdx → ℝ) (i : Y.st.aIdx) :
    0 ≤ localCost V Y m i := add_nonneg (tcost_nonneg ..) (ncost_nonneg ..)

theorem localCost_eq {Y : GState L} {i : Y.st.aIdx} (h : aSupp Y i ⊆ V) (m : Y.st.aIdx → ℝ) :
    localCost V Y m i = if (Y.st.atom i).IsTable then |m i| else |(Y.st.atom i).weight| := by
  by_cases ht : (Y.st.atom i).IsTable <;> simp [localCost,tcost,ncost,h,ht]

theorem ncost_sum {Y Z : GState L} (h : Inventory Z.st V A C D) (E : LocIso V Y Z) :
    ∑ i, ncost V Y i ≤ 3 * (V.card : ℝ) + cohort V A C D := by
  unfold ncost
  rw [← Finset.sum_filter]
  exact h.atoms_local E _ fun _ hi => (Finset.mem_filter.1 hi).2

theorem tcost_pass {Y : GState L} {P : PX.Params} (V : Finset (Fin L)) (π : I1WPass.Prim Y.st)
    (lng : Y.st.ord.idx → Prop) (m : Y.st.aIdx → ℝ) :
    ∑ i, tcost V (FC.cpassC P Y π lng) (rawPass (P := P) π lng m) i = ∑ i, tcost V Y m i := by
  refine (Fintype.sum_sum_type _).trans ?_
  have h0 : ∀ i : {i // i ∈ FC.short P Y.st π lng},
      tcost V (FC.cpassC P Y π lng) (rawPass (P := P) π lng m) (Sum.inr i) = 0 := by
    intro i
    unfold tcost
    split
    · exact abs_zero
    · rfl
  erw [Finset.sum_eq_zero (fun i _ => h0 i),add_zero]
  rfl

section Step

variable (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)
    (tr : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool)

def feed (V : Finset (Fin L)) (τ : TIx L bs) : Finset Z.st.pend.idx :=
  if aSupp (outR (stepDataT P Z R' bs tr) cn) (Sum.inr τ) ⊆ V then QFEcFrz.stockC P Z R' bs tr τ else ∅

theorem feed_mem {τ : TIx L bs} {q : Z.st.pend.idx} (hq : q ∈ feed P Z R' bs tr cn V τ) :
    aSupp (outR (stepDataT P Z R' bs tr) cn) (Sum.inr τ) ⊆ V ∧ q ∈ QFEcFrz.stockC P Z R' bs tr τ ∧
      (stepDataT P Z R' bs tr).asgQ q = some τ := by
  unfold feed at hq
  split at hq
  next h =>
    refine ⟨h,hq,?_⟩
    unfold QFEcFrz.stockC at hq
    split at hq
    next h' => exact (Set.Finite.mem_toFinset h').1 hq
    next => exact False.elim (Finset.notMem_empty _ hq)
  next => exact False.elim (Finset.notMem_empty _ hq)

theorem feed_sum {Z' : GState L} (h : Inventory Z'.st V A C D) (E : LocIso V Z Z')
    (hA : P.b Z.st.k ≤ A)
    (hf : ∀ τ : TIx L bs, aSupp (outR (stepDataT P Z R' bs tr) cn) (Sum.inr τ) ⊆ V →
      FloorAt P Z R' bs tr cn τ) :
    ∑ τ, ∑ q ∈ feed P Z R' bs tr cn V τ, |(Z.st.pend.entry q).weight| ≤ cohort V A C D := by
  have hd : ((Finset.univ : Finset (TIx L bs)) : Set _).PairwiseDisjoint (feed P Z R' bs tr cn V) := by
    intro τ _ σ _ hne
    refine Finset.disjoint_left.2 fun q hq hq' => hne ?_
    exact Option.some_injective _ ((feed_mem P Z R' bs tr cn hq).2.2.symm.trans
      (feed_mem P Z R' bs tr cn hq').2.2)
  rw [← Finset.sum_biUnion hd]
  refine h.pending_local E _ ?_
  intro q hq
  obtain ⟨τ,_,hq⟩ := Finset.mem_biUnion.1 hq
  obtain ⟨hs,hm,_⟩ := feed_mem P Z R' bs tr cn hq
  obtain ⟨hp,ho,hg⟩ := (hf τ hs).2 q hm
  exact ⟨hp.trans hs,ho,hg.trans_le hA⟩

theorem tcost_new (m : Z.st.aIdx → ℝ)
    (hf : ∀ τ : TIx L bs, aSupp (outR (stepDataT P Z R' bs tr) cn) (Sum.inr τ) ⊆ V →
      FloorAt P Z R' bs tr cn τ) (τ : TIx L bs) :
    tcost V (outR (stepDataT P Z R' bs tr) cn) (rawNext P Z R' bs tr cn m) (Sum.inr τ) ≤
      (∑ i, if (stepDataT P Z R' bs tr).asgA i = some τ then localCost V Z m i else 0) +
        ∑ q ∈ feed P Z R' bs tr cn V τ, |(Z.st.pend.entry q).weight| := by
  unfold tcost
  split
  next h =>
    have hn : 0 ≤ mass P Z R' bs tr τ m := add_nonneg
      (Finset.sum_nonneg fun _ _ => by split <;> exact abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    change |mass P Z R' bs tr τ m| ≤ _
    rw [abs_of_nonneg hn,mass,feed,ite_eq_left h.2]
    erw [← Finset.sum_filter (fun i => (stepDataT P Z R' bs tr).asgA i = some τ) (localCost V Z m)]
    refine le_of_eq (congrArg (· + _) (Finset.sum_congr ?_ ?_))
    · ext i; simp only [Finset.mem_filter]
    intro i hi
    exact (localCost_eq (((hf τ h.2).1 i (Finset.mem_filter.1 hi).2).2.trans h.2) m).symm
  next =>
    exact add_nonneg (Finset.sum_nonneg fun _ _ => by split; exact localCost_nonneg ..; exact le_rfl)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem tcost_step (m : Z.st.aIdx → ℝ)
    {Z' : GState L} (h : Inventory Z'.st V A C D) (E : LocIso V Z Z') (hA : P.b Z.st.k ≤ A)
    (hf : ∀ τ : TIx L bs, aSupp (outR (stepDataT P Z R' bs tr) cn) (Sum.inr τ) ⊆ V →
      FloorAt P Z R' bs tr cn τ) :
    ∑ i, tcost V (outR (stepDataT P Z R' bs tr) cn) (rawNext P Z R' bs tr cn m) i ≤
      (∑ i, tcost V Z m i) + (3 * (V.card : ℝ) + 2 * cohort V A C D) := by
  have hcar : ∀ i : {i // (stepDataT P Z R' bs tr).asgA i = none},
      tcost V (outR (stepDataT P Z R' bs tr) cn) (rawNext P Z R' bs tr cn m) (Sum.inl i) ≤
        localCost V Z m i.1 := by
    intro i
    unfold tcost
    split
    next hi =>
      rw [localCost_eq ((QRS4C.aSupp_out_inl (cn := cn) (P := P) (tr := tr) (R' := R') i).1.trans hi.2),
        ite_eq_left (show (Z.st.atom i.1).IsTable from hi.1)]
      exact le_rfl
    next => exact localCost_nonneg ..
  refine (Fintype.sum_sum_type _).trans_le ?_
  refine le_trans (add_le_add (Finset.sum_le_sum (fun i _ => hcar i))
    (Finset.sum_le_sum fun τ _ => tcost_new P Z R' bs tr cn m hf τ)) ?_
  conv_lhs => rhs; rw [Finset.sum_add_distrib]
  erw [← add_assoc,QUNv.sum_asg (stepDataT P Z R' bs tr).asgA (localCost V Z m)]
  change (∑ i, (tcost V Z m i + ncost V Z i)) + _ ≤ _
  rw [Finset.sum_add_distrib,add_assoc]
  exact add_le_add le_rfl ((add_le_add (ncost_sum h E) (feed_sum P Z R' bs tr cn h E hA hf)).trans_eq
    (by ring))

end Step

theorem raw_cost {t : QUNv.TwoRun L} {N : ℕ} (hf : LocalFloor t V N)
    (hp : ∀ m < N, t.W.P.b (t.zA m).st.k ≤ A ∧
      ∃ Z : GState L, Inventory Z.st V A C D ∧ Nonempty (LocIso V (t.zA m) Z)) :
    ∑ i, tcost V (t.rA N).Y (rawA t N) i ≤
      N * (3 * (V.card : ℝ) + 2 * cohort V A C D) := by
  induction N with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact le_of_eq (Finset.sum_eq_zero fun i _ => by simp [tcost,rawA])
  | succ m ih =>
    obtain ⟨hA,Z,hZ,⟨E⟩⟩ := hp m (Nat.lt_succ_self _)
    have hprev := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)) (fun i hi => hp i (Nat.lt_succ_of_lt hi))
    have hpass : ∑ i, tcost V (t.zA m) (rawZ t m) i = ∑ i, tcost V (t.rA m).Y (rawA t m) i :=
      tcost_pass (P := t.W.P) V (t.πA m) (I1JPass.IsLongF t.W.P (t.rA m).Y.st) (rawA t m)
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (tcost_step t.W.P (t.zA m) (t.reg m) (t.bs m) (t.tA m) (t.cnj m)
      (rawZ t m) hZ E hA (hf m (Nat.lt_succ_self _))).trans
      (add_le_add (hpass.trans_le hprev) le_rfl)

end QAGauge
