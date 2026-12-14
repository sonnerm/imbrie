import imbrie.QAGaugeWindow
import imbrie.QAGaugeBirthND

/-! # Interior two-sample estimates through the strong step

Ordinary terms are included here because subsequent passes use them.
The input box only needs to contain the output box and the inputs of
each table supported there.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL Matrix PX PX.PW
namespace QAGauge

variable {L : ℕ} {κ : Type} {Z Z' : GState L} {W ε us : ℝ}
  {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {tb : κ → Z.st.aIdx → ℝ}
  {K U : Finset (Fin L)} {e : I1RLDefs.LocIso (QUNear.UL L) Z Z'} {σ : QRS4C.Sec}

structure Monitor (K : Finset (Fin L)) (W ε us : ℝ) (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) {Z Z' : GState L} (tb : κ → Z.st.aIdx → ℝ)
    (e : I1RLDefs.LocIso (QUNear.UL L) Z Z') : Prop extends Observe K W ε us S φ dv tb e where
  ord : ∀ i, I1RLDefs.oSupp Z i ⊆ K →
    ‖(Z'.st.ord.entry (QUNear.eoU e i)).op - (Z.st.ord.entry i).op‖ ≤
      ∑ c ∈ S, QPS2.env W ε us (Z.st.ord.entry i).weight (Z.st.ord.entry i).grade 0
        (φ c (Z.st.ord.entry i).anchor) * dv c

theorem Monitor.of_inv (hd : ∀ c, 0 ≤ dv c)
    (h : QFEcFrz.Inv W ε us S φ dv σ tb e) : Monitor K W ε us S φ dv tb e := by
  refine ⟨Observe.of_inv hd h,?_⟩
  obtain ⟨_,_,_,_,_,_,_,ho,_,_,ho',_⟩ := h
  exact fun i _ => (ho i).trans (Finset.sum_le_sum fun c hc =>
    mul_le_mul_of_nonneg_right (ho' c hc i) (hd c))

variable {P : Params} (R : PP.Reg) (bs : List QUO2aRun.Trip) (tr : Fin bs.length → unitaryGroup (Config L) ℂ)
  (cn : I1OpStep.TIx L bs → Bool)

local notation "X" => QUO2aRun.stepDataT P Z R bs tr
local notation "Sq" => QFEcFrz.stockC P Z R bs tr
local notation "nextBook" => QFEcFrz.ledgNext P Z R bs tr cn W ε us φ Sq tb

def AssignedIn (P : Params) (Z : GState L) (R : PP.Reg) (bs : List QUO2aRun.Trip)
    (tr : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : I1OpStep.TIx L bs → Bool) (K U : Finset (Fin L)) : Prop :=
  ∀ τ : I1OpStep.TIx L bs, I1RLDefs.aSupp (QUO2aRun.outR (QUO2aRun.stepDataT P Z R bs tr) cn) (.inr τ) ⊆ K →
    QULe.AsgInM P U Z (I1OpStep.tC τ) (I1OpStep.tB τ)

variable (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty)

private theorem filter_change {α : Type} {p : α → Prop} {d d' : DecidablePred p} {t t' : Fintype α} :
    @Finset.filter α p d (@Finset.univ α t) = @Finset.filter α p d' (@Finset.univ α t') := by
  rw [Subsingleton.elim d d',Subsingleton.elim t t']

theorem Observe.table (h : Observe U W ε us S φ dv tb e) (τ : (X).tIdx)
    (ha : QULe.AsgInM P U Z (I1OpStep.tC τ) (I1OpStep.tB τ)) :
    QUNv.tabB P Z R bs tr cn (fun j => ‖(Z'.st.atom (QUNear.eaU e j)).op - (Z.st.atom j).op‖)
      (fun q => ‖(Z'.st.pend.entry (QUNear.epU e hne hne' q)).op - (Z.st.pend.entry q).op‖) Sq 0 τ ≤ ∑ c ∈ S,
      QFEcFrz.aBd W ε us φ (QUO2aRun.outR X cn) nextBook c (.inr τ) * dv c := by
  have ht : ((QUO2aRun.outR X cn).st.atom (.inr τ)).IsTable :=
    ⟨_,_,(QRS4C.out_inr_kind (P := P) (Z := Z) (R' := R) (bs := bs) (tr := tr) cn τ).1⟩
  simp only [QFEcFrz.aBd_tab ht,QFEcFrz.ledgNext,QUNv.tabB,QUNv.asgB,mul_zero,ite_self,add_zero]
  change _ ≤ ∑ c ∈ S, ((∑ j ∈ Finset.univ.filter (fun j => (X).asgA j = some τ),
    QFEcFrz.aBd W ε us φ Z tb c j) + ∑ q ∈ Sq τ, QPS2.env W ε us (Z.st.pend.entry q).weight
      (Z.st.pend.entry q).grade 0 (φ c (Z.st.pend.entry q).anchor)) * dv c
  simp only [add_mul,Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum fun i hi =>
      h.atom i (ha.atom i (assigned_A (Finset.mem_filter.1 hi).2))).trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    erw [Finset.sum_mul]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    exact filter_change
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm (s := S)]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq' : (X).asgQ q = some τ := by
      unfold QFEcFrz.stockC at hq
      split at hq
      next h' => exact (Set.Finite.mem_toFinset h').1 hq
      next => exact False.elim (Finset.notMem_empty _ hq)
    exact h.pend ⟨q,Finset.subset_univ _,hne q⟩ (ha.pend q (assigned_Q hq')).1

end QAGauge
