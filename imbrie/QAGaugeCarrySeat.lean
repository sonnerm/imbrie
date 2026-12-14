import imbrie.QAGaugeCarryEntry
import imbrie.QAGaugeShiftStep
import imbrie.QAGaugeBirthND

/-! # Collecting the charges of a clock as a single finite set -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL Matrix PX PX.PW PX.RS
namespace QAGauge.Track

variable {L : ℕ} {Z : GState L} {P : Params} {V G : Finset (Fin L)} {p : ℕ} {x : ℤ}
  {R : PP.Reg} {bs : List QUO2aRun.Trip} {t : Fin bs.length → unitaryGroup (Config L) ℂ}
  {b : I1OpStep.TIx L bs → Prop} {τ : I1OpStep.TIx L bs}

section

variable (P : Params) (Z : GState L) (R : PP.Reg) (bs : List QUO2aRun.Trip)
  (t : Fin bs.length → unitaryGroup (Config L) ℂ) (G : Finset (Fin L)) (b : I1OpStep.TIx L bs → Prop)
local notation "g" => QUO2aRun.stepDataT P Z R bs t

def seat (τ : I1OpStep.TIx L bs) : Finset (Name Z) :=
  if b τ then
    ((assignedTo g τ).filter (fun i => (Z.st.atom i).IsPos ∧ ¬ Disjoint (I1RLDefs.kindSupp (Z.st.atom i).kind) G)).disjSum
      (QFEcFrz.stockC P Z R bs t τ)
  else ∅

def seats : Finset (Name Z) := Finset.univ.biUnion (seat P Z R bs t G b)

end

local notation "g" => QUO2aRun.stepDataT P Z R bs t

theorem seat_left {i : Z.st.aIdx} (hi : Sum.inl i ∈ seat P Z R bs t G b τ) :
    b τ ∧ (g).asgA i = some τ ∧ (Z.st.atom i).IsPos ∧ ¬ Disjoint (I1RLDefs.kindSupp (Z.st.atom i).kind) G := by
  unfold seat at hi
  split at hi
  next h =>
    obtain ⟨ha,hc⟩ := Finset.mem_filter.1 (Finset.inl_mem_disjSum.1 hi)
    exact ⟨h,(assignedTo_iff _ _ _).1 ha,hc⟩
  next => exact False.elim (Finset.notMem_empty _ hi)

theorem seat_right {q : Z.st.pend.idx} (hi : Sum.inr q ∈ seat P Z R bs t G b τ) :
    b τ ∧ (g).asgQ q = some τ := by
  unfold seat at hi
  split at hi
  next h =>
    refine ⟨h,?_⟩
    have hq := Finset.inr_mem_disjSum.1 hi
    unfold QFEcFrz.stockC at hq
    split at hq
    next h' => exact (Set.Finite.mem_toFinset h').1 hq
    next => exact False.elim (Finset.notMem_empty _ hq)
  next => exact False.elim (Finset.notMem_empty _ hi)

theorem seats_eligible (h : QULh.AsgMR P Z bs V)
    (hb : ∀ τ, b τ → clip L (I1VCompose.tS τ) ⊆ V)
    {i : Name Z} (hi : i ∈ seats P Z R bs t G b) : eligible V Z i := by
  obtain ⟨τ,_,hi⟩ := Finset.mem_biUnion.1 hi
  rcases i with i|q
  · obtain ⟨hb',ha,hp,_⟩ := seat_left hi
    have hs := hb τ hb'
    exact ⟨hp,((h.asg _ (List.get_mem _ _) τ.2 hs).atom i (assigned_A ha)).trans hs⟩
  · obtain ⟨hb',ha⟩ := seat_right hi
    have hs := hb τ hb'
    obtain ⟨hp,hn⟩ := (h.asg _ (List.get_mem _ _) τ.2 hs).pend q (assigned_Q ha)
    exact ⟨hn,hp.trans hs⟩

theorem seats_skip (G : Finset (Fin L)) (b : I1OpStep.TIx L bs → Prop) (i : Keep g) :
    oldName g i ∉ seats P Z R bs t G b := by
  intro h
  obtain ⟨τ,_,h⟩ := Finset.mem_biUnion.1 h
  rcases i with i|q
  · change Sum.inl i.1 ∈ seat P Z R bs t G b τ at h
    cases (seat_left h).2.1.symm.trans i.2
  · change Sum.inr q.1 ∈ seat P Z R bs t G b τ at h
    cases (seat_right h).2.symm.trans q.2.1

theorem seat_disjoint (P : Params) (Z : GState L) (R : PP.Reg) (bs : List QUO2aRun.Trip)
    (t : Fin bs.length → unitaryGroup (Config L) ℂ) (G : Finset (Fin L)) (b : I1OpStep.TIx L bs → Prop) :
    ((Finset.univ : Finset (I1OpStep.TIx L bs)) : Set _).PairwiseDisjoint (seat P Z R bs t G b) := by
  intro τ _ σ _ hne
  refine Finset.disjoint_left.2 ?_
  rintro (i|q) hi hj
  · exact hne (Option.some.inj ((seat_left hi).2.1.symm.trans (seat_left hj).2.1))
  · exact hne (Option.some.inj ((seat_right hi).2.symm.trans (seat_right hj).2))

end QAGauge.Track
