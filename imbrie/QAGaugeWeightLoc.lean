import imbrie.QAGaugeWeightBox
import imbrie.I1RLDefs

/-! # Pulling back the weighted inventory to a frozen chain -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX PX.PW I1RLDefs

namespace QAGauge.Budget

variable {L : ℕ} {U : Finset (Fin L)} {Y Z : GState L} {ε : ℝ}

def Atoms (Y : GState L) (U : Finset (Fin L)) (ε : ℝ) : Prop :=
  ∀ s : Finset Y.st.aIdx, (∀ i ∈ s, ¬ (Y.st.atom i).IsTable ∧ aSupp Y i ⊆ U) →
    ∑ i ∈ s, |(Y.st.atom i).weight| * (16 * ε) ^ (Y.st.atom i).grade ≤ 4 * (U.card : ℝ)

def Pending (Y : GState L) (U : Finset (Fin L)) (ε : ℝ) : Prop :=
  ∀ s : Finset Y.st.pend.idx, (∀ q ∈ s, pSupp Y q ⊆ U ∧ (Y.ori q).I.Nonempty) →
    ∑ q ∈ s, |(Y.st.pend.entry q).weight| * ε ^ (Y.st.pend.entry q).grade ≤ (U.card : ℝ)

def Positive (Y : GState L) (U : Finset (Fin L)) (ε : ℝ) : Prop :=
  ∀ s : Finset Y.st.aIdx, (∀ i ∈ s, (Y.st.atom i).IsPos ∧ aSupp Y i ⊆ U) →
    ∑ i ∈ s, |(Y.st.atom i).weight| * (16 * ε) ^ (Y.st.atom i).grade ≤ U.card * (1/5000:ℝ)

theorem AtomBank.sum {X : State L} (h : AtomBank X U ε)
    (s : Finset X.aIdx) (hs : ∀ i ∈ s, ¬ (X.atom i).IsTable ∧ kindSupp (X.atom i).kind ⊆ U) :
    ∑ i ∈ s, |(X.atom i).weight| * (16 * ε) ^ (X.atom i).grade ≤ 4 * (U.card : ℝ) := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => (X.atom i).IsBare)]
  refine le_trans (b := 3 * (U.card:ℝ) + U.card * (1/5000:ℝ)) (add_le_add ?_ ?_) ?_
  · refine le_trans ?_ (h.bare _ fun i hi => ⟨(Finset.mem_filter.1 hi).2,(hs i (Finset.mem_filter.1 hi).1).2⟩)
    exact le_of_eq (Finset.sum_congr rfl fun i hi => by
      obtain ⟨src,hk⟩ := (Finset.mem_filter.1 hi).2
      simp only [Atom.grade,hk,pow_zero,mul_one])
  · apply h.pos
    intro i hi
    obtain ⟨hi,hb⟩ := Finset.mem_filter.1 hi
    refine ⟨?_,(hs i hi).2⟩
    cases hk : (X.atom i).kind with
    | bare src => exact (hb ⟨_,hk⟩).elim
    | table K r => exact ((hs i hi).1 ⟨_,_,hk⟩).elim
    | pos p y α I => exact ⟨_,_,_,_,hk⟩
  linarith only [Nat.cast_nonneg (α := ℝ) U.card]

theorem AtomBank.localize (h : AtomBank Z.st U ε) (E : LocIso U Y Z) :
    Atoms Y U ε ∧ Positive Y U ε := by
  constructor
  · intro s hs
    let a : s → ASub U Y := fun i => ⟨i.1,(hs _ i.2).2⟩
    let f : s → Z.st.aIdx := fun i => (E.ea (a i)).1
    have hinj : Function.Injective f := fun i j he => Subtype.ext (congrArg (fun z : ASub U Y => z.1)
      (E.ea.injective (Subtype.ext he) : a i = a j))
    have hk : ∀ i, (Z.st.atom (f i)).kind = (Y.st.atom i.1).kind := by
      intro i
      have he : I1ZDefs.eraseρ (Z.st.atom (f i)).kind = I1ZDefs.eraseρ (Y.st.atom i.1).kind :=
        E.ea_kind (a i)
      cases h1 : (Y.st.atom i.1).kind with
      | table K r => exact ((hs _ i.2).1 ⟨_,_,h1⟩).elim
      | _ =>
        cases h2 : (Z.st.atom (f i)).kind <;> rw [h1,h2] at he <;> simp [I1ZDefs.eraseρ] at he ⊢
        exact he
    refine le_trans ?_ (h.sum (Finset.univ.image f) ?_)
    · rw [Finset.sum_image hinj.injOn,← Finset.sum_coe_sort s]
      exact le_of_eq (Finset.sum_congr rfl fun i _ => by simp only [Atom.weight,Atom.grade,hk])
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 hz
    rw [show (Z.st.atom (f i)).IsTable = (Y.st.atom i.1).IsTable from by simp only [Atom.IsTable,hk],hk]
    exact ⟨(hs _ i.2).1,Finset.subset_union_right.trans (hs _ i.2).2⟩
  intro s hs
  let a : s → ASub U Y := fun i => ⟨i.1,(hs _ i.2).2⟩
  let f : s → Z.st.aIdx := fun i => (E.ea (a i)).1
  have hinj : Function.Injective f := fun i j he => Subtype.ext (congrArg (fun z : ASub U Y => z.1)
    (E.ea.injective (Subtype.ext he) : a i = a j))
  have hk : ∀ i, (Z.st.atom (f i)).kind = (Y.st.atom i.1).kind := by
    intro i
    have he : I1ZDefs.eraseρ (Z.st.atom (f i)).kind = I1ZDefs.eraseρ (Y.st.atom i.1).kind :=
      E.ea_kind (a i)
    cases h1 : (Y.st.atom i.1).kind with
    | table K r =>
      obtain ⟨_,_,_,_,hp⟩ := (hs _ i.2).1
      rw [h1] at hp
      contradiction
    | _ =>
      cases h2 : (Z.st.atom (f i)).kind <;> rw [h1,h2] at he <;> simp [I1ZDefs.eraseρ] at he ⊢
      exact he
  refine le_trans ?_ (h.pos (Finset.univ.image f) ?_)
  · rw [Finset.sum_image hinj.injOn,← Finset.sum_coe_sort s]
    exact le_of_eq (Finset.sum_congr rfl fun i _ => by simp only [Atom.weight,Atom.grade,hk])
  intro z hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 hz
  rw [show (Z.st.atom (f i)).IsPos = (Y.st.atom i.1).IsPos from by simp only [Atom.IsPos,hk],hk]
  exact ⟨(hs _ i.2).1,Finset.subset_union_right.trans (hs _ i.2).2⟩

theorem pending_local (h : PendBank Z.st U ε) (E : LocIso U Y Z) : Pending Y U ε := by
  intro s hs
  let a : s → PSub U Y := fun i => ⟨i.1,(hs _ i.2).1,(hs _ i.2).2⟩
  let f : s → Z.st.pend.idx := fun i => (E.ep (a i)).1
  have hinj : Function.Injective f := fun i j he => Subtype.ext (congrArg (fun z : PSub U Y => z.1)
    (E.ep.injective (Subtype.ext he) : a i = a j))
  refine le_trans ?_ (h (Finset.univ.image f) ?_)
  · rw [Finset.sum_image hinj.injOn,← Finset.sum_coe_sort s]
    exact le_of_eq (Finset.sum_congr rfl fun i _ => by unfold f; rw [E.ep_weight,E.ep_grade])
  intro z hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 hz
  unfold f
  rw [E.ep_anchor]
  exact (hs _ i.2).1 (anchor_mem_pSupp Y _)

end QAGauge.Budget
