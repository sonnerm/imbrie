import imbrie.QAGaugeInventory
import imbrie.QAGaugeWeightSum
import imbrie.I1RLDefs
import imbrie.QPConstExRule
import imbrie.QPConstExCI

/-! # A weighted inventory of non-table atoms and pending records

The grade sum distinguishes positive atoms, whose physical register
does not incur the residual constant, from pending records. It also
counts the bare fields and bonds at their actual locations.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW I1RLDefs QPConstEx QPConstExCI

namespace QAGauge.Budget

variable {L : ℕ} {V : Finset (Fin L)} {P : PX.Params} {ε : ℝ}
  {ω : Disorder} {X : State L}

structure AtomBank (X : State L) (V : Finset (Fin L)) (ε : ℝ) : Prop where
  bare : ∀ s : Finset X.aIdx, (∀ i ∈ s, (X.atom i).IsBare ∧ kindSupp (X.atom i).kind ⊆ V) →
    ∑ i ∈ s, |(X.atom i).weight| ≤ 3 * (V.card : ℝ)
  pos : ∀ s : Finset X.aIdx, (∀ i ∈ s, (X.atom i).IsPos ∧ kindSupp (X.atom i).kind ⊆ V) →
    ∑ i ∈ s, |(X.atom i).weight| * (16 * ε) ^ (X.atom i).grade ≤ (V.card : ℝ) * (1/5000)

def PendBank (X : State L) (V : Finset (Fin L)) (ε : ℝ) : Prop :=
  ∀ s : Finset X.pend.idx, (∀ q ∈ s, (X.pend.entry q).anchor ∈ V) →
    ∑ q ∈ s, |(X.pend.entry q).weight| * ε ^ (X.pend.entry q).grade ≤ (V.card : ℝ)

theorem atom_bank (h0 : J0 ω 0 X) (hH : GHist P ω 0 X) (hL : 0 < L)
    (hb : ∀ y p, X.Npos y p ≤ DsT ^ p)
    (hε : 0 < ε) (hs : ε ≤ δT) (hsm : 8 * (32*DsT)^2 * ε ≤ 1) :
    AtomBank X V ε := by
  constructor
  · intro s ht
    refine bare_register hL hH s fun i hi => ?_
    obtain ⟨⟨src,hk⟩,hu⟩ := ht i hi
    exact ⟨_,hk,by simpa only [hk,kindSupp] using hu⟩
  intro s ht
  let f : X.aIdx → Fin L := fun i => match (X.atom i).kind with
    | .pos _ y _ _ => y
    | _ => ⟨0,hL⟩
  obtain ⟨h1,h2⟩ := weighted_positive hε hs hsm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  refine by_site s f (fun i => (X.atom i).grade) (fun i => |(X.atom i).weight|)
    ?_ zero_le_one (zero_le_one.trans one_le_DsT) (by positivity) h1 ?_
  · intro i hi
    obtain ⟨⟨p,y,α,I,hk⟩,hu⟩ := ht i hi
    simp only [f,Atom.grade,hk]
    exact ⟨hu (by rw [hk,kindSupp]; exact Finset.mem_insert_self ..),(h0.pos _ _ _ _ _ hk).1⟩
  intro y p t hsub hf
  have ha : t ⊆ Finset.univ.filter (fun i => ∃ α I, (X.atom i).kind = .pos p y α I) := by
    intro i hi
    obtain ⟨q,z,α,I,hk⟩ := (ht i (hsub hi)).1
    have he := hf i hi
    simp only [f,hk,Atom.grade] at he
    rw [he.1,he.2] at hk
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,α,I,hk⟩
  rw [one_mul]
  refine le_trans ?_ ((PX.PW.hist_posReg_inline P ω 0 h0 hH y p).trans (hb y p))
  rw [Finset.sum_congr (s₁ := t) rfl (g := fun i => (X.atom i).weight)
    (fun i _ => abs_of_nonneg (WeakA.atom_weight_pos ω 0 h0 i).le)]
  exact Finset.sum_le_sum_of_subset_of_nonneg ha (fun i _ _ => (WeakA.atom_weight_pos ω 0 h0 i).le)

theorem pend_bank (h0 : J0 ω 0 X) (hH : GHist P ω 0 X)
    (hb : ∀ y p, X.Nres y p ≤ CresT * (32 * DsT)^p)
    (hε : 0 < ε) (hs : ε ≤ δT) :
    PendBank X V ε := by
  intro s ht
  obtain ⟨h1,h2⟩ := weighted_pending hε hs
  have hd := one_le_DsT
  refine le_trans ?_ (mul_le_of_le_one_right (Nat.cast_nonneg _) h2)
  refine by_site s (fun q => (X.pend.entry q).anchor) (fun q => (X.pend.entry q).grade)
    (fun q => |(X.pend.entry q).weight|) (fun q hq => ⟨ht q hq,(h0.pend q).2.1⟩)
    (zero_le_two.trans CresT_ge_two) (by positivity) hε.le h1 ?_
  intro y p t _ hf
  exact (pending_register h0 hH y p t hf).trans (hb y p)

end QAGauge.Budget
