import imbrie.I1RLDefs
import imbrie.QAGaugeWeightAbs
import imbrie.QAGaugeWindowStep

/-! # Uniform bounds for the change in a single seed or connector -/

set_option autoImplicit false
noncomputable section
open scoped Classical NNReal Matrix.Norms.L2Operator
open PX.PW I1RLDefs

namespace QAGauge.Budget

variable {κ : Type} {L : ℕ} {Y Y' : GState L} {K : Finset (Fin L)} {ε W : ℝ}
  {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
  {tb : κ → Y.st.aIdx → ℝ} {E : LocIso (QUNear.UL L) Y Y'} {ρ : ℝ≥0} {n : ℕ}

theorem Spatial.ord (h : Spatial ε S φ dv) (hW : 0 ≤ W) (hd : ∀ c, 0 ≤ dv c)
    (hε : 0 < ε) (hu : ε ≤ 1) (hp : ε ≤ QPConstEx.ePre ρ) (hn : 20 ≤ n)
    (hm : Monitor K W ε 157 S φ dv tb E)
    (i : Y.st.ord.idx) (hi : oSupp Y i ⊆ K) (hg : (Y.st.ord.entry i).grade ≤ 2*n) :
    ‖(Y'.st.ord.entry (QUNear.eoU E i)).op - (Y.st.ord.entry i).op‖ ≤
      |(Y.st.ord.entry i).weight| * ε ^ (157 * ((Y.st.ord.entry i).grade:ℝ)) *
        W * ε ^ (-(n:ℝ)/100) := by
  refine (hm.ord i hi).trans (h.high (V := {(Y.st.ord.entry i).anchor})
    hW hd hε hu hp hn hg (by rw [Finset.card_singleton]; omega) ?_)
  exact fun _ => ⟨_,Finset.mem_singleton_self _,rfl⟩

theorem Spatial.connector (h : Spatial ε S φ dv) (hW : 0 ≤ W) (hd : ∀ c, 0 ≤ dv c)
    (hε : 0 < ε) (hu : ε ≤ 1) (hp : ε ≤ QPConstEx.ePre ρ) (hn : 20 ≤ n)
    (hm : Monitor K W ε 157 S φ dv tb E)
    (i : Y.st.aIdx) (hi : aSupp Y i ⊆ K) (hp' : (Y.st.atom i).IsPos)
    (hg : (Y.st.atom i).grade ≤ 2*n) (hc : (aSupp Y i).card ≤ 10000*n) :
    ‖(Y'.st.atom (QUNear.eaU E i)).op - (Y.st.atom i).op‖ ≤
      |(Y.st.atom i).weight| * ε ^ (157 * ((Y.st.atom i).grade:ℝ)) *
        W * ε ^ (-(n:ℝ)/100) := by
  obtain ⟨p,s,α,I,hk⟩ := hp'
  have hne : (aSupp Y i).Nonempty := by
    refine ⟨s,Finset.mem_union.2 (Or.inr ?_)⟩
    rw [hk,kindSupp]
    exact Finset.mem_insert_self ..
  have hnt : ¬ (Y.st.atom i).IsTable := by rintro ⟨_,_,he⟩; rw [hk] at he; cases he
  refine (hm.atom i hi).trans ?_
  simp only [QFEcFrz.aBd_ntab hnt]
  exact h.high hW hd hε hu hp hn hg hc (floor_witness φ hne (Finset.Subset.refl _))

end QAGauge.Budget
