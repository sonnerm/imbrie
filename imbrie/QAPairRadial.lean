import imbrie.QAPairBoundary
import imbrie.QAPairBox
import imbrie.QAPairInsert

/-! # Prefix estimates with a common positive dilation on physical collar channels -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel ImbrieModel.SLPolar

namespace QAPair
variable {e : CD.Key} {r : QPT1Price.RowKey} {x y z : QPT1Price.coords e → ℝ} {k : QPT1Price.coords e}
  {S : Finset (QPT1Price.coords e)} {F : QPRun.RuleFam} {γ W ε us : ℝ} {L : ℕ}
  {φ : QPT1Price.coords e → Fin L → ℝ} {σ : QRS4C.Sec}

variable {Crec : QRPC.ConstRec} {P : DisorderLaw}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "ε₀" => QPConstEx.epsOf γ

theorem pref_side (hγ : (F₀).InRange γ)
    (hc : Side x y) (hx : x ∈ QPDR.Prod (QPDRA.Ar ((F₀).n γ).τ0 e r))
    (hy : y ∈ QPDR.Prod (QPDRA.Ar ((F₀).n γ).τ0 e r))
    (hoff : ∀ j, j ∉ S → x j = y j)
    (hφ : ∀ j ∈ S, ∀ i, φ j i ≤ |(((i.val : ℤ) - j.1.1 : ℤ) : ℝ)|) :
    QFEtStart.PrefTwo F₀ γ L e r 2 ε₀ 159 S φ (QAJet.prefixSec ε₀) x y := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    by_cases ht : ∀ j ∈ S, j.1.1 = CD.lo e
    · exact boundary hγ L ⟨ht,hoff⟩ hc hx hy φ hφ
    push Not at ht
    obtain ⟨k,hk,hkn⟩ := ht
    let z := Function.update x k (y k)
    have hz : z k = y k := Function.update_self _ _ _
    have he : ∀ j, j ≠ k → z j = x j := fun _ hj => Function.update_of_ne hj _ _
    have hm : z ∈ QPDR.Prod (QPDRA.Ar ((F₀).n γ).τ0 e r) := by
      intro j
      by_cases hj : j = k
      · subst j; rw [hz]; exact hy k
      · rw [he j hj]; exact hx j
    have hn : ∀ j ∈ S.erase k, z j = x j := fun j hj => he j (Finset.mem_erase.mp hj).1
    have hs : Side z y := by
      intro h0
      obtain ⟨t,ht,hv⟩ := hc h0
      refine ⟨t,ht,fun j hj => ?_⟩
      rw [he j (by rintro rfl; contradiction)]
      exact hv j hj
    have hb : ∀ j, j ∉ S.erase k → z j = y j := by
      intro j hj
      by_cases hjk : j = k
      · subst j; exact hz
      · exact (he j hjk).trans (hoff j fun h => hj (Finset.mem_erase.mpr ⟨hjk,h⟩))
    have hf := ih (S.erase k) (Finset.erase_ssubset hk) hs hm hb
      (fun j hj => hφ j (Finset.mem_of_mem_erase hj))
    rw [← Finset.insert_erase hk]
    exact combine (Finset.notMem_erase _ _) hz hn
      (single hγ L (fun j hj => (he j hj).symm) hkn hx hm φ (hφ k hk)) hf

def Together (S : Finset (QPT1Price.coords e)) : Prop :=
  0 ≤ CD.lo e → ∀ k ∈ S, k.1.1 = CD.lo e → ∀ j : QPT1Price.coords e, j.1.1 = CD.lo e → j ∈ S

theorem Together.side (hc : Together S) {u : ℝ} (hu : 0 < u) : Side x (dil S u x) := by
  intro h0
  by_cases h : ∃ k ∈ S, k.1.1 = CD.lo e
  · obtain ⟨k,hk,hkn⟩ := h
    exact ⟨u, hu, fun j hj => by simp [dil, hc h0 k hk hkn j hj]⟩
  · refine ⟨1, one_pos, fun j hj => ?_⟩
    have hn : j ∉ S := fun he => h ⟨j,he,hj⟩
    simp [dil, hn]

theorem pref_radial (hγ : (F₀).InRange γ)
    (hc : Together S) (hx : x ∈ QPDR.Prod (QPDRA.Ar ((F₀).n γ).τ0 e r))
    {u : ℝ} (hu : 0 < u) (hy : dil S u x ∈ QPDR.Prod (QPDRA.Ar ((F₀).n γ).τ0 e r))
    (hφ : ∀ j ∈ S, ∀ i, φ j i ≤ |(((i.val : ℤ) - j.1.1 : ℤ) : ℝ)|) :
    QFEtStart.PrefTwo F₀ γ L e r 2 ε₀ 159 S φ (QAJet.prefixSec ε₀) x (dil S u x) :=
  pref_side hγ (hc.side hu) hx hy (fun j hj => by simp [dil, hj]) hφ

end QAPair
