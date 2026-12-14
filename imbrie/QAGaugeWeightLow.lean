import imbrie.QAGaugeWeightCost
import imbrie.QAGaugeWeightAbs
import imbrie.QAGaugeWeightVariation
import imbrie.I1RLDefs
import imbrie.QFEcFrz

/-! # Absolute price of a layer, using the lower rate monitor -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL Matrix PX.PW I1RLDefs QFEcFrz

namespace QAGauge.Budget

variable {κ : Type} {L n j : ℕ} {V : Finset (Fin L)} {T : QUNv.TwoRun L} {Y : GState L}
  {ε W Wc w : ℝ} {p : ℕ} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv d : κ → ℝ}
  {A : ℕ → ℝ}

def lowFactor (Wc : ℝ) (V : Finset (Fin L)) : ℝ := Wc * (V.card * 2400000000)
def integral (S : Finset κ) (dv : κ → ℝ) (Y : GState L) (tb : κ → Y.st.aIdx → ℝ) (i : Y.st.aIdx) :=
  ∑ c ∈ S, tb c i * dv c

theorem Spatial.low (h : Spatial ε S φ dv) (hW : 0 ≤ W) (hWc : W ≤ Wc)
    (hd : ∀ c, 0 ≤ dv c) (he : 0 < ε) (hu : ε ≤ 1) (hv : ∀ c, ∃ s ∈ V, d c = φ c s) :
    ∑ c ∈ S, QPS2.env W ε 150 w p 0 (d c) * dv c ≤
      |w| * ε ^ p * lowFactor Wc V := by
  refine (h.envelope hW hd he hu hv (a := p) ?_).trans ?_
  · intro c
    have h₁ : (p:ℝ) ≤ max (max (p:ℝ) 0) (d c) := (le_max_left _ _).trans (le_max_left _ _)
    have h₂ := le_max_right (max (p:ℝ) 0) (d c)
    linarith only [h₁,h₂,Nat.cast_nonneg (α := ℝ) p]
  rw [Real.rpow_natCast]
  unfold lowFactor
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hWc (by positivity : 0 ≤ V.card * (2400000000:ℝ))) (by positivity))
  exact le_of_eq (by ring)

theorem Spatial.atom (h : Spatial ε S φ dv) (hW : 0 ≤ W) (hWc : W ≤ Wc)
    (hd : ∀ c, 0 ≤ dv c) (he : 0 < ε) (hu : ε ≤ 1) (tb : κ → Y.st.aIdx → ℝ)
    (i : Y.st.aIdx) (hi : (aSupp Y i).Nonempty) (hs : aSupp Y i ⊆ V) :
    ∑ c ∈ S, aBd W ε 150 φ Y tb c i * dv c ≤
      aCost (lowFactor Wc V) ε Y (integral S dv Y tb) i := by
  unfold aCost
  split
  next ht =>
    simp only [aBd_tab ht]
    exact le_abs_self _
  next ht =>
    simp only [aBd_ntab ht]
    refine (h.low hW hWc hd he hu (floor_witness φ hi hs)).trans ?_
    have hc := hW.trans hWc
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ he.le (by linarith : ε ≤ 16 * ε) _) (abs_nonneg _)) (by unfold lowFactor; positivity)

section Step

variable (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List QUO2aRun.Trip)
    (tr : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : I1OpStep.TIx L bs → Bool)
local notation "Δ" => QUO2aRun.stepDataT P Z R' bs tr
local notation "X" => QUO2aRun.outR Δ cn
local notation "Sq" => stockC P Z R' bs tr

theorem Spatial.step (h : Spatial ε S φ dv) (hW : 0 ≤ W) (hWc : W ≤ Wc)
    (hd : ∀ c, 0 ≤ dv c) (he : 0 < ε) (hu : ε ≤ 1)
    {tb : κ → Z.st.aIdx → ℝ} (hb : ∀ c i, 0 ≤ tb c i)
    (hf : ∀ τ : I1OpStep.TIx L bs, aSupp X (.inr τ) ⊆ V → FloorAt P Z R' bs tr cn τ) :
    Step P Z R' bs tr cn V (lowFactor Wc V) ε (integral S dv Z tb)
      (integral S dv X (ledgNext P Z R' bs tr cn W ε 150 φ Sq tb)) := by
  refine ⟨fun _ => le_rfl,?_⟩
  intro τ hτ
  have h0 : 0 ≤ integral S dv X (ledgNext P Z R' bs tr cn W ε 150 φ Sq tb) (.inr τ) :=
    Finset.sum_nonneg fun c _ => mul_nonneg (ledgNext_nonneg P Z R' bs tr cn hW he.le φ Sq tb hb c _) (hd c)
  rw [abs_of_nonneg h0]
  let F : Finset Z.st.aIdx := Finset.univ.filter (fun i : Z.st.aIdx => (Δ).asgA i = some τ)
  have hh : ∀ c, ledgNext P Z R' bs tr cn W ε 150 φ Sq tb c (.inr τ) =
      (∑ i ∈ F, aBd W ε 150 φ Z tb c i) +
        ∑ q ∈ Sq τ, QPS2.env W ε 150 (Z.st.pend.entry q).weight
          (Z.st.pend.entry q).grade 0 (φ c (Z.st.pend.entry q).anchor) := by
    intro c
    unfold ledgNext
    refine congrArg₂ (· + ·) ?_ rfl
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp only [F,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _,h⟩,fun h => (Finset.mem_filter.1 h).2⟩
  unfold integral
  simp only [hh,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hne,hs⟩ := (hf τ hτ).1 i (Finset.mem_filter.1 hi).2
    exact h.atom hW hWc hd he hu tb i hne (hs.trans hτ)
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun q hq => h.low hW hWc hd he hu fun c =>
    ⟨_,hτ (((hf τ hτ).2 q hq).1 (anchor_mem_pSupp Z q)),rfl⟩

end Step

theorem Layer.low (h : Layer T j n V ε)
    (hsp : Spatial ε S φ dv) (he : 0 < ε) (hu : ε ≤ 1)
    (hd : ∀ c, 0 ≤ dv c) (hA : ∀ i ≤ j, 0 ≤ A i ∧ A i ≤ Wc)
    (hw : ∀ k < j, After (T.zA k) V ε)
    (s : Finset (T.rA j).Y.st.aIdx)
    (hs : ∀ i ∈ s, (aSupp (T.rA j).Y i).Nonempty ∧ aSupp (T.rA j).Y i ⊆ V) :
    ∑ i ∈ s, ∑ c ∈ S, aBd (A j) ε 150 φ (T.rA j).Y
      ((rateLedger T A (fun _ => 150) ε φ).a j) c i * dv c ≤
      (5 * j + 4) * V.card * lowFactor Wc V := by
  let Λ := rateLedger T A (fun _ => 150) ε φ
  let a := fun k => integral S dv (T.rA k).Y (Λ.a k)
  let z := fun k => integral S dv (T.zA k) (Λ.z k)
  obtain ⟨h0,h1⟩ := hA j le_rfl
  have hwc := h0.trans h1
  have hc : 0 ≤ lowFactor Wc V := by unfold lowFactor; positivity
  have ht : ∑ i, tcost V (T.rA j).Y (a j) i ≤ j * (5 * V.card * lowFactor Wc V) := by
    refine table_bound hc he.le h.floors hw a z ?_ (fun _ _ _ => rfl) ?_
    · intro i
      have h₀ : a 0 i = ∑ c ∈ S, (0:ℝ) * dv c := rfl
      simp [tcost,h₀]
    intro k hk
    obtain ⟨hw,hw'⟩ := hA (k+1) hk
    have ht : ∀ c i, 0 ≤ Λ.z k c i :=
      ledgPass_nonneg (P := T.W.P) (T.πA k) (I1JPass.IsLongF T.W.P (T.rA k).Y.st) _
        (Triangle.rate_nonneg (r := fun _ => 150) T φ he.le (fun i hi => (hA _ (Nat.le_trans hi hk.le)).1))
    exact Spatial.step T.W.P (T.zA k) (T.reg k) (T.bs k) (T.tA k) (T.cnj k)
      hsp hw hw' hd he hu ht (h.floors k hk)
  exact (Finset.sum_le_sum fun i hi => hsp.atom h0 h1 hd he hu (Λ.a j) i (hs i hi).1 (hs i hi).2).trans
    (charge_total hc he.le h.now.atoms (a j) ht s (fun i hi => (hs i hi).2))

end QAGauge.Budget
