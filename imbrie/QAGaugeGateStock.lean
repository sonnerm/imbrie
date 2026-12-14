import imbrie.QAGaugeG6
import imbrie.QAGaugeStock
import imbrie.QAGaugeWindowRates

/-! # A uniform bound on every table read by a short split

The unweighted assignment recursion applies on a fixed current booking.
At every earlier clock the tables there are a subfamily of the
inventory on the same sites. This estimate includes untested gates.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace QAGauge.Triangle

variable {L j k n : ℕ} {T : QUNv.TwoRun L} {U : Finset (Fin L)}
  {κ : Type} {ε Wc u : ℝ} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
  {A r : ℕ → ℝ}

def stockBound (ε : ℝ) (n : ℕ) : ℝ := rawFactor QPConstEx.CresT * ε ^ (-(1 * (n:ℝ)))

def flat (Wc ε u : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ)
    (n : ℕ) (U : Finset (Fin L)) : ℝ :=
  ∑ c ∈ S, QPS2.env Wc ε u (stockBound ε n) 0 0 (QRS4C.sFloor (φ c) U) * dv c

theorem flat_nonneg (hW : 0 ≤ Wc) (hε : 0 < ε) (hd : ∀ c, 0 ≤ dv c) :
    0 ≤ flat Wc ε u S φ dv n U :=
  Finset.sum_nonneg fun c _ => mul_nonneg (QPS2.env_nonneg hW hε.le _ _ _ _) (hd c)

theorem rate_nonneg (T : QUNv.TwoRun L) (φ : κ → Fin L → ℝ)
    (hε : 0 ≤ ε) (hA : ∀ m < k, 0 ≤ A (m+1)) :
    ∀ c i, 0 ≤ (rateLedger T A r ε φ).a k c i := by
  induction k with
  | zero => exact fun _ _ => le_rfl
  | succ m ih =>
    exact QFEcFrz.ledgNext_nonneg T.W.P (T.zA m) (T.reg m) (T.bs m) (T.tA m) (T.cnj m)
      (hA m (Nat.lt_succ_self _)) hε φ _ _
      (QFEcFrz.ledgPass_nonneg (P := T.W.P) (T.πA m) (I1JPass.IsLongF T.W.P (T.rA m).Y.st) _
        (ih fun i hi => hA i (Nat.lt_succ_of_lt hi)))

structure Stock (T : QUNv.TwoRun L) (A r : ℕ → ℝ) (Wc ε u : ℝ) (φ : κ → Fin L → ℝ)
    (j n : ℕ) (U : Finset (Fin L)) : Prop where
  pos : 0 < ε
  small : ε ≤ 1
  weight : 0 ≤ Wc
  rate : 0 ≤ u
  ranges : ∀ i < j, 0 ≤ A (i+1) ∧ A (i+1) ≤ Wc ∧ u ≤ r (i+1)
  cost : ∀ k ≤ j, ∑ i, tcost U (T.rA k).Y (rawA T k) i ≤ stockBound ε n
  bounds : ∀ k ≤ j, LocalBound U Wc ε u φ (T.rA k).Y ((rateLedger T A r ε φ).a k) (rawA T k)

theorem Stock.tables (h : Stock T A r Wc ε u φ j n U) (hk : k ≤ j)
    (hd : ∀ c, 0 ≤ dv c) (s : Finset (T.rA k).Y.st.aIdx)
    (hs : ∀ i ∈ s, ((T.rA k).Y.st.atom i).IsTable ∧
      (I1RLDefs.aSupp (T.rA k).Y i).Nonempty ∧ I1RLDefs.aSupp (T.rA k).Y i ⊆ U) :
    let f := ∑ i ∈ s, ∑ c ∈ S, (rateLedger T A r ε φ).a k c i * dv c
    0 ≤ f ∧ f ≤ flat Wc ε u S φ dv n U := by
  intro f
  have ht := rate_nonneg (r := r) (k := k) (A := A) T φ h.pos.le
    (fun m hm => (h.ranges m (hm.trans_le hk)).1)
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun c _ => mul_nonneg (ht c i) (hd c),?_⟩
  unfold f flat
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro c _
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (hd c)
  rw [QFEcFrz.env_lin]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun i _ _ => tcost_nonneg U (T.rA k).Y (rawA T k) i)).trans (h.cost k hk)).trans
      (le_abs_self _)) (QPS2.env_nonneg h.weight h.pos.le _ _ _ _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨hit,hne,hsu⟩ := hs i hi
  rw [tcost,ite_eq_left ⟨hit,hsu⟩,← QFEcFrz.env_lin]
  exact (h.bounds k hk c i hsu).trans (QRS4C.env_anti h.weight h.pos.le h.small h.rate _ _
    (QRS4C.sFloor_anti (φ c) hsu (fun he => (hne.ne_empty he).elim)))

end QAGauge.Triangle
