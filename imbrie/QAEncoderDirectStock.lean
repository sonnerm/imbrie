import imbrie.QAEncoderDirectInputs
import imbrie.QFEcHr

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel
namespace QAAligned

variable {ρ : QPFRow.FormalRow} {x y : ρ.κ → ℝ} {j : ℕ}
local notation "T" => pair ρ x y

variable {e : CD.Key} {P : DisorderLaw} {ε : ℝ}

variable {A u : ℕ → ℝ} {S : Finset ρ.κ} {φ : ρ.κ → Fin ρ.L → ℝ}
local notation "N₀" => ρ.clock
local notation "V₀" => QAGauge.afterZone ρ.L e j

theorem Setup.guard_floors (h : Setup ρ e P ε x y) (hj : j < N₀) {D : Finset (Fin ρ.L)}
    (hd : D ⊆ V₀) :
    QAGauge.LocalFloor T D (j+1) := by
  intro m hm τ hτ
  have hk : m < N₀ := (Nat.le_of_lt_succ hm).trans_lt hj
  have hsub : V₀ ⊆ QAGauge.afterZone ρ.L e m := by
    rcases (Nat.le_of_lt_succ hm).eq_or_lt with ha|ha
    · rw [ha]
    exact (QAGauge.after_post e j).trans ((post_sub _ _ j).trans
      ((inner_anti _ _ ha).trans (next_after e m)))
  have ht := (h.table hk τ).symm.subset.trans (hτ.trans (hd.trans hsub))
  exact QAGauge.floorAt (T).W.P ((T).zA m) ((T).reg m) ((T).bs m) ((T).tA m) ((T).cnj m) τ
    (pair_cell h.rx hk y τ) ((h.asg m hk).asg _ (List.get_mem _ τ.1) τ.2 ht)

theorem Setup.guard_stock (h : Setup ρ e P ε x y)
    (he : 0 < ε) (hle : ε ≤ 1) (hsm : 8 * (32*QPConstExCI.DsT)^2 * ε ≤ 1)
    (hj : j < N₀) {D : Finset (Fin ρ.L)}
    (hd : D ⊆ V₀) (hn : D.Nonempty) (hsize : D.card ≤ 216 * QPConstEx.aT (j+1))
    (hA : ∀ m ≤ j, 1 ≤ A (m+1)) (ha : Monotone A)
    (hu : ∀ m ≤ j, 93 ≤ u (m+1)) (hu' : Antitone u) (φ : ρ.κ → Fin ρ.L → ℝ) :
    QAGauge.Triangle.Stock T A u (A (j+1)) ε (u (j+1)) φ (j+1) (QPConstEx.aT (j+1)) D := by
  let p := QPConstEx.aT (j+1)
  have hf := h.guard_floors hj hd
  have hwt : 0 ≤ A (j+1) := zero_le_one.trans (hA j le_rfl)
  have hrate : 0 ≤ u (j+1) := le_trans (by norm_num) (hu j le_rfl)
  have hR : ∀ i < j+1, 0 ≤ A (i+1) ∧ A (i+1) ≤ A (j+1) ∧ u (j+1) ≤ u (i+1) :=
    fun i hi => ⟨zero_le_one.trans (hA i (Nat.le_of_lt_succ hi)),ha hi,hu' hi⟩
  refine ⟨he,hle,hwt,hrate,hR,?_,?_⟩
  · intro k hk
    have hkn : k ≤ p := hk.trans (QPConstEx.aT_strictMono.id_le _)
    refine (QAGauge.raw_cost (t := T) (V := D) (N := k) (A := 2*p)
      (C := QPConstEx.CresT) (D := 32*QPConstExCI.DsT) (fun m hm => hf m (hm.trans_le hk)) ?_).trans
      (QAGauge.raw_cost_bound (by linarith [QPConstEx.CresT_ge_two]) (by linarith [QPConstExCI.one_le_DsT]) he hsm hkn hsize)
    intro m hm
    have hsub : V₀ ⊆ QAGauge.postBox ρ.L e m := by
      rcases (Nat.le_of_lt_succ (hm.trans_le hk)).eq_or_lt with ha|ha
      · rw [ha]
        exact QAGauge.after_post e j
      exact (QAGauge.after_post e j).trans ((post_sub _ _ j).trans
        ((inner_anti _ _ ha).trans (next_sub _ _ m)))
    exact h.samples m ((hm.trans_le hk).trans_le hj) D hn (hd.trans hsub) p
      (QPConstEx.aT_strictMono.monotone (hm.trans_le hk))
  · intro k hk c i hi
    have ht := QFEcHr.ledAR_le T (fun m => A (m+1)) (fun m => u (m+1)) (A (j+1)) (u (j+1)) ε φ
      he hle k (fun _ hm => hR _ (hm.trans_le hk)) c i
    exact ht.trans (QAGauge.raw_bounds (t := T) (V := D) (N := k) (fun m hm => hf m (hm.trans_le hk))
      hwt he hle hrate φ c (.inl i) hi)

end QAAligned
