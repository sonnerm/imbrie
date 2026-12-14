import imbrie.QAEncoderProtectedShape
import imbrie.QAEncoderProtectedSwing
import imbrie.QAEncoderProtectedWatch
import imbrie.QAGaugeWindowMajor
import imbrie.QAGaugeWindowSplit

/-! # Surviving records pay only for rotations at high grades -/


set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL QAGauge

namespace QAProtected


namespace Prices

variable {L j : ℕ} {T : QUNv.TwoRun L} {U K : Finset (Fin L)} {W W' δ ε u Γ : ℝ}
  {κ : Type} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
local notation "ZA" => QUNv.TwoRun.zA T j
local notation "ZB" => QUNv.TwoRun.zB T j
local notation "gA" => QUO2aRun.stepDataT (I1WRun.WPar.P (QUNv.TwoRun.W T)) ZA (QUNv.TwoRun.reg T j) (QUNv.TwoRun.bs T j) (QUNv.TwoRun.tA T j)
local notation "gB" => QUO2aRun.stepDataT (I1WRun.WPar.P (QUNv.TwoRun.W' T)) ZB (QUNv.TwoRun.reg T j) (QUNv.TwoRun.bs T j) (QUNv.TwoRun.tB T j)


theorem pay_total (hW : 0 ≤ W) (hδ : 0 ≤ δ) (h : W + δ ≤ W') (hε : 0 < ε)
    (he : ε ≤ 1) (hd : ∀ c, 0 ≤ dv c) (w : ℝ) (m : ℕ) (s : Fin L) :
    pay W ε u S φ dv w m s + pay δ ε u S φ dv w m s ≤ pay W' ε u S φ dv w m s := by
  rw [pay_add]
  exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right
    (QFEcR5.env_rate_mono (add_nonneg hW hδ) h hε he (le_refl u) _ _ _ _) (hd c)

theorem paid_step {a b : ℝ} (w : ℝ) (m : ℕ) (s : Fin L)
    (hc : a ≤ b + pay δ ε u S φ dv w m s)
    (hh : b ≤ pay W ε u S φ dv w m s)
    (ht : pay W ε u S φ dv w m s + pay δ ε u S φ dv w m s ≤ pay W' ε u S φ dv w m s) :
    a ≤ pay W' ε u S φ dv w m s :=
  hc.trans ((add_le_add hh le_rfl).trans ht)

theorem rotated {E : I1RLDefs.LocIso (QUNear.UL L) (T.zA j) (T.zB j)} {tb : κ → (T.zA j).st.aIdx → ℝ} (hne : ∀ q, ((ZA).ori q).I.Nonempty) (hne' : ∀ q, ((ZB).ori q).I.Nonempty)
    (hk : K ⊆ U) (hs : Shapes ZA j) (hw : Watch T (j+1) j K)
    (hW : 0 ≤ W) (hδ : 0 ≤ δ) (h : W + δ ≤ W') (hε : 0 < ε)
    (he : ε ≤ 1) (hd : ∀ c, 0 ≤ dv c)
    (hm : Monitor U W ε u S φ dv tb E) (hb : Major U ZA Γ)
    (hp : ∀ {D : Finset (Fin L)} {M M' : Op L} {s : Fin L} {m : ℕ} {w : ℝ}, Shape D M s m → QPConstEx.aT (j+1) ≤ m → D ⊆ K →
      ‖M‖ ≤ |w| * Γ ^ m → swung (gA).Tall (gB).Tall M M' ≤ ‖M' - M‖ + pay δ ε u S φ dv w m s) :
    Rotated T.W.P T.W'.P (T.reg j) (T.bs j) (T.tA j) (T.tB j) K W' ε u S φ dv E hne hne' := by
  have ht := pay_total (u := u) (S := S) (φ := φ) hW hδ h hε he hd
  constructor
  · intro i hi
    have hi' := hi.trans hk
    obtain ⟨hg,hi₀⟩ := hs.ordinary i
    let a := (ZA).st.ord.entry i
    have h₁ : (ZA).st.part.phys a.book ⊆ K := fun _ hz => hi (Finset.mem_insert_of_mem hz)
    have hh := hp (M' := ((ZB).st.ord.entry (QUNear.eoU E i)).op) (w := a.weight) hi₀ hg h₁ (hb.ord i hi')
    have hz := ht a.weight a.grade a.anchor
    exact paid_step (W := W) (W' := W') (δ := δ) (ε := ε) (u := u) (S := S) (φ := φ) (dv := dv) a.weight a.grade a.anchor hh (hm.ord i hi') hz
  intro q hq hq'
  have hq₀ := hq'.trans hk
  have hu : (ZA).st.part.phys ((ZA).st.pend.entry q).base ⊆ K :=
    fun _ hz => hq' (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hz)))
  by_cases hl : ((ZA).st.pend.entry q).grade < QPConstEx.aT (j+1)
  · obtain ⟨h1,h2⟩ := hw.frozen q hq hl hu
    let M := ((ZA).st.pend.entry q).op
    have hz : swung (gA).Tall (gB).Tall M M = 0 := by
      change ‖QPGauge.cj (gB).Tall M - QPGauge.cj (gA).Tall M‖ = 0
      unfold M
      rw [h1,h2,sub_self,norm_zero]
    refine (swing_split _ _ _ _).trans ?_
    rw [hz,add_zero]
    have hm' : Monitor U W' ε u S φ dv tb E :=
      hm.transfer hW ((le_add_of_nonneg_right hδ).trans h) hε he le_rfl hd (fun _ _ => le_rfl)
    exact hm'.pend ⟨q,Finset.subset_univ _,hne q⟩ hq₀
  have hg := le_of_not_gt hl
  let a := (ZA).st.pend.entry q
  have hh := hp (M' := ((ZB).st.pend.entry (QUNear.epU E hne hne' q)).op) (w := a.weight)
    (hs.pending q hg) hg hu (hb.pend q hq₀)
  exact paid_step (W := W) (W' := W') (δ := δ) (ε := ε) (u := u) (S := S) (φ := φ) (dv := dv) a.weight a.grade a.anchor hh
    (hm.pend ⟨q,Finset.subset_univ _,hne q⟩ hq₀) (ht a.weight a.grade a.anchor)

end Prices
end QAProtected
