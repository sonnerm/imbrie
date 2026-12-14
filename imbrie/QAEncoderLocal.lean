import imbrie.QAEncoderEnergy
import imbrie.QAEncoderWidthEffect
import imbrie.QAEncoderLetters
import imbrie.QAShellLocalCost
import imbrie.QAShellScaleCost

/-! # All local shell charges on the incoming run -/

set_option autoImplicit false
noncomputable section
open scoped Classical NNReal
open ImbrieModel PX PX.PW

namespace QAShell
variable {L n j : ℕ} {κ : Type} {W ε : ℝ} {A r : ℕ → ℝ}
    {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
    {T : QUNv.TwoRun L} {K V : Finset (Fin L)} {p : Params} {Y : GState L}
    {E : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y}
    {i : (T.rA j).Y.st.ord.idx}

variable {ρ : ℝ≥0} {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
local notation "Y₀" => QUNv.TwoRun.rA T j
local notation "p₀" => T.W.P

theorem localMotion_nonneg (hd : ∀ c, 0 ≤ dv c) (s : Fin L) :
    0 ≤ localMove S φ dv s n := by
  apply Finset.sum_nonneg
  intro c _
  split
  · exact hd c
  · exact le_rfl

theorem tiny_delta (h : Tiny ε) : ε ≤ QPConstEx.δT := by
  refine le_trans ?_ h.aux
  simpa only [Real.rpow_one] using h.power (by norm_num [QPConstEx.κT] : QPConstEx.κT ≤ (1:ℝ))

def LocalBound (T : QUNv.TwoRun L) (j : ℕ) (K V : Finset (Fin L))
    (E : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y)
    (W : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (ρ : ℝ≥0) : Prop :=
  let Y := (T.rA j).Y
  let p := T.W.P
  ∀ (a : QULocNF.AccN p Y.st (QUNv.lF p Y)), Y.st.part.phys (QULocNF.tbN p Y.st (QUNv.lF p Y) a) ⊆ V →
    let g := Y.st.ord.entry a.1.1
    QAGauge.Triangle.Region K V (QULocShell.recClos Y a.1.1) g.anchor j g.grade ∧
    Local p E a.1.1 a.1.2
      (effect W p.ε S φ dv (QULocNF.tgN p Y.st (QUNv.lF p Y) a) g.anchor)
      (inverseWidth ρ p.ε g.grade) (localMove S φ dv g.anchor g.grade)

theorem AtomsAt.local_bound (h : AtomsAt T j K (p₀).ε)
    (hp : (p₀).Valid) (hf : p₀ = {QPConstEx.PT (p₀).ε with rq := (p₀).rq})
    (htiny : Tiny (p₀).ε) (hsm : 8 * (32*QPConstExCI.DsT)^2 * (p₀).ε ≤ 1)
    (hi : ∀ m, 1 ≤ m → ∀ k : ℕ, k ≤ 5 →
      inverseWidth ρ (p₀).ε m ^ k ≤ (p₀).ε ^ (-((m:ℝ)/20000)))
    (h4 : J4 p₀ (Y₀).Y.st) (hh : (Y₀).Y.st.k = j+1)
    (ha : QLPass.AllDiam (617 * QPConstEx.aT (j+1)) (Y₀).Y) (hb : I1RPShell.Book (Y₀).Y)
    (hR : ∀ z ∈ V, ∀ w : Fin L, QAGauge.Triangle.within z w (833 * QPConstEx.aT (j+1)) → w ∈ K)
    (hW : 1 ≤ W) (hd : ∀ c, 0 ≤ dv c) (hs : QAGauge.Triangle.Slow φ)
    (hr : ∀ k < j, 0 ≤ A (k+1) ∧ A (k+1) ≤ W ∧ 157 ≤ r (k+1))
    (hm : QAGauge.Monitor K W (p₀).ε 157 S φ dv ((QAGauge.rateLedger T A r (p₀).ε φ).a j) E)
    (hmj : QAGauge.Major K (Y₀).Y (p₀).Γ) :
    LocalBound T j K V E W S φ dv ρ := by
  unfold LocalBound
  intro Y p a hv g
  let i := a.1.1
  have hε := htiny.pos
  have hu := htiny.one
  have hw := zero_le_one.trans hW
  have hn : QPConstEx.aT (j+1) ≤ g.grade := by
    have h' := h4.ord i
    rw [hh,show (p₀).a = QPConstEx.aT from congrArg Params.a hf] at h'
    exact h'
  have h₂ := (QPConstEx.aT_ge j).trans hn
  have h₁ : 1 ≤ g.grade := by omega
  have hj : j ≤ g.grade := (Nat.le_succ j).trans ((QPConstEx.aT_strictMono.id_le _).trans hn)
  have ht : a.1.2 ∈ Weak.shells Y.st i :=
    (Finset.mem_filter.mp ((I1JNat.mem_accSet p Y.st (QUNv.lF p Y) a.1).mp a.2).2).1
  have hs' := reset_fraction hp hf a
  have ht' : 23/50 * (g.grade:ℝ) ≤ QULocNF.tgN p Y.st (QUNv.lF p Y) a :=
    hs'.trans (Nat.cast_le.mpr (Weak.reset_le_tGrade p Y.st i a.1.2))
  have hg := region_of_acc (p := p) (congrArg Params.Cph hf) ha hb a hv hn hR
  obtain ⟨hvary,hmass⟩ := h.energy hε hu hsm hw hd hs hr hm hn hg
  have ho := (QULocShell.oSupp_sub_recClos Y i).trans hg.inside
  have hc := effect_pos (S := S) (φ := φ) (s := g.anchor) (t := QULocNF.tgN p Y.st (QUNv.lF p Y) a)
    hw hε hd
  refine ⟨hg,hc,?_,⟨localMotion_nonneg hd _,localMove_effect hW hε hd ?_⟩,?_,hmj.ord i ho,?_,
    seed_letter hw hε hu hd hm ho (Weak.reset_le_grade p Y.st hp (h4.ord i)) _,?_,?_,?_⟩
  · have := QPConstEx.τT_pos ρ
    unfold inverseWidth
    positivity
  · exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)) ht'
  · intro k hk
    rw [neg_div]
    exact hi g.grade h₁ k hk
  · intro k hk
    obtain ⟨hk',_,hk''⟩ := conn_region hb ht hk
    exact hmj.positive k hk' ((Finset.subset_union_left.trans hk'').trans hg.inside)
  · intro k hk
    exact connector_letter hw hε hu hd hs hm hs' hg hb ht hk
  · exact variation_cost hε hu (tiny_delta htiny) ((by decide : 2 ≤ 40).trans h₂) hc
      (hvary.trans (mul_le_mul_of_nonneg_left (stock_effect hw hε hu hd ht') (by norm_num)))
  · exact mass_cost htiny h₁ hj hmass

end QAShell
