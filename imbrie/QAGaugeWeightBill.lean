import imbrie.QAGaugeWeightRef
import imbrie.QAGaugeWeightRoom
import imbrie.QAGaugeWeightCrowded
import imbrie.QAGaugeWindowBill
import imbrie.QAEncoderWidthRun

/-! # The two cases of the local correction estimate -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator NNReal
open ImbrieModel PX

namespace QAGauge.Budget

variable {L N j : ℕ} {T : QUNv.TwoRun L} {B A V : ℕ → Finset (Fin L)} {κ : Type}
  {ρ : ℝ≥0} {ε : ℝ} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
  {e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y}
  {i : (T.rA j).Y.st.ord.idx}

variable (h : Scope T N j B A V ρ ε S φ dv)
include h

theorem Scope.receipt (x : QULocNF.SelN T.W.P (T.rA j).Y.st) :
    let g := (T.rA j).Y.st.ord.entry x.1
    let f := correctionFee T.W.P g.grade
    Room f (discount ε g.grade)
      (pay (high ε j) ε 157 S φ dv g.weight g.grade g.anchor)
      (pay (anchorW ε j g.grade) ε 157 S φ dv g.weight g.grade g.anchor)
      (pay (high ε (j+1)/4) ε 157 S φ dv (f * g.weight) g.grade g.anchor) := by
  have he := h.tiny.pos
  exact room h.tiny h.hd (congrArg Params.Cres h.family) (by positivity) (h.grade x.1) (h.upper x)

theorem Scope.crowded (ok : T.OK N)
    (hf : Running T j (B j) ε S φ dv (high ε) 157 e)
    (hl : ∃ e, Running T j (B j) ε S φ dv (low ε) 150 e)
    (hδ : QAShell.WidthsOn T j e (V j) ρ ε S φ dv)
    (x : QULocNF.SelN T.W.P (T.rA j).Y.st)
    (hw : Local (T.rA j).Y x.1 (B j) ((T.rA j).Y.st.ord.entry x.1).grade)
    (hb : (T.rA j).Y.st.part.phys ((T.rA j).Y.st.ord.entry x.1).book ⊆ V j)
    (hd : (localRef (T.rA j).Y x.1).IsDiag) :
    let g := (T.rA j).Y.st.ord.entry x.1
    let f := correctionFee T.W.P g.grade
    lowPrice T j e (high ε j) ε 157 S φ dv ((rateLedger T (high ε) (fun _ => 157) ε φ).a j) x.1 ≤
      pay (high ε (j+1)/4) ε 157 S φ dv (f * g.weight) g.grade g.anchor := by
  intro g f
  have hp := h.receipt x
  have hn := (h.clock (i := x.1)).2
  have hg := h.gains.1
  have ha : 0 ≤ |g.weight| * T.W.P.Γ ^ g.grade := by positivity
  obtain ⟨ht,hr⟩ := h.ref_high hw ok hf
  obtain ⟨h0,h1⟩ := h.ref_norm hw
  have h2 := (discount_ref h.tiny hn)
  have hc : Coeff T.W.P.χ (discount ε g.grade) := by
    rw [show T.W.P.χ = Birth.Stage.Cutoff.witness from congrArg Params.χ h.family]
    exact h.extra.coeff h.tiny h.small hn

  have h3 := h.ref_low (e := e) hw ok hl hd
  refine le_trans ?_ hp.crowded
  unfold lowPrice
  refine low_price hp.one hc (hδ _ hb) (discount_width h.tiny hn h.pre)
    ha hp.base h0 ((norm_nonneg _).trans ht) (norm_nonneg _) (h1.trans h2) h3 hr ?_ ?_
  · exact gap_pay h.high_one h.tiny h.hd h.small ((QPConstEx.aT_pos _).trans_le (h.grade _)) T.W.P.Γ h.gamma
  have ht' := (tilt_le hd).trans (mul_le_mul_of_nonneg_left ht zero_le_two)
  exact (mul_le_mul_of_nonneg_left ht' ha).trans (by linarith only [hr])

theorem Scope.coef (hw : Local (T.rA j).Y i (B j) ((T.rA j).Y.st.ord.entry i).grade)
    {D : ℝ} (hD : 0 ≤ D) (he : D ≤ ε) :
    let f := correctionFee T.W.P ((T.rA j).Y.st.ord.entry i).grade
    let m := multiplier T.W.P (T.rA j).Y i D
    0 ≤ m ∧ 8 * m ≤ f ∧ 8 * m * refNorm (T.rA j).Y i ≤ f := by
  intro f m
  obtain ⟨h0,h1⟩ := hw.multiplier (h.layer hw).now.positive h.roster
    (congrArg Params.s h.family) h.book hD he (congrArg Params.Ksh h.family)
  have hc : T.W.P.Cres = QPConstEx.CresT := congrArg Params.Cres h.family
  have h2 := h.ref_norm hw
  refine ⟨h0,?_,fee_pay hc h0 h1 h2.1 h2.2⟩
  rw [←mul_one (8*m)]
  exact fee_pay hc h0 h1 zero_le_one (by
    have hp : (1:ℝ) ≤ (1 + (((T.rA j).Y.st.ord.entry i).grade:ℝ))^2 :=
      one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
    linarith only [hp])

end QAGauge.Budget
