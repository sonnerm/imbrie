import imbrie.QAGaugeWeightWindow
import imbrie.QAGaugeWeightLoc
import imbrie.QAGaugeWindowCharge
import imbrie.QAGaugeWindowMass

/-! # The residual coefficient pays the deterministic shell multiplier -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX PX.PW PX.SL

namespace QAGauge.Budget

variable {L j n : ℕ} {V : Finset (Fin L)} {Y : GState L} {P : Params}
  {i : Y.st.ord.idx} {D ε : ℝ}

theorem xi_one : 1 ≤ Count.Xi QPConstEx.θT := by
  have h0 := QPConstEx.θT_pos.le
  have hr : 32 * QPConstEx.θT < 1 := by linarith only [QPConstEx.θT_le_small]
  have hg : Summable fun n : ℕ => (32 * QPConstEx.θT) ^ n := summable_geometric_of_lt_one (by positivity) hr
  have hg2 : Summable fun j : ℕ × ℕ => (32 * QPConstEx.θT) ^ j.1 * (32 * QPConstEx.θT) ^ j.2 :=
    Summable.mul_of_nonneg hg hg (fun n => by positivity) (fun n => by positivity)
  have hs : Summable fun j : ℕ × ℕ => (1 + (j.1 : ℝ) + j.2) ^ 5 * QPConstEx.θT ^ (j.1 + j.2) :=
    Summable.of_nonneg_of_le (fun n => by positivity) (Count.Xi_term_le h0) hg2
  exact le_trans (by norm_num) (hs.le_tsum (0,0) (fun _ _ => by positivity))

theorem kres : 4 + 1000000000 * KshS ≤ QPConstEx.CresT := by
  refine le_trans ?_ (le_max_left _ _)
  have hθ := QPConstEx.θT_pos.le
  have hs := KshS_pos.le
  have hX := xi_one
  have hY : 0 ≤ Count.Yc QPConstEx.KbT QPConstEx.θT := by unfold Count.Yc QPConstEx.KbT; positivity
  have hc : 0 ≤ Count.cplus QPConstEx.KbT QPConstEx.θT := tsum_nonneg fun _ => by unfold QPConstEx.KbT; positivity
  have h1 : 2 * KshS * 27 * (183:ℝ)^3 ≤ Count.Yc QPConstEx.KbT QPConstEx.θT := by
    unfold Count.Yc
    refine le_trans ?_ (le_mul_of_one_le_right (by unfold QPConstEx.KbT; positivity) hX)
    norm_num [QPConstEx.KbT]
  unfold Count.CresOf
  linarith only [h1,hs,mul_nonneg hY hc]

theorem length_price {a : Y.st.aIdx} (hr : GF.Roster P Y) (h3 : P.s = 3)
    (hp : (Y.st.atom a).IsPos) :
    (lengths Y.st a : ℝ) ≤ 16 ^ (Y.st.atom a).grade := by
  obtain ⟨p,x,α,I,hk⟩ := hp
  have hh := hr.st.posJ3 a p x α I hk
  rw [h3] at hh
  have h1 : 3*p+1 ≤ 4^p := by
    clear hh hk
    induction p with
    | zero => simp
    | succ p ih => rw [pow_succ]; omega
  rw [Atom.grade,hk]
  have h2 := Nat.pow_le_pow_left (show (Y.st.atom a).book.card + 1 ≤ 4^p by omega) 2
  rw [← pow_mul,Nat.mul_comm,pow_mul] at h2
  exact_mod_cast h2

theorem Local.connector (h : Local Y i V n)
    (hpos : Positive Y (window Y i) ε) (hr : GF.Roster P Y) (h3 : P.s = 3)
    (hb : I1RPShell.Book Y) (hD : 0 ≤ D) (he : D ≤ ε) :
    0 ≤ connectorSum Y.st i (bracket Y.st D) ∧ connectorSum Y.st i (bracket Y.st D) ≤ n := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => by unfold bracket; positivity
  refine le_trans ?_ ((hpos _ (window_conn (i := i) hb)).trans ?_)
  · apply Finset.sum_le_sum
    intro a ha
    rw [mul_pow,← mul_assoc]
    rw [mul_comm _ ((16:ℝ)^_)]
    unfold bracket
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (length_price hr h3 (window_conn hb a ha).1) (abs_nonneg _))
      (pow_le_pow_left₀ hD he _) (by positivity) (by positivity)
  have hc : ((window Y i).card:ℝ) ≤ 3025*n := by exact_mod_cast h.card
  linarith only [hc,Nat.cast_nonneg (α := ℝ) n]

theorem Local.multiplier (h : Local Y i V n)
    (hpos : Positive Y (window Y i) ε) (hr : GF.Roster P Y) (h3 : P.s = 3)
    (hb : I1RPShell.Book Y) (hD : 0 ≤ D) (he : D ≤ ε) (hk : P.Ksh = KshS) :
    0 ≤ QAGauge.multiplier P Y i D ∧
      QAGauge.multiplier P Y i D ≤ KshS * (2 * (1 + (n:ℝ))^2) := by
  obtain ⟨h0,h1⟩ := h.connector hpos hr h3 hb hD he
  have hs := KshS_pos.le
  rw [QAGauge.multiplier,hk,abs_of_nonneg hs,shellFactor]
  refine ⟨by positivity,mul_le_mul_of_nonneg_left ?_ hs⟩
  have h₂ := pow_le_pow_left₀ h0 h1 2
  linarith only [h1,h₂,Nat.cast_nonneg (α := ℝ) n]

theorem fee_ge (hc : P.Cres = QPConstEx.CresT) (n : ℕ) :
    1000000000 * KshS * (1 + (n:ℝ))^5 ≤ correctionFee P n := by
  have h := mul_le_mul_of_nonneg_right kres (show (0:ℝ) ≤ (1 + (n:ℝ))^5 by positivity)
  have h1 : (1:ℝ) ≤ (1 + (n:ℝ))^5 := one_le_pow₀ (by simp)
  rw [correctionFee,hc]
  linarith only [h,h1]

theorem fee_pay {a b : ℝ} (hc : P.Cres = QPConstEx.CresT)
    (_ha : 0 ≤ a) (haa : a ≤ KshS * (2 * (1 + (n:ℝ))^2))
    (hb : 0 ≤ b) (hbb : b ≤ 1000000 * (1 + (n:ℝ))^2) :
    8 * a * b ≤ correctionFee P n := by
  have hs := KshS_pos.le
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left haa (by norm_num)) hbb hb
    (by positivity)) ?_
  refine le_trans ?_ (fee_ge hc n)
  calc
    _ = 16000000 * KshS * (1 + (n:ℝ))^4 := by ring
    _ ≤ _ := by
      gcongr
      · norm_num
      · simp
      · decide

end QAGauge.Budget
