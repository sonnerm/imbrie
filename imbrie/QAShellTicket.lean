import imbrie.QAShellSmall
import imbrie.QAShellClock
import imbrie.QAShellNote
import imbrie.QAGaugeGateCharge
import imbrie.QAGaugeWindowMass
import imbrie.QAGaugeWindowSize
import imbrie.QUNvNF
import imbrie.QULocNF
import imbrie.QPConstExGeom

/-! # A common charge for the two estimates at a shell -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open PX PX.PW QUNv QULocNF QPConstEx QAGauge QAGauge.Triangle

namespace QAShell
variable {L j n t : ℕ} {κ : Type} {W ε : ℝ} {S : Finset κ} {P : Params} {Y : GState L}
    {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {s : Fin L}

def bonus (P : Params) (X : State L) (i : X.ord.idx) (a : ShellIx X.aIdx) :=
  if Weak.Crowded P X i then (1:ℝ) else P.ε ^ (a.conns.map fun k => (X.atom k).grade).sum

def ticket (P : Params) (Y : GState L) (W : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ)
    (dv : κ → ℝ) (a : AccN P Y.st (lF P Y)) :=
  let g := Y.st.ord.entry a.1.1
  P.ε ^ (-(g.grade:ℝ)/20) * note W P.ε S φ dv (twN P Y.st (lF P Y) a)
    (tgN P Y.st (lF P Y) a) g.anchor * bonus P Y.st a.1.1 a.1.2

theorem ticket_profile (h : Tiny P.ε) (hw : 0 ≤ W) (hd : ∀ c, 0 ≤ dv c)
    (a : AccN P Y.st (lF P Y))
    (hn : (Y.st.ord.entry a.1.1).grade ≤ 2*aT (j+1))
    (hm : ∀ c ∈ S, leastProfile P Y (φ c) a ≤ max (tgN P Y.st (lF P Y) a : ℝ)
      (φ c (Y.st.ord.entry a.1.1).anchor + (37/10000) * (aT (j+1):ℝ))) :
    ticket P Y (QADual.reserve W P.ε j) S φ dv a ≤
      1/8 * profilePrice P Y (toll j * (QADual.reserve W P.ε (j+1)/4)) S φ dv a := by
  have he := h.pos
  have hx := hw.trans (QADual.reserve_ge hw he h.one j)
  have hc := clock_pay he h.one h.half hw hn
  rw [mul_assoc (157:ℝ) _ (aT (j+1):ℝ)] at hc
  have hb : bonus P Y.st a.1.1 a.1.2 ≤ 1 := by
    unfold bonus
    split
    · exact le_rfl
    · exact pow_le_one₀ he.le h.one
  have hh := effect_pos (S := S) (φ := φ) (t := tgN P Y.st (lF P Y) a)
    (s := (Y.st.ord.entry a.1.1).anchor) hx he hd
  unfold ticket
  dsimp only
  refine (mul_le_of_le_one_right ?_ hb).trans
    (transport he h.one hd hx (by positivity) (by positivity) hc hm _)
  unfold note
  positivity

theorem anchor_rate (h : Tiny ε) (hw : 0 ≤ W) (hd : ∀ c, 0 ≤ dv c)
    (w : ℝ) (hn : 1 ≤ n) (ht : n ≤ t) :
    ε^(-(n:ℝ)/20) * note W ε S φ dv w t s ≤
      1/8 * pay (W * ε^(-(n:ℝ)/5)) ε 157 S φ dv w n s := by
  have he := h.pos
  have hg : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h8 : 8 ≤ ε ^ (-(3*(n:ℝ)/20)) := h.const (by linarith [moments_pos]) (by unfold κT; linarith)
  have hp : W * ε^(-(n:ℝ)/20) * ε ^ (-(157 * 0:ℝ)) ≤ W * ε^(-(n:ℝ)/5) / 8 := by
    rw [mul_zero,neg_zero,Real.rpow_zero,mul_one,le_div_iff₀ (by norm_num)]
    refine (mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ W * ε ^ (-(n:ℝ)/20))).trans_eq ?_
    rw [mul_assoc,← Real.rpow_add he]
    congr 2
    ring
  have hm : ∀ c ∈ S, φ c s ≤ max (t:ℝ) (φ c s + 0) := fun c _ => by simp
  refine (transport he h.one hd hw (by positivity) le_rfl hp hm w).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) (by norm_num))
  apply mul_le_mul_of_nonneg_right _ (hd c)
  unfold QPS2.env
  refine mul_le_mul_of_nonneg_left (h.power ?_) (by positivity)
  gcongr

theorem ticket_anchor (a : AccN P Y.st (lF P Y)) (h : Tiny P.ε)
    (hc : ¬ Weak.Crowded P Y.st a.1.1) (hw : 0 ≤ W) (hd : ∀ c, 0 ≤ dv c)
    (hn : 1 ≤ (Y.st.ord.entry a.1.1).grade) :
    ticket P Y W S φ dv a ≤ 1/8 * allowance P Y P.ε
      (anchorPrice P Y (W * P.ε ^ (-((Y.st.ord.entry a.1.1).grade:ℝ)/5)) S φ dv a.1.1)
      a.1.2 := by
  let g := Y.st.ord.entry a.1.1
  let z := (a.1.2.conns.map fun i => (Y.st.atom i).grade).sum
  have ht : tgN P Y.st (lF P Y) a = g.grade + z := by
    change Weak.tGrade P Y.st a.1.1 a.1.2 = _
    rw [Weak.tGrade,Weak.reset,ite_eq_right hc]
  have ht' : g.grade ≤ tgN P Y.st (lF P Y) a := ht.symm ▸ Nat.le_add_right _ _
  have he := h.pos
  unfold ticket bonus
  dsimp only
  rw [ite_eq_right hc]
  refine (mul_le_mul_of_nonneg_right
    (anchor_rate (S := S) (φ := φ) (s := g.anchor) h hw hd _ hn ht') (by positivity)).trans_eq ?_
  change 1/8 * pay (W * P.ε ^ (-(g.grade:ℝ)/5)) P.ε 157 S φ dv
    (Weak.tWeight P Y.st a.1.1 a.1.2) g.grade g.anchor * P.ε ^ z = _
  rw [allowance,bracket_prod,anchorPrice,pay_weight,Weak.tWeight,Weak.reset,ite_eq_right hc,
    Nat.sub_self,pow_zero,mul_one,abs_mul,abs_mul,pay_weight _ _ _ _ _ _ g.weight]
  unfold g z
  ring

end QAShell
