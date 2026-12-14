import imbrie.QAShellLocalCost
import imbrie.QAShellCrowdPay
import imbrie.QAGaugeWeightHigh

/-! # Absolute estimates at the actual connector sites on both sides -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator NNReal
open MBL PX PX.PW

namespace QAShell

variable {L n p j : ℕ} {κ : Type} {Y Z : GState L} {K V : Finset (Fin L)}
  {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {ε W w : ℝ}
  {tb : κ → Y.st.aIdx → ℝ} {e : I1RLDefs.LocIso (QUNear.UL L) Y Z} {ρ : ℝ≥0}
  {P P' : Params} {i : Y.st.ord.idx} {t : ShellIx Y.st.aIdx} {E R D : ℝ}

theorem partners (h : Tiny P.ε) (hB : P.B = 162)
    (hn : QPConstEx.aT (j+1) ≤ n) (hw : W ≤ QADual.reserve (4/P.ε) P.ε j)
    {X X' : Op L} (hx : ‖X‖ ≤ |w| * P.Γ^p)
    (hd : ‖X'-X‖ ≤ |w| * P.ε ^ (157 * (p:ℝ)) * W * P.ε ^ (-(n:ℝ)/100)) :
    ‖X‖ ≤ rate P.ε w p * partner P.ε n ∧ ‖X'‖ ≤ rate P.ε w p * partner P.ε n := by
  have he := h.pos
  have hp := rate_pos he w p
  rw [full_rate h hB] at hx
  have h₁ := hx.trans (mul_le_of_le_one_right hp (pow_le_one₀ he.le h.one))
  refine ⟨h₁.trans (le_mul_of_one_le_right hp (h.partner_one n)),?_⟩
  have h₂ := norm_add_le (X'-X) X
  rw [sub_add_cancel] at h₂
  have hh := (add_le_add le_rfl (mul_le_mul_of_nonneg_right hw
    (show 0 ≤ P.ε ^ (-(n:ℝ)/100) by positivity))).trans (h.partner_pay hn)
  refine h₂.trans ((add_le_add hd h₁).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hh hp)))
  unfold rate
  exact le_of_eq (by ring)

def Both (P : Params) (e : I1RLDefs.LocIso (QUNear.UL L) Y Z) (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) : Prop :=
  let g := Y.st.ord.entry i
  let m := partner P.ε g.grade
  (‖g.op‖ ≤ rate P.ε g.weight g.grade * m ∧
    ‖(Z.st.ord.entry (QUNear.eoU e i)).op‖ ≤ rate P.ε g.weight g.grade * m) ∧
  ∀ k ∈ t.conns,
    ‖(Y.st.atom k).op‖ ≤ QAGauge.bracket Y.st (P.ε ^ (157:ℝ)) k * m ∧
    ‖(Z.st.atom (QUNear.eaU e k)).op‖ ≤ QAGauge.bracket Y.st (P.ε ^ (157:ℝ)) k * m

theorem Local.both (h : Tiny P.ε) (hP : P.Valid) (h4 : J4 P Y.st)
    (hB : P.B = 162) (hp : P.ε ≤ QPConstEx.ePre ρ) (hn : QPConstEx.aT (j+1) ≤ (Y.st.ord.entry i).grade)
    (hw : W ≤ QADual.reserve (4/P.ε) P.ε j)
    (h0 : 0 ≤ W) (hd : ∀ c, 0 ≤ dv c) (hS : QAGauge.Budget.Spatial P.ε S φ dv)
    (hm : QAGauge.Monitor K W P.ε 157 S φ dv tb e)
    (hb : I1RPShell.Book Y) (ht : t ∈ Weak.shells Y.st i)
    (hr : QAGauge.Triangle.Region K V (QULocShell.recClos Y i) (Y.st.ord.entry i).anchor j (Y.st.ord.entry i).grade)
    (u : Local P e i t E R D) : Both P e i t := by
  have h2 : 20 ≤ (Y.st.ord.entry i).grade := (by decide : 20 ≤ 40).trans ((QPConstEx.aT_ge j).trans hn)
  have hs := hS.ord h0 hd h.pos h.one hp h2 hm i
    ((QULocShell.oSupp_sub_recClos Y i).trans hr.inside) (by omega)
  refine ⟨partners h hB hn hw u.seedA hs,?_⟩
  intro k hk
  have ha := I1RPShell.conn_meets (hb.ord i) (PZ.mem_conn_of_mem_shells Y.st i ht hk)
  have ht' := QULocShell.allClos_recClos Y i k ha.2
  have hsum := sum_conn hP h4 ht
  have hg : (Y.st.atom k).grade ≤ 2 * (Y.st.ord.entry i).grade :=
    (List.le_sum_of_mem (List.mem_map_of_mem (f := fun j => (Y.st.atom j).grade) hk)).trans hsum
  have hcard := (Finset.card_le_card ht').trans (hr.size.trans
    (Nat.mul_le_mul_right _ (by decide : 1729 ≤ 10000)))
  have hx := hS.connector h0 hd h.pos h.one hp h2 hm k (ht'.trans hr.inside) ha.1 hg hcard
  rw [bracket_rate h.pos]
  exact partners h hB hn hw (u.atomA k hk) hx

end QAShell
