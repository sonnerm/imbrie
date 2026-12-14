import imbrie.QAShellFold
import imbrie.QAShellSize
import imbrie.QAShellTicket
import imbrie.QAShellReset

/-! # Case of small total variation in the principal window -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open PX PX.PW

namespace QAShell
variable {L : ℕ} {P : Params} {X : State L} {Y Z : GState L}
    {i : X.ord.idx} {t : ShellIx X.aIdx} {E : ℝ}

def discount (P : Params) (X : State L) (i : X.ord.idx) (k : X.aIdx) :=
  if Weak.Crowded P X i then (1:ℝ) else P.ε ^ (X.atom k).grade

theorem bonus_prod (i : X.ord.idx) (t : ShellIx X.aIdx) :
    (t.conns.map (discount P X i)).prod = bonus P X i t := by
  unfold bonus discount
  by_cases hc : Weak.Crowded P X i
  · simp [hc]
  simp only [ite_eq_right hc]
  induction t.conns with
  | nil => simp
  | cons k l ih => simp only [List.map_cons,List.prod_cons,List.sum_cons,ih,pow_add]

theorem bonus_le (h : Tiny P.ε) (k : X.aIdx) (hk : k ∈ t.conns) :
    bonus P X i t ≤ discount P X i k := by
  unfold bonus discount
  split
  · exact le_rfl
  exact pow_le_pow_of_le_one h.pos.le h.one
    (List.le_sum_of_mem (List.mem_map_of_mem hk))

theorem bonus_range (h : Tiny P.ε) (i : X.ord.idx) (t : ShellIx X.aIdx) :
    0 ≤ bonus P X i t ∧ bonus P X i t ≤ 1 := by
  have he := h.pos
  unfold bonus
  split
  · exact ⟨by norm_num,le_rfl⟩
  exact ⟨by positivity,pow_le_one₀ he.le h.one⟩

theorem bonus_floor (h : Tiny P.ε)
    (hp : (t.conns.map fun k => (X.atom k).grade).sum ≤ 2 * (X.ord.entry i).grade) :
    P.ε ^ (2 * (X.ord.entry i).grade) ≤ bonus P X i t := by
  unfold bonus
  split
  · exact pow_le_one₀ h.pos.le h.one
  exact pow_le_pow_of_le_one h.pos.le h.one hp

theorem atom_letter (h : Tiny P.ε) (hB : P.B = 162) (e : I1RLDefs.LocIso (QUNear.UL L) Y Z)
    (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) (k : Y.st.aIdx) (hk : k ∈ t.conns)
    (he : 0 ≤ E) (he' : E ≤ bonus P Y.st i t)
    (ha : ‖(Y.st.atom k).op‖ ≤ QAGauge.bracket Y.st P.Γ k)
    (hd : (atom e k).move ≤ QAGauge.bracket Y.st (P.ε ^ (157:ℝ)) k * E) :
    Letter (atom e k) (QAGauge.bracket Y.st (P.ε ^ (157:ℝ)) k) (discount P Y.st i k) E := by
  have hi := h.pos
  let w := QAGauge.bracket Y.st (P.ε ^ (157:ℝ)) k
  let s := discount P Y.st i k
  have hw : 0 ≤ w := by unfold w QAGauge.bracket; positivity
  have hs : E ≤ s := he'.trans (bonus_le h k hk)
  have h1 : s ≤ 1 := by
    unfold s discount
    split
    · exact le_rfl
    exact pow_le_one₀ hi.le h.one
  have hl : ‖(Y.st.atom k).op‖ ≤ w * s := by
    refine ha.trans ?_
    unfold w s
    rw [bracket_rate hi, QAGauge.bracket, full_rate h hB]
    refine mul_le_mul_of_nonneg_left ?_ (rate_pos hi _ _)
    unfold discount
    split
    · exact pow_le_one₀ hi.le h.one
    exact pow_le_pow_of_le_one hi.le h.one (by omega)
  have hu := hd.trans (mul_le_mul_of_nonneg_left hs hw)
  refine ⟨⟨(norm_nonneg _).trans (le_max_left _ _),norm_nonneg _⟩,hw,he.trans hs,h1,?_,hd⟩
  change max _ _ ≤ 2 * w * s
  have hn := norm_add_le ((Z.st.atom (QUNear.eaU e k)).op - (Y.st.atom k).op) (Y.st.atom k).op
  rw [sub_add_cancel] at hn
  change ‖(Z.st.atom (QUNear.eaU e k)).op - (Y.st.atom k).op‖ ≤ w * s at hu
  exact max_le (by linarith [norm_nonneg (Y.st.atom k).op]) (by linarith)

end QAShell
