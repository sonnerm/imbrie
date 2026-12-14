import imbrie.QATestsCrowd

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX PX.PW

variable {L s : ℕ}

variable {P : PX.Params} {X : State L} {i : X.ord.idx}

theorem principal_premium (hP : P.Valid) (hp : Schedule P) (hk : X.k = s+1)
    (hi : i ∈ Weak.sel P X) :
    (X.ord.entry i).grade ≤ Weak.reset P X i + (P.a X.k - 1) := by
  have hk' : P.kc ≤ (X.k : ℕ∞) := by rw [hp.2.1,hk]; exact_mod_cast Nat.succ_pos s
  have heq : P.ashell X.k = QPConstEx.ashT (s+1) := by
    rw [PX.Params.ashell, ite_eq_left hk', hp.2.2.1, hp.2.2.2, hk, QPConstEx.ashT, ite_eq_right (by omega)]
  have h := QPConstEx.ashT_ge (s+1)
  have h' : 19 * QPConstEx.aT (s+1) ≤ 20 * QPConstEx.ashT (s+1) := by
    have h'' : (19 : ℝ) * QPConstEx.aT (s+1) ≤ 20 * QPConstEx.ashT (s+1) := by linarith
    exact_mod_cast h''
  have h1 := QPConstEx.aT_ge s
  have h3 := heq.symm.trans_le (Weak.ashell_le_reset' P X hP (QUSw.grade_of_sel hi))
  have h4 := (WeakA.mem_selSet_of_mem_sel P hi).2
  rw [PX.Params.b,hp.2.2.1,hk] at h4
  change (X.ord.entry i).grade < QPConstEx.aT (s+2) at h4
  rw [QPConstEx.aT_succ_succ] at h4
  rw [hp.2.2.1,hk]
  omega

end QATests
