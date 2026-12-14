import imbrie.QAShellCrowdValue

/-! # One side of the averaged comparison using the original weights -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open ImbrieModel PX

namespace QAShell

variable {L : ℕ} {P P' : Params} {X X' : State L} {i : X.ord.idx}
  {i' : X'.ord.idx} {t : ShellIx X.aIdx} {R : ℝ}

theorem crowd_side (h : Tiny P.ε) (hP : P.Valid) (haux : P.δaux = QPConstEx.δT)
    (hn : 1 ≤ (X.ord.entry i).grade)
    (hq : (Weak.reset P X i:ℝ) ≤ 39/40 * (X.ord.entry i).grade)
    (cs : I1WPrim.Units L) (hd : cs.Pairwise (fun c c' => Disjoint c.1 c'.1))
    (hg : ∀ c ∈ cs, 0 ≤ c.2 ∧ c.2 ≤ 1)
    (hχ : P'.χ = Birth.Stage.Cutoff.witness) (hw : 0 < Weak.win P' X' i')
    (hlo : (Weak.win P' X' i')⁻¹ ≤ R)
    (hR : ∀ k : ℕ, k ≤ 3 → R^k ≤ P.ε ^ (-((X.ord.entry i).grade:ℝ)/20000))
    (f : X.aIdx → X'.aIdx)
    (ho : ‖(X'.ord.entry i').op‖ ≤ rate P.ε (X.ord.entry i).weight (X.ord.entry i).grade *
      partner P.ε (X.ord.entry i).grade)
    (ha : ∀ k ∈ t.conns, ‖(X'.atom (f k)).op‖ ≤
      QAGauge.bracket X (P.ε ^ (157:ℝ)) k * partner P.ε (X.ord.entry i).grade) :
    ‖I1WPrim.shellS P' cs X' i' (reindex f t)‖ ≤
      rate P.ε (Weak.tWeight P X i t) (Weak.tGrade P X i t) / 2048 := by
  have he := h.pos
  have hr := (inv_pos.mpr hw).le.trans hlo
  have hl := hR _ (Nat.succ_le_succ (ShellIx.conns_length t))
  have hp := (zero_le_one.trans (h.partner_one (X.ord.entry i).grade))
  have hb (x : X.aIdx) : 0 ≤ QAGauge.bracket X (P.ε ^ (157:ℝ)) x := by unfold QAGauge.bracket; positivity
  have hv := prod_fixed t.conns (fun k => ‖(X'.atom (f k)).op‖) (QAGauge.bracket X (P.ε ^ (157:ℝ)))
    (fun _ => norm_nonneg _) hb hp ha
  have hn' := (PX.NormR.norm_goff_le i').trans (mul_le_mul_of_nonneg_left ho (by norm_num))
  have h0 : 0 ≤ (t.conns.map (fun k => ‖(X'.atom (f k)).op‖)).prod :=
    List.prod_nonneg (by
      intro y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact norm_nonneg _)
  have hk := PZ.Ksh_nonneg Birth.Stage.Cutoff.witness
  have hs := shell_basic P' X' i' (reindex f t) cs hd hg hw
  rw [reindex_conns,List.length_map,List.map_map,hχ] at hs
  refine hs.trans (le_trans ?_ (crowd_value h hP haux hn hq t (pow_nonneg hr _) hl))
  exact mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlo _) hk) hn'
      (norm_nonneg _) (by positivity)) hv h0
    (by have := rate_pos he (X.ord.entry i).weight (X.ord.entry i).grade; positivity)

end QAShell
