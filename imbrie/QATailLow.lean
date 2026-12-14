import imbrie.QATailProvenance

/-! # A small word seed meeting a late node cannot move its protected sites -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.RP

namespace QATail.Seed
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {Kc : Count.Consts} {L : ℕ} {K : Finset (Fin L)}
  {ω : Disorder} {j : ℕ} {c m : ℕ}

theorem ordinary {n : ℕ} (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hω : AJGood.UnitBox ω) (r : (QPT2Cover.St F γ ω L n).ord.idx)
    (hm : m ≤ (F.Pr γ ω).a (c+1)) (hc : c < (QPT2Cover.St F γ ω L n).k) :
    m ≤ ((QPT2Cover.St F γ ω L n).ord.entry r).grade := by
  have hv : (F.Pr γ ω).Valid := SH.withRq_valid F.bp h.valid
  exact le_trans (hm.trans (hv.a_mono.monotone hc)) ((QPFacts.run_inv h hω L n).1.wf.j4.ord r)

def Small (K : Finset (Fin L)) (c m : ℕ) : QUBxTree.AT → QPBXTC.CEx L → Prop
  | .word d _ _ _ ys _, .word _ s _ _ =>
    c < d → ys.mass < m → ∃ W, QRM7.SuppL W s ∧ Disjoint K W
  | _, _ => True

theorem Born.small {t : QUBxTree.AT} {e : QPBXTC.CEx L}
    (hw : Born F γ ω L j c m K t e)
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hω : AJGood.UnitBox ω) (hm : m ≤ (F.Pr γ ω).a (c+1)) : Small K c m t e := by
  cases hw with
  | @ord n hn w =>
    intro hc hl
    have hg := QUBxTreeRun.good_runTrees h hω L n
    have he := QUBxTreeRun.mass_seedT (F.Pr γ ω) (QUBxTree.runTrees F γ ω L n) hg.mord w.2.1.1
    exact False.elim ((not_lt_of_ge (ordinary h hω w.2.1.1.1.1 hm hc)) (he ▸ hl))
  | @pend n hn w clear =>
    intro hc hl
    have hcn : c ≤ n := by
      change c < (QPT2Cover.St F γ ω L n).k at hc
      have hk : (QPT2Cover.St F γ ω L n).k = 1 + n := runStW_clock _ _ _ _ _ _ n
      omega
    have hg := (QUBxTreeRun.good_runTrees h hω L n).mpend w.seed
    have low : ((QPT2Cover.St F γ ω L n).pend.entry w.seed).grade < m := by
      rw [← hg]
      exact hl
    exact ⟨_, (QRM7.lj2_texCAt h hω L n).1.pend w.seed, (clear hcn).self low⟩
  | @zero n hn z =>
    intro hc hl
    exact False.elim ((not_lt_of_ge (ordinary h hω z.seed hm hc)) hl)

end QATail.Seed
