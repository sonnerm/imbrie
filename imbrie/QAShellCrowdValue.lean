import imbrie.QAShellCrowdPay
import imbrie.QAShellSize
import imbrie.QAShellCharges
import imbrie.QAGaugeWindowCrowded

/-! # The crowded estimate from two independent pure-label bounds -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open ImbrieModel PX

namespace QAShell

variable {L : ℕ} {P P' : Params} {X X' : State L} {i : X.ord.idx} {t : ShellIx X.aIdx}

theorem prod_fixed {ι : Type} (l : List ι) (f g : ι → ℝ) {d : ℝ}
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) (hd : 0 ≤ d)
    (hle : ∀ a ∈ l, f a ≤ g a * d) :
    (l.map f).prod ≤ (l.map g).prod * d ^ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,List.length_cons,pow_succ]
    have h0 : 0 ≤ (l.map f).prod := List.prod_nonneg (by
      intro y hy
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hy
      exact hf a)
    refine (mul_le_mul (hle x List.mem_cons_self) (ih (fun a ha => hle a (List.mem_cons_of_mem x ha))) h0
      (mul_nonneg (hg x) hd)).trans_eq ?_
    ring

theorem reindex_conns {ι κ : Type} (f : ι → κ) (a : ShellIx ι) :
    (reindex f a).conns = a.conns.map f := by cases a <;> rfl

theorem shell_basic (P : Params) (X : State L) (i : X.ord.idx) (t : ShellIx X.aIdx)
    (cs : I1WPrim.Units L) (hd : cs.Pairwise (fun c c' => Disjoint c.1 c'.1))
    (hg : ∀ c ∈ cs, 0 ≤ c.2 ∧ c.2 ≤ 1) (hw : 0 < Weak.win P X i) :
    ‖I1WPrim.shellS P cs X i t‖ ≤ PZ.Ksh P.χ * ((Weak.win P X i)⁻¹) ^
      (t.conns.length + 1) * ‖Weak.goff X i‖ * (t.conns.map fun j => ‖(X.atom j).op‖).prod := by
  apply QAGauge.norm_shellS_le_of_pure P cs hd hg X i t
  intro y
  let Xy := { X with plus := y }
  have he : PZ.ShellIx.res t = t.conns.length + 1 := by cases t <;> rfl
  have hA := PZ.T2g_general P.χ Xy i (δ := Weak.win P X i) hw t
  have hw' : Weak.win P Xy i = Weak.win P X i := rfl
  rw [he, ← hw', PZ.Ad_eq_A P Xy i t (hw' ▸ hw.ne')] at hA
  exact hA

theorem crowd_value (h : Tiny P.ε) (hP : P.Valid) (haux : P.δaux = QPConstEx.δT)
    (hn : 1 ≤ (X.ord.entry i).grade)
    (hq : (Weak.reset P X i:ℝ) ≤ 39/40 * (X.ord.entry i).grade)
    (a : ShellIx X.aIdx) {R : ℝ} (hr : 0 ≤ R)
    (hR : R ≤ P.ε ^ (-((X.ord.entry i).grade:ℝ)/20000)) :
    let g := X.ord.entry i
    let v := partner P.ε g.grade
    PZ.Ksh Birth.Stage.Cutoff.witness * R * (2 * (rate P.ε g.weight g.grade * v)) *
        ((a.conns.map (QAGauge.bracket X (P.ε ^ (157:ℝ)))).prod * v ^ a.conns.length) ≤
      rate P.ε (Weak.tWeight P X i a) (Weak.tGrade P X i a) / 2048 := by
  intro g v
  have he := h.pos
  have hb : 0 ≤ (a.conns.map (QAGauge.bracket X (P.ε ^ (157:ℝ)))).prod := by
    refine List.prod_nonneg (fun x hx => ?_)
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
    unfold QAGauge.bracket
    positivity
  have hm : a.conns.length + 1 ≤ 3 := Nat.succ_le_succ (ShellIx.conns_length a)
  have ht := h.crowd_pay hn hm hq hr hR
  rw [pow_succ] at ht
  have hW := mul_le_mul_of_nonneg_right ht
    (mul_nonneg hb (abs_nonneg (X.ord.entry i).weight))
  rw [le_div_iff₀ (by norm_num)]
  refine le_trans ?_ (total_le hP haux i a)
  unfold total rate v g
  linarith only [hW]

end QAShell
