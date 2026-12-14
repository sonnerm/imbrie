import imbrie.QAGaugeWindowSeries
import imbrie.QAGaugeWindowComm

/-! # Weighted sums for noncrowded shells

Use the original grade of the principal, and pay for every
connector of a shell at a freely chosen rate. The constant
depends only on the weighted sum over actual connectors.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX PX.PW

namespace QAGauge

variable {L : ℕ} {Y : GState L} {P : Params} {i : Y.st.ord.idx} {D a : ℝ}

def bracket (X : State L) (D : ℝ) (j : X.aIdx) :=
  |(X.atom j).weight| * D ^ (X.atom j).grade

def multiplier (P : Params) (Y : GState L) (i : Y.st.ord.idx) (D : ℝ) :=
  |P.Ksh| * shellFactor (connectorSum Y.st i (bracket Y.st D))

def allowance (P : Params) (Y : GState L) (D a : ℝ) (t : ShellIx Y.st.aIdx) :=
  |P.Ksh| * a * (t.conns.map (bracket Y.st D)).prod

theorem charge_sum (hi : i ∈ QULocNF.shortN P Y.st (QUNv.lF P Y))
    (hD : 0 ≤ D) (ha : 0 ≤ a)
    {f : QULocNF.AccN P Y.st (QUNv.lF P Y) → ℝ}
    (hf : ∀ x ∈ QUNv.fib P Y i, f x ≤ allowance P Y D a x.1.2) :
    ∑ x ∈ QUNv.fib P Y i, f x ≤ multiplier P Y i D * a := by
  have he : ∑ x ∈ QUNv.fib P Y i, allowance P Y D a x.1.2 =
      ∑ t ∈ Weak.acc P Y.st i, allowance P Y D a t := by
    symm
    refine Finset.sum_bij
      (fun t ht => (⟨(i, t), (I1JNat.mem_accSet P Y.st (QUNv.lF P Y) (i, t)).2 ⟨hi, ht⟩⟩ :
        QULocNF.AccN P Y.st (QUNv.lF P Y)))
      (fun _ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
      (fun a _ b _ h => congrArg (fun x : QULocNF.AccN P Y.st (QUNv.lF P Y) => x.1.2) h)
      (fun x hx => ?_) (fun _ _ => rfl)
    obtain ⟨⟨i', t⟩, hm⟩ := x
    obtain rfl : i' = i := (Finset.mem_filter.1 hx).2
    exact ⟨t, ((I1JNat.mem_accSet P Y.st (QUNv.lF P Y) (i', t)).1 hm).2, rfl⟩
  refine (Finset.sum_le_sum hf).trans (he.le.trans ?_)
  have hh : 0 ≤ |P.Ksh| * a := mul_nonneg (abs_nonneg _) ha
  exact (shell_total Y.st i (Weak.acc P Y.st i) (Finset.filter_subset _ _) _
    (bracket Y.st D) (fun j => by unfold bracket; positivity) hh
      (fun _ _ => le_rfl)).trans_eq (by unfold multiplier; ring)

theorem bracket_prod (X : State L) (D : ℝ) (c : List X.aIdx) :
    (c.map (bracket X D)).prod =
      |(c.map (fun j => (X.atom j).weight)).prod| *
        D ^ (c.map (fun j => (X.atom j).grade)).sum := by
  induction c with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons,List.prod_cons,ih]
    simp only [bracket,List.map_cons,List.prod_cons,List.sum_cons,abs_mul,pow_add]
    ring

theorem shellMass_le (hi : i ∈ QULocNF.shortN P Y.st (QUNv.lF P Y))
    (hc : ¬ Weak.Crowded P Y.st i) (hP : P.Valid) :
    let g := Y.st.ord.entry i
    shellMass P Y i ≤ multiplier P Y i P.Γ * (|g.weight| * P.Γ ^ g.grade) := by
  intro g
  have hΓ : 0 ≤ P.Γ := Real.rpow_nonneg hP.ε_pos.le _
  refine charge_sum hi hΓ (by positivity : 0 ≤ |g.weight| * P.Γ ^ g.grade) ?_
  intro x hx
  have hix := (Finset.mem_filter.1 hx).2
  apply le_trans (le_abs_self _)
  rw [radius,hix,Weak.tM,Weak.tWeight,Weak.tGrade,Weak.reset,ite_eq_right hc,
    Nat.sub_self,pow_zero,mul_one,Params.M,abs_mul,abs_mul,abs_mul,
    abs_of_nonneg (pow_nonneg hΓ _),pow_add,allowance,bracket_prod]
  unfold g
  exact le_of_eq (by ring)

end QAGauge
