import imbrie.ClearSweep
import imbrie.ContractedExterior

/-! # Grouped field response of the outgoing clear remainder

The real off-diagonal projection is linear over the reals and costs at most
two in operator norm. Paying an entire support therefore commutes with
grouping. The two field values may use different interaction labels.
-/

noncomputable section
open MBL BoundedMBL BoundedMBL.Multiscale MeasureTheory Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.ClearRemainderField
open Interaction ClearDiagonalField
variable {L : ℕ} {ι κ χ η : Type} [Fintype ι] [Fintype κ] [Fintype χ] [Fintype η]

private theorem off_piece (N : Interaction L ι) (S : Region L) :
    N.offPart.piece S = N.piece S - realDiag (N.piece S) := by
  calc
    _ = N.piece S-N.diagPart.piece S := piece_difference N N.diagPart rfl S
    _ = _ := by
      congr 1
      let W := N.select fun j => N.region j=S
      change _ = realDiag W.total
      rw [← W.diagPart_total]
      apply Finset.sum_congr rfl
      intro j _
      by_cases eq : N.region j=S <;> simp [W,select,diagPart,eq,realDiag]

theorem offPart_response_le (N : Interaction L ι) (N' : Interaction L κ) (ν : ℝ) :
    responseMass ν N.offPart N'.offPart ≤ 2*responseMass ν N N' := by
  unfold responseMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  rw [off_piece,off_piece,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  let X := N.piece S
  let Y := N'.piece S
  have diag : realDiag (X-Y)=realDiag X-realDiag Y := by
    simp only [realDiag,Matrix.sub_apply,Complex.sub_re,Complex.ofReal_sub,← diagonal_sub]
  change ‖X-realDiag X-(Y-realDiag Y)‖≤2*‖X-Y‖
  rw [show X-realDiag X-(Y-realDiag Y)=X-Y-realDiag (X-Y) by rw [diag]; abel]
  exact (norm_sub_le ..).trans (by linarith only [norm_realDiag (X-Y)])

/-- The raw bank consists of the unrotated kept interaction and the real
off-diagonal part of the exact nonlinear correction. -/
theorem response_le (A A' : Interaction L ι) (R R' : Interaction L κ)
    (V V' : Interaction L χ) (K K' : Interaction L η) (ν : ℝ) :
    responseMass ν (ClearSweep.remainder A R V K) (ClearSweep.remainder A' R' V' K') ≤
    responseMass ν K K' + 2*responseMass ν (SweptPulledLie.correction A R V) (SweptPulledLie.correction A' R' V')  := by
  let T := SweptPulledLie.correction A R V
  let U := SweptPulledLie.correction A' R' V'
  exact (ClearLiePrice.appended K K' T.offPart U.offPart ν).trans
    (add_le_add le_rfl (offPart_response_le T U ν))

/-- The loss between the incoming and outgoing field weights is explicit;
the same lemma can be used with different weights at every scale. -/
theorem remainder_secant (A A' : Interaction L ι) (R R' : Interaction L κ)
    (V V' : Interaction L χ) (K K' : Interaction L η) {μ ν M z h : ℝ}
    (hν : 0≤ν) (hμ : ν<μ) (hM : 0<M) (hz : 0<z) (hh : 0≤h)
    (small : (4*Real.exp 1*M/(μ-ν))*z ≤ 1/2)
    (ga : A.Bounded μ (M*z)) (ga' : A'.Bounded μ (M*z))
    (rb : R.Bounded μ (M*z)) (vb : V.Bounded μ (M*z))
    (da : responseMass μ A A'≤M*h) (dr : responseMass μ R R'≤M*h)
    (dv : responseMass μ V V'≤M*h) :
    responseMass ν (ClearSweep.remainder A R V K) (ClearSweep.remainder A' R' V' K') ≤
      responseMass ν K K' + (36*M*(4*Real.exp 1*M/(μ-ν))*z)*h := by
  apply (response_le A A' R R' V V' K K' ν).trans
  apply add_le_add le_rfl
  have cost := ClearLiePrice.correction_price_variable A A' R R' V V' hν hμ hM hz hh small ga ga' rb vb da dr dv
  linarith only [cost]

/-- A pointwise site-mass estimate obtained directly from both Lie tails.
The commutator cancellation used in the frame identity is unnecessary here. -/
theorem remainder_bounded (A : Interaction L ι) (R : Interaction L κ) (V : Interaction L χ)
    (K : Interaction L η) (ia : A.Intervals) (ir : R.Intervals) (iv : V.Intervals)
    {μ ν a b v e : ℝ} (hn : 0≤ν) (hm : ν<μ) (ha : 0≤a) (hb : 0≤b) (hv : 0≤v)
    (ga : A.Bounded μ a) (rb : R.Bounded μ b) (vb : V.Bounded μ v) (kb : K.Bounded ν e)
    (small : 4*Real.exp 1*a/(μ-ν)<1) :
    let q := 4*Real.exp 1*a/(μ-ν)
    (ClearSweep.remainder A R V K).Bounded ν (e+2*((b+2*v)*q/(1-q))) := by
  intro q
  let U := SweptPulledLie.kept R V
  have keptB : U.Bounded μ (b+v) := by
    apply bounded_append rb
    intro j
    simpa [scaled,weight] using vb j
  have keptI : U.Intervals := intervals_append ir (intervals_scaled iv _)
  have part₁ := (lieTail_cert_any A V elimCoeff (by norm_num [elimCoeff]) elimCoeff_bounds ia iv
    hn hm ha hv ga vb small).2.1
  have part₂ := (lieTail_cert_any A U transportCoeff (by simp [transportCoeff]) transportCoeff_bounds ia keptI
    hn hm ha (add_nonneg hb hv) ga keptB small).2.1
  have price : (SweptPulledLie.correction A R V).Bounded ν ((b+2*v)*q/(1-q)) := by
    rw [show (b+2*v)*q/(1-q) = v*q/(1-q)+(b+v)*q/(1-q) by ring]
    exact bounded_append part₁ part₂
  exact bounded_append kb ((SweptPulledLie.correction A R V).offPart_bound price)

private theorem selected_piece (N : Interaction L ι) (p : Region L → Prop) (S : Region L)
    [DecidablePred fun j => p (N.region j)] :
    (N.select (fun j => p (N.region j))).piece S = if p S then N.piece S else 0 := by
  by_cases hs : p S
  · rw [ite_eq_left hs]
    apply Finset.sum_congr rfl
    intro j _
    by_cases eq : N.region j=S <;> simp [select,eq,hs]
  · rw [ite_eq_right hs]
    apply Finset.sum_eq_zero
    intro j _
    by_cases eq : N.region j=S <;> simp [select,eq,hs]

/-- Endpoint selectors need only agree as predicates on supports. The
interaction labels and their assignments to supports can change. -/
theorem select_response_le (N : Interaction L ι) (N' : Interaction L κ)
    (p q : Region L → Prop) (ν : ℝ) (stable : ∀ S, p S ↔ q S)
    [dp : DecidablePred fun j => p (N.region j)] [dq : DecidablePred fun j => q (N'.region j)] :
    responseMass ν (N.select (fun j => p (N.region j))) (N'.select (fun j => q (N'.region j)))
      ≤ responseMass ν N N' := by
  unfold responseMass
  apply Finset.sum_le_sum
  intro S _
  rw [selected_piece,selected_piece,← propext (stable S)]
  by_cases eq : p S
  · simp only [eq,ite_true,le_refl]
  · simp only [eq,ite_false,sub_self,norm_zero,mul_zero]
    positivity

theorem exterior_response_le (B B' : Hulls L) (N : Interaction L ι) (N' : Interaction L κ)
    (ν : ℝ) (stable : ∀ S : Region L, (∃ I ∈ B, S ⊆ I) ↔ ∃ I ∈ B', S ⊆ I) :
    responseMass ν (N.select (fun j => ¬Internal B N j)) (N'.select (fun j => ¬Internal B' N' j))
      ≤ responseMass ν N N' := by
  exact select_response_le N N' (fun S : Region L => ¬∃ I∈B, S⊆I) (fun S : Region L => ¬∃ I∈B', S⊆I) ν
    (fun S => not_congr (stable S)) (dp := inferInstanceAs (DecidablePred fun j => ¬Internal B N j))
    (dq := inferInstanceAs (DecidablePred fun j => ¬Internal B' N' j))

section Measurability
variable {Ω : Type*} [MeasurableSpace Ω]

private theorem realDiag_measurable (X : Ω → Op L) (m : Measurable X) :
    Measurable fun ω => realDiag (X ω) := by
  apply Measurable.of_eval_matrix
  intro s t
  by_cases eq : s=t
  · subst t
    simpa only [realDiag,diagonal_apply_eq,Function.comp_def] using
      Complex.measurable_ofReal.comp (Complex.measurable_re.comp (m.eval_matrix (i:=s) (j:=s)))
  · simp [realDiag,diagonal_apply_ne _ eq,measurable_const]

omit [Fintype ι] in
theorem measurable_offPart (N : Ω → Interaction L ι) (mn : MeasurableBank N) :
    MeasurableBank fun ω => (N ω).offPart :=
  ⟨fun j => (mn.term j).sub (realDiag_measurable (fun ω => (N ω).term j) (mn.term j)), mn.region⟩

omit [Fintype η] in
theorem measurable_remainder (A : Ω → Interaction L ι) (R : Ω → Interaction L κ)
    (V : Ω → Interaction L χ) (K : Ω → Interaction L η) (ma : MeasurableBank A)
    (mr : MeasurableBank R) (mv : MeasurableBank V) (mk : MeasurableBank K) :
    MeasurableBank fun ω => ClearSweep.remainder (A ω) (R ω) (V ω) (K ω) := by
  let T := fun ω => SweptPulledLie.correction (A ω) (R ω) (V ω)
  have mt := ma.correction mr mv
  constructor
  · rintro (j|j)
    · exact mk.term j
    · exact (mt.term j).sub (realDiag_measurable (fun ω => (T ω).term j) (mt.term j))
  · rintro (j|j)
    · exact mk.region j
    · exact mt.region j

omit [Fintype ι] in
/-- A Borel paid-hull membership predicate suffices, even if supports vary. -/
theorem measurable_exterior (B : Ω → Hulls L) (N : Ω → Interaction L ι)
    (mb : ∀ I, MeasurableSet {ω | I∈B ω}) (mn : MeasurableBank N) :
    MeasurableBank fun ω => (N ω).select fun j => ¬Internal (B ω) (N ω) j := by
  constructor
  · intro j
    have subset (I : Region L) : MeasurableSet {ω | (N ω).region j ⊆ I} := by
      have eq : {ω | (N ω).region j ⊆ I} =
          ⋃ S : Region L, if S ⊆ I then {ω | (N ω).region j = S} else ∅ := by
        ext ω
        simp only [Set.mem_iUnion]
        constructor
        · intro h
          change (N ω).region j ⊆ I at h
          exact ⟨(N ω).region j, by rw [ite_eq_left h]; rfl⟩
        · rintro ⟨S,mem⟩
          split_ifs at mem with incl
          · change (N ω).region j ⊆ I
            simpa only [show (N ω).region j=S from mem] using incl
          · exact mem.elim
      rw [eq]
      apply MeasurableSet.iUnion
      intro S
      split_ifs
      · exact mn.region j S
      · exact MeasurableSet.empty
    have inside : MeasurableSet {ω | Internal (B ω) (N ω) j} := by
      simp only [Internal, Set.ofPred_exists, Set.ofPred_and]
      exact MeasurableSet.iUnion fun I => (mb I).inter (subset I)
    exact (mn.term j).ite inside.compl measurable_const
  · exact mn.region

omit [Fintype η] in
theorem measurable_exterior_remainder (B : Ω → Hulls L) (A : Ω → Interaction L ι)
    (R : Ω → Interaction L κ) (V : Ω → Interaction L χ) (K : Ω → Interaction L η)
    (mb : ∀ I, MeasurableSet {ω | I∈B ω}) (ma : MeasurableBank A)
    (mr : MeasurableBank R) (mv : MeasurableBank V) (mk : MeasurableBank K) :
    MeasurableBank fun ω =>
      let N := ClearSweep.remainder (A ω) (R ω) (V ω) (K ω)
      N.select fun j => ¬Internal (B ω) N j :=
  measurable_exterior B _ mb (measurable_remainder A R V K ma mr mv mk)

end Measurability
end ImbrieModel.Multiscale.ClearRemainderField
