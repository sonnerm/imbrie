import imbrie.LogCubedBareRunResponse
import imbrie.LogPowerBareErrorBounds
import imbrie.FrozenEpochAnalyticResponse

/-! # The discarded bare interaction as a canonical function of the disorder -/
noncomputable section
open MBL Matrix BoundedMBL BoundedMBL.Multiscale MeasureTheory Filter
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.LogCubedBareResponse
open FiniteOrder LogSquaredSweep Interaction LogCubedEpochFootprint
variable {L : ℕ}

def errorUpdate {α β χ : Type} [Fintype α] [Fintype β] [Fintype χ]
    (w : ℕ) (A : Interaction L α) (raw : Interaction L β) (V : Interaction L χ)
    (E : Interaction L (Region L)) :=
  ((errorTransport A E).append ((SweptPulledLie.correction A raw V).hermitianPart.long w)).bySupport

def nextError (w : ℕ) (t : ℝ) (o : ℤ) (B : Banks L)
    (E : Disorder → Interaction L (Region L)) (ω : Disorder) :=
  errorUpdate w (FiniteOrderTrial.generator w (Real.exp (-t/8)) o ω (B.R ω))
    (((B.D ω).append (B.P ω)).append (B.R ω))
    (FiniteOrderTrial.accepted w (Real.exp (-t/8)) o ω (B.R ω)) (E ω)

theorem long_piece {ι : Type} [Fintype ι] (X : Interaction L ι) (w : ℕ) (S : Region L) :
    (X.long w).piece S = if w ≤ S.card then X.piece S else 0 := by
  by_cases yes : w ≤ S.card
  · simp only [yes,ite_true,piece,long,select]
    apply Finset.sum_congr rfl
    intro j _
    by_cases eq : X.region j = S <;> simp [eq,yes]
  · simp only [yes,ite_false,piece,long,select]
    apply Finset.sum_eq_zero
    intro j _
    by_cases eq : X.region j = S <;> simp [eq,yes]

/-- Transporting the long interaction adds no disorder-read radius.
All participating coefficients live on subsets of the output support. -/
theorem errorUpdate_congr {ι κ χ ξ α β : Type} [Fintype ι] [Fintype κ] [Fintype χ]
    [Fintype ξ] [Fintype α] [Fintype β] {A : Interaction L ι} {A' : Interaction L κ}
    {X : Interaction L χ} {X' : Interaction L ξ} {V : Interaction L α} {V' : Interaction L β}
    {E E' : Interaction L (Region L)} (w : ℕ) (S : Region L)
    (ga : ∀ T ⊆ S, A.piece T = A'.piece T) (raw : ∀ T ⊆ S, X.piece T = X'.piece T)
    (v : ∀ T ⊆ S, V.piece T = V'.piece T) (e : ∀ T ⊆ S, E.piece T = E'.piece T) :
    (errorUpdate w A X V E).term S = (errorUpdate w A' X' V' E').term S := by
  simp only [errorUpdate,Interaction.bySupport,errorTransport,piece_append,lieTail_piece,
    lieTail_term_eq_on transportCoeff S ga e,e S le_rfl,long_piece,hermitianPart_piece,
    correction_piece_eq_on S ga raw v]

structure ErrorControl {γ t : ℝ} {o : ℤ} {n k w : ℕ}
    (B : Banks L) (E : Disorder → Interaction L (Region L)) : Prop where
  regular : Responsive (γ:=γ) (t:=t) (o:=o) (n:=n) (k:=k) (w:=w) B
  error_response : BankResponse o (paidAt w t o L) E (errorWeight k t) (errorSlope k t)
  error_reads : ∀ ω ω' S, Agree o (w+2) S ω ω' → (E ω).piece S = (E ω').piece S
  same_state : ∀ ω : Disorder, (∀ j, |transverse ω j| ≤ 1) →
    ∃ x : State γ t o ω L n k w, Controlled x ∧
      x.D.bySupport = B.D ω ∧ x.P.bySupport = B.P ω ∧ x.R.bySupport = B.R ω ∧
      (E ω).total = x.E ∧ (E ω).Intervals ∧ (E ω).Bounded (errorWeight k t) (errorPrice n k t)

theorem errorControl_start {γ t : ℝ} (size : |γ| = Real.exp (-t)) (ht : 0 ≤ t)
    (o : ℤ) (n w : ℕ) (hw : 1 ≤ w) :
    ErrorControl (γ:=γ) (t:=t) (o:=o) (n:=n) (k:=0) (w:=w) (startBanks γ o L) (fun _ => zeroBank L) := by
  refine ⟨response_start size ht o n w hw,⟨⟨fun _ => measurable_const,fun _ _ => MeasurableSet.const _⟩,
    ?_⟩,fun _ _ _ _ => rfl,?_⟩
  · intro ω i x y f hx hy
    simp [responseMass,errorSlope]
  · intro ω amp
    obtain ⟨x,hx,d,p,r,z⟩ := start_with_error_bank size ht o L ω amp n w hw
    have empty (S : Region L) : (zeroBank L).piece S = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      change (if j = S then (0 : Op L) else 0) = 0
      split_ifs <;> rfl
    refine ⟨x,hx,grouped_ext _ _ (fun S => (d S).trans (empty S).symm),
      grouped_ext _ _ (fun S => (p S).trans (empty S).symm),r,?_,fun _ nz => (nz rfl).elim,?_⟩
    · simp [z,zeroBank,total]
    · intro i
      simp [zeroBank,Interaction.weight,errorPrice]

theorem nextError_reads {γ t : ℝ} {o : ℤ} {n k w : ℕ} {B : Banks L} {E}
    (h : ErrorControl (γ:=γ) (t:=t) (o:=o) (n:=n) (k:=k) (w:=w) B E)
    (ω ω' : Disorder) (S : Region L) (same : Agree o (w+2) S ω ω') :
    (nextError w t o B E ω).piece S = (nextError w t o B E ω').piece S := by
  let eqs (T : Region L) (sub : T ⊆ S) := h.regular.reads ω ω' T (same.mono sub le_rfl)
  simp only [nextError,errorUpdate,piece_grouped]
  apply errorUpdate_congr (A:=FiniteOrderTrial.generator w (Real.exp (-t/8)) o ω (B.R ω))
    (A':=FiniteOrderTrial.generator w (Real.exp (-t/8)) o ω' (B.R ω'))
    (X:=((B.D ω).append (B.P ω)).append (B.R ω)) (X':=((B.D ω').append (B.P ω')).append (B.R ω'))
    (V:=FiniteOrderTrial.accepted w (Real.exp (-t/8)) o ω (B.R ω))
    (V':=FiniteOrderTrial.accepted w (Real.exp (-t/8)) o ω' (B.R ω')) (E:=E ω) (E':=E ω') w S
  · intro T sub
    exact generator_piece_congr (same.mono sub le_rfl) fun K inside => (eqs K (inside.trans sub)).2.2
  · intro T sub
    simp only [piece_append,(eqs T sub).1,(eqs T sub).2.1,(eqs T sub).2.2]
  · intro T sub
    exact accepted_piece_congr (same.mono sub le_rfl) (eqs T sub).2.2
  · intro T sub
    exact h.error_reads ω ω' T (same.mono sub le_rfl)

end ImbrieModel.Multiscale.LogCubedBareResponse
