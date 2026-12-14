import imbrie.LogCubedBareResponse
import imbrie.LogCubedBareResponseRates
import imbrie.LogCubedEpochFootprintTrial
import imbrie.ext.bounded_mbl.RatioShortLaw
import imbrie.LogSquaredRun

/-! # Clear-field response at the attained order of the bare epoch -/

noncomputable section

open MBL Matrix MeasureTheory Filter BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.LogCubedBareResponse

open FiniteOrder LogSquaredSweep Interaction LogCubedEpochFootprint

variable {L : ℕ}

/-- Clear pivots are compared only when the transverse support condition
holds. The physical paid family is recovered almost surely. -/
def paidAt (w : ℕ) (t : ℝ) (o : ℤ) (L : ℕ) : Disorder → Hulls L :=
  paidOn (fun ω => ∀ j, |transverse ω j| ≤ 1) (FiniteOrderHull.paid w (w+2) t o L)

theorem paidAt_ae (P : DisorderLaw) (w : ℕ) (t : ℝ) (o : ℤ) (L : ℕ) :
    paidAt w t o L =ᵐ[law P] FiniteOrderHull.paid w (w+2) t o L :=
  paidOn_ae_eq P (ae_transverse_bound P) _

structure Banks (L : ℕ) where
  D : Disorder → Interaction L (Region L)
  P : Disorder → Interaction L (Region L)
  R : Disorder → Interaction L (Region L)

def zeroBank (L : ℕ) : Interaction L (Region L) :=
  ⟨id, fun _ => 0, fun _ _ _ _ => Commute.zero_right _⟩

def startBanks (γ : ℝ) (o : ℤ) (L : ℕ) : Banks L :=
  ⟨fun _ => (zeroBank L).bySupport, fun _ => (zeroBank L).bySupport, fun ω => (bareFlips γ ω o L).bySupport⟩

def nextBanks (w : ℕ) (t : ℝ) (o : ℤ) (B : Banks L) : Banks L :=
  let g := Real.exp (-t/8)
  ⟨fun ω => ((B.D ω).append (B.R ω).diagPart).bySupport,
    fun ω => ((B.P ω).append (FiniteOrderTrial.deferred w g o ω (B.R ω))).bySupport,
    fun ω => ((SweptPulledLie.correction (FiniteOrderTrial.generator w g o ω (B.R ω))
      (((B.D ω).append (B.P ω)).append (B.R ω)) (FiniteOrderTrial.accepted w g o ω (B.R ω))).hermitianPart.short w).bySupport⟩

/-- A family of canonical banks carries the exact coefficients of a
physical state at each admissible sample. The field comparison is global
in the box at each changed pivot. -/
structure Responsive {γ t : ℝ} {o : ℤ} {n k w : ℕ} (B : Banks L) : Prop where
  indexed : ∀ ω, (B.R ω).region = id
  diagonal : BankResponse o (paidAt w t o L) B.D (μ k t) ((k:ℝ)*sourceRate 0 t)
  reserved : BankResponse o (paidAt w t o L) B.P (μ k t) (2*k*sourceRate 0 t)
  active : BankResponse o (paidAt w t o L) B.R (μ k t) (sourceRate k t)
  physical : ∀ ω : Disorder, (∀ j, |transverse ω j| ≤ 1) →
    ∃ x : State γ t o ω L n k w, Controlled x ∧
      x.D.bySupport = B.D ω ∧ x.P.bySupport = B.P ω ∧ x.R.bySupport = B.R ω
  reads : ∀ ω ω' S, Agree o (w+2) S ω ω' →
    (B.D ω).piece S = (B.D ω').piece S ∧ (B.P ω).piece S = (B.P ω').piece S ∧
      (B.R ω).piece S = (B.R ω').piece S

/-- The energy of the actual diagonal reconstructed from its support bank. -/
def Banks.energy (B : Banks L) (o : ℤ) (ω : Disorder) (s : Config L) : ℝ :=
  bareEnergy ω o s + (B.D ω).energy s

theorem Banks.energy_eq_state {γ t : ℝ} {o : ℤ} {n k w : ℕ} {ω : Disorder}
    (B : Banks L) (x : State γ t o ω L n k w) (eq : x.D.bySupport = B.D ω) :
    B.energy o ω = x.referenceEnergy := by
  have total : (B.D ω).total = x.D.total := by rw [← eq, Interaction.bySupport_total]
  funext s
  have ent := congrArg (fun T : Op L => (T s s).re) total
  simp only [Interaction.total, Matrix.sum_apply, Complex.re_sum] at ent
  exact congrArg (bareEnergy ω o s+·) ent

theorem Responsive.measurable_energy {γ t : ℝ} {o : ℤ} {n k w : ℕ} {B : Banks L}
    (old : Responsive (γ:=γ) (t:=t) (o:=o) (n:=n) (k:=k) (w:=w) B) (s : Config L) :
    Measurable fun ω => B.energy o ω s := by
  have bare : Measurable fun ω : Disorder => bareEnergy ω o s := by
    unfold bareEnergy field bond
    fun_prop
  exact bare.add (old.diagonal.measurable_energy s)

theorem Responsive.gapResponse {γ t : ℝ} {o : ℤ} {n k w : ℕ} {B : Banks L}
    (old : Responsive (γ:=γ) (t:=t) (o:=o) (n:=n) (k:=k) (w:=w) B)
    (hμ : 0 ≤ μ k t) :
    GapResponse o (paidAt w t o L) (B.energy o) (2*((k:ℝ)*sourceRate 0 t)) := by
  have bare : GapResponse o (paidAt w t o L) (fun ω s => bareEnergy ω o s) 0 := by
    intro ω s u i _ x y
    simp
  change GapResponse o (paidAt w t o L) (fun ω s => bareEnergy ω o s + (B.D ω).energy s) _
  simpa only [zero_add] using old.diagonal.install_gap hμ bare (fun _ _ h => h)

theorem response_weaken_slope {o : ℤ} {H : Disorder → Hulls L}
    {X : Disorder → Interaction L (Region L)} {ν s s' : ℝ}
    (h : BankResponse o H X ν s) (le : s ≤ s') :
    BankResponse o H X ν s' :=
  ⟨h.measurable_bank, fun ω i x y hx hy =>
    (h.secant ω i x y hx hy).trans (mul_le_mul_of_nonneg_right le (abs_nonneg _))⟩

theorem grouped_ext {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : Interaction L ι) (B : Interaction L κ) (eq : ∀ S, A.piece S = B.piece S) :
    A.bySupport = B.bySupport := by
  have reg : A.bySupport.region = B.bySupport.region := rfl
  have terms : A.bySupport.term = B.bySupport.term := funext eq
  generalize A.bySupport = A' at reg terms ⊢
  generalize B.bySupport = B' at reg terms ⊢
  cases A'
  cases B'
  congr

theorem response_start {γ t : ℝ} (size : |γ| = Real.exp (-t)) (t0 : 0 ≤ t)
    (o : ℤ) (n w : ℕ) (w0 : 1 ≤ w) :
    Responsive (γ:=γ) (t:=t) (o:=o) (n:=n) (k:=0) (w:=w) (startBanks γ o L) := by
  have zero : BankResponse o (paidAt w t o L) (fun _ => zeroBank L) (μ 0 t) 0 :=
    ⟨⟨fun _ => measurable_const, fun _ _ => MeasurableSet.const _⟩,
      by intro ω i x y f hx hy; simp [responseMass]⟩
  have flipResp : BankResponse o (paidAt w t o L) (fun ω => bareFlips γ ω o L) (μ 0 t) 0 := by
    refine ⟨FirstField.bareFlips_bank γ o L, ?_⟩
    intro ω i x y f hx hy
    have eq : bareFlips γ (f x) o L = bareFlips γ (f y) o L :=
      FirstField.flips_eq γ o ω i x y
    simp [responseMass,eq]
  refine ⟨fun _ => rfl, by simpa [startBanks] using zero.bySupport,
    by simpa [startBanks] using zero.bySupport,
    response_weaken_slope flipResp.bySupport (Real.exp_pos _).le, ?_, ?_⟩
  · intro ω amp
    obtain ⟨x,hx,hd,hp,hr⟩ := start_with_banks size t0 o L ω amp n w w0
    have zero_piece (S : Region L) : (zeroBank L).piece S = 0 := by
      apply Finset.sum_eq_zero
      intro T _
      change (if T = S then (0 : Op L) else 0) = 0
      split_ifs <;> rfl
    exact ⟨x,hx,grouped_ext x.D (zeroBank L) (fun S => (hd S).trans (zero_piece S).symm),
      grouped_ext x.P (zeroBank L) (fun S => (hp S).trans (zero_piece S).symm),hr⟩
  · intro ω ω' S same
    exact ⟨rfl,rfl,by
      change (bareFlips γ ω o L).bySupport.piece S = (bareFlips γ ω' o L).bySupport.piece S
      rw [piece_grouped,piece_grouped]
      exact bareFlips_piece_congr same⟩

private theorem physical_next {γ t : ℝ} {o : ℤ} {n k w : ℕ} {B : Banks L}
    (old : Responsive (γ:=γ) (t:=t) (o:=o) (n:=n) (k:=k) (w:=w) B)
    (budget : LogSquaredSweep.Prices n k t) (wide : 64*(n+2) ≤ w) :
    ∀ ω : Disorder, (∀ j, |transverse ω j| ≤ 1) →
      ∃ y : State γ t o ω L n (k+1) w, Controlled y ∧
        y.D.bySupport = (nextBanks w t o B).D ω ∧
        y.P.bySupport = (nextBanks w t o B).P ω ∧ y.R.bySupport = (nextBanks w t o B).R ω := by
  intro ω amp
  obtain ⟨x,hx,hD,hP,hR⟩ := old.physical ω amp
  obtain ⟨y,hy,yD,yP,yR⟩ := step_with_banks x hx budget wide
  let g := Real.exp (-t/8)
  have D (S : Region L) : x.D.piece S = (B.D ω).piece S := by rw [← hD,piece_grouped]
  have P (S : Region L) : x.P.piece S = (B.P ω).piece S := by rw [← hP,piece_grouped]
  have R (S : Region L) : x.R.piece S = (B.R ω).piece S := by rw [← hR,piece_grouped]
  refine ⟨y,hy,yD.trans (grouped_ext _ _ ?_), yP.trans (grouped_ext _ _ ?_),
    yR.trans (grouped_ext _ _ ?_)⟩
  · intro S
    simp only [piece_append, diag_piece, D, R]
  · intro S
    simp only [piece_append, deferred_piece, P, R]
  · intro S
    rw [piece_short,piece_short]
    split_ifs
    · rw [hermitianPart_piece,hermitianPart_piece]
      apply congrArg (fun X : Op L => (selfAdjointPart ℝ X : Op L))
      apply correction_piece_eq_on
      · intro T _
        have gen := generator_bySupport w g o ω x.R
        exact (congrArg (fun A : Interaction L (Region L) => A.term T) (gen.symm.trans
          (by rw [hR])) : _)
      · intro T _
        simp only [piece_append,D,P,R]
      · intro T _
        simp only [accepted_piece,R]
    · rfl

private theorem next_reads {γ t : ℝ} {o : ℤ} {n k w : ℕ} {B : Banks L}
    (old : Responsive (γ:=γ) (t:=t) (o:=o) (n:=n) (k:=k) (w:=w) B)
    (ω ω' : Disorder) (S : Region L) (same : Agree o (w+2) S ω ω') :
    ((nextBanks w t o B).D ω).piece S = ((nextBanks w t o B).D ω').piece S ∧
    ((nextBanks w t o B).P ω).piece S = ((nextBanks w t o B).P ω').piece S ∧
    ((nextBanks w t o B).R ω).piece S = ((nextBanks w t o B).R ω').piece S := by
  let g := Real.exp (-t/8)
  have previous (T : Region L) (sub : T ⊆ S) := old.reads ω ω' T (same.mono sub le_rfl)
  obtain ⟨d,p,r⟩ := previous S le_rfl
  refine ⟨by simp only [nextBanks, piece_grouped, piece_append, diag_piece, d, r], ?_, ?_⟩
  · simp only [nextBanks, piece_grouped, piece_append, p, deferred_piece_congr same r]
  · have raw (T : Region L) (sub : T ⊆ S) :
        (((B.D ω).append (B.P ω)).append (B.R ω)).piece T =
          (((B.D ω').append (B.P ω')).append (B.R ω')).piece T := by
      obtain ⟨d,p,r⟩ := previous T sub
      simp only [piece_append,d,p,r]
    have pass (T : Region L) (sub : T ⊆ S) :
        (FiniteOrderTrial.accepted w g o ω (B.R ω)).piece T =
          (FiniteOrderTrial.accepted w g o ω' (B.R ω')).piece T :=
      accepted_piece_congr (same.mono sub le_rfl) (previous T sub).2.2
    have gen (T : Region L) (sub : T ⊆ S) :
        (FiniteOrderTrial.generator w g o ω (B.R ω)).piece T =
          (FiniteOrderTrial.generator w g o ω' (B.R ω')).piece T :=
      generator_piece_congr (same.mono sub le_rfl) (fun K contained => (previous K (contained.trans sub)).2.2)
    simp only [nextBanks, piece_grouped, piece_short, hermitianPart_piece]
    split_ifs
    · apply congrArg (fun X : Op L => (selfAdjointPart ℝ X : Op L))
      exact correction_piece_eq_on S gen raw pass
    · rfl

theorem step_response_data {γ t : ℝ} {o : ℤ} {n k w : ℕ} {B : Banks L}
    (old : Responsive (γ:=γ) (t:=t) (o:=o) (n:=n) (k:=k) (w:=w) B)
    (budget : LogSquaredSweep.Prices n k t) (wide : 64*(n+2) ≤ w)
    (price : correctionSlope (4*Real.exp 1*gen k t/(μ k t-μ (k+1) t))
      (bulkMass t) (bulkMass t) (generatorRate k t/gen k t)
      ((k:ℝ)*sourceRate 0 t+2*k*sourceRate 0 t+sourceRate k t) (2*sourceRate k t) ≤
        sourceRate (k+1) t) :
    let pay := paidAt w t o L
    let A := fun ω => FiniteOrderTrial.generator w (Real.exp (-t/8)) o ω (B.R ω)
    let V := fun ω => FiniteOrderTrial.accepted w (Real.exp (-t/8)) o ω (B.R ω)
    let raw := fun ω => ((B.D ω).append (B.P ω)).append (B.R ω)
    BankResponse o pay A (μ k t) ((generatorRate k t/gen k t)*gen k t) ∧
      (∀ ω i, Clear (pay ω) i → (A ω).Bounded (μ k t) (gen k t)) ∧
      BankResponse o pay (fun ω => (SweptPulledLie.correction (A ω) (raw ω) (V ω)).hermitianPart)
        (μ (k+1) t) (sourceRate (k+1) t) ∧
      Responsive (γ:=γ) (t:=t) (o:=o) (n:=n) (k:=k+1) (w:=w) (nextBanks w t o B) := by
  let paid := paidAt w t o L
  let g := Real.exp (-t/8)
  let A := fun ω => FiniteOrderTrial.generator w g o ω (B.R ω)
  let S := fun ω => FiniteOrderTrial.accepted w g o ω (B.R ω)
  let F := fun ω => FiniteOrderTrial.deferred w g o ω (B.R ω)
  let X := fun ω => ((B.D ω).append (B.P ω)).append (B.R ω)
  have diff : μ k t-μ (k+1) t = 16 := by unfold μ; push_cast; ring
  have loss : μ (k+1) t < μ k t := by linarith
  have out0 : 0 ≤ μ (k+1) t := by linarith only [budget.room]
  have in0 : 0 ≤ μ k t := out0.trans loss.le
  have keep (ω : Disorder) (i : Fin L) (h : Clear (paid ω) i) :
      Clear (FiniteOrderHull.paid w (w+2) t o L ω) i := (clear_paidOn.mp h).2
  have atSample (ω : Disorder) (i : Fin L) (h : Clear (paid ω) i) :
      (B.R ω).Intervals ∧ (∀ S, (B.R ω).term S ≠ 0 → S.card ≤ w) ∧
      (B.R ω).Bounded (μ k t) (slack t*mass k t) ∧ (X ω).Bounded (μ k t) (bulkMass t) := by
    obtain ⟨x,hx,hD,hP,hR⟩ := old.physical ω (clear_paidOn.mp h).1
    rw [← hR]
    have raw : (X ω).Bounded (μ k t) (bulkMass t) := by
      dsimp [X]
      rw [← hD,← hP,← hR]
      exact fun j => (Interaction.bounded_append (Interaction.bounded_append
        (Interaction.bySupport_bounded hx.wd) (Interaction.bySupport_bounded hx.wp))
        (Interaction.bySupport_bounded hx.wr) j).trans budget.input
    refine ⟨grouped_intervals x.ri,?_,Interaction.bySupport_bounded hx.wr,raw⟩
    intro T nz
    obtain ⟨j,rfl,live⟩ := Interaction.bySupport_witness x.R T nz
    exact x.rwid j live
  obtain ⟨ac,de,gen⟩ := trial_response w (w+2) w le_rfl le_rfl t o paid keep B.R old.indexed
    (fun ω i h => (atSample ω i h).1) (fun ω i h => (atSample ω i h).2.1) in0 le_rfl
    (fun ω i h => (atSample ω i h).2.2.1) old.active
  have a0 : 0 < LogSquaredSweep.gen k t := Real.exp_pos _
  have gen' : BankResponse o paid A (μ k t) ((generatorRate k t / LogSquaredSweep.gen k t)*LogSquaredSweep.gen k t) := by
    rw [div_mul_cancel₀ _ a0.ne']
    exact gen
  have aBound (ω : Disorder) (i : Fin L) (h : Clear (paid ω) i) :
      (A ω).Bounded (μ k t) (LogSquaredSweep.gen k t) := by
    obtain ⟨ints,wd,bd,_⟩ := atSample ω i h
    have hA := FiniteOrderTrial.generator_weighted w g (Real.exp_pos _) o ω in0
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) ints
      (fun T nz => by simpa only [old.indexed ω,id_eq] using wd T nz) bd
    exact fun j => (hA j).trans budget.generator
  have sBound (ω : Disorder) (i : Fin L) (h : Clear (paid ω) i) :
      (S ω).Bounded (μ k t) (bulkMass t) := fun j =>
    ((FiniteOrderTrial.source_weighted w g o ω (atSample ω i h).2.2.1).1 j).trans budget.accepted
  have qsmall : 4*Real.exp 1*LogSquaredSweep.gen k t/(μ k t-μ (k+1) t) < 1 := by
    rw [diff, div_lt_iff₀ (by norm_num : (0:ℝ)<16)]
    have fee : 4*Real.exp 1 ≤ 16 := by linarith only [Real.exp_one_lt_d9]
    have one : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr
      (by linarith only [Nat.cast_nonneg (α := ℝ) n])
    have aHalf : LogSquaredSweep.gen k t ≤ 1/2 := by linarith only [budget.motion,one]
    linarith only [mul_le_mul_of_nonneg_right fee a0.le, aHalf]
  have ret := full_correction_response A X S out0 loss (Real.exp_pos _).le
    (Real.exp_pos _).le (Real.exp_pos _).le
    (by unfold generatorRate slack mass sourceRate LogSquaredSweep.gen; positivity)
    aBound (fun ω i h => (atSample ω i h).2.2.2) sBound gen'
    ((old.diagonal.append old.reserved).append old.active) ac qsmall
  have full := ret.hermitianPart
  refine ⟨gen',aBound,⟨full.measurable_bank, fun ω i x y hx hy =>
    (full.secant ω i x y hx hy).trans (mul_le_mul_of_nonneg_right price (abs_nonneg _))⟩,
    fun _ => rfl, ?_,?_,response_weaken_slope (full.short w).bySupport price,
    physical_next old budget wide,next_reads old⟩
  · apply response_weaken_slope ((old.diagonal.append old.active.diagPart).weaken_weight loss.le).bySupport
    have rates := sourceRate_le budget.pos k
    push_cast
    linarith only [rates]
  · apply response_weaken_slope ((old.reserved.append de).weaken_weight loss.le).bySupport
    have rates := sourceRate_le budget.pos k
    push_cast
    linarith only [rates]

/-- The response bounds are inherited by the same physical runs that
supply the terminal bare-epoch input, at any admissible linear depth. -/
theorem reaches_response : ∀ᶠ t : ℝ in atTop, ∀ n w : ℕ, (n:ℝ) ≤ t/2048 →
    64*(n+2) ≤ w → ∀ γ : ℝ, |γ| = Real.exp (-t) → ∀ (o : ℤ) (L : ℕ),
    ∃ B : Banks L, Responsive (γ:=γ) (t:=t) (o:=o) (n:=n) (k:=n) (w:=w) B := by
  filter_upwards [LogSquaredSweep.prices,response_price,eventually_ge_atTop (0:ℝ)]
    with t fees response t0
  intro n w cap wide γ size o L
  have run (k : ℕ) (inside : k ≤ n) :
      ∃ B : Banks L, Responsive (γ:=γ) (t:=t) (o:=o) (n:=n) (k:=k) (w:=w) B := by
    induction k with
    | zero => exact ⟨_, response_start size t0 o n w (by omega)⟩
    | succ k ih =>
      obtain ⟨B,h⟩ := ih (by omega)
      exact ⟨_,(step_response_data h (fees n k cap (by omega)) wide (response n k cap (by omega))).2.2.2⟩
  exact run n le_rfl

/-- At the attained linear depth the accumulated slope is uniformly
smaller than one, with room to use the installed first-epoch window law. -/
theorem handoff_slope_le_one {t : ℝ} {n : ℕ} (cap : (n:ℝ) ≤ t/2048) :
    2*((n:ℝ)*sourceRate 0 t) ≤ 1 := by
  have t0 : 0 ≤ t := by linarith only [cap,Nat.cast_nonneg (α := ℝ) n]
  have count : 2*(n:ℝ) ≤ Real.exp (t/64) := by
    linarith only [cap,t0,Real.add_one_le_exp (t/64)]
  have base : sourceRate 0 t = Real.exp (-(1/2:ℝ)*t) := by norm_num [sourceRate]
  rw [← mul_assoc,base]
  refine (mul_le_mul_of_nonneg_right count (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_one_iff]
  linarith only [t0]

end ImbrieModel.Multiscale.LogCubedBareResponse
