import imbrie.FrozenEpochRunBounds
import imbrie.LogSquaredFrame
/-! # Iteration against one frozen diagonal and its inherited reserve -/

noncomputable section
open MBL MBL.Imbrie MBL.LightCone Matrix NormedSpace BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.FrozenEpoch
open LogCubedEpochRates

variable {γ t A ν : ℝ} {o : ℤ} {ω : Disorder} {L d j : ℕ} {marks old : Region L}
variable {κ : Type} [Fintype κ]

/-- Only the diagonal and reserved terms generated in this epoch enter the
small drift budgets. The background contains the previous epochs' reserve. -/
abbrev Stage (γ t : ℝ) (o : ℤ) (ω : Disorder) (L : ℕ) (A ν : ℝ) (j : ℕ)
    (marks : Region L) (background : Op L) :=
  FiniteOrder.State γ t o ω L (rotations ν) j (width A) marks background
    (2*spent A j) (mass A j) (error A ν j)

structure Control {background : Op L} (U₀ : Frame L) (x : Stage γ t o ω L A ν j marks background)
    (slots : ℕ := 2*rotations ν+1) : Prop where
  wd : x.D.Bounded (weight ν j) (spent A j)
  wp : x.P.Bounded (weight ν j) (2*spent A j)
  wr : x.R.Bounded (weight ν j) (mass A j)
  localError : ∃ E : Interaction L (Region L), E.total = x.E ∧ E.Intervals ∧
    E.Bounded (errorWeight ν j) (error A ν j)
  product : ∃ V : Frame L, x.U = V*U₀ ∧ LogSquaredSweep.Transport slots j V

/-- The exact weighted bank represented by the state's discarded operator. -/
structure Discarded {background : Op L} (x : Stage γ t o ω L A ν j marks background)
    (E : Interaction L (Region L)) : Prop where
  total : E.total = x.E
  intervals : E.Intervals
  bounded : E.Bounded (errorWeight ν j) (error A ν j)

private def empty (L : ℕ) : Interaction L Empty := ⟨Empty.elim,Empty.elim,fun j => j.elim⟩

theorem start_with_banks {slots : ℕ} (c : Room A ν d) (U : Frame L) (background : Op L)
    {ι : Type} [Fintype ι] (X : Interaction L ι) (xi : X.Intervals) (herm : ∀ j, (X.term j).IsHermitian)
    (bd : X.Bounded ν (Real.exp (-A)))
    (form : inEigenbasis U (boxHam γ ω o L) = background + X.total) :
    ∃ x : Stage γ t o ω L A ν 0 marks background, Control U x slots ∧
      (∀ S, x.D.piece S = 0) ∧ (∀ S, x.P.piece S = 0) ∧
      x.R.bySupport = (X.short (width A)).bySupport ∧ Discarded x (X.long (width A)).bySupport := by
  let W := width A
  let R := X.short W
  let E := X.long W
  have ηeq : errorWeight ν 0 = ν-ν/4 := by simp [errorWeight,weight]
  have μeq : weight ν 0 = ν := by simp [weight]
  have m0 : mass A 0 = Real.exp (-A) := by simp [mass]
  have err0 : error A ν 0 = discard A ν := by norm_num [error]
  have ν0 : 0 ≤ ν := by linarith only [c.warm]
  have η0 : 0 ≤ errorWeight ν 0 := by rw [ηeq]; linarith
  have eb : E.Bounded (errorWeight ν 0) (error A ν 0) := by
    have h := Interaction.long_bounded (by rw [ηeq]; linarith : errorWeight ν 0 ≤ ν) bd W
    have cut := discard_budget ν0 (by linarith only [c.cold] : 64 ≤ A)
    have gap : ν-errorWeight ν 0 = ν/4 := by rw [ηeq]; ring
    intro i
    apply (h i).trans
    rw [gap,err0]
    have price : Real.exp (-A) ≤ 1/2 := m0 ▸ c.mass_half 0
    exact (mul_le_mul (by simpa only [← neg_mul,W] using cut) price
      (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq (by unfold discard; ring)
  have rb : R.Bounded (weight ν 0) (mass A 0) := by
    rw [μeq,m0]; exact Interaction.bounded_select _ bd
  let x : Stage γ t o ω L A ν 0 marks background := {
    DI := Empty
    PI := Empty
    RI := ι
    D := empty L
    P := empty L
    R := R
    U := U
    E := E.total
    form := by simpa [empty,Interaction.total] using
                form.trans (congrArg (background+·) (X.split_total W)) |>.trans (add_assoc ..).symm
    diag := fun j => j.elim
    pHerm := fun j => j.elim
    rHerm := by
      intro j
      change (if _ then X.term j else 0).IsHermitian
      split_ifs <;> first | exact herm j | exact isHermitian_zero
    di := fun j => j.elim
    pi := fun j => j.elim
    ri := Interaction.intervals_select xi _
    dw := fun j => j.elim
    pw := fun j => j.elim
    rwid := by
      intro j nz
      by_contra! h
      exact nz (ite_eq_right (not_lt.mpr h.le))
    marked := fun j => j.elim
    db := by intro i; simp [spent]
    pb := by intro i; simp [spent]
    rb := rb.weaken (by rw [μeq]; exact ν0)
    error := FirstField.total_norm_of_site_bound E η0 eb (fun j emptySet => by
      have no : ¬W ≤ (X.region j).card := by
        change X.region j = ∅ at emptySet
        simpa only [emptySet,Finset.card_empty,not_le] using c.width_pos
      exact ite_eq_right no) }
  exact ⟨x,⟨by intro i; simp [x,spent],by intro i; simp [x,spent],rb,
    ⟨E.bySupport,E.bySupport_total,grouped_intervals (Interaction.intervals_select xi _),
      Interaction.bySupport_bounded eb⟩,1,(one_mul U).symm,LogSquaredSweep.transport_one _⟩,
    fun S => by simp [x,empty,Interaction.piece], fun S => by simp [x,empty,Interaction.piece],rfl,
    ⟨E.bySupport_total,grouped_intervals (Interaction.intervals_select xi _), Interaction.bySupport_bounded eb⟩⟩

theorem start (c : Room A ν d) (U : Frame L) (background : Op L)
    {ι : Type} [Fintype ι] (X : Interaction L ι) (xi : X.Intervals) (herm : ∀ j, (X.term j).IsHermitian)
    (bd : X.Bounded ν (Real.exp (-A)))
    (form : inEigenbasis U (boxHam γ ω o L) = background + X.total) :
    ∃ x : Stage γ t o ω L A ν 0 marks background, Control U x := by
  obtain ⟨x, hx, _, _, _, _⟩ := start_with_banks (slots := 2*rotations ν+1) (marks := marks)
    c U background X xi herm bd form
  exact ⟨x,hx⟩

/-- All rejected short intervals have an anchor in the epoch mask. This
condition can be certified before the epoch, since its gap test is fixed. -/
def Covers (e : Config L → ℝ) (g : ℝ) (d W : ℕ) (old marks : Region L) : Prop :=
  ∀ F : Region L, F.card ≤ W → (∀ i ∈ F, ∀ j ∈ F, Finset.Icc i j ⊆ F) →
    ¬Pass e g d old F → ∃ i ∈ marks, F ⊆ ball i W

theorem advance_with_banks {slots : ℕ} (c : Room A ν d) (later : j+1 ≤ rotations ν)
    (e : Config L → ℝ) (P : Interaction L κ) (inside : ∀ k, P.term k ≠ 0 → P.region k ⊆ old)
    (loc : ∀ F, LocalEnergyDifferences e F (pad d F))
    (cover : Covers e (gapFloor A) d (width A) old marks) (U₀ : Frame L)
    (x : Stage γ t o ω L A ν j marks (diagonal (fun s => (e s:ℂ)) + P.total))
    (h : Control U₀ x slots) (E : Interaction L (Region L)) (hE : Discarded x E)
    (transportSmall : 2*generatorMass A j ≤ 1/((slots:ℝ)+1)) :
    let X := x.R
    let G := generator e (gapFloor A) d old X.offPart loc
    let S := accepted e (gapFloor A) d old X.offPart
    let T := (SweptPulledLie.correction G ((x.D.append x.P).append X) S).hermitianPart
    let Z := (LogSquaredSweep.errorTransport G E).append (T.long (width A))
    ∃ y : Stage γ t o ω L A ν (j+1) marks (diagonal (fun s => (e s:ℂ))+P.total),
      Control U₀ y slots ∧ y.D.bySupport = (x.D.append X.diagPart).bySupport ∧
      y.P.bySupport = (x.P.append (deferred e (gapFloor A) d old X.offPart)).bySupport ∧
      y.R.bySupport = (T.short (width A)).bySupport ∧ Discarded y Z.bySupport := by
  let K := x.D.append x.P
  let X := x.R
  let g := gapFloor A
  let B := deferred e g d old X.offPart
  let S := accepted e g d old X.offPart
  let G := generator e g d old X.offPart loc
  let V := ClearSweep.frame G (skew e g d old X.offPart loc (off_herm X x.rHerm))
  let T := (SweptPulledLie.correction G (K.append X) S).hermitianPart
  let Q := T.short (width A)
  let D := diagonal (fun s => (e s:ℂ))
  obtain ⟨ee,ei,eb⟩ := hE
  let Z := (LogSquaredSweep.errorTransport G E).append (T.long (width A))
  obtain ⟨next2,η0,ηs,ret,ew,loss,half,small,price,dc,dc'⟩ := c.step_prices later
  have curr0 : 0 ≤ weight ν j := by linarith only [next2,loss]
  have hg : 0 < g := Real.exp_pos _
  have dh (l : x.DI) : (x.D.term l).IsHermitian := by
    rw [x.diag l]
    exact isHermitian_diagonal_of_self_adjoint _ (by funext s; simp)
  have kherm : K.total.IsHermitian := by
    rw [Interaction.append_total]
    exact (FiniteOrder.total_hermitian x.D dh).add
      (FiniteOrder.total_hermitian x.P x.pHerm)
  have wd := (FiniteOrderTrial.source_weighted 0 1 o ω h.wr).2.2
  have ob := X.offPart_bound h.wr
  have sel : B.Bounded (weight ν j) (2*mass A j) := Interaction.bounded_select _ ob
  have massRoom := c.mass_le j
  have bankRoom := (parked_mass_budget (by linarith only [c.cold] : 24 ≤ A) j).2
  change 3*spent A j + 2*Real.exp (-A) ≤ _ at bankRoom
  have b0 := (Real.exp_pos (-A)).le
  have ab : G.Bounded (weight ν j) (generatorMass A j) := by
    have hb := generator_bounded e hg d old X.offPart loc (off_zero X x.rHerm) curr0
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Real.exp_pos _).le) (X.part_intervals x.ri).2 ob
    have μle := (weights (by linarith only [c.warm] : 0 ≤ ν) (Nat.le_of_succ_le later)).2.2
    have er : 2*(weight ν j)*(d:ℝ) ≤ A/16 := by
      nlinarith only [mul_le_mul_of_nonneg_right μle (Nat.cast_nonneg (α:=ℝ) d),c.collar]
    have scalar := generator_budget j er c.centers
    intro i
    apply (hb i).trans
    rw [show weight ν j*(2*(d:ℝ)) = 2*weight ν j*d by ring]
    exact (le_of_eq (by dsimp only [g,mass]; ring)).trans scalar
  have raw : (K.append X).Bounded (weight ν j) (6*Real.exp (-A)) :=
    fun i => (Interaction.bounded_append (Interaction.bounded_append h.wd h.wp) h.wr i).trans
      (by linarith only [bankRoom,massRoom,b0])
  have accepted_bd : S.Bounded (weight ν j) (6*Real.exp (-A)) :=
    fun i => (Interaction.bounded_select _ ob i).trans (by linarith only [massRoom,b0])
  have before : inEigenbasis x.U (boxHam γ ω o L) = D+P.total+K.total+X.total+E.total := by
    rw [x.form,ee,show K.total = _ from Interaction.append_total _ _]
    dsimp only [D,X]
    abel
  obtain ⟨form,qh,qi,qw,qb,zi,zb,zv⟩ := rotation e hg d (width A) c.width_pos old loc P inside
    K X E kherm x.rHerm (Interaction.intervals_append x.di x.pi) x.ri ei x.U (boxHam γ ω o L)
    before η0 ηs ret ew loss (Real.exp_pos _).le (by positivity) (error_nonneg ..)
    ab raw accepted_bd eb half small price
  have dBound : (x.D.append X.diagPart).Bounded (weight ν (j+1)) (spent A (j+1)) := by
    rw [spent_succ]
    exact (Interaction.bounded_append h.wd wd).weaken loss.le
  have pBound : (x.P.append B).Bounded (weight ν (j+1)) (2*spent A (j+1)) := by
    rw [spent_succ,mul_add]
    exact (Interaction.bounded_append h.wp sel).weaken loss.le
  have fnz (k) (nz : B.term k ≠ 0) : X.term k ≠ 0 ∧ ¬Pass e g d old (X.region k) := by
    change (if ¬Pass e g d old (X.region k) then X.offPart.term k else 0) ≠ 0 at nz
    by_cases bad : ¬Pass e g d old (X.region k)
    · rw [ite_eq_left bad] at nz
      exact ⟨fun z => nz (by change X.term k-realDiag (X.term k)=0; simp [z,realDiag]),bad⟩
    · exact (nz (ite_eq_right bad)).elim
  have β : 0 ≤ weight ν (j+1) := by linarith only [next2]
  have zLocal : Z.Bounded (errorWeight ν (j+1)) (error A ν (j+1)) := fun i =>
    (zb i).trans (by rw [error_succ]; exact add_le_add le_rfl (by simpa only [neg_mul] using dc))
  let y : Stage γ t o ω L A ν (j+1) marks (D+P.total) := {
    DI := x.DI ⊕ x.RI
    PI := x.PI ⊕ x.RI
    RI := _
    D := x.D.append X.diagPart
    P := x.P.append B
    R := Q
    E := Z.total
    U := V*x.U
    form := by
      change inEigenbasis (V*x.U) (boxHam γ ω o L) = D+P.total+(K.total+X.diagPart.total+B.total)+Q.total+Z.total at form
      rw [form,show K.total = _ from Interaction.append_total x.D x.P,
        show (x.D.append X.diagPart).total = _ from Interaction.append_total _ _,
        show (x.P.append B).total = _ from Interaction.append_total _ _]
      abel
    diag := by rintro (k|k); exact x.diag k; exact X.diagPart_real k
    pHerm := by
      rintro (k|k)
      · exact x.pHerm k
      · change (if _ then X.offPart.term k else 0).IsHermitian
        split_ifs <;> first | exact off_herm X x.rHerm k | exact isHermitian_zero
    rHerm := qh
    di := Interaction.intervals_append x.di (X.part_intervals x.ri).1
    pi := Interaction.intervals_append x.pi (Interaction.intervals_select (X.part_intervals x.ri).2 _)
    ri := qi
    dw := by
      rintro (k|k) nz
      · exact x.dw k nz
      · exact x.rwid k fun z => nz (by change realDiag (X.term k) = 0; simp [X,z,realDiag])
    pw := by
      rintro (k|k) nz
      · exact x.pw k nz
      · exact x.rwid k (fnz k nz).1
    rwid := qw
    marked := by
      rintro (k|k) nz
      · exact x.marked k nz
      · have hit := fnz k nz
        exact cover _ (x.rwid k hit.1) (x.ri k hit.1) hit.2
    db := fun i => (dBound.weaken β i).trans (by linarith only [spent_nonneg A (j+1)])
    pb := pBound.weaken β
    rb := qb.weaken β
    error := by
      apply zv.trans
      rw [ee]
      have hvol := add_le_add x.error (mul_le_mul_of_nonneg_left dc' (Nat.cast_nonneg (α:=ℝ) L))
      apply hvol.trans
      rw [← mul_add,error_succ]
      exact mul_le_mul_of_nonneg_left (by linarith only [error_nonneg A ν j]) (Nat.cast_nonneg _) }
  obtain ⟨W,prod,trans⟩ := h.product
  have exactZ : Discarded y Z.bySupport := ⟨Z.bySupport_total,grouped_intervals zi,
    Interaction.bySupport_bounded zLocal⟩
  refine ⟨y,⟨dBound,pBound,qb,⟨Z.bySupport,exactZ.total,exactZ.intervals,exactZ.bounded⟩,V*W,?_,?_⟩,
    rfl,rfl,rfl,exactZ⟩
  · change V*x.U = (V*W)*U₀
    rw [prod,mul_assoc]
  · exact LogSquaredSweep.transport_step (V:=V) trans G (generator_intervals e g d old X.offPart loc (X.part_intervals x.ri).2)
      rfl (skew e g d old X.offPart loc (off_herm X x.rHerm))
      (Real.exp_pos _).le (ab.weaken (next2.trans loss.le)) transportSmall

theorem advance (c : Room A ν d) (later : j+1 ≤ rotations ν)
    (e : Config L → ℝ) (P : Interaction L κ) (inside : ∀ k, P.term k ≠ 0 → P.region k ⊆ old)
    (loc : ∀ F, LocalEnergyDifferences e F (pad d F))
    (cover : Covers e (gapFloor A) d (width A) old marks) (U₀ : Frame L)
    (x : Stage γ t o ω L A ν j marks (diagonal (fun s => (e s:ℂ)) + P.total))
    (h : Control U₀ x) : ∃ y : Stage γ t o ω L A ν (j+1) marks (diagonal (fun s => (e s:ℂ))+P.total),
      Control U₀ y := by
  obtain ⟨E, eq, ints, bd⟩ := h.localError
  obtain ⟨y, hy, _, _, _, _⟩ := advance_with_banks c later e P inside loc cover U₀ x h E
    ⟨eq, ints, bd⟩ (c.transport j)
  exact ⟨y,hy⟩

/-- A whole epoch at arbitrary input mass exponent and spatial weight.
The same floor, reference, inherited reserve and rejection mask serve every
rotation. The number of rotations and the support cutoff grow with the
available weight and mass exponent respectively. -/
theorem run_with_transport {slots : ℕ} (c : Room A ν d)
    (transportSmall : ∀ j < rotations ν, 2*generatorMass A j ≤ 1/((slots:ℝ)+1)) (e : Config L → ℝ)
    (P : Interaction L κ) (inside : ∀ k, P.term k ≠ 0 → P.region k ⊆ old)
    (loc : ∀ F, LocalEnergyDifferences e F (pad d F))
    (cover : Covers e (gapFloor A) d (width A) old marks)
    (U : Frame L) {ι : Type} [Fintype ι] (X : Interaction L ι) (xi : X.Intervals)
    (herm : ∀ j, (X.term j).IsHermitian) (bd : X.Bounded ν (Real.exp (-A)))
    (form : inEigenbasis U (boxHam γ ω o L) = diagonal (fun s => (e s:ℂ)) + P.total + X.total) :
    ∃ y : Stage γ t o ω L A ν (rotations ν) marks (diagonal (fun s => (e s:ℂ)) + P.total),
      Control U y slots := by
  have allSteps (j : ℕ) (limit : j ≤ rotations ν) :
      ∃ y : Stage γ t o ω L A ν j marks (diagonal (fun s => (e s:ℂ)) + P.total), Control U y slots := by
    induction j with
    | zero =>
      obtain ⟨x, hx, _, _, _, _⟩ := start_with_banks c U _ X xi herm bd form
      exact ⟨x,hx⟩
    | succ j ih =>
      obtain ⟨x,h⟩ := ih (Nat.le_of_succ_le limit)
      obtain ⟨E, eq, ints, eb⟩ := h.localError
      obtain ⟨y, hy, _, _, _, _⟩ := advance_with_banks c limit e P inside loc cover U x h E
        ⟨eq, ints, eb⟩ (transportSmall j (Nat.lt_of_succ_le limit))
      exact ⟨y,hy⟩
  exact allSteps _ le_rfl

theorem run (c : Room A ν d) (e : Config L → ℝ)
    (P : Interaction L κ) (inside : ∀ k, P.term k ≠ 0 → P.region k ⊆ old)
    (loc : ∀ F, LocalEnergyDifferences e F (pad d F))
    (cover : Covers e (gapFloor A) d (width A) old marks)
    (U : Frame L) {ι : Type} [Fintype ι] (X : Interaction L ι) (xi : X.Intervals)
    (herm : ∀ j, (X.term j).IsHermitian) (bd : X.Bounded ν (Real.exp (-A)))
    (form : inEigenbasis U (boxHam γ ω o L) = diagonal (fun s => (e s:ℂ)) + P.total + X.total) :
    ∃ y : Stage γ t o ω L A ν (rotations ν) marks (diagonal (fun s => (e s:ℂ)) + P.total),
      Control U y := run_with_transport c (fun j _ => c.transport j) e P inside loc cover U X xi herm bd form

end ImbrieModel.Multiscale.FrozenEpoch
