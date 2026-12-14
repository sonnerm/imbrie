import imbrie.DressedQuadraticReferenceState
import imbrie.ClearRemainderField

/-! # Grouped field response through an installed-reference rotation -/

noncomputable section

open MBL Matrix BoundedMBL BoundedMBL.Multiscale MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FiniteOrder

open Interaction ClearDiagonalField

variable {L : ℕ} {ι χ κ : Type} [Fintype ι] [Fintype χ] [Fintype κ]

/-- A bank is measurable and its grouped coefficients respond to a physical
field change between two samples clear of the paid regions at the pivot. -/
structure BankResponse (o : ℤ) (paid : Disorder → Hulls L)
    (X : Disorder → Interaction L ι) (μ slope : ℝ) : Prop where
  measurable_bank : MeasurableBank X
  secant : ∀ (ω : Disorder) (i : Fin L) (x y : ℝ),
    let f := vary ω (o + (i.val : ℤ))
    Clear (paid (f x)) i → Clear (paid (f y)) i →
    responseMass μ (X (f x)) (X (f y)) ≤ slope * |x-y|

/-- Keep the original paid regions on the chosen sample set. Paying the
whole box elsewhere restricts clear fibers without changing any matrix family. -/
def paidOn (good : Disorder → Prop) (paid : Disorder → Hulls L) (ω : Disorder) :
    Hulls L :=
  if good ω then paid ω else insert Finset.univ (paid ω)

theorem clear_paidOn {good : Disorder → Prop} {paid : Disorder → Hulls L}
    {ω : Disorder} {i : Fin L} :
    Clear (paidOn good paid ω) i ↔ good ω ∧ Clear (paid ω) i := by
  by_cases h : good ω
  · simp [paidOn, h]
  · simp [paidOn, h, Clear]

theorem paidOn_ae_eq (P : DisorderLaw) {good : Disorder → Prop}
    (h : ∀ᵐ ω ∂law P, good ω) (paid : Disorder → Hulls L) :
    paidOn good paid =ᵐ[law P] paid :=
  h.mono fun _ valid => ite_eq_left valid

/-- Compare equal-support labels term by term before grouping. This also
covers several labels assigned to the same support at a box boundary. -/
theorem responseMass_le_sum_terms {μ : ℝ} (A B : Interaction L ι) (same : A.region = B.region) :
    responseMass μ A B ≤ ∑ j, Real.exp (μ*(A.region j).card) * ‖A.term j-B.term j‖ := by
  let f (S : Region L) (j : ι) : ℝ :=
    if A.region j = S then Real.exp (μ*S.card)*‖A.term j-B.term j‖ else 0
  calc
    _ ≤ ∑ S, ∑ j, f S j := by
      apply Finset.sum_le_sum
      intro S _
      have eq : A.piece S-B.piece S =
          ∑ j, if A.region j = S then A.term j-B.term j else 0 := by
        simp only [Interaction.piece, ← Finset.sum_sub_distrib, ← same]
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> simp
      rw [eq]
      apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (Real.exp_pos _).le).trans_eq
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : A.region j = S <;> simp [f,h]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single (A.region j)]
      · simp [f]
      · intro S _ ne
        simp [f,Ne.symm ne]
      · simp

namespace BankResponse

variable {o : ℤ} {paid : Disorder → Hulls L} {μ e : ℝ}
  {X : Disorder → Interaction L ι}

/-- A field update affecting only the term at its own center has a
volume-independent response price, even with clipped supports at an edge. -/
theorem of_single_center {T : Disorder → Interaction L (Fin L)} {r : ℝ} {W : ℕ}
    (m : MeasurableBank T) (hμ : 0 ≤ μ)
    (same : ∀ ω ω', (T ω).region = (T ω').region)
    (width : ∀ ω i, ((T ω).region i).card ≤ W)
    (locality : ∀ (ω : Disorder) (i : Fin L) (x y : ℝ),
      let f := vary ω (o + (i.val : ℤ))
      Clear (paid (f x)) i → Clear (paid (f y)) i →
      (∀ j ≠ i, (T (f x)).term j = (T (f y)).term j) ∧
        ‖(T (f x)).term i - (T (f y)).term i‖ ≤ r*|x-y|) :
    BankResponse o paid T μ (Real.exp (μ*W)*r) := by
  refine ⟨m, fun ω i x y hx hy => ?_⟩
  let f := vary ω (o + (i.val : ℤ))
  obtain ⟨fixed, changed⟩ := locality ω i x y hx hy
  apply (responseMass_le_sum_terms (T (f x)) (T (f y)) (same _ _)).trans
  rw [Finset.sum_eq_single i]
  · rw [mul_assoc]
    refine mul_le_mul ?_ changed (norm_nonneg _) (Real.exp_pos _).le
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast width (f x) i) hμ)
  · intro j _ ne
    simp [f, fixed j ne]
  · simp

omit [Fintype ι] in
private theorem support_set (m : MeasurableBank X) (j : ι) (p : Region L → Prop) :
    MeasurableSet {ω | p ((X ω).region j)} := by
  have eq : {ω | p ((X ω).region j)} =
      ⋃ S : Region L, if p S then {ω | (X ω).region j = S} else ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨(X ω).region j, by simp [h]⟩
    · rintro ⟨S, h⟩
      by_cases hp : p S
      · have atS : (X ω).region j = S := by simpa [hp] using h
        exact atS.symm ▸ hp
      · simp [hp] at h
  rw [eq]
  apply MeasurableSet.iUnion
  intro S
  split_ifs
  · exact m.region j S
  · exact MeasurableSet.empty

omit [Fintype ι] in
private theorem measurable_hermitian (m : MeasurableBank X) :
    MeasurableBank fun ω => (X ω).hermitianPart := by
  apply MeasurableBank.of_entries (A := fun ω => (X ω).hermitianPart) _ m.region
  intro j s u
  simp only [Interaction.hermitianPart, selfAdjointPart_apply_coe, Matrix.smul_apply,
    Matrix.add_apply, Matrix.star_apply]
  have hsu := (m.term j).eval_matrix (i := s) (j := u)
  have hus := (m.term j).eval_matrix (i := u) (j := s)
  fun_prop

omit [Fintype ι] in
private theorem measurable_short (m : MeasurableBank X) (W : ℕ) :
    MeasurableBank fun ω => (X ω).short W :=
  ⟨fun j => (m.term j).ite (support_set m j fun S => S.card < W) measurable_const, m.region⟩

theorem hermitianPart (h : BankResponse o paid X μ e) :
    BankResponse o paid (fun ω => (X ω).hermitianPart) μ e :=
  ⟨measurable_hermitian h.measurable_bank, fun ω i x y hx hy =>
    (hermitianPart_responseMass ..).trans (h.secant ω i x y hx hy)⟩

theorem short (h : BankResponse o paid X μ e) (W : ℕ) :
    BankResponse o paid (fun ω => (X ω).short W) μ e :=
  ⟨measurable_short h.measurable_bank W, fun ω i x y hx hy =>
    (ClearRemainderField.select_response_le _ _ (fun S => S.card < W) (fun S => S.card < W)
      μ (fun _ => Iff.rfl)).trans (h.secant ω i x y hx hy)⟩

/-- Retaining only the long supports uses the same grouped field-response
allowance. The cutoff commutes with grouping at both samples. -/
theorem long (h : BankResponse o paid X μ e) (W : ℕ) :
    BankResponse o paid (fun ω => (X ω).long W) μ e := by
  refine ⟨⟨fun j => (h.measurable_bank.term j).ite
    (support_set h.measurable_bank j fun S => W ≤ S.card) measurable_const,
    h.measurable_bank.region⟩, ?_⟩
  intro ω i x y _ hx hy
  exact (ClearRemainderField.select_response_le _ _ (fun S => W ≤ S.card)
    (fun S => W ≤ S.card) μ (fun _ => Iff.rfl)).trans (h.secant ω i x y hx hy)

theorem offPart (h : BankResponse o paid X μ e) :
    BankResponse o paid (fun ω => (X ω).offPart) μ (2*e) :=
  ⟨ClearRemainderField.measurable_offPart X h.measurable_bank, fun ω i x y hx hy =>
    (ClearRemainderField.offPart_response_le _ _ μ).trans
      ((mul_le_mul_of_nonneg_left (h.secant ω i x y hx hy) (by norm_num)).trans_eq (by ring))⟩

/-- Tightening the set of clear pivots preserves an existing response. -/
theorem enlarge_paid (h : BankResponse o paid X μ e) {newPaid : Disorder → Hulls L}
    (keep : ∀ ω i, Clear (newPaid ω) i → Clear (paid ω) i) :
    BankResponse o newPaid X μ e :=
  ⟨h.measurable_bank, fun ω i x y hx hy => h.secant ω i x y (keep _ _ hx) (keep _ _ hy)⟩

theorem weaken_weight (h : BankResponse o paid X μ e) {ν : ℝ} (low : ν ≤ μ) :
    BankResponse o paid X ν e := by
  refine ⟨h.measurable_bank, fun ω i x y hx hy => le_trans ?_ (h.secant ω i x y hx hy)⟩
  apply Finset.sum_le_sum
  intro S _
  gcongr

private theorem bySupport_piece (A : Interaction L ι) (S : Region L) :
    A.bySupport.piece S = A.piece S := by
  change (∑ T : Region L, if T = S then A.piece T else 0) = _
  rw [Finset.sum_eq_single S] <;> simp_all

theorem bySupport (h : BankResponse o paid X μ e) :
    BankResponse o paid (fun ω => (X ω).bySupport) μ e where
  measurable_bank :=
    ⟨fun S => Finset.measurable_sum _ fun j _ =>
      (h.measurable_bank.term j).ite (h.measurable_bank.region j S) measurable_const,
      fun S T => MeasurableSet.const (S = T)⟩
  secant ω i x y hx hy := by
    simpa only [responseMass, bySupport_piece] using h.secant ω i x y hx hy

private theorem diag_piece {ρ : Type} [Fintype ρ] (Y : Interaction L ρ) (S : Region L) :
    Y.diagPart.piece S = realDiag (Y.piece S) := by
  let T := Y.select fun j => Y.region j = S
  change _ = realDiag T.total
  rw [← T.diagPart_total]
  apply Finset.sum_congr rfl
  intro j _
  by_cases eq : Y.region j = S <;> simp [T, Interaction.select, Interaction.diagPart, eq, realDiag]

private theorem diag_change (Y Z : Interaction L ι) :
    responseMass μ Y.diagPart Z.diagPart ≤ responseMass μ Y Z := by
  apply Finset.sum_le_sum
  intro S _
  rw [diag_piece, diag_piece]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have sub (T U : Op L) : realDiag (T-U) = realDiag T-realDiag U := by
    simp only [realDiag, Matrix.sub_apply, Complex.sub_re, Complex.ofReal_sub, ← diagonal_sub]
  rw [← sub]
  exact norm_realDiag _

theorem diagPart (h : BankResponse o paid X μ e) :
    BankResponse o paid (fun ω => (X ω).diagPart) μ e := by
  refine ⟨?_, fun ω i x y hx hy => (diag_change _ _).trans (h.secant ω i x y hx hy)⟩
  apply MeasurableBank.of_entries (A := fun ω => (X ω).diagPart) _ h.measurable_bank.region
  intro j s u
  by_cases eq : s = u
  · subst u
    simpa only [Interaction.diagPart, realDiag, diagonal_apply_eq, Function.comp_def] using
      Complex.measurable_ofReal.comp
        (Complex.measurable_re.comp ((h.measurable_bank.term j).eval_matrix (i := s) (j := s)))
  · simp [Interaction.diagPart, realDiag, diagonal_apply_ne _ eq, measurable_const]

theorem append {Y : Disorder → Interaction L χ} {c : ℝ}
    (h : BankResponse o paid X μ e) (hy : BankResponse o paid Y μ c) :
    BankResponse o paid (fun ω => (X ω).append (Y ω)) μ (e+c) where
  measurable_bank := {
    term := fun j => match j with
      | .inl j => h.measurable_bank.term j
      | .inr j => hy.measurable_bank.term j
    region := fun j => match j with
      | .inl j => h.measurable_bank.region j
      | .inr j => hy.measurable_bank.region j }
  secant ω i x y hx hY := (ClearLiePrice.appended _ _ _ _ μ).trans
    ((add_le_add (h.secant ω i x y hx hY) (hy.secant ω i x y hx hY)).trans_eq (by ring))

/-- Reference addition reads only the real diagonal of this bank. -/
private theorem energy_eq (Y : Interaction L ι) (s : Config L) :
    Y.energy s = (Y.total s s).re := by
  simp only [Interaction.energy, Interaction.total, Matrix.sum_apply, Complex.re_sum]

theorem measurable_energy (h : BankResponse o paid X μ e) (s : Config L) :
    Measurable fun ω => (X ω).energy s := by
  simp only [energy_eq]
  exact Complex.measurable_re.comp (h.measurable_bank.total.eval_matrix (i := s) (j := s))

theorem energy_secant (h : BankResponse o paid X μ e) (hμ : 0 ≤ μ)
    (ω : Disorder) (i : Fin L) (x y : ℝ) (s : Config L) :
    let f := vary ω (o + (i.val : ℤ))
    Clear (paid (f x)) i → Clear (paid (f y)) i →
    |(X (f x)).energy s - (X (f y)).energy s| ≤ e * |x-y| := by
  intro f hx hy
  rw [energy_eq, energy_eq, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans ((entry_le_norm _ s s).trans
    ((responseMass_total hμ _ _).trans (h.secant ω i x y hx hy)))

/-- The incoming reference uses the diagonal of a carried bank when that
bank is installed at the next entrance. -/
theorem install_gap {oldPaid : Disorder → Hulls L} {E : Disorder → Config L → ℝ} {θ : ℝ}
    (h : BankResponse o paid X μ e) (hμ : 0 ≤ μ) (old : GapResponse o oldPaid E θ)
    (keep : ∀ ω i, Clear (paid ω) i → Clear (oldPaid ω) i) :
    GapResponse o paid (fun ω s => E ω s + (X ω).energy s) (θ+2*e) := by
  apply gapResponse_install old keep
  intro ω s u i _ x y f changeGap hx hy
  have hs := abs_le.mp (h.energy_secant hμ ω i x y s hx hy)
  have hu := abs_le.mp (h.energy_secant hμ ω i x y u hx hy)
  dsimp only [changeGap]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end BankResponse

/-- The exact weighted slope allowance for both nonlinear tails.
The generator slope is supplied relative to its incoming size. -/
def correctionSlope (q b v d r s : ℝ) : ℝ :=
  (d*(b+2*v))*(q/(1-q)^2) + (r+2*s)*q/(1-q)

private theorem correction_response (A B : Interaction L ι) (R R' : Interaction L χ)
    (S S' : Interaction L κ) {μ ν a b v d r s u : ℝ}
    (hν : 0 ≤ ν) (weights : ν < μ) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (v0 : 0 ≤ v)
    (d0 : 0 ≤ d) (u0 : 0 ≤ u)
    (ha : A.Bounded μ a) (hb : B.Bounded μ a) (hr : R.Bounded μ b) (hs : S.Bounded μ v)
    (da : responseMass μ A B ≤ (d*a)*u)
    (dr : responseMass μ R R' ≤ r*u) (ds : responseMass μ S S' ≤ s*u)
    (small : 4*Real.exp 1*a/(μ-ν) < 1) :
    let q := 4*Real.exp 1*a/(μ-ν)
    responseMass ν (SweptPulledLie.correction A R S) (SweptPulledLie.correction B R' S') ≤
      correctionSlope q b v d r s * u := by
  intro q
  have q0 : 0 ≤ q := by dsimp [q]; positivity
  have room : 0 ≤ 1 - q := sub_nonneg.mpr small.le
  let K := SweptPulledLie.kept R S
  let K' := SweptPulledLie.kept R' S'
  have kd : K.Bounded μ (b+v) := by
    apply Interaction.bounded_append hr
    intro i
    simpa [Interaction.scaled, Interaction.weight] using hs i
  have dg : responseMass μ A B ≤ (d*u)*a := da.trans_eq (by ring)
  have addSrc := lieTail_response_of_responseMass A B S S' hν weights a0 v0
    (mul_nonneg d0 u0) ha hb dg hs small elimCoeff (by norm_num [elimCoeff])
    (fun n => by
      simpa only [abs_of_nonneg (elimCoeff_bounds n).1] using (elimCoeff_bounds n).2)
  have addKept := lieTail_response_of_responseMass A B K K' hν weights a0 (add_nonneg b0 v0)
    (mul_nonneg d0 u0) ha hb dg kd small transportCoeff (by simp [transportCoeff])
    (fun n => by
      simpa only [abs_of_nonneg (transportCoeff_bounds n).1] using (transportCoeff_bounds n).2)
  have dK : responseMass μ K K' ≤ (r+s)*u :=
    (ClearLiePrice.kept_mass R R' S S' μ).trans ((add_le_add dr ds).trans_eq (by ring))
  refine (ClearLiePrice.appended (lieTail A S elimCoeff) (lieTail B S' elimCoeff)
    (lieTail A K transportCoeff) (lieTail B K' transportCoeff) ν).trans ?_
  refine (add_le_add addSrc addKept).trans ?_
  calc
    _ ≤ ((d*u)*v)*(q/(1-q)^2) + (s*u)*q/(1-q) +
        (((d*u)*(b+v))*(q/(1-q)^2) + ((r+s)*u)*q/(1-q)) :=
      add_le_add (add_le_add le_rfl
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ds q0) room))
        (add_le_add le_rfl
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right dK q0) room))
    _ = _ := by unfold correctionSlope; ring

/-- Field response through both complete Lie tails. The same estimate
can be applied to either support cutoff after Hermitian projection. -/
theorem full_correction_response {o : ℤ} {paid : Disorder → Hulls L}
    (A : Disorder → Interaction L ι) (R : Disorder → Interaction L χ)
    (S : Disorder → Interaction L κ)
    {μ ν a b v d r s : ℝ} (hν : 0 ≤ ν) (weights : ν < μ)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (v0 : 0 ≤ v) (d0 : 0 ≤ d)
    (ga : ∀ ω i, Clear (paid ω) i → (A ω).Bounded μ a)
    (rb : ∀ ω i, Clear (paid ω) i → (R ω).Bounded μ b)
    (sb : ∀ ω i, Clear (paid ω) i → (S ω).Bounded μ v)
    (aResp : BankResponse o paid A μ (d*a))
    (rResp : BankResponse o paid R μ r) (sResp : BankResponse o paid S μ s)
    (small : 4*Real.exp 1*a/(μ-ν) < 1) :
    let q := 4*Real.exp 1*a/(μ-ν)
    BankResponse o paid (fun ω => SweptPulledLie.correction (A ω) (R ω) (S ω))
      ν (correctionSlope q b v d r s) := by
  intro q
  have all : BankResponse o paid (fun ω => SweptPulledLie.correction (A ω) (R ω) (S ω))
      ν (correctionSlope q b v d r s) := by
    refine ⟨aResp.measurable_bank.correction rResp.measurable_bank sResp.measurable_bank, ?_⟩
    intro ω i x y f hx hy
    exact correction_response _ _ _ _ _ _ hν weights a0 b0 v0 d0 (abs_nonneg _)
      (ga _ i hx) (ga _ i hy) (rb _ i hx) (sb _ i hx) (aResp.secant ω i x y hx hy)
      (rResp.secant ω i x y hx hy) (sResp.secant ω i x y hx hy) small
  exact all

/-- The retained interaction in `rotate_bounded` is field-responsive after
the full rotation. Both infinite Lie tails contribute to the estimate,
then the Hermitian projection and the short-support cutoff contract it. -/
theorem retained_response {o : ℤ} {paid : Disorder → Hulls L}
    (A : Disorder → Interaction L ι) (R : Disorder → Interaction L χ)
    (S : Disorder → Interaction L κ) (W : ℕ)
    {μ ν a b v d r s : ℝ} (hν : 0 ≤ ν) (weights : ν < μ)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (v0 : 0 ≤ v) (d0 : 0 ≤ d)
    (ga : ∀ ω i, Clear (paid ω) i → (A ω).Bounded μ a)
    (rb : ∀ ω i, Clear (paid ω) i → (R ω).Bounded μ b)
    (sb : ∀ ω i, Clear (paid ω) i → (S ω).Bounded μ v)
    (aResp : BankResponse o paid A μ (d*a))
    (rResp : BankResponse o paid R μ r) (sResp : BankResponse o paid S μ s)
    (small : 4*Real.exp 1*a/(μ-ν) < 1) :
    let q := 4*Real.exp 1*a/(μ-ν)
    BankResponse o paid (fun ω => (SweptPulledLie.correction (A ω) (R ω) (S ω)).hermitianPart.short W)
      ν (correctionSlope q b v d r s) := by
  intro q
  exact (full_correction_response A R S hν weights a0 b0 v0 d0 ga rb sb
    aResp rResp sResp small).hermitianPart.short W

/-- When a rotation promotes the incoming source diagonal, its outgoing
state has a measurable reference and the updated absolute gap slope.
The retained short correction stays in the active bank until the next
entrance. States may use different label types at different samples. -/
theorem state_install_response {γ t : ℝ} {o : ℤ} {n k nextIndex w W : ℕ}
    {marks nextMarks : Disorder → Region L} {paid : Disorder → Hulls L}
    (x : ∀ ω, State γ t o ω L n k w (marks ω))
    (y : ∀ ω, State γ t o ω L n nextIndex W (nextMarks ω))
    (ref : InstalledReference o L) (sameRef : ∀ ω, ref.Matches (x ω))
    (R : Disorder → Interaction L χ) {μ r : ℝ}
    (rResp : BankResponse o paid R μ r) (hμ : 0 ≤ μ)
    (keep : ∀ ω i, Clear (paid ω) i → Clear (ref.paid ω) i)
    (install : ∀ ω, (y ω).D.total = (x ω).D.total + (R ω).diagPart.total) :
    (∀ s, Measurable fun ω => (y ω).referenceEnergy s) ∧
      GapResponse o paid (fun ω => (y ω).referenceEnergy) (ref.slope+2*r) := by
  have eq (ω : Disorder) (s : Config L) :
      (y ω).referenceEnergy s = ref.energy ω s + (R ω).energy s := by
    have mat := (y ω).reference_eq
    rw [install ω, ← add_assoc, ← ref.diagonal_eq (sameRef ω), Interaction.diagPart_total] at mat
    have entry := congrArg (fun T : Op L => (T s s).re) mat
    simp only [Matrix.add_apply, diagonal_apply_eq, Complex.ofReal_re, Complex.add_re, realDiag] at entry
    rw [BankResponse.energy_eq]
    exact entry
  refine ⟨fun s => ?_, ?_⟩
  · simp_rw [eq]
    exact (ref.measurable_energy s).add (rResp.measurable_energy s)
  · rw [show (fun ω => (y ω).referenceEnergy) =
        (fun ω s => ref.energy ω s + (R ω).energy s) from funext fun ω => funext (eq ω)]
    exact rResp.install_gap hμ ref.response keep

/-- A rotation that carries its old diagonal forward keeps the same
reference certificate on the outgoing state. -/
theorem state_carry_reference {γ t : ℝ} {o : ℤ} {ω : Disorder} {n k nextIndex w W : ℕ}
    {marks nextMarks : Region L} (x : State γ t o ω L n k w marks)
    (y : State γ t o ω L n nextIndex W nextMarks)
    (ref : InstalledReference o L) (sameRef : ref.Matches x)
    (carry : y.D.total = x.D.total) : ref.Matches y := by
  apply ref.matches_of_diagonal
  rw [carry]
  exact ref.diagonal_eq sameRef

end ImbrieModel.Multiscale.FiniteOrder
