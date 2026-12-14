import imbrie.ext.heavy_tail.Strong

/-!
# Strong fields with arbitrary bounded Hermitian site and bond terms

`disorderedStrongHam` adds the Pauli expansion of the background directly to
`strongHam` in the laboratory frame. A fixed background is specified by real
coefficients on the identity, the three site Pauli matrices and the nine bond
products. A bond with an identity factor contributes a site term or a scalar.
-/

open MBL Matrix MeasureTheory
open WeakLink (Disorder bondVar law)
noncomputable section
namespace HeavyTail

/-- A fixed, spatially inhomogeneous Hermitian background in Pauli coordinates. -/
def Background.fixed (J : ℕ → Word → ℝ) (B : ℝ) (h : ∀ k, ∑ w, |J k w| ≤ B) : Background where
  coeff := fun _ => J
  measurable_coeff := fun _ _ => measurable_const
  bound := B
  bounded := fun _ => h

/-- The unprojected open-chain interaction. -/
def Background.operator (D : Background) (l : ℕ → ℝ) (L : ℕ) : Op L :=
  ∑ k ∈ Finset.range L, ∑ w, D.term l 0 L k w

/-- Physical Hamiltonian before rotating the spins. -/
def disorderedStrongHam (t : ℝ → ℝ) (D : Background) (L : ℕ) (ω : Disorder) : Op L :=
  strongHam t L ω + D.operator (bondVar ω) L

section
variable [Site]

private def mix (l : ℝ) : Option (Fin 3) → Option (Fin 3) → ℝ
  | none, none => 1
  | some a, some b =>
    if a = 0 then (if b = 0 then -ca l else if b = 2 then cb l else 0)
    else if a = 1 then (if b = 1 then -1 else 0)
    else (if b = 0 then cb l else if b = 2 then ca l else 0)
  | _, _ => 0

private theorem mix_meas (a b) : Measurable (fun l => mix l a b) := by
  cases a <;> cases b <;> simp only [mix] <;> (try split_ifs) <;>
    first | exact measurable_ca | exact measurable_cb | exact measurable_ca.neg | exact measurable_const

private theorem mix_bound (l a b) : |mix l a b| ≤ 1 := by
  cases a <;> cases b <;> simp only [mix] <;> (try split_ifs) <;>
    first | exact abs_ca_le _ | exact abs_cb_le _ | simpa only [abs_neg] using abs_ca_le l | norm_num

/-- Pauli coefficients of the laboratory background after the on-site field rotations. -/
def Background.toFrame (D : Background) : Background where
  coeff := fun l k v => ∑ w : Word,
    D.coeff l k w * mix (l k) w.1 v.1 * mix (l (k+1)) w.2 v.2
  measurable_coeff := fun k v => Finset.measurable_fun_sum _ fun w _ =>
    ((D.measurable_coeff k w).mul ((mix_meas _ _).comp (measurable_pi_apply k))).mul
      ((mix_meas _ _).comp (measurable_pi_apply (k+1)))
  bound := 16 * D.bound
  bounded := by
    intro l k
    have h (v : Word) : |∑ w : Word, D.coeff l k w * mix (l k) w.1 v.1 *
        mix (l (k+1)) w.2 v.2| ≤ D.bound := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun w _ => ?_).trans (D.bounded l k))
      rw [abs_mul, abs_mul]
      exact (mul_le_of_le_one_right (by positivity) (mix_bound ..)).trans
        (mul_le_of_le_one_right (abs_nonneg _) (mix_bound ..))
    exact (Finset.sum_le_sum fun v _ => h v).trans_eq (by simp [Word, Fintype.card_prod])

private def spinMatrix : Option (Fin 3) → Matrix (Fin 2) (Fin 2) ℂ
  | none => 1
  | some a => pauli a

private theorem rot_mix (l : ℝ) (a : Option (Fin 3)) :
    rot (tilt l) * spinMatrix a * star (rot (tilt l)) =
      ∑ b, (mix l a b : ℂ) • spinMatrix b := by
  rw [star_rot, Fintype.sum_option, Fin.sum_univ_three]
  cases a with
  | none => simp [spinMatrix, mix, rot_mul_self]
  | some a =>
    unfold rot
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, rot_scalar]
    fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [mix, spinMatrix, ca, cb, pauli] <;>
      field_simp [rot_ne] <;> ring_nf <;> simp

omit [Site] in
theorem siteOp_sum {n : ℕ} (i : Fin n) {ι : Type*} (S : Finset ι)
    (T : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp i (∑ a ∈ S, T a) = ∑ a ∈ S, siteOp i (T a) := by
  classical
  induction S using Finset.induction_on with
  | empty => ext s t; simp [siteOp]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Anderson.siteOp_add, ih]

private def rightFactor {n : ℕ} (k : ℕ) (a : Option (Fin 3)) : Op n :=
  match a with
  | none => 1
  | some b => if h : k+1 < n then siteOp ⟨k+1,h⟩ (pauli b) else 0

omit [Site] in
private theorem word_eq {n k : ℕ} (hk : k < n) (w : Word) : wordOp (n := n) k w =
    factor ⟨k,hk⟩ w.1 * rightFactor k w.2 := by
  cases e : w.2 <;> simp [wordOp, rightFactor, hk, e]

private theorem frame_background (D : Background) (n : ℕ) (ω : Disorder)
    (R : Matrix.unitaryGroup (Config n) ℂ)
    (hR : ∀ i P, (R : Op n) * siteOp i P * star (R : Op n) =
      siteOp i (rot (tilt (bondVar ω i.val)) * P * star (rot (tilt (bondVar ω i.val))))) :
    (R : Op n) * D.operator (bondVar ω) n * star (R : Op n) =
      D.toFrame.operator (bondVar ω) n := by
  let l := bondVar ω
  let conj (T : Op n) := (R : Op n) * T * star (R : Op n)
  have h1 : conj 1 = 1 := by simp only [conj, mul_one]; exact Unitary.coe_mul_star_self R
  have hmul (A B : Op n) : conj (A*B) = conj A * conj B := by
    have hu : star (R : Op n) * (R : Op n) = 1 := Unitary.coe_star_mul_self R
    simp only [conj, mul_assoc]
    rw [← mul_assoc (star (R : Op n)), hu, one_mul]
  have hf (i : Fin n) (a) : conj (factor i a) = ∑ b, (mix (l i.val) a b : ℂ) • factor i b := by
    have e (b) : factor i b = siteOp i (spinMatrix b) := by
      cases b <;> simp [factor, spinMatrix, MFI.siteOp_one]
    simp only [e, conj, hR, rot_mix, siteOp_sum, Anderson.siteOp_smul, l]
  have hr (k : ℕ) (a) : conj (rightFactor k a) = ∑ b, (mix (l (k+1)) a b : ℂ) • rightFactor k b := by
    by_cases h : k+1 < n
    · have eqf (b) : rightFactor k b = factor (⟨k+1,h⟩ : Fin n) b := by
        cases b <;> simp [rightFactor, factor, h]
      simp only [eqf]; exact hf _ _
    · cases a <;> simp [Fintype.sum_option, rightFactor, h, mix, h1, conj]
  have hw (k : ℕ) (hk : k < n) (w : Word) : conj (wordOp k w) =
      ∑ v : Word, ((mix (l k) w.1 v.1 * mix (l (k+1)) w.2 v.2 : ℝ) : ℂ) • wordOp k v := by
    simp only [word_eq hk, hmul, hf, hr, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul, Complex.ofReal_mul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  unfold Background.operator
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  simp only [Background.term, zero_add, mul_smul_comm, smul_mul_assoc, Background.toFrame]
  change (∑ w : Word, (D.coeff l k w : ℂ) • conj (wordOp k w)) = _
  simp only [hw k (Finset.mem_range.mp hk), Finset.smul_sum, smul_smul, Complex.ofReal_sum,
    Finset.sum_smul, Complex.ofReal_mul, mul_assoc, l]
  rw [Finset.sum_comm]

end

theorem ae_nonzero_bondVar : ∀ᵐ ω ∂law, ∀ k, bondVar ω k ≠ 0 := by
  rw [ae_all_iff]
  intro k
  have h : law.map (fun ω : Disorder => ω (k,3)) {0} = 0 := by
    rw [WeakLink.law_map_eval, WeakLink.unif, Measure.smul_apply]
    simp
  rw [Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _)] at h
  rw [ae_iff]
  simpa only [WeakLink.bondVar, Set.preimage, Set.mem_singleton_iff, not_not] using h

private theorem physical_eq (t : ℝ → ℝ) (ht : ∀ l, 0 ≤ t l) (hm : Measurable t)
    (D : Background) (L : ℕ) (ω : Disorder) (hn : ∀ k, bondVar ω k ≠ 0) :
    @hamiltonian (strong t ht hm (@Background.toFrame (strong t ht hm) D)) L ω =
      disorderedStrongHam t D L ω := by
  let E := @Background.toFrame (strong t ht hm) D
  let _ : Site := strong t ht hm E
  have he : extra ω 0 L false false 0 = E.operator (bondVar ω) L := by
    simp [extra, Background.interval, Background.operator, Background.keep, Background.frozen, frz, hn]
    rfl
  have e0 : isingHamiltonian L ω = strongHam t L ω := by
    have := strong_hamiltonian t ht hm L ω
    rwa [@hamiltonian_empty (strong t ht hm) rfl] at this
  let R := (exists_field_frame L ω).choose
  have hR := frame_background D L ω R (exists_field_frame L ω).choose_spec.2
  have hu : star (R : Op L) * (R : Op L) = 1 := Unitary.coe_star_mul_self R
  change isingHamiltonian L ω + star (R : Op L) * extra ω 0 L false false 0 * (R : Op L) = _
  rw [he, show E.operator (bondVar ω) L = _ from hR.symm, e0]
  unfold disorderedStrongHam
  congr 1
  rw [← mul_assoc, ← mul_assoc, hu, one_mul, mul_assoc, hu, mul_one]

/-- Localization for every fixed bounded Hermitian site and bond background, in
the original spin axes and with the original strong-field distribution. -/
private def fixedWitness (t : ℝ → ℝ) (ht : ∀ l, 0 ≤ t l) (hm : Measurable t)
    (D : ℕ → Background) (B : ℝ) (hB : ∀ L, (D L).bound = B) :
    PLIOMWitness law (fun L => disorderedStrongHam t (D L) L) := by
  let E L := @Background.toFrame (strong t ht hm) (D L)
  let S L := strong t ht hm (E L)
  let W := witnessOfIntervals law (fun L _ => S L) id ⌈16 * B⌉₊
    (fun L _ => strong_restorable t ht hm (E L)) WeakLink.ae_bounded (by
      intro L o n hn hwide
      have hstart : @initialWidth (S L) = ⌈16 * B⌉₊ := by change ⌈16 * (D L).bound⌉₊ = _; rw [hB]
      exact @law_fail_le (S L) o n hn (hstart ▸ hwide))
  refine { W with conserved := ?_ }
  intro L
  filter_upwards [W.conserved L, ae_nonzero_bondVar] with ω hω hn
  exact physical_eq t ht hm (D L) L ω hn ▸ hω

theorem disorderedStrongHam_isPLIOMLocalized (t : ℝ → ℝ) (ht : ∀ l, 0 ≤ t l)
    (hm : Measurable t) (D : Background) : IsPLIOMLocalized law (disorderedStrongHam t D) (3/4) :=
  ⟨fixedWitness t ht hm (fun _ => D) D.bound (fun _ => rfl), rfl⟩

/-- Joint measurability of the frozen-interval failure when the bounded background varies. -/
theorem measurableSet_failed {A : Type*} [MeasurableSpace A] (base : Site)
    (hres : ∀ n, MeasurableSet (base.res n)) (E : A → Background) (B : ℝ)
    (hbound : ∀ a, (E a).bound = B)
    (hcoeff : ∀ k v, Measurable fun x : A × Disorder => (E x.1).coeff (bondVar x.2) k v)
    (o n : ℕ) : MeasurableSet {x : A × Disorder |
      x.2 ∈ @fail {base with background := E x.1} o n} := by
  let S (a : A) : Site := {base with background := E a}
  let l (x : A × Disorder) := bondVar x.2
  have hlk (k : ℕ) : Measurable fun x => l x k :=
    (measurable_pi_apply ((k,3) : ℕ × Fin 7)).comp measurable_snd
  have hsep (o n : ℕ) (fl fr : Bool) :
      MeasurableSet {x : A × Disorder | ¬ @SepS (S x.1) x.2 o n fl fr} := by
    have hmat (u v : Config n) : Measurable fun x : A × Disorder => @hamS (S x.1) x.2 o n fl fr u v := by
      change Measurable fun x : A × Disorder => @isingS base x.2 o n fl fr u v +
        (E x.1).interval (l x) o n fl fr n u v
      have hising : Measurable fun ω : Disorder => @isingS base ω o n fl fr u v :=
        @measurable_chain_apply _ _ n (fun ω => @Fs base ω o n fr) (fun ω => @Ad base ω o)
        (fun ω => @Bd base ω o n fl fr n) (@measurable_Fs base o n fr) (@measurable_Ad base o)
        (@measurable_Bd base o n fl fr n) u v
      have hextra := Background.measurable_interval_family (fun x : A × Disorder => E x.1) l
        (show Measurable l from Measurable.of_eval hlk) hcoeff o n fl fr n u v
      exact (hising.comp measurable_snd).add hextra
    have he (j : Config n) := WeakLink.measurable_eigenvalues
      (fun x : A × Disorder => @hamS (S x.1) x.2 o n fl fr)
      (fun x => @hamS_isHermitian (S x.1) x.2 o n fl fr) hmat j
    change MeasurableSet {x : A × Disorder | @SepS (S x.1) x.2 o n fl fr}ᶜ
    apply MeasurableSet.compl
    simp only [SepS, Set.ofPred_forall]
    exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun v =>
      MeasurableSet.iInter fun _ => measurableSet_le measurable_const ((he u).sub (he v)).abs
  have hmf (o n : ℕ) : MeasurableSet {x : A × Disorder | x.2 ∈ @fail (S x.1) o n} := by
    have hstart (a : A) : @initialWidth (S a) = ⌈B⌉₊ := by change ⌈(E a).bound⌉₊ = _; rw [hbound]
    unfold fail
    simp only [Set.mem_union, Set.mem_ofPred_eq, hstart]
    change MeasurableSet ((({x | ∀ j, o+1 ≤ j → j < o+1+(n-2) →
      WeakLink.ensembleCutLevel n < |l x j|} ∪
      {x | ∃ fl fr, ¬ @SepS (S x.1) x.2 o n fl fr}) ∪
      {x | ∃ k, k+1 < n ∧ (l x (o+k), l x (o+k+1)) ∈ base.res n}) ∪
      {x : A × Disorder | n < ⌈B⌉₊})
    refine ((MeasurableSet.union ?_ ?_).union ?_).union (MeasurableSet.const _)
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ => measurableSet_lt measurable_const (hlk j).abs
    · simp only [Set.ofPred_exists]
      exact MeasurableSet.iUnion fun fl => MeasurableSet.iUnion fun fr => hsep o n fl fr
    · simp only [Set.ofPred_exists]
      refine MeasurableSet.iUnion fun k => MeasurableSet.inter (MeasurableSet.const _) ?_
      have he : Measurable fun x => (l x (o+k), l x (o+k+1)) := (hlk _).prodMk (hlk _)
      exact he (hres n)
  exact hmf o n


/-- The joint ensemble for an arbitrary independent random background with a common
finite bound. All the site and bond coefficients may share the same random input. -/
private def randomWitness {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (t : ℝ → ℝ) (ht : ∀ l, 0 ≤ t l) (hm : Measurable t)
    (J : ℕ → A → ℕ → Word → ℝ) (hJ : ∀ L k w, Measurable fun a => J L a k w)
    (B : ℝ) (hB : ∀ L a k, ∑ w, |J L a k w| ≤ B) :
    PLIOMWitness (μ.prod law) (fun L x =>
      disorderedStrongHam t (Background.fixed (J L x.1) B (hB L x.1)) L x.2) := by
  let base := strong t ht hm
  let D L (a : A) := Background.fixed (J L a) B (hB L a)
  let E L (a : A) := @Background.toFrame base (D L a)
  let S L (a : A) := strong t ht hm (E L a)
  let l (x : A × Disorder) := bondVar x.2
  have hlk (k : ℕ) : Measurable fun x => l x k :=
    (measurable_pi_apply ((k,3) : ℕ × Fin 7)).comp measurable_snd
  have hcoeff (L k : ℕ) (v : Word) : Measurable fun x : A × Disorder => (E L x.1).coeff (l x) k v := by
    change Measurable fun x : A × Disorder => ∑ w : Word, J L x.1 k w *
      @mix base (l x k) w.1 v.1 * @mix base (l x (k+1)) w.2 v.2
    exact Finset.measurable_fun_sum _ fun w _ =>
      (((hJ L k w).comp measurable_fst).mul ((@mix_meas base w.1 v.1).comp (hlk k))).mul
        ((@mix_meas base w.2 v.2).comp (hlk (k+1)))
  have hres (n : ℕ) : MeasurableSet (base.res n) := by
    have hc : Measurable (cell n) := Nat.measurable_floor.comp (measurable_const.mul measurable_id.abs)
    exact (measurableSet_le measurable_fst.abs measurable_const).inter
      ((measurableSet_le measurable_snd.abs measurable_const).inter
        (measurableSet_eq_fun (hc.comp measurable_fst) (hc.comp measurable_snd)))
  have hmf L := measurableSet_failed base hres (E L) (16 * B) (fun _ => rfl) (hcoeff L)
  let W := witnessOfIntervals (μ.prod law) (fun L x => S L x.1) Prod.snd ⌈16 * B⌉₊
    (fun L x => strong_restorable t ht hm (E L x.1))
    (Measure.quasiMeasurePreserving_snd.tendsto_ae WeakLink.ae_bounded) (by
      intro L o n hn hwide
      rw [Measure.prod_apply (hmf L o n)]
      exact (lintegral_mono fun a => @law_fail_le (S L a) o n hn hwide).trans_eq (by simp))
  refine { W with conserved := ?_ }
  intro L
  have hn : ∀ᵐ x ∂μ.prod law, ∀ k, bondVar x.2 k ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae ae_nonzero_bondVar
  filter_upwards [W.conserved L, hn] with x hx hne
  exact physical_eq t ht hm (D L x.1) L x.2 hne ▸ hx

theorem randomDisorderedStrongHam_isPLIOMLocalized {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (t : ℝ → ℝ) (ht : ∀ l, 0 ≤ t l) (hm : Measurable t)
    (J : A → ℕ → Word → ℝ) (hJ : ∀ k w, Measurable fun a => J a k w)
    (B : ℝ) (hB : ∀ a k, ∑ w, |J a k w| ≤ B) :
    IsPLIOMLocalized (μ.prod law) (fun L x =>
      disorderedStrongHam t (Background.fixed (J x.1) B (hB x.1)) L x.2) (3/4) :=
  ⟨randomWitness μ t ht hm (fun _ => J) (fun _ => hJ) B (fun _ => hB), rfl⟩


/-- Separate real Pauli expansions for the one- and two-spin matrices. Here
`none` is the identity on either spin, including the right spin of a bond. -/
structure LocalTerms where
  site : ℕ → Option (Fin 3) → ℝ
  bond : ℕ → Word → ℝ

namespace LocalTerms

/-- Collect the identity on the right spin of a bond at its left endpoint.
At the end of the open chain there is no outgoing bond. -/
def coefficient (P : LocalTerms) (L k : ℕ) (w : Word) : ℝ :=
  match w.2 with
  | none => P.site k w.1 + if k+1 < L then P.bond k w else 0
  | some _ => P.bond k w

def BoundedBy (P : LocalTerms) (B : ℝ) : Prop :=
  (∀ k a, |P.site k a| ≤ B) ∧ ∀ k w, |P.bond k w| ≤ B

private theorem coefficient_bound {P : LocalTerms} {B : ℝ} (h : P.BoundedBy B) (L k : ℕ) :
    ∑ w, |P.coefficient L k w| ≤ 32 * B := by
  have hB := (abs_nonneg _).trans (h.1 k none)
  refine (Finset.sum_le_sum (g := fun _ => 2*B) fun w _ => ?_).trans_eq (by
    simp [Word, Fintype.card_prod]; ring)
  unfold coefficient
  cases w.2 with
  | none =>
    split_ifs
    · exact (abs_add_le _ _).trans (by linarith [h.1 k w.1, h.2 k w])
    · rw [add_zero]; linarith [h.1 k w.1]
  | some _ => linarith [h.2 k w]

/-- The original strong-field Hamiltonian plus every site matrix and every bond
matrix in the open chain, including their scalar parts. -/
def hamiltonian (P : LocalTerms) (t : ℝ → ℝ) (L : ℕ) (ω : Disorder) : Op L :=
  strongHam t L ω + ∑ k ∈ Finset.range L, ∑ w : Word, (P.coefficient L k w : ℂ) • wordOp k w

/-- Exact localization for arbitrary uniformly bounded Hermitian site and bond matrices. -/
theorem isPLIOMLocalized (P : LocalTerms) (B : ℝ) (hB : P.BoundedBy B)
    (t : ℝ → ℝ) (ht : ∀ l, 0 ≤ t l) (hm : Measurable t) : IsPLIOMLocalized law (P.hamiltonian t) (3/4) := by
  let D (L : ℕ) := Background.fixed (P.coefficient L) (32*B) (coefficient_bound hB L)
  have he : (fun L => disorderedStrongHam t (D L) L) = P.hamiltonian t := by
    funext L ω
    simp [disorderedStrongHam, Background.operator, Background.term, Background.fixed, D, hamiltonian]
  rw [← he]
  exact ⟨fixedWitness t ht hm D (32*B) (fun _ => rfl), rfl⟩

/-- Joint localization for any probability law on bounded local matrices,
sampled independently of the original fields. -/
theorem isPLIOMLocalized_prod {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (P : A → LocalTerms) (hs : ∀ k b, Measurable fun x => (P x).site k b)
    (hj : ∀ k w, Measurable fun x => (P x).bond k w) (B : ℝ) (hB : ∀ x, (P x).BoundedBy B)
    (t : ℝ → ℝ) (ht : ∀ l, 0 ≤ t l) (hm : Measurable t) :
    IsPLIOMLocalized (μ.prod law) (fun L x => (P x.1).hamiltonian t L x.2) (3/4) := by
  have hc (L k : ℕ) (w : Word) : Measurable fun x => (P x).coefficient L k w := by
    unfold coefficient
    cases w.2 with
    | none =>
      split_ifs
      · exact (hs _ _).add (hj _ _)
      · simpa using hs k w.1
    | some _ => exact hj k w
  let D (L : ℕ) (a : A) := Background.fixed ((P a).coefficient L) (32*B) (coefficient_bound (hB a) L)
  have he : (fun L (x : A × Disorder) => disorderedStrongHam t (D L x.1) L x.2) =
      (fun L (x : A × Disorder) => (P x.1).hamiltonian t L x.2) := by
    funext L x
    simp [disorderedStrongHam, Background.operator, Background.term, Background.fixed, D, hamiltonian]
  rw [← he]
  exact ⟨randomWitness μ t ht hm (fun L x => (P x).coefficient L) hc (32*B)
    (fun L x => coefficient_bound (hB x) L), rfl⟩

end LocalTerms
end HeavyTail
