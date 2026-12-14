import imbrie.FiniteOrderTrial
import imbrie.InstalledResponse

/-! # Field response of the actual bare trial in the first epoch -/

noncomputable section

open MBL Matrix MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.LogCubedBareResponse

open FiniteOrder FiniteOrderTrial FiniteScaleHull Interaction

variable {L : ℕ}

private theorem chunk_vary_eq (o : ℤ) (ω : Disorder) (i j : Fin L) (r : ℕ)
    (out : i ∉ ball j r) (x y : ℝ) :
    chunk o j.val r (vary ω (o+i.val) x) = chunk o j.val r (vary ω (o+i.val) y) := by
  funext q
  obtain ⟨a,k⟩ := q
  have ne : o + (j.val:ℤ) - r + k.val ≠ o + (i.val:ℤ) := by
    have hk := k.isLt
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at out
    omega
  fin_cases a <;> simp [chunk, field, transverse, bond, vary, Function.update_of_ne ne]

/-- At two clear values of a field, every test using a bare window gives
the same decision. A changed window can read the pivot only if its failed
center would pay for the pivot. -/
theorem passes_eq_of_clear (W d w : ℕ) (wide : w ≤ W) (collar : w+2 ≤ d)
    (t : ℝ) (o : ℤ) (ω : Disorder) (i : Fin L) (x y : ℝ)
    (hx : Clear (FiniteOrderHull.paid W d t o L (vary ω (o+i.val) x)) i)
    (hy : Clear (FiniteOrderHull.paid W d t o L (vary ω (o+i.val) y)) i)
    (S : Region L) :
    passes w (Real.exp (-t/8)) o (vary ω (o+i.val) x) S ↔
      passes w (Real.exp (-t/8)) o (vary ω (o+i.val) y) S := by
  by_cases hS : S.Nonempty
  · let j := S.min' hS
    rw [passes_of_nonempty _ _ _ _ hS, passes_of_nonempty _ _ _ _ hS]
    change chunk o j.val (w+2) (vary ω (o+i.val) x) ∉ _ ↔
      chunk o j.val (w+2) (vary ω (o+i.val) y) ∉ _
    by_cases hit : i ∈ ball j (w+2)
    · have near : i ∈ ball j d := by
        simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hit ⊢
        omega
      have ok (u : ℝ) (clear : Clear (FiniteOrderHull.paid W d t o L (vary ω (o+i.val) u)) i) :
          chunk o j.val (w+2) (vary ω (o+i.val) u) ∉ gapTest (w+2) (Real.exp (-t/8)) := by
        intro fail
        obtain ⟨I,hI,fit⟩ := FiniteOrderHull.paid_contains_ball W d t o _ j
          (FiniteOrderHull.mem_of_fail W t o _ j wide fail)
        exact clear I hI (fit near)
      exact iff_of_true (ok x hx) (ok y hy)
    · rw [chunk_vary_eq o ω i j (w+2) hit x y]
  · simp [passes, FiniteOrderTrial.center, hS]

private theorem gap_change (ω : Disorder) (o : ℤ) (i : Fin L) (x y : ℝ)
    (S : Region L) (s u : Config L) (agree : ∀ j ∉ S, s j = u j) :
    let X := vary ω (o+i.val) x
    let Y := vary ω (o+i.val) y
    |(bareEnergy X o s-bareEnergy X o u)-(bareEnergy Y o s-bareEnergy Y o u)| ≤
      if i ∈ S then 2*|x-y| else 0 := by
  intro X Y
  have eq : (bareEnergy X o s-bareEnergy X o u)-(bareEnergy Y o s-bareEnergy Y o u) =
      (x-y)*(spinSign (s i)-spinSign (u i)) := by
    rw [mul_sub]
    linarith only [bare_field_sub ω o s i x y, bare_field_sub ω o u i x y]
  rw [eq, abs_mul]
  by_cases hit : i ∈ S
  · rw [ite_eq_left hit, mul_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have sign (a : Fin 2) : |spinSign a| = 1 := by
      fin_cases a <;> norm_num [spinSign]
    exact (abs_sub _ _).trans_eq (by rw [sign,sign]; norm_num)
  · simp [hit, agree i hit]

private def sector (S : Region L) (s : Config L) : {j : Fin L // j ∉ S} → Fin 2 :=
  fun j => s j.val

private theorem sector_agree {S : Region L} {s u : Config L} (same : sector S s = sector S u) :
    ∀ j ∉ S, s j = u j := fun j hj => congrFun same ⟨j,hj⟩

private theorem sector_zero {S : Region L} {T : Op L} (supported : MFI.SupportedOn S T)
    (s u : Config L) (different : sector S s ≠ sector S u) : T s u = 0 := by
  by_contra nz
  apply different
  funext j
  by_contra ne
  exact nz (HeavyTail.apply_eq_zero_of_commute_z T j.val (supported j.val j.property (pauli 2)).symm s u ne)

private theorem off_diff (T U : Op L) :
    ‖(T-realDiag T)-(U-realDiag U)‖ ≤ 2*‖T-U‖ := by
  have eq : realDiag (T-U) = realDiag T-realDiag U := by
    simp only [realDiag, Matrix.sub_apply, Complex.sub_re, Complex.ofReal_sub, ← diagonal_sub]
  rw [sub_sub_sub_comm, ← eq]
  exact (norm_sub_le ..).trans (by linarith only [norm_realDiag (T-U)])

private theorem off_norm (T : Op L) : ‖T-realDiag T‖ ≤ 2*‖T‖ :=
  (norm_sub_le ..).trans (by linarith only [norm_realDiag T])

/-- For one canonical source coefficient, only a flipped pivot contributes
to the denominator term. A coefficient can vanish at either endpoint. -/
theorem generator_term_secant (w : ℕ) {g : ℝ} (gpos : 0 < g) (o : ℤ) (ω : Disorder)
    (i : Fin L) (x y : ℝ) (H K : Interaction L (Region L))
    (regH : H.region = id) (regK : K.region = id)
    (intsH : H.Intervals) (intsK : K.Intervals)
    (wH : ∀ S, H.term S ≠ 0 → S.card ≤ w) (wK : ∀ S, K.term S ≠ 0 → S.card ≤ w)
    (S : Region L)
    (pass : passes w g o (vary ω (o+i.val) x) S ↔ passes w g o (vary ω (o+i.val) y) S) :
    let X := vary ω (o+i.val) x
    let Y := vary ω (o+i.val) y
    ‖(generator w g o X H).term S-(generator w g o Y K).term S‖ ≤
      (4/g)*‖H.term S-K.term S‖ +
        (if i ∈ S then (8/g^2)*‖K.term S‖*|x-y| else 0) := by
  intro X Y
  let E := bareEnergy (L := L) X o
  let E' := bareEnergy (L := L) Y o
  let T := H.offPart.term S
  let U := K.offPart.term S
  let δ := if i ∈ S then 2*|x-y| else 0
  have nonneg : 0 ≤ (4/g)*‖H.term S-K.term S‖ +
      (if i ∈ S then (8/g^2)*‖K.term S‖*|x-y| else 0) := by
    have dn : 0 ≤ (if i ∈ S then (8/g^2)*‖K.term S‖*|x-y| else 0) := by split_ifs <;> positivity
    exact add_nonneg (by positivity) dn
  have aa : (generator w g o X H).term S =
      swGenerator E (if passes w g o X S then T else 0) := by
    change swGenerator E (if passes w g o X (H.region S) then T else 0) = _
    rw [regH]
    rfl
  have bb : (generator w g o Y K).term S =
      swGenerator E' (if passes w g o Y S then U else 0) := by
    change swGenerator E' (if passes w g o Y (K.region S) then U else 0) = _
    rw [regK]
    rfl
  rw [aa,bb]
  have sw0 (e : Config L → ℝ) : swGenerator e (0 : Op L) = 0 := by ext; simp [swGenerator]
  by_cases accept : passes w g o X S
  · rw [ite_eq_left accept, ite_eq_left (pass.mp accept)]
    by_cases inert : H.term S = 0 ∧ K.term S = 0
    · have t0 : T = 0 := by simp [T,offPart,difference,diagPart,realDiag,inert.1]
      have u0 : U = 0 := by simp [U,offPart,difference,diagPart,realDiag,inert.2]
      simpa only [t0,u0,sw0,sub_self,norm_zero] using nonneg
    · have shape : (∀ j ∈ S, ∀ k ∈ S, Finset.Icc j k ⊆ S) ∧ S.card ≤ w := by
        by_cases alive : H.term S ≠ 0
        · have intr := intsH S alive
          rw [regH] at intr
          exact ⟨intr, wH S alive⟩
        · have aliveK : K.term S ≠ 0 := fun k0 => inert ⟨of_not_not alive,k0⟩
          have intr := intsK S aliveK
          rw [regK] at intr
          exact ⟨intr, wK S aliveK⟩
      have sep (s u : Config L) (ne : s ≠ u) (same : sector S s = sector S u) :
          g ≤ |E s-E u| :=
        (gap_of_pass w g o X shape.1 shape.2 accept s u ne (sector_agree same)).le
      have sep' (s u : Config L) (ne : s ≠ u) (same : sector S s = sector S u) :
          g ≤ |E' s-E' u| :=
        (gap_of_pass w g o Y shape.1 shape.2 (pass.mp accept) s u ne (sector_agree same)).le
      have ts : MFI.SupportedOn S T := by
        change MFI.SupportedOn S (H.offPart.term S)
        have base := H.offPart.supported S
        change MFI.SupportedOn (H.region S) _ at base
        simpa only [regH, id_eq] using base
      have us : MFI.SupportedOn S U := by
        change MFI.SupportedOn S (K.offPart.term S)
        have base := K.offPart.supported S
        change MFI.SupportedOn (K.region S) _ at base
        simpa only [regK, id_eq] using base
      have dn : 0 ≤ δ := by dsimp [δ]; split_ifs <;> positivity
      have normVar := swGenerator_bound (sector S) E (T-U) (sector_zero (ts.sub us)) gpos sep
      have gapVar := swGenerator_difference (sector S) E E' U (sector_zero us) gpos gpos dn
        sep sep' (fun s u same => gap_change ω o i x y S s u (sector_agree same))
      have num : ‖T-U‖ ≤ 2*‖H.term S-K.term S‖ := off_diff (H.term S) (K.term S)
      have den : ‖U‖ ≤ 2*‖K.term S‖ := off_norm (K.term S)
      have split : swGenerator E T-swGenerator E' U =
          swGenerator E (T-U)+(swGenerator E U-swGenerator E' U) := by
        ext s u
        simp only [swGenerator, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply, mul_sub]
        abel
      rw [split]
      refine (norm_add_le ..).trans ((add_le_add normVar gapVar).trans ?_)
      apply (add_le_add (mul_le_mul_of_nonneg_left num (by positivity))
        (mul_le_mul_of_nonneg_left den (by positivity))).trans_eq
      dsimp only [δ]
      split_ifs <;> ring
  · rw [ite_eq_right accept, ite_eq_right (mt pass.mpr accept), sw0, sw0, sub_self, norm_zero]
    exact nonneg

private theorem piece_eq_term (H : Interaction L (Region L)) (reg : H.region = id)
    (S : Region L) : H.piece S = H.term S := by
  simp [Interaction.piece, reg]

/-- Grouped generator response in a nonincreasing spatial weight. The
moving-denominator charge is a single site mass at the resampled pivot. -/
theorem generator_secant (w : ℕ) {g : ℝ} (gpos : 0 < g) (o : ℤ) (ω : Disorder)
    (i : Fin L) (x y : ℝ) (H K : Interaction L (Region L))
    (regH : H.region = id) (regK : K.region = id)
    (intsH : H.Intervals) (intsK : K.Intervals)
    (wH : ∀ S, H.term S ≠ 0 → S.card ≤ w) (wK : ∀ S, K.term S ≠ 0 → S.card ≤ w)
    {μ ν b : ℝ} (ν0 : 0 ≤ ν) (weights : ν ≤ μ) (mass : K.Bounded μ b)
    (pass : ∀ S : Region L, passes w g o (vary ω (o+i.val) x) S ↔ passes w g o (vary ω (o+i.val) y) S) :
    let A := generator w g o (vary ω (o+i.val) x) H
    let B := generator w g o (vary ω (o+i.val) y) K
    responseMass ν A B ≤ Real.exp (2*ν)*((4/g)*responseMass μ H K+(8/g^2)*b*|x-y|) := by
  intro A B
  have align : A.region = B.region := by
    funext S
    change pad 1 (H.region S) = pad 1 (K.region S)
    rw [regH,regK]
  let d (S : Region L) := Real.exp (μ*S.card)*‖H.term S-K.term S‖
  let k (S : Region L) := if i ∈ S then Real.exp (μ*S.card)*‖K.term S‖ else 0
  have sumD : ∑ S, d S = responseMass μ H K := by
    simp only [responseMass, piece_eq_term H regH, piece_eq_term K regK, d]
  have sumK : ∑ S, k S ≤ b := by
    simpa only [Interaction.weight, regK, id_eq, k] using mass i
  have per (S : Region L) :
      Real.exp (ν*(A.region S).card)*‖A.term S-B.term S‖ ≤
        Real.exp (2*ν)*((4/g)*d S+(8/g^2)*k S*|x-y|) := by
    have sec := generator_term_secant w gpos o ω i x y H K regH regK intsH intsK wH wK S (pass S)
    change ‖A.term S-B.term S‖ ≤ _ at sec
    by_cases inert : H.term S = 0 ∧ K.term S = 0
    · have zero : ‖A.term S-B.term S‖ = 0 := le_antisymm
        (sec.trans_eq (by simp [inert.1,inert.2])) (norm_nonneg _)
      simp [zero, d, k, inert.1, inert.2]
    · have shape : ∀ j ∈ S, ∀ l ∈ S, Finset.Icc j l ⊆ S := by
        by_cases liveH : H.term S ≠ 0
        · simpa only [regH, id_eq] using intsH S liveH
        · have liveK : K.term S ≠ 0 := fun h => inert ⟨of_not_not liveH,h⟩
          simpa only [regK, id_eq] using intsK S liveK
      have size : (A.region S).card ≤ S.card+2 := by
        change (pad 1 (H.region S)).card ≤ S.card+2
        rw [regH, id_eq]
        simpa using pad_card shape 1
      have fee : Real.exp (ν*(A.region S).card) ≤ Real.exp (2*ν)*Real.exp (μ*S.card) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hN : ((A.region S).card:ℝ) ≤ S.card+2 := by exact_mod_cast size
        linarith only [mul_le_mul_of_nonneg_left hN ν0,
          mul_le_mul_of_nonneg_right weights (Nat.cast_nonneg (α := ℝ) S.card)]
      refine (mul_le_mul fee sec (norm_nonneg _) (by positivity)).trans_eq ?_
      unfold d k
      split_ifs <;> ring
  apply (responseMass_le_sum_terms A B align).trans
  refine (Finset.sum_le_sum fun S _ => per S).trans ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, sumD]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sumK (by positivity)) (abs_nonneg _))

private theorem measurable_chunk (o : ℤ) (i r : ℕ) : Measurable (chunk o i r) := by
  apply Measurable.of_eval
  rintro ⟨a,k⟩
  fin_cases a <;> simp [chunk, field, transverse, bond] <;> fun_prop

theorem measurable_passes (w : ℕ) (g : ℝ) (o : ℤ) (S : Region L) :
    MeasurableSet {ω | passes w g o ω S} := by
  by_cases h : S.Nonempty
  · simp only [passes_of_nonempty w g o _ h]
    exact ((measurable_gapTest (w+2) g).preimage (measurable_chunk o (S.min' h).val (w+2))).compl
  · simp [passes, FiniteOrderTrial.center, h]

private theorem measurable_bare (o : ℤ) (s : Config L) : Measurable fun ω => bareEnergy ω o s := by
  unfold bareEnergy field bond
  fun_prop

/-- The actual bare trial carries measurable accepted, rejected and generator banks.
Its input slope is measured on the raw interaction before diagonal projection. -/
theorem trial_response (W d w : ℕ) (wide : w ≤ W) (collar : w+2 ≤ d)
    (t : ℝ) (o : ℤ) (paid : Disorder → Hulls L)
    (keep : ∀ ω i, Clear (paid ω) i → Clear (FiniteOrderHull.paid W d t o L ω) i)
    (H : Disorder → Interaction L (Region L))
    (reg : ∀ ω, (H ω).region = id)
    (ints : ∀ ω i, Clear (paid ω) i → (H ω).Intervals)
    (width : ∀ ω i, Clear (paid ω) i → ∀ S, (H ω).term S ≠ 0 → S.card ≤ w)
    {μ ν b r : ℝ} (ν0 : 0 ≤ ν) (weights : ν ≤ μ)
    (hb : ∀ ω i, Clear (paid ω) i → (H ω).Bounded μ b)
    (resp : BankResponse o paid H μ r) :
    let g := Real.exp (-t/8)
    BankResponse o paid (fun ω => accepted w g o ω (H ω)) μ (2*r) ∧
    BankResponse o paid (fun ω => deferred w g o ω (H ω)) μ (2*r) ∧
    BankResponse o paid (fun ω => generator w g o ω (H ω)) ν
      (Real.exp (2*ν)*((4/g)*r+(8/g^2)*b)) := by
  intro g
  have gpos : 0 < g := Real.exp_pos _
  let select (q : Prop → Prop) (ω : Disorder) (S : Region L) :=
    q (passes w g o ω S)
  have selector (q : Prop → Prop)
      (meas : ∀ S, MeasurableSet {ω | select q ω S}) :
      BankResponse o paid
        (fun ω => (H ω).offPart.select (fun j => select q ω ((H ω).region j))) μ (2*r) := by
    have off := resp.offPart
    refine ⟨⟨?_,off.measurable_bank.region⟩,?_⟩
    · intro j
      change Measurable fun ω => if select q ω ((H ω).region j) then (H ω).offPart.term j else 0
      simp only [reg, id_eq]
      exact (off.measurable_bank.term j).ite (meas j) measurable_const
    · intro ω i x y atH hx hy
      have same (S : Region L) : select q (atH x) S ↔ select q (atH y) S := by
        unfold select
        rw [propext (passes_eq_of_clear W d w wide collar t o ω i x y (keep _ _ hx) (keep _ _ hy) S)]
      exact (ClearRemainderField.select_response_le _ _ _ _ μ same).trans (off.secant ω i x y hx hy)
  have ac : BankResponse o paid (fun ω => accepted w g o ω (H ω)) μ (2*r) :=
    selector id (measurable_passes w g o)
  have de : BankResponse o paid (fun ω => deferred w g o ω (H ω)) μ (2*r) := by
    have response := selector Not (fun S => (measurable_passes w g o S).compl)
    convert response using 1
    funext ω
    unfold deferred select
    congr 1
  refine ⟨ac,de,⟨⟨?_,?_⟩,?_⟩⟩
  · intro j
    apply Measurable.of_eval_matrix
    intro s u
    exact (Complex.measurable_ofReal.comp (((measurable_bare o s).sub (measurable_bare o u)).inv)).mul
      ((ac.measurable_bank.term j).eval_matrix)
  · intro j S
    simp only [generator,reg,id_eq]
    exact MeasurableSet.const _
  · intro ω i x y atH hx hy
    have sec := generator_secant w gpos o ω i x y (H (atH x)) (H (atH y))
      (reg _) (reg _) (ints _ _ hx) (ints _ _ hy) (width _ _ hx) (width _ _ hy) ν0 weights (hb _ _ hy)
      (passes_eq_of_clear W d w wide collar t o ω i x y (keep _ _ hx) (keep _ _ hy))
    refine sec.trans ?_
    have delta := mul_le_mul_of_nonneg_left (resp.secant ω i x y hx hy) (show 0 ≤ 4/g by positivity)
    exact (mul_le_mul_of_nonneg_left (add_le_add delta le_rfl) (Real.exp_pos _).le).trans_eq (by ring)

end ImbrieModel.Multiscale.LogCubedBareResponse
