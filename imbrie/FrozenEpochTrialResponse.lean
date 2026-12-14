import imbrie.FrozenEpochMaskResponse
import imbrie.InstalledResponse

/-! # Field response of the actual fixed-floor generator -/

noncomputable section

open MBL Matrix MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FrozenEpoch

open FiniteOrder Interaction LogCubedEpochFootprint

variable {L : ℕ}

/-- The hypotheses needed to compare one frozen trial on clear fibers.
The inherited mask may depend on disorder, but its decisions must be
stable on those fibers. The fresh failures pay their disorder footprints. -/
structure TrialFiber {o : ℤ} (ref : InstalledReference o L) (paid : Disorder → Hulls L)
    (old : Disorder → Region L) (g : ℝ) (W radius : ℕ) : Prop where
  slope_nonneg : 0 ≤ ref.slope
  slope_le_two : ref.slope ≤ 2
  clear_ref : ∀ ω i, Clear (paid ω) i → Clear (ref.paid ω) i
  old_measurable : ∀ i, MeasurableSet {ω | i ∈ old ω}
  old_stable : ∀ ω (i : Fin L) x y,
    let f := vary ω (o+i.val)
    Clear (paid (f x)) i → Clear (paid (f y)) i → old (f x) = old (f y)
  reads : ∀ ω ω' F, Agree o radius F ω ω' → ∀ s u : Config L,
    (∀ j ∉ F, s j = u j) → ref.energy ω s-ref.energy ω u = ref.energy ω' s-ref.energy ω' u
  pay : ∀ ω (F : Region L), F.card ≤ W → (∀ j ∈ F, ∀ k ∈ F, Finset.Icc j k ⊆ F) →
    Disjoint (pad ref.collar F) (old ω) → ¬ Pass (ref.energy ω) g ref.collar (old ω) F →
      ∀ i ∈ pad radius F, ¬ Clear (paid ω) i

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

private theorem TrialFiber.gap_change {o : ℤ} {ref : InstalledReference o L}
    {paid : Disorder → Hulls L} {old : Disorder → Region L} {g : ℝ} {W radius : ℕ}
    (h : TrialFiber ref paid old g W radius)
    (ω : Disorder) (i : Fin L) (x y : ℝ) (S : Region L) (s u : Config L)
    (agree : ∀ j ∉ S, s j = u j)
    (hx : Clear (paid (vary ω (o+i.val) x)) i) (hy : Clear (paid (vary ω (o+i.val) y)) i) :
    let X := vary ω (o+i.val) x
    let Y := vary ω (o+i.val) y
    |(ref.energy X s-ref.energy X u)-(ref.energy Y s-ref.energy Y u)| ≤
      if Disjoint (ball i radius) S then 0 else (2+ref.slope)*|x-y| := by
  intro X Y
  by_cases dis : Disjoint (ball i radius) S
  · have out : i ∉ pad radius S := by
      intro hit
      obtain ⟨j,hj,near⟩ := Finset.mem_biUnion.mp hit
      exact Finset.disjoint_left.mp dis (show j ∈ ball i radius from by
        simpa [ball,and_comm] using near) hj
    have eq := h.reads X Y S (vary_agree_of_outside o ω radius i out x y) s u agree
    simp [dis, eq]
  · rw [ite_eq_right dis]
    exact ref.response.upper_secant_all h.slope_nonneg h.slope_le_two ω s u i x y
      (h.clear_ref _ _ hx) (h.clear_ref _ _ hy)

private theorem TrialFiber.pass_eq {o : ℤ} {ref : InstalledReference o L}
    {paid : Disorder → Hulls L} {old : Disorder → Region L} {g : ℝ} {W radius : ℕ}
    (h : TrialFiber ref paid old g W radius)
    (ω : Disorder) (i : Fin L) (x y : ℝ) (S : Region L)
    (width : S.card ≤ W) (interval : ∀ j ∈ S, ∀ k ∈ S, Finset.Icc j k ⊆ S)
    (hx : Clear (paid (vary ω (o+i.val) x)) i) (hy : Clear (paid (vary ω (o+i.val) y)) i) :
    Pass (ref.energy (vary ω (o+i.val) x)) g ref.collar (old (vary ω (o+i.val) x)) S ↔
      Pass (ref.energy (vary ω (o+i.val) y)) g ref.collar (old (vary ω (o+i.val) y)) S :=
  pass_eq_of_clear o ref.energy g ref.collar radius old paid h.reads ω i x y S hx hy
    (h.old_stable ω i x y hx hy) (fun ω' eligible fail => h.pay ω' S width interval eligible fail i)

private theorem generator_secant_of_gate {e e' : Config L → ℝ} {X Y : Op L} {F : Region L}
    (suppX : MFI.SupportedOn F X) (suppY : MFI.SupportedOn F Y)
    {g δ : ℝ} (gpos : 0 < g) (δ0 : 0 ≤ δ)
    (sep : ∀ s u, s ≠ u → (∀ j ∉ F, s j = u j) → g ≤ |e s-e u|)
    (sep' : ∀ s u, s ≠ u → (∀ j ∉ F, s j = u j) → g ≤ |e' s-e' u|)
    (changeE : ∀ s u, (∀ j ∉ F, s j = u j) → |(e s-e u)-(e' s-e' u)| ≤ δ) :
    ‖swGenerator e X-swGenerator e' Y‖ ≤ (2/g)*‖X-Y‖+(δ/g)*(2/g)*‖Y‖ := by
  have lo (s u : Config L) (ne : s ≠ u) (same : sector F s = sector F u) :=
    sep s u ne (sector_agree same)
  have lo' (s u : Config L) (ne : s ≠ u) (same : sector F s = sector F u) :=
    sep' s u ne (sector_agree same)
  have numerator := swGenerator_bound (sector F) e (X-Y) (sector_zero (suppX.sub suppY)) gpos lo
  have denominator := swGenerator_difference (sector F) e e' Y (sector_zero suppY)
    gpos gpos δ0 lo lo' (fun s u same => changeE s u (sector_agree same))
  have eq : swGenerator e X-swGenerator e' Y =
      swGenerator e (X-Y)+(swGenerator e Y-swGenerator e' Y) := by
    ext s u
    simp only [swGenerator, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply, mul_sub]
    abel
  rw [eq]
  exact (norm_add_le ..).trans (add_le_add numerator denominator)

private theorem piece_eq_term (X : Interaction L (Region L)) (indexed : X.region = id)
    (S : Region L) : X.piece S = X.term S := by
  simp [Interaction.piece, indexed]

/-- The floor multiplier is linear in the source secant. The denominator
term costs only the site masses of supports that meet the pivot's read
ball, even though the reference is dressed. -/
theorem generator_secant {o : ℤ} {ref : InstalledReference o L}
    {paid : Disorder → Hulls L} {old : Disorder → Region L} {g : ℝ} {W radius : ℕ}
    (h : TrialFiber ref paid old g W radius) (gpos : 0 < g)
    (ω : Disorder) (i : Fin L) (x y : ℝ) (X Y : Interaction L (Region L))
    (idxX : X.region = id) (idxY : Y.region = id)
    (intsX : X.Intervals) (intsY : Y.Intervals)
    (wX : ∀ S, X.term S ≠ 0 → S.card ≤ W) (wY : ∀ S, Y.term S ≠ 0 → S.card ≤ W)
    (hx : Clear (paid (vary ω (o+i.val) x)) i) (hy : Clear (paid (vary ω (o+i.val) y)) i)
    {μ ν b : ℝ} (ν0 : 0 ≤ ν) (weight : ν ≤ μ) (massY : Y.Bounded μ b) :
    let a := vary ω (o+i.val) x
    let b' := vary ω (o+i.val) y
    let A := generator (ref.energy a) g ref.collar (old a) X (ref.local_gaps a)
    let B := generator (ref.energy b') g ref.collar (old b') Y (ref.local_gaps b')
    responseMass ν A B ≤ Real.exp (2*ν*ref.collar)*
      ((2/g)*responseMass μ X Y +
        (2*(2+ref.slope)/g^2)*((ball i radius).card*b)*|x-y|) := by
  intro a b' A B
  have shelves : A.region = B.region := by
    funext S
    change pad ref.collar (X.region S) = pad ref.collar (Y.region S)
    rw [idxX,idxY]
  let dx (S : Region L) := Real.exp (μ*S.card)*‖X.term S-Y.term S‖
  let my (S : Region L) := if Disjoint (ball i radius) S then 0
    else Real.exp (μ*S.card)*‖Y.term S‖
  let C := 2*(2+ref.slope)/g^2
  have C0 : 0 ≤ C := by dsimp [C]; positivity [h.slope_nonneg]
  have sumDX : (∑ S, dx S) = responseMass μ X Y := by
    simp only [responseMass, piece_eq_term X idxX, piece_eq_term Y idxY, dx]
  have sumMY : (∑ S, my S) ≤ (ball i radius).card*b := by
    simpa only [Interaction.weight, idxY, id_eq, my] using Interaction.touch_sum massY (ball i radius)
  have one (S : Region L) : Real.exp (ν*(A.region S).card)*‖A.term S-B.term S‖ ≤
      Real.exp (2*ν*ref.collar)*((2/g)*dx S+C*my S*|x-y|) := by
    have aTerm : A.term S = swGenerator (ref.energy a)
        (if Pass (ref.energy a) g ref.collar (old a) S then X.term S else 0) := by
      change swGenerator _ (if Pass (ref.energy a) g ref.collar (old a) (X.region S)
        then X.term S else 0) = _
      rw [idxX]
      rfl
    have bTerm : B.term S = swGenerator (ref.energy b')
        (if Pass (ref.energy b') g ref.collar (old b') S then Y.term S else 0) := by
      change swGenerator _ (if Pass (ref.energy b') g ref.collar (old b') (Y.region S)
        then Y.term S else 0) = _
      rw [idxY]
      rfl
    have sw0 (E : Config L → ℝ) : swGenerator E (0 : Op L) = 0 := by ext; simp [swGenerator]
    by_cases zero : X.term S = 0 ∧ Y.term S = 0
    · simp [aTerm,bTerm,zero.1,zero.2,sw0,dx,my,ite_self]
    · have shape : S.card ≤ W ∧ ∀ j ∈ S, ∀ k ∈ S, Finset.Icc j k ⊆ S := by
        by_cases live : X.term S ≠ 0
        · exact ⟨wX S live, by simpa only [idxX,id_eq] using intsX S live⟩
        · have live' : Y.term S ≠ 0 := fun inert => zero ⟨of_not_not live,inert⟩
          exact ⟨wY S live', by simpa only [idxY,id_eq] using intsY S live'⟩
      have decision := h.pass_eq ω i x y S shape.1 shape.2 hx hy
      by_cases pass : Pass (ref.energy a) g ref.collar (old a) S
      · have pass' := decision.mp pass
        have sx : MFI.SupportedOn S (X.term S) := by simpa only [idxX,id_eq] using X.supported S
        have sy : MFI.SupportedOn S (Y.term S) := by simpa only [idxY,id_eq] using Y.supported S
        have δ0 : 0 ≤ if Disjoint (ball i radius) S then 0 else (2+ref.slope)*|x-y| := by
          split_ifs <;> positivity [h.slope_nonneg]
        have sec := generator_secant_of_gate sx sy gpos δ0 pass.2 pass'.2
          (fun s u agree => h.gap_change ω i x y S s u agree hx hy)
        have weighted : Real.exp (ν*(A.region S).card) ≤
            Real.exp (2*ν*ref.collar)*Real.exp (μ*S.card) := by
          have card : ((A.region S).card:ℝ) ≤ S.card+2*(ref.collar:ℝ) := by
            change ((pad ref.collar (X.region S)).card:ℝ) ≤ _
            rw [idxX,id_eq]
            exact_mod_cast pad_card shape.2 ref.collar
          rw [← Real.exp_add, Real.exp_le_exp]
          nlinarith only [mul_le_mul_of_nonneg_left card ν0,
            mul_le_mul_of_nonneg_right weight (Nat.cast_nonneg (α:=ℝ) S.card)]
        rw [aTerm,bTerm,ite_eq_left pass,ite_eq_left pass']
        refine (mul_le_mul weighted sec (norm_nonneg _) (by positivity)).trans_eq ?_
        dsimp [dx,my,C]
        split_ifs <;> ring
      · rw [aTerm,bTerm,ite_eq_right pass,ite_eq_right (mt decision.mpr pass),sw0,sw0,sub_self,norm_zero,mul_zero]
        have my0 : 0 ≤ my S := by dsimp [my]; split_ifs <;> positivity
        positivity
  apply (responseMass_le_sum_terms A B shelves).trans
  refine (Finset.sum_le_sum fun S _ => one S).trans ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, sumDX]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sumMY C0) (abs_nonneg _)))
    (Real.exp_pos _).le

private theorem measurable_pass {o : ℤ} {ref : InstalledReference o L}
    {paid : Disorder → Hulls L} {old : Disorder → Region L} {g : ℝ} {W radius : ℕ}
    (h : TrialFiber ref paid old g W radius) (F : Region L) :
    MeasurableSet {ω | Pass (ref.energy ω) g ref.collar (old ω) F} := by
  have elig :
      {ω : Disorder | Disjoint (pad ref.collar F) (old ω)} =
        ⋂ j : Fin L, {ω | j ∈ pad ref.collar F → j ∉ old ω} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Finset.disjoint_left]
  unfold Pass
  simp only [Set.ofPred_and, Set.ofPred_forall]
  apply MeasurableSet.inter
  · rw [elig]
    refine MeasurableSet.iInter fun j => ?_
    by_cases inF : j ∈ pad ref.collar F
    · simp only [inF,true_implies]
      exact (h.old_measurable j).compl
    · simp [inF]
  · exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun u =>
      MeasurableSet.iInter fun _ : s ≠ u =>
        MeasurableSet.iInter fun _ : ∀ j ∉ F, s j = u j =>
          measurableSet_le measurable_const ((ref.measurable_energy s).sub (ref.measurable_energy u)).abs

/-- The actual fixed-floor trial, including the real off-diagonal
projection, has measurable accepted, rejected and generator banks.
Two clear endpoints can be in different connected pieces of a fiber. -/
theorem trial_response {o : ℤ} {ref : InstalledReference o L} {paid : Disorder → Hulls L}
    {old : Disorder → Region L} {g : ℝ} {W radius : ℕ}
    (h : TrialFiber ref paid old g W radius) (gpos : 0 < g)
    (X : Disorder → Interaction L (Region L)) (idx : ∀ ω, (X ω).region = id)
    (ints : ∀ ω i, Clear (paid ω) i → (X ω).Intervals)
    (width : ∀ ω i, Clear (paid ω) i → ∀ S, (X ω).term S ≠ 0 → S.card ≤ W)
    {μ ν b r : ℝ} (ν0 : 0 ≤ ν) (spatial : ν ≤ μ) (b0 : 0 ≤ b)
    (mass : ∀ ω i, Clear (paid ω) i → (X ω).Bounded μ b)
    (resp : BankResponse o paid X μ r) :
    let A := fun ω => generator (ref.energy ω) g ref.collar (old ω) (X ω).offPart (ref.local_gaps ω)
    let S := fun ω => accepted (ref.energy ω) g ref.collar (old ω) (X ω).offPart
    let F := fun ω => deferred (ref.energy ω) g ref.collar (old ω) (X ω).offPart
    BankResponse o paid S μ (2*r) ∧ BankResponse o paid F μ (2*r) ∧
    BankResponse o paid A ν (Real.exp (2*ν*ref.collar)*
      ((4/g)*r+(4*(2+ref.slope)/g^2)*((2*(radius:ℝ)+1)*b))) := by
  intro A S F
  let Y := fun ω => (X ω).offPart
  let p := fun ω T => Pass (ref.energy ω) g ref.collar (old ω) T
  have off : BankResponse o paid Y μ (2*r) := resp.offPart
  have indexed (ω : Disorder) : (Y ω).region = id := idx ω
  have localInts (ω : Disorder) (i : Fin L) (clear : Clear (paid ω) i) :
      (Y ω).Intervals := ((X ω).part_intervals (ints ω i clear)).2
  have localWidth (ω : Disorder) (i : Fin L) (clear : Clear (paid ω) i)
      (T : Region L) (live : (Y ω).term T ≠ 0) : T.card ≤ W := by
    apply width ω i clear T
    intro zero
    exact live (by simp [Y,Interaction.offPart,Interaction.difference,Interaction.diagPart,realDiag,zero])
  have selector (q : Prop → Prop) (m : ∀ T, MeasurableSet {ω | q (p ω T)}) :
      BankResponse o paid (fun ω => (Y ω).select fun j => q (p ω ((Y ω).region j))) μ (2*r) := by
    let Z := fun ω => (Y ω).select fun j => q (p ω ((Y ω).region j))
    have zr (ω : Disorder) : (Z ω).region = id := indexed ω
    refine ⟨⟨?_,off.measurable_bank.region⟩,?_⟩
    · intro j
      change Measurable fun ω => if q (p ω ((Y ω).region j)) then (Y ω).term j else 0
      simp only [indexed,id_eq]
      exact (off.measurable_bank.term j).ite (m j) measurable_const
    · intro ω i x y atH hx hy
      let K := atH x
      let L' := atH y
      have pair (T : Region L) : ‖(Z K).term T-(Z L').term T‖ ≤
          ‖(Y K).term T-(Y L').term T‖ := by
        have eqK : (Z K).term T = if q (p K T) then (Y K).term T else 0 := by
          change (if q (p K ((Y K).region T)) then (Y K).term T else 0) = _
          rw [indexed]
          rfl
        have eqL : (Z L').term T = if q (p L' T) then (Y L').term T else 0 := by
          change (if q (p L' ((Y L').region T)) then (Y L').term T else 0) = _
          rw [indexed]
          rfl
        rw [eqK,eqL]
        by_cases inert : (Y K).term T = 0 ∧ (Y L').term T = 0
        · simp [inert.1,inert.2]
        · have shape : T.card ≤ W ∧ ∀ j ∈ T, ∀ k ∈ T, Finset.Icc j k ⊆ T := by
            by_cases live : (Y K).term T ≠ 0
            · exact ⟨localWidth K i hx T live, by simpa only [indexed,id_eq] using localInts K i hx T live⟩
            · have live' : (Y L').term T ≠ 0 := fun hz => inert ⟨of_not_not live,hz⟩
              exact ⟨localWidth L' i hy T live',
                by simpa only [indexed,id_eq] using (localInts L' i hy T live')⟩
          have stable : p K T ↔ p L' T := h.pass_eq ω i x y T shape.1 shape.2 hx hy
          rw [show p K T = p L' T from propext stable]
          split_ifs <;> simp
      apply le_trans ?_ (off.secant ω i x y hx hy)
      apply Finset.sum_le_sum
      intro T _
      rw [piece_eq_term _ (zr K),piece_eq_term _ (zr L'),
        piece_eq_term _ (indexed K),piece_eq_term _ (indexed L')]
      exact mul_le_mul_of_nonneg_left (pair T) (Real.exp_pos _).le
  have passMeas (T : Region L) := measurable_pass h T
  have accepted : BankResponse o paid S μ (2*r) := selector id passMeas
  have deferred : BankResponse o paid F μ (2*r) := by
    have hF := selector Not (fun T => (passMeas T).compl)
    convert hF using 1
    funext ω
    unfold F FrozenEpoch.deferred p
    congr 1
  refine ⟨accepted,deferred,⟨⟨?_,?_⟩,?_⟩⟩
  · intro j
    apply Measurable.of_eval_matrix
    intro s u
    exact (Complex.measurable_ofReal.comp
      (((ref.measurable_energy s).sub (ref.measurable_energy u)).inv)).mul
      ((accepted.measurable_bank.term j).eval_matrix)
  · intro j T
    change MeasurableSet {ω | pad ref.collar ((Y ω).region j) = T}
    simp only [indexed,id_eq]
    exact MeasurableSet.const _
  · intro ω i x y atH hx hy
    have massY : (Y (atH y)).Bounded μ (2*b) := (X (atH y)).offPart_bound (mass _ _ hy)
    have sec := generator_secant h gpos ω i x y (Y (atH x)) (Y (atH y))
      (indexed _) (indexed _) (localInts _ _ hx) (localInts _ _ hy)
      (localWidth _ _ hx) (localWidth _ _ hy) hx hy ν0 spatial massY
    apply sec.trans
    have count : ((ball i radius).card:ℝ) ≤ 2*(radius:ℝ)+1 := by exact_mod_cast MFI.card_ball_le i radius
    have moved : ((ball i radius).card:ℝ)*(2*b) ≤ (2*(radius:ℝ)+1)*(2*b) :=
      mul_le_mul_of_nonneg_right count (by positivity)
    refine (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (off.secant ω i x y hx hy) (by positivity))
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left moved (by positivity [h.slope_nonneg])) (abs_nonneg _)))
      (Real.exp_pos _).le).trans_eq ?_
    ring

end ImbrieModel.Multiscale.FrozenEpoch
