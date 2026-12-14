import imbrie.ConnectorGradedProfileSchedule
import imbrie.LogPowerTransport
import imbrie.ConnectorGradedProfileTail
import imbrie.ConnectorGradedProfileExact

/-! # Bridge from the connector-graded surrogate to the transport and settlement machinery

The transport lemmas (`ObservableExpansion.rotate`, `TransportBudget`, `transport_tail`) and the
terminal settlement (`settle_banks`, `TerminalCertificate`) speak about
`BoundedMBL.Interaction`s: finite families of operators with a region each, supported there,
measured by the per-site sum of `exp (μ·|region|)·‖term‖`. The connector-graded run speaks
about `Family` rows `op flip row`. This file contains the first statements that connect them.

* `op_supported`: `op a f` is supported on any region containing the mask of `a` which `f`
  reads. No such statement existed for any `Graph*`/`ConnectorGraded*` family.
* `genBank`: the capped shells of rotation `k` of the surrogate as an `Interaction` on their
  windows; `genBank_total` (it is `Exact.psurGen`), `genBank_intervals`, and
  `genBank_bounded`: at weight `2` its site mass is at most `2·(bridgeC·A k)^(cut k)`,
  `bridgeC = 3·e⁶·shellBase`, at every sample, uniformly in `k`, `L`, `N`.
* `budget_of_generator`, `budget_mono`: one rotation `exp B.total` of a skew interaction on
  intervals with `B.Bounded 2 a` has `TransportBudget (2a)`; no slot count is needed.
* `psurFrame`: the product of the surrogate rotations as a `Frame`;
  `psurFrame_rotated`: `inEigenbasis (psurFrame k) boxHam = Exact.psurRotated k`;
  `psurFrame_budget`, and `psurFrame_tail`: if `∑_{j<k} 4·(bridgeC·A j)^(cut j) ≤ 1` then
  `tail (psurFrame k) i a r ≤ 2e²·e^(−r/2)`, which is the field `incoming` of
  `FrozenEpoch.TerminalCertificate`. `budget_sum_le` and `tail_witness` show the hypothesis
  holds when `bridgeC·A j ≤ 1/8` for all `j`.
* `defect_mark`: with canonical caps a nonzero defect row of a principal at rotation `k`
  puts the sample in the floor-failure event `Prof.PFail` of that principal, the event priced
  by `Sched.law_root_mark`; `defectOp_marked`: the defect is a sum over failed principals.
* `law_root_marks`: the mark law summed over the rotations `k < K`.
-/

noncomputable section
open MBL Matrix NormedSpace Finset BoundedMBL.Interaction MeasureTheory
open BoundedMBL (pad Interaction)
open BoundedMBL.Multiscale (Region Frame)
open MBL.Imbrie (inEigenbasis)
open scoped Matrix.Norms.L2Operator ENNReal
namespace ImbrieModel.GraphRotation.ConnectorGraded.Bridge
open IntervalGraded (Reads)
open GraphPhysicalClasses
open ImbrieModel.GraphRotation.ConnectorGraded.TailBound
open ImbrieModel.GraphRotation.ConnectorGraded.Exact
open ImbrieModel.GraphRotation.ConnectorGraded.Prof
open ImbrieModel.GraphRotation.ConnectorGraded.Positive
open ImbrieModel.Multiscale.LogPower (TransportBudget transport_tail transportLoss_zero)
open EndpointPivot.Dressed (dressedK)

variable {L N : ℕ}

/-! ## Support of a flip operator -/

/-- **A flip operator is supported where its mask lies and its row reads.** -/
theorem op_supported {S : Region L} {a : Config L} {f : Config L → ℝ}
    (mask : maskSites a ⊆ S) (reads : Reads S f) : MFI.SupportedOn S (op a f) := by
  intro j hj P
  have aj : a j = 0 := by
    by_contra ne
    exact hj (mask (by simp [maskSites, ne]))
  have fj (s : Config L) (b : Fin 2) : f (Function.update s j b) = f s :=
    reads _ _ fun i hi => Function.update_of_ne (fun e => hj (by rw [← e]; exact hi)) _ _
  change siteOp j P * op a f = op a f * siteOp j P
  ext s t
  rw [MFI.siteOp_mul_apply, MFI.mul_siteOp_apply]
  simp only [op]
  by_cases Q : ∀ i, i ≠ j → t i = s i + a i
  · have l (b : Fin 2) : (t = Function.update s j b + a) ↔ b = t j := by
      constructor
      · intro e
        have := congrFun e j
        simp only [Pi.add_apply, Function.update_self, aj, add_zero] at this
        exact this.symm
      · intro e
        funext i
        by_cases h : i = j
        · subst h
          simp [aj, e]
        · simp [Function.update_of_ne h, Q i h]
    have r (b : Fin 2) : (Function.update t j b = s + a) ↔ b = s j := by
      constructor
      · intro e
        have := congrFun e j
        simpa only [Pi.add_apply, Function.update_self, aj, add_zero] using this
      · intro e
        funext i
        by_cases h : i = j
        · subst h
          simp [aj, e]
        · simp [Function.update_of_ne h, Q i h]
    simp only [l, r, fj]
    rw [Finset.sum_eq_single (t j) (fun b _ ne => by simp [ne]) (fun h => absurd (mem_univ _) h),
      Finset.sum_eq_single (s j) (fun b _ ne => by simp [ne]) (fun h => absurd (mem_univ _) h)]
    simp only [↓reduceIte]
    ring
  · have l (b : Fin 2) : ¬ (t = Function.update s j b + a) := by
      intro e
      apply Q
      intro i h
      rw [e]
      simp [Function.update_of_ne h]
    have r (b : Fin 2) : ¬ (Function.update t j b = s + a) := by
      intro e
      apply Q
      intro i h
      have := congrFun e i
      simpa [Function.update_of_ne h] using this
    simp [l, r]

/-! ## The surrogate generator as an interaction -/

section Run
variable (η A : ℕ → ℝ) (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)

/-- The capped shells of rotation `k`, each on its window. -/
def genBank (hA : ∀ j, 0 < A j) (k : ℕ) :
    Interaction L (shells (cfamily L N k) (cut (k+1))).Label where
  region q := seg (shellLeft (cfamily L N k) (cut (k+1)) q)
    (shellRight (cfamily L N k) (cut (k+1)) q)
  term q := op ((shells (cfamily L N k) (cut (k+1))).flip q) (prowsG η A γ ω o L N k q)
  supported q :=
    have P := Prof.ppieces (η := η k) (A := A k)
      (Prof.psnap_good hA γ ω o L N k (η := η)) (cut (k+1))
    op_supported ((sub_pad _ 1).trans (P.gmask q)) (P.greads q)

variable {η A γ ω o L N}

/-- **The interaction is the surrogate generator.** -/
theorem genBank_total (hA : ∀ j, 0 < A j) (k : ℕ) :
    (genBank η A γ ω o L N hA k).total = psurGen η A γ ω o L N k := rfl

theorem genBank_intervals (hA : ∀ j, 0 < A j) (k : ℕ) :
    (genBank η A γ ω o L N hA k).Intervals := by
  intro q _ i hi j hj z hz
  obtain ⟨iz, zj⟩ := Finset.mem_Icc.mp hz
  have a := mem_seg.mp hi
  have b := mem_seg.mp hj
  have iz' : i.val ≤ z.val := iz
  have zj' : z.val ≤ j.val := zj
  exact mem_seg.mpr ⟨a.1.trans iz', zj'.trans b.2⟩

/-- The constant of the weighted site mass at weight `2`: `3·e⁶·shellBase`. -/
def bridgeC : ℝ := 3 * Real.exp 6 * shellBase

theorem bridgeC_pos : 0 < bridgeC := mul_pos (mul_pos (by norm_num) (Real.exp_pos 6)) shellBase_pos

/-- **The weighted site mass of the surrogate generator**, at every sample: at weight `2`
(the weight consumed by `ObservableExpansion.rotate` through `TransportBudget`) it is at most
`2·(bridgeC·A k)^(cut k)`. Uniform in the rotation, the volume and the arity. -/
theorem genBank_bounded (hA : ∀ j, 0 < A j) (k : ℕ) (small : bridgeC * A k ≤ 1/2) :
    (genBank η A γ ω o L N hA k).Bounded 2 (2 * (bridgeC * A k) ^ cut k) := by
  intro x
  let F := cfamily L N k
  let hi := cut (k+1)
  have hG := Prof.psnap_good hA γ ω o L N k (η := η)
  have Ak := (hA k).le
  set y : ℝ := 3 * Real.exp 6 * A k with hy
  have y0 : 0 ≤ y := by positivity
  have term (q : (shells F hi).Label) :
      (genBank η A γ ω o L N hA k).weight 2 q ≤
      if ∃ t, prowsG η A γ ω o L N k q t ≠ 0 then y ^ (shells F hi).degree q else 0 := by
    have nb : ‖op ((shells F hi).flip q) (prowsG η A γ ω o L N k q)‖ ≤ pγ η A γ ω o L N k q :=
      op_norm_le _ _ (pγ_bound hA k q)
    have step : (genBank η A γ ω o L N hA k).weight 2 q ≤
        Real.exp (2 * ((seg (shellLeft F hi q) (shellRight F hi q) : Region L).card : ℝ)) *
          pγ η A γ ω o L N k q :=
      mul_le_mul_of_nonneg_left nb (Real.exp_pos _).le
    refine step.trans ?_
    unfold pγ
    split
    · rename_i ne
      obtain ⟨t, ht⟩ := ne
      have span : shellRight F hi q + 1 ≤ shellLeft F hi q + 3 * (shells F hi).degree q :=
        shells_span hG hi q ⟨t, Prof.pphysical_ne (hA k) hi q t ht⟩
      have card := seg_card_le (L := L) (shellLeft F hi q) (shellRight F hi q)
      have c3 : (((seg (shellLeft F hi q) (shellRight F hi q) : Region L).card : ℕ) : ℝ) ≤
          (((shells F hi).degree q : ℕ) : ℝ) * 3 := by
        exact_mod_cast (by omega : (seg (shellLeft F hi q) (shellRight F hi q) : Region L).card ≤
          (shells F hi).degree q * 3)
      have e : Real.exp (2 * ((seg (shellLeft F hi q) (shellRight F hi q) : Region L).card : ℝ)) ≤
          Real.exp 6 ^ (shells F hi).degree q := by
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by linarith)
      calc Real.exp (2 * ((seg (shellLeft F hi q) (shellRight F hi q) : Region L).card : ℝ)) *
            (3 * A k) ^ (shells F hi).degree q
          ≤ Real.exp 6 ^ (shells F hi).degree q * (3 * A k) ^ (shells F hi).degree q :=
            mul_le_mul_of_nonneg_right e (by positivity)
        _ = y ^ (shells F hi).degree q := by rw [hy, ← mul_pow]; ring_nf
    · simp
  have small' : shellBase * y ≤ 1/2 := by
    have e : shellBase * y = bridgeC * A k := by rw [hy, bridgeC]; ring
    rw [e]; exact small
  have e : bridgeC * A k = shellBase * y := by rw [hy, bridgeC]; ring
  calc (∑ q, if x ∈ (genBank η A γ ω o L N hA k).region q then
          (genBank η A γ ω o L N hA k).weight 2 q else 0)
      ≤ ∑ q : (shells F hi).Label,
        if x ∈ (seg (shellLeft F hi q) (shellRight F hi q) : Region L) then
          (if ∃ t, prowsG η A γ ω o L N k q t ≠ 0 then y ^ (shells F hi).degree q else 0)
        else 0 := sum_le_sum fun q _ => by
          change (if x ∈ (seg (shellLeft F hi q) (shellRight F hi q) : Region L) then
            (genBank η A γ ω o L N hA k).weight 2 q else 0) ≤ _
          split
          · exact term q
          · exact le_rfl
    _ = ∑ q ∈ thru η A γ ω o L N k x, y ^ (shells F hi).degree q := by
        rw [← sum_filter, ← sum_filter, filter_filter]
        rfl
    _ ≤ 1 * (2 * (shellBase * y) ^ cut k) :=
        sum_by_degree _ _ (cut k) y0 shellBase_pos.le zero_le_one
          (fun q _ => shells_lower F (cut k) hi (clower L N k) q)
          (fun d => by rw [one_mul]; exact thru_card hA k d x) small'
    _ = _ := by rw [one_mul, e]

end Run

/-! ## Transport budget of one rotation and of the run -/

/-- **One rotation.** A skew interaction on intervals with site mass `a` at weight `2`
generates a frame that moves anchored expansions by at most `2a` units of weight. This is
`LogSquaredSweep.transport_step` without the slot count. -/
theorem budget_of_generator {ι : Type} [Fintype ι] {V : Frame L} (B : Interaction L ι)
    (ints : B.Intervals) (frame : (V : Op L) = exp B.total) (skew : star B.total = -B.total)
    {a : ℝ} (ha : 0 ≤ a) (bank : B.Bounded 2 a) : TransportBudget (2 * a) V := by
  refine ⟨by positivity, ?_⟩
  intro i v b X lo hi hx
  let G := scaled (-1) B
  have gn : G.total = -B.total := by simp [G, scaled_total]
  have hG : G.Bounded v a := by
    intro j
    calc
      _ = siteMass B v j := by simp [G, siteMass, Interaction.weight, scaled]
      _ ≤ _ := (bank.weaken hi) j
  have step := hx.rotate G (intervals_scaled ints _) ha lo hG
  rw [gn, neg_neg, ← frame, ← skew, ← star_exp, ← frame] at step
  exact step

/-- A larger loss is a weaker statement. -/
theorem budget_mono {U : Frame L} {p q : ℝ} (h : TransportBudget p U) (pq : p ≤ q) :
    TransportBudget q U :=
  ⟨h.nonneg.trans pq, fun hv h2 hx => (h.pull (pq.trans hv) h2 hx).weaken (by linarith)⟩

theorem budget_one : TransportBudget 0 (1 : Frame L) :=
  ⟨le_rfl, fun _ _ hx => by simpa using hx⟩

section Frame
variable (η A : ℕ → ℝ) (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)

/-- The rotation `exp (psurGen k)` as a frame. -/
def rotFrame (k : ℕ) : Frame L := ⟨exp (psurGen η A γ ω o L N k), psurGen_unitary η A γ ω o L N k⟩

/-- The product of the surrogate rotations `j < k`, the latest on the left. -/
def psurFrame : ℕ → Frame L
  | 0 => 1
  | k+1 => rotFrame η A γ ω o L N k * psurFrame k

/-- **The frame conjugates the box Hamiltonian to the surrogate-rotated Hamiltonian**
(`Exact.psurRotated`, which is the surrogate snapshot plus the reserve), at every sample. -/
theorem psurFrame_rotated (k : ℕ) :
    inEigenbasis (psurFrame η A γ ω o L N k) (boxHam γ ω o L) = psurRotated η A γ ω o L N k := by
  induction k with
  | zero => simp [inEigenbasis, psurFrame, psurRotated]
  | succ k ih =>
    have e : inEigenbasis (psurFrame η A γ ω o L N (k+1)) (boxHam γ ω o L) =
        exp (psurGen η A γ ω o L N k) * inEigenbasis (psurFrame η A γ ω o L N k) (boxHam γ ω o L) *
          star (exp (psurGen η A γ ω o L N k)) := by
      simp only [inEigenbasis, psurFrame, rotFrame, Submonoid.coe_mul, star_mul, Matrix.mul_assoc]
    rw [e, ih, ← exp_neg_star (psurGen_skew η A γ ω o L N k)]
    rfl

variable {η A γ ω o L N}

/-- **The transport budget of the surrogate frame**: the sum of the generator masses. -/
theorem psurFrame_budget (hA : ∀ j, 0 < A j) (k : ℕ) (small : ∀ j < k, bridgeC * A j ≤ 1/2) :
    TransportBudget (∑ j ∈ range k, 4 * (bridgeC * A j) ^ cut j) (psurFrame η A γ ω o L N k) := by
  induction k with
  | zero => simpa [psurFrame] using budget_one (L := L)
  | succ k ih =>
    have old := ih fun j hj => small j (by omega)
    have x0 : 0 ≤ 2 * (bridgeC * A k) ^ cut k :=
      mul_nonneg zero_le_two (pow_nonneg (mul_nonneg bridgeC_pos.le (hA k).le) _)
    have next : TransportBudget (2 * (2 * (bridgeC * A k) ^ cut k)) (rotFrame η A γ ω o L N k) :=
      budget_of_generator (genBank η A γ ω o L N hA k) (genBank_intervals hA k) rfl
        (psurGen_skew η A γ ω o L N k) x0 (genBank_bounded hA k (small k (by omega)))
    have both := old.product next
    rw [sum_range_succ, show 4 * (bridgeC * A k) ^ cut k = 2 * (2 * (bridgeC * A k) ^ cut k) by ring]
    exact both

/-- **Tails of the dressed spins of the surrogate frame**, at every sample: the field
`incoming` of `FrozenEpoch.TerminalCertificate`. -/
theorem psurFrame_tail (hA : ∀ j, 0 < A j) (k : ℕ) (small : ∀ j < k, bridgeC * A j ≤ 1/2)
    (total : ∑ j ∈ range k, 4 * (bridgeC * A j) ^ cut j ≤ 1) (i : Fin L) (a : Fin 3) (r : ℕ) :
    tail (psurFrame η A γ ω o L N k) i a r ≤ (2 * Real.exp 2) * Real.exp (-(1/2) * (r : ℝ)) :=
  transport_tail (k := 0)
    (budget_mono (psurFrame_budget hA k small) (by rw [transportLoss_zero]; exact total)) i a r

end Frame

/-! ## The budget hypothesis can hold -/

/-- The cutoff grows at least linearly. -/
theorem succ_le_cut (j : ℕ) : j + 1 ≤ cut j := by
  induction j with
  | zero => exact cut_pos 0
  | succ j ih =>
    rcases Nat.lt_or_ge j 2 with small | large
    · interval_cases j
      · exact first_cuts.2.1.ge
      · rw [first_cuts.2.2.1]; norm_num
    · have three : 3 ≤ cut j := by omega
      have below : (15/8 : ℚ) ^ j + 1 > (cut j : ℚ) := Nat.ceil_lt_add_one (by positivity)
      have strict : cut j < cut (j+1) := by
        apply Nat.lt_ceil.mpr
        have c3 : (3:ℚ) ≤ cut j := by exact_mod_cast three
        rw [pow_succ]
        linarith
      omega

/-- **The total budget is at most one** when `bridgeC·A j ≤ 1/8` at every rotation. -/
theorem budget_sum_le {A : ℕ → ℝ} (hA : ∀ j, 0 < A j) (k : ℕ)
    (small : ∀ j < k, bridgeC * A j ≤ 1/8) :
    ∑ j ∈ range k, 4 * (bridgeC * A j) ^ cut j ≤ 1 := by
  have each (j : ℕ) (hj : j ∈ range k) : 4 * (bridgeC * A j) ^ cut j ≤ (1/2 : ℝ) ^ (j+1) := by
    have x0 : 0 ≤ bridgeC * A j := mul_nonneg bridgeC_pos.le (hA j).le
    have x8 := small j (mem_range.mp hj)
    calc 4 * (bridgeC * A j) ^ cut j ≤ 4 * (1/8 : ℝ) ^ cut j :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x0 x8 _) (by norm_num)
      _ ≤ 4 * (1/8 : ℝ) ^ (j+1) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (succ_le_cut j)) (by norm_num)
      _ = 4 * ((1/4 : ℝ) ^ (j+1) * (1/2 : ℝ) ^ (j+1)) := by rw [← mul_pow]; norm_num
      _ ≤ 4 * ((1/4 : ℝ) * (1/2 : ℝ) ^ (j+1)) := by
          have : (1/4 : ℝ) ^ (j+1) ≤ 1/4 := by
            calc (1/4 : ℝ) ^ (j+1) ≤ (1/4 : ℝ) ^ 1 :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
              _ = 1/4 := pow_one _
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right this (by positivity)) (by norm_num)
      _ = _ := by ring
  refine (sum_le_sum each).trans ?_
  have geo : ∑ j ∈ range k, (1/2 : ℝ) ^ (j+1) = (1/2) * ∑ j ∈ range k, (1/2 : ℝ) ^ j := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [pow_succ]; ring
  rw [geo]
  have := sum_geometric_two_le k
  linarith

/-- **Witness**: constant caps `A j = 1/(8·bridgeC)` meet every hypothesis of
`psurFrame_tail`, so the frame of every depth, volume, arity and sample has the tails
`2e²·e^(−r/2)`. -/
theorem tail_witness : ∃ A : ℕ → ℝ, (∀ j, 0 < A j) ∧
    ∀ (η : ℕ → ℝ) (γ : ℝ) (ω : Disorder) (o : ℤ) (L N k : ℕ) (i : Fin L) (a : Fin 3) (r : ℕ),
      tail (psurFrame η A γ ω o L N k) i a r ≤ (2 * Real.exp 2) * Real.exp (-(1/2) * (r : ℝ)) := by
  have c0 := bridgeC_pos
  refine ⟨fun _ => 1 / (8 * bridgeC), fun _ => by positivity, ?_⟩
  intro η γ ω o L N k i a r
  have hA : ∀ j : ℕ, 0 < (fun _ : ℕ => 1 / (8 * bridgeC)) j := fun _ => by positivity
  have val : bridgeC * (1 / (8 * bridgeC)) = 1/8 := by field_simp
  exact psurFrame_tail hA k (fun j _ => by rw [val]; norm_num)
    (budget_sum_le hA k fun j _ => val.le) i a r

/-! ## The defect is anchored at marks -/

section Marks
variable {η : ℕ → ℝ} {γ : ℝ} {ω : Disorder} {o : ℤ}

/-- **A nonzero defect row is a floor failure.** With canonical caps, at a sample with
`|transverse| ≤ 1`, a nonzero defect row of principal `i` at rotation `k` puts the sample in
`Prof.PFail … k i`, the event priced by `Sched.law_root_mark`. The cap alternative of
`Exact.pdefectRows_ne` (stated for the physical shell) does not occur: where the
half-strength floors hold the physical shell is the floored one, which is below the cap. -/
theorem defect_mark (hη : ∀ j, 0 < η j) (hη1 : ∀ j, η j ≤ 1) (hγ : γ ≠ 0)
    (hω : ∀ z, |transverse ω z| ≤ 1) (L N k : ℕ)
    (i : Principal (cfamily L N k) (cut (k+1))) (t : Config L)
    (ne : defectRows (cfamily L N k) (cut (k+1)) (psnap η (canonCap η γ) γ ω o L N k)
      (pcappedShell (η k) (canonCap η γ k) (cfamily L N k) (cut (k+1))
        (psnap η (canonCap η γ) γ ω o L N k)) i t ≠ 0) :
    ω ∈ PFail η (canonCap η γ) γ o L N k i := by
  let F := cfamily L N k
  let hi := cut (k+1)
  let X := psnap η (canonCap η γ) γ ω o L N k
  have hA := (canonCap_props hη hη1 hγ).1
  obtain ⟨hb, alt⟩ := pdefectRows_ne (hη k) (hA k) i t ne
  have half : 0 < η k ^ F.degree i.val / 2 := by have := hη k; positivity
  by_cases fl : ∃ l r, l ≤ F.left i.val ∧ F.right i.val ≤ r ∧
      |dw X.con (F.flip i.val) t l r| < η k ^ F.degree i.val / 2
  · obtain ⟨l, r, hl, hr, lt⟩ := fl
    exact ⟨t, hb, l, r, hl, hr, lt.trans (half_lt_self (pow_pos (hη k) _))⟩
  · exfalso
    have floor : ∀ l r, l ≤ F.left i.val → F.right i.val ≤ r →
        η k ^ F.degree i.val / 2 ≤ |dw X.con (F.flip i.val) t l r| := by
      intro l r hl hr
      by_contra lt
      rw [not_le] at lt
      exact fl ⟨l, r, hl, hr, lt⟩
    rcases alt with ⟨l, r, hl, hr, lt⟩ | ⟨σ, lt⟩
    · exact fl ⟨l, r, hl, hr, lt⟩
    · have e : pushell (η k) F hi X ⟨i, σ⟩ t = shellRows F hi X ⟨i, σ⟩ t := by
        unfold pushell
        rw [coefWith_floor _ _ _ _ le_rfl half t floor, ← coef_eq]
        rfl
      have bound := psurr_shell_bound hη hη1 hA γ ω o L N hω k ⟨i, σ⟩ t
      rw [e] at bound
      exact absurd bound (not_le.mpr lt)

/-- **The defect of rotation `k` is a sum over the failed principals.** -/
theorem defectOp_marked (hη : ∀ j, 0 < η j) (hη1 : ∀ j, η j ≤ 1) (hγ : γ ≠ 0)
    (hω : ∀ z, |transverse ω z| ≤ 1) (L N k : ℕ) :
    defectOp (cfamily L N k) (cut (k+1)) (psnap η (canonCap η γ) γ ω o L N k)
        (pcappedShell (η k) (canonCap η γ k) (cfamily L N k) (cut (k+1))
          (psnap η (canonCap η γ) γ ω o L N k)) =
      ∑ i : Principal (cfamily L N k) (cut (k+1)),
        open Classical in
        if ω ∈ PFail η (canonCap η γ) γ o L N k i then
          op ((cfamily L N k).flip i.val)
            (defectRows (cfamily L N k) (cut (k+1)) (psnap η (canonCap η γ) γ ω o L N k)
              (pcappedShell (η k) (canonCap η γ k) (cfamily L N k) (cut (k+1))
                (psnap η (canonCap η γ) γ ω o L N k)) i)
        else 0 := by
  rw [defectOp_eq]
  unfold Family.total
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rfl
  · rename_i out
    have z : defectRows (cfamily L N k) (cut (k+1)) (psnap η (canonCap η γ) γ ω o L N k)
        (pcappedShell (η k) (canonCap η γ k) (cfamily L N k) (cut (k+1))
          (psnap η (canonCap η γ) γ ω o L N k)) i = fun _ => 0 := by
      funext t
      by_contra ne
      exact out (defect_mark hη hη1 hγ hω L N k i t ne)
    change op ((cfamily L N k).flip i.val) _ = 0
    rw [z]
    ext s t
    simp [op]

end Marks

/-! ## The mark law summed over rotations -/

open Sched in
/-- **The mark at an anchor, all rotations below `K`.** Along the schedule of
`Sched.law_root_mark`, the probability that the surrogate floor of some principal anchored at
`z` fails at some rotation `k < K` is at most the one-rotation constant times `|γ|^c`. -/
theorem law_root_marks (P : DisorderLaw) {a c t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hδ : 0 < margin a c) (ht : thresh a c ≤ t) {γ : ℝ} (hγ : |γ| = Real.exp (-t)) (K : ℕ)
    (hK : ∀ k < K, (k : ℝ) ≤ a * t / Real.log (15/8) + 1) (o : ℤ) (L N : ℕ) (z : Fin L) :
    law P {ω | ∃ k < K, ω ∈ PRootFail (seta t c) (canonCap (seta t c) γ) γ o L N k z} ≤
      3 * dressedK P (4 * (7 * CountSharper.sharperBase * sigma)) *
        ENNReal.ofReal (Real.exp (-(t * c))) := by
  have cover : {ω | ∃ k < K, ω ∈ PRootFail (seta t c) (canonCap (seta t c) γ) γ o L N k z} ⊆
      ⋃ k ∈ range K, PRootFail (seta t c) (canonCap (seta t c) γ) γ o L N k z := by
    rintro ω ⟨k, hk, mem⟩
    exact Set.mem_iUnion₂.mpr ⟨k, mem_range.mpr hk, mem⟩
  refine (measure_mono cover).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (sum_le_sum fun k hk =>
    law_root_mark P ha hc hδ ht hγ (hK k (mem_range.mp hk)) o L N z).trans ?_
  rw [← mul_sum]
  gcongr
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← sum_mul]
  have geo : ∑ k ∈ range K, (1/2 : ℝ) ^ cut k ≤ 1 := by
    have each (k : ℕ) (_ : k ∈ range K) : (1/2 : ℝ) ^ cut k ≤ (1/2) * (1/2 : ℝ) ^ k := by
      calc (1/2 : ℝ) ^ cut k ≤ (1/2 : ℝ) ^ (k+1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (succ_le_cut k)
        _ = _ := by rw [pow_succ]; ring
    refine (sum_le_sum each).trans ?_
    rw [← mul_sum]
    have := sum_geometric_two_le K
    linarith
  exact (mul_le_mul_of_nonneg_right geo (Real.exp_pos _).le).trans_eq (one_mul _)

end ImbrieModel.GraphRotation.ConnectorGraded.Bridge
