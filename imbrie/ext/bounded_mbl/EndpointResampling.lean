import imbrie.ext.bounded_mbl.FirstSweep
import imbrie.ext.bounded_mbl.ResonanceHistory
import Mathlib.Topology.Maps.Proper.Basic

/-! # Resampling an endpoint field in an exactly diagonalized physical box -/

open MBL Matrix MBL.Imbrie MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section
namespace BoundedMBL

variable {L : ℕ}

/-- Changing one field in a standalone box changes precisely its on-site Z term. -/
theorem boxHam_update_sub (J Δ : ℝ) (ω : Disorder) (o : ℕ) (i : Fin L) (x y : ℝ) :
    boxHam J Δ (Function.update ω (o+i.val) x) o L -
      boxHam J Δ (Function.update ω (o+i.val) y) o L =
      ((x-y : ℝ) : ℂ) • siteOp i (pauli 2) := by
  unfold boxHam chainHam
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp only [Function.update_self,add_sub_add_right_eq_sub,← sub_smul,Complex.ofReal_sub]
  · intro j _ ne
    have h : o+j.val ≠ o+i.val := fun eq => ne (Fin.ext (Nat.add_left_cancel eq))
    simp [Function.update_of_ne h]
  · simp

/-- Fields outside a physical box leave the box Hamiltonian unchanged. -/
theorem boxHam_update_outside (J Δ : ℝ) (ω : Disorder) (o L k : ℕ) (x : ℝ)
    (outside : ∀ b : Fin L,o+b.val ≠ k) :
    boxHam J Δ (Function.update ω k x) o L=boxHam J Δ ω o L := by
  unfold boxHam chainHam
  apply Finset.sum_congr rfl
  intro b _
  simp only [Function.update_of_ne (outside b)]

/-- Exact two-field-value estimate for any diagonal charge. The overlap tracks
which eigenstate is followed between the two exact frames. -/
theorem diagonal_charge_secant_identity {H K : Op L} (q : Config L → ℂ) {d : ℝ}
    (field : H-K=(d : ℂ) • diagonal q) (U V : unitaryGroup (Config L) ℂ)
    (diagU : (inEigenbasis U H).IsDiag) (diagV : (inEigenbasis V K).IsDiag) (s : Config L) :
    let Z := diagonal q
    ((inEigenbasis U H s s-inEigenbasis V K s s)-(d:ℂ)*q s)*(((U:Op L)*star (V:Op L)) s s) =
      (d:ℂ)*((((U:Op L)*Z-Z*(U:Op L))*star (V:Op L)) s s) := by
  let P := (U : Op L)*star (V : Op L)
  let Z := diagonal q
  have intertwine : (inEigenbasis U H)*P-P*(inEigenbasis V K)=(U : Op L)*(H-K)*star (V : Op L) := by
    simp only [inEigenbasis,P,mul_sub,sub_mul,mul_assoc,← mul_assoc (star (U : Op L)) (U : Op L),
      ← mul_assoc (star (V : Op L)) (V : Op L),Unitary.coe_star_mul_self,one_mul]
  let D := inEigenbasis U H s s-inEigenbasis V K s s
  have ent : D*P s s= (d : ℂ)*(((U : Op L)*diagonal q*star (V : Op L)) s s) := by
    rw [field,Matrix.mul_smul,Matrix.smul_mul] at intertwine
    have e := congrArg (fun A : Op L => A s s) intertwine
    conv at e => lhs; rw [← diagU.diagonal_diag,← diagV.diagonal_diag]
    simp only [Matrix.sub_apply,diagonal_mul,mul_diagonal,diag_apply,Matrix.smul_apply,smul_eq_mul] at e
    dsimp [D]
    linear_combination e
  have sign : (Z*P) s s=q s*P s s := by simp [Z]
  have eq : (D-(d : ℂ)*q s)*P s s =
      (d : ℂ)*((((U : Op L)*Z-Z*(U : Op L))*star (V : Op L)) s s) := by
    rw [sub_mul,ent,sub_mul,Matrix.sub_apply,Matrix.mul_assoc Z,← show P=(U : Op L)*star (V : Op L) from rfl,sign]
    dsimp only [Z]
    ring
  exact eq

theorem diagonal_charge_secant_overlap {H K : Op L} (q : Config L → ℂ) {d : ℝ}
    (field : H-K=(d : ℂ) • diagonal q) (U V : unitaryGroup (Config L) ℂ)
    (diagU : (inEigenbasis U H).IsDiag) (diagV : (inEigenbasis V K).IsDiag) (s : Config L) :
    let Z := diagonal q
    ‖(inEigenbasis U H s s-inEigenbasis V K s s)-(d : ℂ)*q s‖ *
        ‖((U : Op L)*star (V : Op L)) s s‖ ≤ |d| * ‖(U : Op L)*Z-Z*(U : Op L)‖ := by
  intro Z
  have eq := diagonal_charge_secant_identity q field U V diagU diagV s
  have err := (entry_le_norm (((U : Op L)*Z-Z*(U : Op L))*star (V : Op L)) s s).trans_eq
    (CStarRing.norm_mul_coe_unitary _ (star V))
  have id := congrArg norm eq
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs] at id
  exact id.le.trans (mul_le_mul_of_nonneg_left err (abs_nonneg _))

/-- The field secant for a labeled level is governed by its overlap between
the two frames and by the disturbance of the one resampled Z observable. -/
theorem level_secant_overlap {H K : Op L} (i : Fin L) {d : ℝ}
    (field : H-K=(d : ℂ) • siteOp i (pauli 2)) (U V : unitaryGroup (Config L) ℂ)
    (diagU : (inEigenbasis U H).IsDiag) (diagV : (inEigenbasis V K).IsDiag) (s : Config L) :
    let Z := siteOp i (pauli 2)
    ‖(inEigenbasis U H s s-inEigenbasis V K s s)-(d : ℂ)*Anderson.zsign (s i)‖ *
        ‖((U : Op L)*star (V : Op L)) s s‖ ≤ |d| * ‖(U : Op L)*Z-Z*(U : Op L)‖ := by
  rw [Anderson.siteOp_pauli_two] at field ⊢
  exact diagonal_charge_secant_overlap _ field U V diagU diagV s

/-- A secant estimate for one *exact*, computationally labeled eigenvalue.
Only the frames at the two endpoints of the secant enter the argument. -/
theorem near_frame_level_secant {H K : Op L} (i : Fin L) {d : ℝ}
    (field : H-K=(d : ℂ) • siteOp i (pauli 2))
    (U V : unitaryGroup (Config L) ℂ) (hu : ‖(U : Op L)-1‖ ≤ 1/8)
    (hv : ‖(V : Op L)-1‖ ≤ 1/8)
    (diagU : (inEigenbasis U H).IsDiag) (diagV : (inEigenbasis V K).IsDiag) (s : Config L) :
    ‖(inEigenbasis U H s s-inEigenbasis V K s s) - (d : ℂ)*Anderson.zsign (s i)‖ ≤ |d|/2 := by
  let P := (U : Op L)*star (V : Op L)
  let Z := siteOp i (pauli 2)
  have hs : ‖star (V : Op L)-1‖ ≤ 1/8 := by
    rw [show star (V : Op L)-1=star ((V : Op L)-1) by rw [star_sub,star_one],norm_star]
    exact hv
  have near : ‖P-1‖ ≤ 1/4 := by
    have eq : P-1 = ((U : Op L)-1)*star (V : Op L)+(star (V : Op L)-1) := by dsimp [P]; rw [sub_mul,one_mul]; abel
    rw [eq]
    refine (norm_add_le ..).trans ?_
    rw [← Unitary.coe_star,CStarRing.norm_mul_coe_unitary]
    change ‖(U : Op L)-1‖+‖star (V : Op L)-1‖ ≤ _
    linarith only [hu,hs]
  have overlap : 3/4 ≤ ‖P s s‖ := by
    have e : ‖P s s-1‖ ≤ 1/4 := by simpa using (entry_le_norm (P-1) s s).trans near
    have b := norm_sub_norm_le (1 : ℂ) (P s s)
    rw [norm_one,norm_sub_rev] at b
    linarith
  have disturbance : ‖(U : Op L)*Z-Z*(U : Op L)‖ ≤ 1/4 := by
    have eq : (U : Op L)*Z-Z*(U : Op L)=((U : Op L)-1)*Z-Z*((U : Op L)-1) := by
      rw [sub_mul,mul_sub,one_mul,mul_one]; abel
    rw [eq]
    have hz : ‖Z‖ ≤ 1 := Anderson.norm_siteOp_pauli_le i 2
    refine (norm_sub_le ..).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans ?_)
    nlinarith only [mul_le_mul hu hz (norm_nonneg Z) (by norm_num : (0:ℝ) ≤ 1/8)]
  have h := level_secant_overlap i field U V diagU diagV s
  dsimp only at h
  let e := ‖(inEigenbasis U H s s-inEigenbasis V K s s)-(d : ℂ)*Anderson.zsign (s i)‖
  change e ≤ _
  change e*‖P s s‖ ≤ |d| * ‖(U : Op L)*Z-Z*(U : Op L)‖ at h
  linarith only [h,mul_le_mul_of_nonneg_left disturbance (abs_nonneg d),
    mul_le_mul_of_nonneg_left overlap (show 0 ≤ e from norm_nonneg _),abs_nonneg d]

/-- Exact transition energy of a specified pair of computational labels
in a chosen frame. -/
def frameGap (U : unitaryGroup (Config L) ℂ) (H : Op L) (s t : Config L) : ℂ :=
  inEigenbasis U H s s-inEigenbasis U H t t

private theorem gap_of_level_secants {H K : Op L} (i : Fin L) (d : ℝ)
    (U V : unitaryGroup (Config L) ℂ) {s t : Config L} (flip : s i ≠ t i)
    (hs : ‖(inEigenbasis U H s s-inEigenbasis V K s s)-(d : ℂ)*Anderson.zsign (s i)‖ ≤ |d|/2)
    (ht : ‖(inEigenbasis U H t t-inEigenbasis V K t t)-(d : ℂ)*Anderson.zsign (t i)‖ ≤ |d|/2) :
    |d| ≤ ‖frameGap U H s t-frameGap V K s t‖ := by
  let E (u : Config L) := (inEigenbasis U H u u-inEigenbasis V K u u) - (d : ℂ)*Anderson.zsign (u i)
  have sign : ‖Anderson.zsign (s i)-Anderson.zsign (t i)‖ = 2 := by
    generalize s i = a at flip ⊢
    generalize t i = b at flip ⊢
    fin_cases a <;> fin_cases b <;> norm_num [Anderson.zsign] at *
  have id : (d : ℂ)*(Anderson.zsign (s i)-Anderson.zsign (t i)) =
      (frameGap U H s t-frameGap V K s t)-(E s-E t) := by dsimp [frameGap,E]; ring
  have h := norm_sub_le (frameGap U H s t-frameGap V K s t) (E s-E t)
  rw [← id,norm_mul,sign,Complex.norm_real,Real.norm_eq_abs] at h
  linarith only [h,norm_sub_le (E s) (E t),hs,ht]

/-- If two labels disagree at the resampled site, their exact transition
moves by at least the field displacement on the near-identity event. -/
theorem near_frame_gap_secant {H K : Op L} (i : Fin L) {d : ℝ}
    (field : H-K=(d : ℂ) • siteOp i (pauli 2))
    (U V : unitaryGroup (Config L) ℂ) (hu : ‖(U : Op L)-1‖ ≤ 1/8)
    (hv : ‖(V : Op L)-1‖ ≤ 1/8)
    (diagU : (inEigenbasis U H).IsDiag) (diagV : (inEigenbasis V K).IsDiag)
    {s t : Config L} (flip : s i ≠ t i) :
    |d| ≤ ‖frameGap U H s t-frameGap V K s t‖ := by
  exact gap_of_level_secants i d U V flip (near_frame_level_secant i field U V hu hv diagU diagV s)
    (near_frame_level_secant i field U V hu hv diagU diagV t)

/-- A common change of basis far from the identity is allowed. Only the
disturbance of the flipped Z and the two label overlaps are needed. -/
theorem gap_secant_of_overlaps {H K : Op L} (i : Fin L) {d : ℝ}
    (field : H-K=(d : ℂ) • siteOp i (pauli 2))
    (U V : unitaryGroup (Config L) ℂ)
    (diagU : (inEigenbasis U H).IsDiag) (diagV : (inEigenbasis V K).IsDiag)
    {s t : Config L} (flip : s i ≠ t i)
    (spin : ‖(U : Op L)*siteOp i (pauli 2)-siteOp i (pauli 2)*(U : Op L)‖ ≤ 1/4)
    (os : 1/2 ≤ ‖((U : Op L)*star (V : Op L)) s s‖)
    (ot : 1/2 ≤ ‖((U : Op L)*star (V : Op L)) t t‖) :
    |d| ≤ ‖frameGap U H s t-frameGap V K s t‖ := by
  apply gap_of_level_secants i d U V flip
  · have h := level_secant_overlap i field U V diagU diagV s
    dsimp only at h
    linarith only [h,mul_le_mul_of_nonneg_left spin (abs_nonneg d),
      mul_le_mul_of_nonneg_left os (norm_nonneg ((inEigenbasis U H s s-inEigenbasis V K s s)-(d:ℂ)*Anderson.zsign (s i)))]
  · have hh := level_secant_overlap i field U V diagU diagV t
    dsimp only at hh
    linarith only [hh,mul_le_mul_of_nonneg_left spin (abs_nonneg d),
      mul_le_mul_of_nonneg_left ot (norm_nonneg ((inEigenbasis U H t t-inEigenbasis V K t t)-(d:ℂ)*Anderson.zsign (t i)))]

/-- There is an exact diagonalizing frame within the specified radius of the
identity in which this labeled transition belongs to the energy window. -/
def nearTransition (J Δ : ℝ) (o : ℕ) (s t : Config L) (c : ℂ) (ε ρ : ℝ) : Set Disorder :=
  {ω | ∃ U : unitaryGroup (Config L) ℂ, ‖(U : Op L)-1‖ ≤ ρ ∧
    (inEigenbasis U (boxHam J Δ ω o L)).IsDiag ∧ ‖frameGap U (boxHam J Δ ω o L) s t-c‖ ≤ ε}

theorem closed_nearTransition (J Δ : ℝ) (o : ℕ) (s t : Config L) (c : ℂ) (ε ρ : ℝ) :
    IsClosed (nearTransition J Δ o s t c ε ρ) := by
  let G := unitaryGroup (Config L) ℂ
  have compact : IsCompact (G : Set (Op L)) :=
    (isCompact_closedBall (0 : Op L) 1).of_isClosed_subset isClosed_unitary (by
      intro X hX
      simpa [Metric.mem_closedBall] using (CStarRing.norm_coe_unitary (⟨X,hX⟩ : unitary (Op L))).le)
  let : CompactSpace G := isCompact_iff_compactSpace.mp compact
  let D (p : Disorder × G) := inEigenbasis p.2 (boxHam J Δ p.1 o L)
  have Hcont : Continuous (fun p : Disorder × G => boxHam J Δ p.1 o L) := by
    unfold boxHam chainHam
    apply continuous_finsetSum
    intro i _
    apply Continuous.add _ continuous_const
    exact (Complex.continuous_ofReal.comp ((continuous_apply _).comp continuous_fst)).smul continuous_const
  have uc : Continuous (fun p : Disorder × G => (p.2 : Op L)) := continuous_subtype_val.comp continuous_snd
  have dc : Continuous D := (uc.mul Hcont).mul uc.star
  have cd : IsClosed {p | (D p).IsDiag} := by
    simp only [Matrix.IsDiag,Pairwise,Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (dc.matrix_elem i j) continuous_const
  let F : Set (Disorder × G) := {p | ‖(p.2 : Op L)-1‖ ≤ ρ ∧ (D p).IsDiag ∧ ‖D p s s-D p t t-c‖ ≤ ε}
  have cf : IsClosed F := (isClosed_le (uc.sub continuous_const).norm continuous_const).inter
    (cd.inter (isClosed_le (((dc.matrix_elem s s).sub (dc.matrix_elem t t)).sub continuous_const).norm continuous_const))
  have eq : nearTransition J Δ o s t c ε ρ = Prod.fst '' F := by
    ext ω
    constructor
    · rintro ⟨U,h⟩; exact ⟨(ω,U),h,rfl⟩
    · rintro ⟨⟨ω,U⟩,h,rfl⟩; exact ⟨U,h⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ cf

theorem unif_le_of_diameter (F : Set ℝ) (ε : ℝ)
    (h : ∀ x ∈ F,∀ y ∈ F,|x-y| ≤ 2*ε) : WeakLink.unif F ≤ ENNReal.ofReal ε := by
  have de : Metric.ediam F ≤ ENNReal.ofReal (2*ε) := Metric.ediam_le fun x hx y hy => by
    rw [edist_dist,Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (h x hx y hy)
  rw [WeakLink.unif,Measure.smul_apply,smul_eq_mul]
  calc
    _ ≤ (2:ℝ≥0∞)⁻¹*volume F := mul_le_mul_right (Measure.restrict_le_self (s := Set.Icc (-1:ℝ) 1) F) _
    _ ≤ (2:ℝ≥0∞)⁻¹*ENNReal.ofReal (2*ε) := mul_le_mul_right ((Real.volume_le_diam F).trans de) _
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,← mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,one_mul]

/-- On each one-field slice, even disconnected sets of good field values
obey a linear small-window estimate for an exact labeled transition. -/
theorem unif_nearTransition_le (J Δ : ℝ) (o : ℕ) {s t : Config L} (i : Fin L)
    (flip : s i ≠ t i) (c : ℂ) (ε : ℝ) (ω : Disorder) :
    WeakLink.unif {x | Function.update ω (o+i.val) x ∈ nearTransition J Δ o s t c ε (1/8)} ≤
      ENNReal.ofReal ε := by
  let F := {x | Function.update ω (o+i.val) x ∈ nearTransition J Δ o s t c ε (1/8)}
  let H x := boxHam J Δ (Function.update ω (o+i.val) x) o L
  apply unif_le_of_diameter F ε
  intro x hx y hy
  obtain ⟨U,hu,du,gu⟩ := hx
  obtain ⟨V,hv,dv,gv⟩ := hy
  have gap := near_frame_gap_secant i (boxHam_update_sub J Δ ω o i x y) U V hu hv du dv flip
  have eq : frameGap U (H x) s t-frameGap V (H y) s t =
      (frameGap U (H x) s t-c)-(frameGap V (H y) s t-c) := by abel
  change |x-y| ≤ ‖frameGap U (H x) s t-frameGap V (H y) s t‖ at gap
  rw [eq] at gap
  change ‖frameGap U (H x) s t-c‖ ≤ ε at gu
  change ‖frameGap V (H y) s t-c‖ ≤ ε at gv
  linarith only [gap,norm_sub_le (frameGap U (H x) s t-c) (frameGap V (H y) s t-c),gu,gv]

/-- Conditioning on a measurable event that is unchanged by resampling the
endpoint preserves the small-window bound. -/
theorem law_inter_nearTransition_le (J Δ : ℝ) (o : ℕ) {s t : Config L} (i : Fin L)
    (flip : s i ≠ t i) (c : ℂ) (ε : ℝ) {A : Set Disorder} (meas : MeasurableSet A)
    (fixed : ∀ ω x,Function.update ω (o+i.val) x ∈ A ↔ ω ∈ A) :
    law (A ∩ nearTransition J Δ o s t c ε (1/8)) ≤ law A*ENNReal.ofReal ε := by
  let F := nearTransition J Δ o s t c ε (1/8)
  have cl := meas.inter (closed_nearTransition J Δ o s t c ε (1/8)).measurableSet
  let upd := fun p : Disorder × ℝ => Function.update p.1 (o+i.val) p.2
  have hm : (law.prod WeakLink.unif).map upd=law := Anderson.map_update_disorderLaw WeakLink.unif _
  calc
    _ = ∫⁻ ω, WeakLink.unif {x | upd (ω,x) ∈ A ∩ F} ∂law := by
      conv_lhs => rw [← hm]
      rw [Measure.map_apply measurable_update' cl,Measure.prod_apply (measurable_update' cl)]
      rfl
    _ ≤ ∫⁻ ω, A.indicator (fun _ => ENNReal.ofReal ε) ω ∂law := by
      apply lintegral_mono
      intro ω
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]
        exact (measure_mono fun x hx => hx.2).trans (unif_nearTransition_le J Δ o i flip c ε ω)
      · rw [Set.indicator_of_notMem hω]
        have empty : {x | upd (ω,x) ∈ A ∩ F} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
          (fun x hx => hω ((fixed ω x).mp hx.1))
        change WeakLink.unif {x | upd (ω,x) ∈ A ∩ F} ≤ 0
        rw [empty,measure_empty]
    _ = _ := by rw [lintegral_indicator_const meas,mul_comm]

/-- For any fixed pair differing at the resampled site the small-gap event
in a near-identity exact basis costs at most the window half-width. -/
theorem law_nearTransition_le (J Δ : ℝ) (o : ℕ) {s t : Config L} (i : Fin L)
    (flip : s i ≠ t i) (c : ℂ) (ε : ℝ) :
    law (nearTransition J Δ o s t c ε (1/8)) ≤ ENNReal.ofReal ε := by
  simpa using law_inter_nearTransition_le J Δ o i flip c ε MeasurableSet.univ (by simp)

/-- Successive labeled transitions may use overlapping physical boxes. One
flipped site outside all preceding boxes suffices to pay the new factor. -/
theorem law_nearTransition_history (J Δ : ℝ) (o m : ℕ → ℕ)
    (i : (j : ℕ) → Fin (m j)) (s t : (j : ℕ) → Config (m j))
    (c : ℕ → ℂ) (ε : ℕ → ℝ) (n : ℕ)
    (flip : ∀ j < n,s j (i j) ≠ t j (i j))
    (fresh : ∀ j < n,∀ k < j,∀ b : Fin (m k),o k+b.val ≠ o j+(i j).val) :
    law {ω | ∀ j < n,ω ∈ nearTransition J Δ (o j) (s j) (t j) (c j) (ε j) (1/8)} ≤
      ∏ j ∈ Finset.range n,ENNReal.ofReal (ε j) := by
  let F j := nearTransition J Δ (o j) (s j) (t j) (c j) (ε j) (1/8)
  let A (k : ℕ) := {ω | ∀ j < k,ω ∈ F j}
  change law (A n) ≤ _
  induction n with
  | zero => simp [A]
  | succ n ih =>
    have eq : A (n+1) = A n ∩ F n := by
      ext ω
      exact ⟨fun h => ⟨fun j hj => h j (Nat.lt_succ_of_lt hj),h n (Nat.lt_succ_self _)⟩,
        fun h j hj => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim (fun lt => h.1 j lt) (fun e => e ▸ h.2)⟩
    have measurableA : MeasurableSet (A n) := by
      simp only [A,Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (closed_nearTransition ..).measurableSet
    have fixed (ω : Disorder) (x : ℝ) : Function.update ω (o n+(i n).val) x ∈ A n ↔ ω ∈ A n := by
      have eqF (k : ℕ) (hk : k < n) : Function.update ω (o n+(i n).val) x ∈ F k ↔ ω ∈ F k := by
        have he : boxHam J Δ (Function.update ω (o n+(i n).val) x) (o k) (m k)=boxHam J Δ ω (o k) (m k) := by
          exact boxHam_update_outside J Δ ω _ _ _ x (fresh n (Nat.lt_succ_self _) k hk)
        simp only [F,nearTransition,Set.mem_ofPred_eq,he]
      exact ⟨fun h k hk => (eqF k hk).mp (h k hk),fun h k hk => (eqF k hk).mpr (h k hk)⟩
    rw [eq,Finset.prod_range_succ]
    exact (law_inter_nearTransition_le J Δ (o n) (i n) (flip n (Nat.lt_succ_self _)) (c n) (ε n)
      measurableA fixed).trans (mul_le_mul_left (ih (fun j hj => flip j (Nat.lt_succ_of_lt hj))
        (fun j hj => fresh j (Nat.lt_succ_of_lt hj))) _)

/-- LLA supplies the initial exact near-identity frame. A separate linear
window cost handles the labeled denominator even when its target energy is
nonzero. -/
theorem LLA.law_no_separated_transition {J Δ v C g η : ℝ} (lla : LLA J Δ v C)
    (o : ℕ) (i : Fin L) {s t : Config L} (flip : s i ≠ t i) (c : ℂ) (ε : ℝ)
    (hg : 0 < g) (hop : (L-1 : ℕ)*(2*|J|) ≤ η) (small : 64*η ≤ g) :
    law {ω | ¬∃ U : unitaryGroup (Config L) ℂ, ‖(U : Op L)-1‖ ≤ 1/8 ∧
      (inEigenbasis U (boxHam J Δ ω o L)).IsDiag ∧ ε < ‖frameGap U (boxHam J Δ ω o L) s t-c‖} ≤
      ENNReal.ofReal (g^v*C^L)+ENNReal.ofReal ε := by
  let A := {ω | ¬BoxNearIdentity J Δ ω o L (8*η/g)}
  let F := nearTransition J Δ o s t c ε (1/8)
  have hη : 0 ≤ η := (mul_nonneg (Nat.cast_nonneg _) (by positivity)).trans hop
  have rad : 8*η/g ≤ 1/8 := (div_le_iff₀ hg).mpr (by linarith)
  apply le_trans (measure_mono (t := A ∪ F) ?_)
  · exact (measure_union_le ..).trans (add_le_add (lla.law_not_nearIdentity_uniform_le o L hg hop
      (by linarith)) (law_nearTransition_le J Δ o i flip c ε))
  intro ω bad
  by_cases near : BoxNearIdentity J Δ ω o L (8*η/g)
  · obtain ⟨U,⟨d,hd⟩,hu⟩ := near
    have di : (inEigenbasis U (boxHam J Δ ω o L)).IsDiag := by rw [inEigenbasis,hd]; exact isDiag_diagonal _
    exact Or.inr ⟨U,hu.trans rad,di,le_of_not_gt (fun large => bad ⟨U,hu.trans rad,di,large⟩)⟩
  · exact Or.inl near

end BoundedMBL
