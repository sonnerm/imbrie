import imbrie.I1NVZero
import imbrie.I1NVReg
import imbrie.I1YNV
import imbrie.RTWindow

/-!
# I1NVGate · the first regular step of the rule's run on one hard flat site at `SJ.PJ`: the pass, the
birth matrix, the gate, and the register outcome (worker T10, round `i1c`; log `imbrie/I1NV_log.md`)

The run is the one of `I1MRule.rX` / `I1WAgree.wRun_rule`: parameters `Pw bp = RT.withRq bp SJ.PJ ωh 0`,
gate `RP.ruleGate bp (Pw bp) ωh 0`, start `SB.start`, `SB.startReg`, register `parP1`, on the one-site
sample `ωh = I1ZInvInst.ωhard` (`Γ_0 = 1`, `h = J = 0`; the site is hard at `nJ.τ0 = 1/2`).

* `startReg_h`: the register after the prefix is `([([0,0], 4)], no core, no cell, origins)`.
* `seedList_nil`: the pass of PX clock 1 selects nothing (`I1NVZero.ordIdx_empty`): no seed.
* **`birthOp_h`**: the birth matrix `RS.birthOp` of `([0,0], [-28,28])` on `gpassZ` is `γ X_0`
  (`γ = PJ.γ = ε_J²`): every atom is zero (no field, no bond, no positive atom, nothing promoted), the
  only pending record is the stage-1 residual of the letter, and it is assigned (grade `1 < b = 6`).
* `eig_gap_two`, `slice_gap`: a Hermitian `A` with `A² = c²·1`, `tr A = 0` on two labels has its two
  eigenvalues `2|c|` apart; the slices of `c X_0` on the full one-site box are such.
* `guard_h`, `boxB_h`, `thrB_h`, `hardB_h`: `S_B = [-28,28]`, `Q_B = {0}`, `r_{Q_B} = 1`, the threshold
  is `ε_J^{4κ_B}`, the mask clause holds iff `τ_0 ≤ |Γ_0| = 1`.
* **`gate_pass`** (`τ_0 ≤ 1`, `κ_B ≥ 1/2`): the rule's gate passes; **`gate_fail`** (`κ_B ≤ 1/4`): it fails.
* **`step_birth`**, **`step_raise`**: the births of the step (`RP.bsG`) are `[([0,0], [-28,28], [-28,28])]`
  and the register after it has the core `([-28,28], 4, [-28,28])`; or, for `κ_B ≤ 1/4`, the log is one
  raise and the waiting object stays with `ν = 6`.

Paper counterpart: `rule_spec.md` 1.4–1.5 (W-pass, G1–G7, the gate G5 with `r_{Q_B} ε^{κ_B a}`) on the
resonant hard site of `i1z_legal_run.md` samples Z, M1 (there at legal constants: the gate fails until
`ε^{κ_B a_k} < γτ_0`). Instance computations; no hypothesis carries a hard part (`bp` is free apart
from `τ_0 ≤ 1` and the range of `κ_B`; the rule asks `κ_B < κ = 1` at `PJ`, which both ranges meet).
-/

set_option autoImplicit false

noncomputable section
open MBL ImbrieModel PX PX.PW PX.RS PX.RP PX.RP.NVP

namespace I1NVGate

/-- A Hermitian matrix on a two-element index with `A² = c²·1` and `tr A = 0`: its two eigenvalues
differ by `2|c|`. -/
theorem eig_gap_two {n : Type*} [Fintype n] [DecidableEq n] (hc2 : Fintype.card n = 2)
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℝ)
    (h2 : A * A = ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ)) (ht : A.trace = 0) {x y : n} (hxy : x ≠ y) :
    |hA.eigenvalues x - hA.eigenvalues y| = 2 * |c| := by
  have hsq : ∀ i, hA.eigenvalues i ^ 2 = c ^ 2 := by
    intro i
    have e := hA.conjStarAlgAut_star_eigenvectorUnitary
    have h2' := congrArg (Unitary.conjStarAlgAut ℂ _ (star hA.eigenvectorUnitary)) h2
    rw [map_mul, map_smul, map_one, e] at h2'
    have h3 := congrFun (congrFun h2' i) i
    simp at h3
    have h4 : ((hA.eigenvalues i ^ 2 : ℝ) : ℂ) = ((c ^ 2 : ℝ) : ℂ) := by push_cast; rw [← h3]; ring
    exact_mod_cast h4
  have hsum : hA.eigenvalues x + hA.eigenvalues y = 0 := by
    have htr := hA.trace_eq_sum_eigenvalues
    rw [ht] at htr
    have huniv : (Finset.univ : Finset n) = {x, y} :=
      (Finset.eq_of_subset_of_card_le (Finset.subset_univ {x, y})
        (by rw [Finset.card_univ, hc2, Finset.card_pair hxy])).symm
    rw [huniv, Finset.sum_pair hxy] at htr
    have : ((hA.eigenvalues x + hA.eigenvalues y : ℝ) : ℂ) = 0 := by push_cast; exact htr.symm
    exact_mod_cast this
  have hy : hA.eigenvalues y = -hA.eigenvalues x := by linarith
  rw [hy, sub_neg_eq_add, ← two_mul, abs_mul, abs_two]
  congr 1
  exact (sq_eq_sq_iff_abs_eq_abs _ _).1 (hsq x)


/-! ## The birth matrix `c X_0` on one site and its slices -/

/-- The flip of site `0`. -/
abbrev f0 : MBL.Config 1 := Pi.single 0 1

theorem f0_add : f0 + f0 = 0 := PX.SJ.f0_f0

theorem add_f0_ne (s : MBL.Config 1) : s + f0 ≠ s := fun h => PX.SJ.f0_ne (add_eq_left.mp h)

/-- `c X_0` as a flip operator. -/
abbrev Xc (c : ℝ) : Op 1 := GraphRotation.op f0 (fun _ => c)

theorem Xc_sq (c : ℝ) : Xc c * Xc c = ((c ^ 2 : ℝ) : ℂ) • (1 : Op 1) := by
  ext s t
  simp only [Matrix.mul_apply, GraphRotation.op, mul_ite, mul_zero, ite_mul, zero_mul,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (s + f0)]
  · have e : s + f0 + f0 = s := by rw [add_assoc, f0_add, add_zero]
    simp only [↓reduceIte, e]
    by_cases h : t = s
    · subst h; simp; ring
    · simp [h, Ne.symm h]
  · intro u _ hu; simp [hu]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem Xc_herm (c : ℝ) : (Xc c).IsHermitian := by
  ext s t
  simp only [Matrix.conjTranspose_apply, GraphRotation.op]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (by rw [h1, add_assoc, f0_add, add_zero]) h2
  · exact absurd (by rw [h2, add_assoc, f0_add, add_zero]) h1
  · simp

section Slice
variable {Q : Finset (Fin 1)} (hQ : ∀ i, i ∈ Q)
include hQ

theorem outside_sub : Subsingleton (BHFibers.Outside Q) :=
  ⟨fun _ _ => funext fun i => absurd (hQ i.1) i.2⟩

theorem fQ_bij (e : BHFibers.Outside Q) :
    Function.Bijective (fun z : BHFibers.Inside Q => (BHFibers.labels Q).symm (z, e)) := by
  constructor
  · intro z z' h
    have := congrArg (fun s => (BHFibers.labels Q s).1) h
    simpa using this
  · intro s
    refine ⟨(BHFibers.labels Q s).1, ?_⟩
    have h2 : (BHFibers.labels Q s).2 = e := (outside_sub hQ).elim _ _
    show (BHFibers.labels Q).symm ((BHFibers.labels Q s).1, e) = s
    rw [← h2]
    exact (BHFibers.labels Q).symm_apply_apply s

theorem inside_card : Fintype.card (BHFibers.Inside Q) = 2 := by
  have hQ1 : Q = Finset.univ := Finset.eq_univ_of_forall hQ
  have hc : Fintype.card ↥Q = 1 := by rw [Fintype.card_coe, hQ1, Finset.card_univ, Fintype.card_fin]
  show Fintype.card (↥Q → Fin 2) = 2
  rw [Fintype.card_fun, hc, Fintype.card_fin]
  norm_num

theorem slice_sq (c : ℝ) (e : BHFibers.Outside Q) :
    BHFibers.slice Q (Xc c) e * BHFibers.slice Q (Xc c) e =
      ((c ^ 2 : ℝ) : ℂ) • (1 : BHFibers.Block Q) := by
  unfold BHFibers.slice
  rw [← Matrix.submatrix_mul _ _ _ _ _ (fQ_bij hQ e), Xc_sq]
  ext z z'
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, (fQ_bij hQ e).1.eq_iff]

omit hQ in
theorem slice_trace (c : ℝ) (e : BHFibers.Outside Q) : (BHFibers.slice Q (Xc c) e).trace = 0 := by
  unfold BHFibers.slice Matrix.trace
  refine Finset.sum_eq_zero fun z _ => ?_
  simp [Matrix.diag, GraphRotation.op, (add_f0_ne _).symm]

omit hQ in
theorem slice_herm (c : ℝ) (e : BHFibers.Outside Q) : (BHFibers.slice Q (Xc c) e).IsHermitian := by
  unfold BHFibers.slice
  exact (Xc_herm c).submatrix _

/-- **The slice gaps of `c X_0`** on a box containing the site: `2|c|` between the two eigenvalues. -/
theorem slice_gap (c : ℝ) (e : BHFibers.Outside Q) (h : (BHFibers.slice Q (Xc c) e).IsHermitian)
    {x y : BHFibers.Inside Q} (hxy : x ≠ y) : |h.eigenvalues x - h.eigenvalues y| = 2 * |c| :=
  eig_gap_two (inside_card hQ) h c (slice_sq hQ c e) (slice_trace c e) hxy

end Slice


/-! ## The rule's run on `ωhard` at `withRq bp PJ`: the start, the pass of PX clock 1, the birth matrix -/

open I1NVZero I1NVReg

/-- The one-site hard sample of `I1ZInvInst` (`Γ_0 = 1`, `h = J = 0`). -/
abbrev ωh : Disorder := I1ZInvInst.ωhard

theorem flat_h : Flat ωh := ⟨fun _ => rfl, fun _ => rfl⟩

theorem ivOf_one (S : Finset (Fin 1)) : RS.ivOf S = I00 := by
  unfold RS.ivOf
  split_ifs with h
  · have e1 : ((S.min' h : Fin 1).val : ℤ) = 0 := by simp [Fin.val_eq_zero]
    have e2 : ((S.max' h : Fin 1).val : ℤ) = 0 := by simp [Fin.val_eq_zero]
    simp only [e1, e2]
    rfl
  · rfl

section Run
variable (bp : BoxPar)

/-- The rule's parameters on `ωhard` (window `rq = r_{Q_g}`). -/
abbrev Pw : Params := RT.withRq bp SJ.PJ ωh 0

theorem K_Pw : SB.K (Pw bp) = 3 := I1YNV.K_PJ

theorem one_le_K : 1 ≤ SB.K (Pw bp) := by rw [K_Pw]; norm_num

theorem γ_pos : 0 < (Pw bp).γ := SJ.γJ_pos

theorem trans_h : transverse ωh 0 = 1 := rfl

theorem Rres_value : (Rres (Pw bp).χ SJ.nJ (Pw bp).γ ωh).value = Xc (Pw bp).γ := by
  show GraphRotation.op f0 (Rres (Pw bp).χ SJ.nJ (Pw bp).γ ωh).row = _
  congr 1
  funext s
  rw [Rres_row _ _ _ flat_h, trans_h, mul_one]

/-- **The prefix seeds on `ωhard`**: the first is `([0,0], 1, nz = true)`, all others are zero. -/
theorem seeds_h : ∃ s0 rest, SB.seeds (Pw bp) SJ.nJ ωh 0 1 = s0 :: rest ∧ s0.iv = I00 ∧
    s0.nz = true ∧ ∀ s ∈ rest, s.nz = false := by
  obtain ⟨p, rest, hor, hs, -, hr⟩ := origs_struct (Pw bp) SJ.nJ (one_le_K bp) flat_h I1YNV.mask_hardJ
  refine ⟨_, _, by unfold SB.seeds; rw [hor, List.map_cons], ivOf_one _, ?_, ?_⟩
  · show decide (p.seed.value ≠ 0) = true
    rw [hs]
    exact decide_eq_true (Rres_value_ne _ _ flat_h (by rw [trans_h, mul_one]; exact (γ_pos bp).ne'))
  · intro s hsm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hsm
    show decide (q.seed.value ≠ 0) = false
    simp [value_zero (hr q hq).1]

/-- **The register after the prefix on `ωhard`**: one waiting object `([0,0], a_0 = 4)`, nothing else. -/
theorem startReg_h : ∃ os, SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1 = ⟨[⟨I00, 4⟩], [], [], os⟩ := by
  obtain ⟨s0, rest, hs, h0, hnz, hr⟩ := seeds_h bp
  refine ⟨(s0 :: rest).map (fun s => (⟨s.iv, s.n, true, s.nz⟩ : PP.Origin)), ?_⟩
  unfold SB.startReg
  rw [cfg_zero]
  show (PP.strongRegLog cfgJ0 ⟨SB.seeds (Pw bp) SJ.nJ ωh 0 1, id, fun _ _ => false⟩ RS.emptyReg).1 = _
  rw [hs, startReg_step id _ s0 rest h0 hnz hr]

end Run


section Pass
variable (bp : BoxPar) (plus : MBL.Config 1)

/-- The start of the rule's run on `ωhard`. -/
abbrev Y0 : GState 1 := SB.start (Pw bp) SJ.nJ ωh 0 1 parP1 plus

theorem ord_empty : IsEmpty (Y0 bp plus).st.ord.idx := ordIdx_empty (Pw bp) SJ.nJ (one_le_K bp) flat_h

theorem sel_empty : Weak.sel (Pw bp) (Y0 bp plus).st = ∅ := by
  have := ord_empty bp plus
  exact Finset.eq_empty_of_isEmpty _

/-- **The pass of PX clock 1 selects nothing**: no seed. -/
theorem seedList_nil (R : PP.Reg) : RS.seedList (Pw bp) (Y0 bp plus) R = [] := by
  unfold RS.seedList
  rw [sel_empty, Finset.toList_empty, List.map_nil]

theorem pend_ne : (Pw bp).γ * transverse ωh 0 ≠ 0 := by rw [trans_h, mul_one]; exact (γ_pos bp).ne'

/-- **The birth matrix of `([0,0], [-28,28])` after the pass of PX clock 1** is `γ X_0`: no atom is
nonzero (no field, no bond, no positive atom, nothing promoted), and the only pending record is the
residual of the letter, assigned (grade `1 < b = 6`, live origin, `I_o ⊆ C`). -/
theorem birthOp_h : RS.birthOp (Pw bp) (gpassZ (Pw bp) (Y0 bp plus)) I00 B28 = Xc (Pw bp).γ := by
  have hord := ord_empty bp plus
  have hpos : IsEmpty (SB.PosIdx (Pw bp) SJ.nJ ωh 0 1) := posIdx_empty _ _ (one_le_K bp) flat_h
  obtain ⟨q0⟩ := pend_nonempty (Pw bp) SJ.nJ (one_le_K bp) flat_h I1YNV.mask_hardJ (pend_ne bp)
  unfold RS.birthOp
  rw [Finset.sum_eq_zero, zero_add]
  · let q1 : (gpassZ (Pw bp) (Y0 bp plus)).st.pend.idx := Sum.inl (Sum.inl q0)
    have hasg : RS.AsgPend (Pw bp) (gpassZ (Pw bp) (Y0 bp plus)) I00 q1 := by
      refine ⟨?_, rfl, ?_⟩
      · have hdg : ∀ (P : Params) (n : Birth.Stage.Numerics) (ω : Disorder) (o : ℤ) (L : ℕ)
            (par : PP.RegParams) (plus : MBL.Config L) (q : SB.PendIdx P n ω o L),
            ((gpassZ P (SB.start P n ω o L par plus)).st.pend.entry (Sum.inl (Sum.inl q))).grade =
              (SB.pendTerm P n ω o L q).degree := fun _ _ _ _ _ _ _ _ => rfl
        have hk : (gpassZ (Pw bp) (Y0 bp plus)).st.k = 1 := rfl
        rw [hdg, hk, pendTerm_eq _ _ (one_le_K bp) flat_h I1YNV.mask_hardJ q0, Rres_degree]
        show 1 < aP 2
        rw [SJ.aP_two]; norm_num
      · intro i _
        rw [RS.mem_clip]
        have := i.2
        simp only [I00]
        omega
    have hop : ((gpassZ (Pw bp) (Y0 bp plus)).st.pend.entry q1).op = Xc (Pw bp).γ := by
      show (SB.pendTerm (Pw bp) SJ.nJ ωh 0 1 q0).value = _
      rw [pendTerm_eq _ _ (one_le_K bp) flat_h I1YNV.mask_hardJ q0, Rres_value]
    rw [tsum_eq_sum (s := {q1}), Finset.sum_singleton, ite_eq_left_of_eq_true _ _ (eq_true hasg), hop]
    rintro ((q | nw) | z) hne
    · have := pend_sub (Pw bp) SJ.nJ (one_le_K bp) flat_h I1YNV.mask_hardJ q q0
      subst this
      exact absurd (Finset.mem_singleton_self _) hne
    · rcases nw with i | w | w
      · exact isEmptyElim i.1
      · exact isEmptyElim w.1.2.1.1.1.1
      · exact isEmptyElim (w.2.1.2 ⟨0, by have := w.2.2.1; omega⟩).1.1
    · exact isEmptyElim z.2.1.1.1
  · rintro (((i | k) | p) | i) _
    · show bareTerm ωh 0 (Sum.inl i) = 0
      ext s t; simp [bareTerm, field, I1ZInvInst.ωhard]
    · show bareTerm ωh 0 (Sum.inr k) = 0
      ext s t; simp [bareTerm, bond, I1ZInvInst.ωhard]
    · exact isEmptyElim p
    · exact isEmptyElim i.1

end Pass


/-! ## The guard, the box `Q_B`, the threshold, the gate -/

theorem εJ_le : SJ.εJ ≤ 1 / 16 := by
  have h1 : SJ.εJ ≤ SB.εnv := min_le_left _ _
  have h2 : SB.εnv = SB.tnv ^ 4 := rfl
  have h3 := SB.tnv_le
  have h4 := SB.tnv_pos
  have h5 : SB.tnv ^ 4 ≤ SB.tnv := by
    have : SB.tnv ^ 3 ≤ 1 := pow_le_one₀ h4.le (by linarith)
    calc SB.tnv ^ 4 = SB.tnv * SB.tnv ^ 3 := by ring
      _ ≤ SB.tnv * 1 := mul_le_mul_of_nonneg_left this h4.le
      _ = SB.tnv := mul_one _
  linarith

theorem ε_Pw (bp : BoxPar) : (Pw bp).ε = SJ.εJ := rfl

theorem γ_eq (bp : BoxPar) : (Pw bp).γ = SJ.εJ ^ 2 := by
  show SJ.εJ ^ ((2 : ℝ)) = _
  exact Real.rpow_two _

/-- With no stored cell the guard of `[-28,28]` is `[-28,28]` (the bookings of the atoms are on site `0`). -/
theorem guard_h (Z : GState 1) {R : PP.Reg} (hR : R.cells = []) : RS.guardIv Z R B28 = B28 := by
  unfold RS.guardIv RS.hullS
  rw [hR]
  split_ifs
  · rw [ivOf_one]; rfl
  · rfl

/-- On one site every box around a register interval starting at or left of `0` is the site `0`. -/
theorem boxOf_h (J : PP.Iv) (r : ℕ) (h1 : J.lo ≤ 0) :
    RP.boxOf 0 1 J r = ⟨0, 0⟩ := by
  have hJ := J.le
  unfold RP.boxOf RP.absIv Birth.Geometry.Ival.clip Birth.Geometry.Ival.pad Birth.Geometry.Ival.ofEnds
  simp only [Birth.Geometry.Ival.hi, Birth.Geometry.Ival.mk.injEq]
  omega

theorem rad_h : RP.rad ωh ⟨0, 0⟩ = 1 := by
  simp [RP.rad, Birth.Records.radius, Birth.Geometry.Ival.sites, Birth.Geometry.Ival.hi, field,
    transverse, bond, I1ZInvInst.ωhard]

theorem clip_B28 (i : Fin 1) : i ∈ RS.clip 1 B28 := by
  rw [RS.mem_clip]; have := i.2; simp only [B28]; omega

section Gate
variable (bp : BoxPar) (plus : MBL.Config 1) {R : PP.Reg} (hR : R.cells = [])
include hR

theorem boxB_h : RP.boxB bp (Pw bp) 0 (gpassZ (Pw bp) (Y0 bp plus)) R B28 = ⟨0, 0⟩ := by
  unfold RP.boxB
  rw [guard_h _ hR]
  exact boxOf_h B28 _ (by decide)

theorem thrB_h : RP.thrB bp (Pw bp) ωh 0 (gpassZ (Pw bp) (Y0 bp plus)) R B28 =
    SJ.εJ ^ (bp.κB * 4) := by
  unfold RP.thrB
  rw [boxB_h bp plus hR, rad_h, one_mul, ε_Pw]
  congr 2
  show (((aP 1 : ℕ) : ℝ)) = 4
  rw [SB.aP_one]; norm_num

theorem hardB_h (hτ : bp.τ0 ≤ 1) : RP.hardB bp (Pw bp) ωh 0 (gpassZ (Pw bp) (Y0 bp plus)) R B28 = true := by
  unfold RP.hardB
  rw [boxB_h bp plus hR]
  refine decide_eq_true ⟨0, ?_, ?_⟩
  · simp [Birth.Geometry.Ival.sites, Birth.Geometry.Ival.hi]
  · show bp.τ0 ≤ |transverse ωh 0|
    rw [trans_h, abs_one]; exact hτ

/-- **The rule's gate at `([0,0], [-28,28])` on the state after the pass of PX clock 1 passes** when
`τ_0 ≤ 1` and `κ_B ≥ 1/2`: a hard site in `Q_B = {0}`, and the two eigenvalues `±γ` of the slice of
`K_B = γX_0` are `2γ = 2ε²` apart, above the threshold `r_{Q_B} ε^{κ_B a_1} = ε^{4κ_B} ≤ ε²`. -/
theorem gate_pass (hτ : bp.τ0 ≤ 1) (hκ : 1 / 2 ≤ bp.κB) :
    RP.ruleGate bp (Pw bp) ωh 0 (gpassZ (Pw bp) (Y0 bp plus)) R I00 B28 = true := by
  show RS.gapGate (Pw bp) _ _ _ R I00 B28 = true
  unfold RS.gapGate
  rw [hardB_h bp plus hR hτ, Bool.true_and, birthOp_h]
  refine decide_eq_true fun e => ⟨slice_herm _ e, fun x y hxy => ?_⟩
  rw [slice_gap clip_B28 _ e _ hxy, thrB_h bp plus hR, abs_of_pos (γ_pos bp), γ_eq]
  have hε := SJ.εJ_pos
  have hε1 : SJ.εJ ≤ 1 := by linarith [εJ_le]
  have h1 : SJ.εJ ^ (bp.κB * 4) ≤ SJ.εJ ^ ((2 : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hε hε1 (by push_cast; linarith)
  rw [Real.rpow_natCast] at h1
  linarith [pow_pos hε 2]

/-- **The same gate fails** when `κ_B ≤ 1/4`: the threshold `ε^{4κ_B} ≥ ε` exceeds the gap `2ε²`. -/
theorem gate_fail (hκ : bp.κB ≤ 1 / 4) :
    RP.ruleGate bp (Pw bp) ωh 0 (gpassZ (Pw bp) (Y0 bp plus)) R I00 B28 = false := by
  show RS.gapGate (Pw bp) _ _ _ R I00 B28 = false
  unfold RS.gapGate
  rw [birthOp_h]
  have hne : ¬ ∀ e : BHFibers.Outside (RS.clip 1 B28),
      ∃ h : (BHFibers.slice (RS.clip 1 B28) (Xc (Pw bp).γ) e).IsHermitian,
        ∀ x y, x ≠ y → RP.thrB bp (Pw bp) ωh 0 (gpassZ (Pw bp) (Y0 bp plus)) R B28 ≤
          |h.eigenvalues x - h.eigenvalues y| := by
    intro hall
    obtain ⟨e⟩ : Nonempty (BHFibers.Outside (RS.clip 1 B28)) := ⟨fun _ => 0⟩
    obtain ⟨h, hg⟩ := hall e
    let x : BHFibers.Inside (RS.clip 1 B28) := fun _ => 0
    let y : BHFibers.Inside (RS.clip 1 B28) := fun _ => 1
    have hxy : x ≠ y := by
      intro hh
      have := congrFun hh ⟨0, clip_B28 0⟩
      simp [x, y] at this
    have h1 := hg x y hxy
    rw [slice_gap clip_B28 _ e _ hxy, thrB_h bp plus hR, abs_of_pos (γ_pos bp), γ_eq] at h1
    have hε := SJ.εJ_pos
    have hε1 : SJ.εJ ≤ 1 := by linarith [εJ_le]
    have h2 : SJ.εJ ^ ((1 : ℕ) : ℝ) ≤ SJ.εJ ^ (bp.κB * 4) :=
      Real.rpow_le_rpow_of_exponent_ge hε hε1 (by push_cast; linarith)
    rw [Real.rpow_natCast, pow_one] at h2
    have h3 : SJ.εJ ^ 2 ≤ SJ.εJ * (1 / 16) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left εJ_le hε.le
    linarith
  simp only [Bool.and_eq_false_iff]
  right
  exact decide_eq_false hne

end Gate


/-! ## The step of PX clock 1 of the rule's run on `ωhard` -/

section Step
variable (bp : BoxPar) (plus : MBL.Config 1) (D : Diag 1)

/-- The register step of PX clock 1 of the rule's run from the prefix on `ωhard`, as `PP.strongRegLog`
at `cfgJ1` on `([([0,0], 4)], no core, no cell)`, with no seed. -/
theorem regLog_h : ∃ os, SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1 = ⟨[⟨I00, 4⟩], [], [], os⟩ ∧
    RP.regLogG (Pw bp) parP1 (RP.ruleGate bp (Pw bp) ωh 0) (gpassZ (Pw bp)) (Y0 bp plus)
        (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1) =
      PP.strongRegLog cfgJ1 ⟨[], fun B => RS.guardIv (gpassZ (Pw bp) (Y0 bp plus))
          (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1) B,
        RP.ruleGate bp (Pw bp) ωh 0 (gpassZ (Pw bp) (Y0 bp plus)) (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1)⟩
        ⟨[⟨I00, 4⟩], [], [], os⟩ := by
  obtain ⟨os, hos⟩ := startReg_h bp
  refine ⟨os, hos, ?_⟩
  unfold RP.regLogG RP.oracleG
  rw [seedList_nil, show (Y0 bp plus).st.k = 1 from rfl, cfg_one]
  exact congrArg (PP.strongRegLog cfgJ1 _) hos

/-- **Step 0 of the rule's run on `ωhard` commits a birth** (`τ_0 ≤ 1`, `κ_B ≥ 1/2`): its births are
`[([0,0], [-28,28], [-28,28])]`, and the register after it has no waiting object, the core
`([-28,28], 4, [-28,28])` and the cell `[-28,28]`. -/
theorem step_birth (hτ : bp.τ0 ≤ 1) (hκ : 1 / 2 ≤ bp.κB) :
    RP.bsG (Pw bp) parP1 (RP.ruleGate bp (Pw bp) ωh 0) (gpassZ (Pw bp)) (Y0 bp plus)
        (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1) = [(I00, B28, B28)] ∧
      (RP.regG (Pw bp) parP1 (RP.ruleGate bp (Pw bp) ωh 0) (gpassZ (Pw bp)) (Y0 bp plus)
        (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1)).waiting = [] ∧
      (RP.regG (Pw bp) parP1 (RP.ruleGate bp (Pw bp) ωh 0) (gpassZ (Pw bp)) (Y0 bp plus)
        (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1)).cores = [⟨B28, 4, B28⟩] ∧
      (RP.regG (Pw bp) parP1 (RP.ruleGate bp (Pw bp) ωh 0) (gpassZ (Pw bp)) (Y0 bp plus)
        (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1)).cells = [B28] := by
  obtain ⟨os, hos, hlog⟩ := regLog_h bp plus
  have hcells : (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1).cells = [] := by rw [hos]
  have hg := guard_h (gpassZ (Pw bp) (Y0 bp plus)) hcells
  have hgate := gate_pass bp plus hcells hτ hκ
  obtain ⟨h1, h2, h3, h4⟩ := step1_birth _ _ os hgate
  unfold RP.bsG RP.regG
  rw [hlog]
  refine ⟨?_, h2, ?_, ?_⟩
  · rw [h1]; simp only [hg]; rfl
  · rw [h3, hg]
  · rw [h4, hg]

/-- **Step 0 of the rule's run on `ωhard` raises instead** (`κ_B ≤ 1/4`): no birth, the log is the
raise of `[0,0]`, and the waiting object stays with requirement `b = a_1 = 6`, no core, no cell. -/
theorem step_raise (hκ : bp.κB ≤ 1 / 4) :
    RP.bsG (Pw bp) parP1 (RP.ruleGate bp (Pw bp) ωh 0) (gpassZ (Pw bp)) (Y0 bp plus)
        (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1) = [] ∧
      (RP.regLogG (Pw bp) parP1 (RP.ruleGate bp (Pw bp) ωh 0) (gpassZ (Pw bp)) (Y0 bp plus)
        (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1)).2 = [PP.Event.raise I00] ∧
      (RP.regG (Pw bp) parP1 (RP.ruleGate bp (Pw bp) ωh 0) (gpassZ (Pw bp)) (Y0 bp plus)
        (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1)).waiting = [⟨I00, 6⟩] ∧
      (RP.regG (Pw bp) parP1 (RP.ruleGate bp (Pw bp) ωh 0) (gpassZ (Pw bp)) (Y0 bp plus)
        (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1)).cores = [] := by
  obtain ⟨os, hos, hlog⟩ := regLog_h bp plus
  have hcells : (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1).cells = [] := by rw [hos]
  have hgate := gate_fail bp plus hcells hκ
  obtain ⟨h1, h2, h3, -⟩ := step1_raise _ _ os hgate
  unfold RP.bsG RP.regG
  rw [hlog]
  exact ⟨by rw [h1]; rfl, h1, h2, h3⟩

end Step

end I1NVGate
