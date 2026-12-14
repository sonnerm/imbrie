import imbrie.QPCITest
import imbrie.QPCICompEps
import imbrie.AZRadius
import imbrie.QPRaise
import imbrie.QPRestrictBoundary

/-! # QPCI (package CI2): the gap half of (E-raise) — CI-run

Round QA (2026-12-07), package **CI2** of `QP_workorder.md` (row R9 of `QP_design.md`). Log:
`QP_CI2_log.md`. Paper: `CP2_Interaction_Comparison.md` Theorem CP2-CI (§7) with §§2–3, 6, 9.

* `EpsCI F γ c` — the ε conditions (CP2 (27)–(29), repository convention) and `μ, ν` conditions
  (CI1: `2S + ν ≤ μ`, `ν ≥ 1`).
* `DimC M F` — the dimension condition (D) in the repository's box convention.
* `rad_le` — on the hard unit sector, `r_{Q_B} ≤ √(C_dim a)` (CP2 §7, from `|Q_B|` and (D); proved).
* `CIHyp M F γ c` — the hypothesis structure: `Inter` (CP2 (7)), `HermPhys` (W12 at the test state;
  gives CP2 (11), Hermitian part, by `herm_of_phys`),
  `Scene` (CP2 (10), (11), (26), §6.3, (22)), `EpsCI`, `DimC`.
* **`gapOwner : … → QPRaise.GapOwner M F γ`** — CP2-CI assembled: CI1's boundary identity
  (`boundary_fwd_128`) and window frame (`frame_fwd`), the comparison (`QPCI.comparison`: Lemma G,
  Weyl, the lift), the budget (`budget`, `tail_exp`, `strip_exp`), the threshold (`rad_le`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL
open scoped Matrix.Norms.L2Operator
open ImbrieModel PX.RS PX.RP QPRaise

namespace QPCI

open ImbrieModel.FrozenSector (Interval)

/-- **The ε conditions of the comparison** (CP2-I §9 (27)–(29), in the repository convention; the
two conditions of CI1 on the rates). Each is a finite upper bound on `ε` (or a condition on
constants fixed before `ε`). -/
structure EpsCI (F : QPRun.RuleFam) (γ : ℝ) (c : CIPar) : Prop where
  /-- CI1: `ν ≥ 1` (the constant `128` of (17)); MR/CP2 (27) has `μ_cmp ≥ 1`, CI1 needs
  `μ_cmp ≥ 3` when `S ≤ 1`, `ν = μ_cmp − 2S`. -/
  nu_ge : 1 ≤ c.ν
  /-- CI1: `2S + ν ≤ μ` (repository weights lose the rate `2S`). -/
  room : 2 * c.S + c.ν ≤ c.μ
  /-- `K_strip ≥ 2` (CP2 §9 has `K_strip ≥ 32`; only `β ≥ 2` is used here). -/
  Ks_ge : 2 ≤ c.Ks
  Crem_nonneg : 0 ≤ c.Crem
  /-- unit sample: `h_* ≤ 1` needs `|γ_run| ≤ 1` (`(P γ).γ = |γ|`). -/
  coup : |(F.P γ).γ| ≤ 1
  /-- (27): `0 < ε ≤ e^{−1}` -/
  eps_pos : 0 < (F.P γ).ε
  eps_le : (F.P γ).ε ≤ Real.exp (-1)
  /-- (27): `C_norm ≤ ε^{−(B−1)/2}`, i.e. `Γ̄ = C_norm ε^{B−1} ≤ ε^{(B−1)/2}`; `Γ̄ ≥ 0`. -/
  Gbar_nonneg : 0 ≤ c.Gbar
  Gbar_le : c.Gbar ≤ (F.P γ).ε ^ ((c.B - 1) / 2)
  B_ge : 1 ≤ c.B
  /-- the clock: `a_{k+1} ≥ q₋ a_k` -/
  sched : ∀ j : ℕ, c.qm * ((F.P γ).a (j + 1) : ℝ) ≤ (F.P γ).a (j + 2)
  /-- (28), first: `(B−1)q₋/2 ≥ κ_B + 4` -/
  e28a : F.bp.κB + 4 ≤ (c.B - 1) * c.qm / 2
  /-- (28), second, repository form: `4(κ_B+4) log(1/ε) ≤ ν K_strip` (CP2: `(B−1)K_strip/(64C_ph) ≥
  κ_B+4` with `μ_cmp = log(1/Γ̄)/(4C_ph)`; here the rate is CI1's `ν`). -/
  e28b : 4 * (F.bp.κB + 4) * Real.log (1 / (F.P γ).ε) ≤ c.ν * c.Ks
  /-- (29): `4 C_err ε^4 ≤ 1`, `C_err = C_rem C_cmp + 128 e^{4S}(K_strip+1)`. -/
  e29 : 4 * (c.Crem * F.Ccmp + 128 * Real.exp (4 * c.S) * (c.Ks + 1)) * (F.P γ).ε ^ (4 : ℝ) ≤ 1

/-- **The dimension condition (D)** in the repository's box convention
(`Q_B = (S_B^{(K_cmp a)})^{(h + C_inv a + 3)} ∩ Λ`, `|S_B| ≤ G a`, `(q₋−1)h ≤ (C_inv+K_cmp+3)a`):
`3|Q_B| + 1 ≤ C_dim a`. CP2 (D) reads `C_dim ≥ 3(G + 2H_par) + 1`. -/
structure DimC (M : CD.Params) (F : QPRun.RuleFam) : Prop where
  dim : 3 * (F.par.G + 2 * F.bp.Kcmp + 2 * F.bp.Cinv +
    2 * ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (M.qm - 1) + 6) + 1 ≤ F.Cdim

/-- **The coordinate radius of the birth box** (CP2 §7: `r_{Q_B} ≤ √(3|Q_B|+1) ≤ √(C_dim a)`). -/
theorem rad_le {M : CD.Params} {F : QPRun.RuleFam} {P : DisorderLaw} {lam γ : ℝ}
    (hC : QPLadder.Consts M F P lam) (hRF : QPLadder.RunFacts F γ) (hX : RunExtra F γ) (hD : DimC M F)
    {L : ℕ} {ω : Disorder} (hu : AJGood.UnitBox ω) {j : ℕ} {C B : PP.Iv} {R1 : PP.Reg}
    (hI : rsB_Inv ((F.runAt γ ω L j).2.g1 (cfgS F j) (orc F γ ω L j).seeds) R1)
    (hB : R1.cand (cfgS F j) C = .ok B) :
    rad ω (boxB F.bp (F.Pr γ ω) 0 (passZ F γ ω L j) (F.runAt γ ω L j).2 B) ≤
      Real.sqrt (F.Cdim * (F.P γ).a (j + 1)) := by
  have hk : (passZ F γ ω L j).st.k = j + 1 := by rw [gpassZ_k]; exact QPKeys.clock F γ ω L j
  set R := (F.runAt γ ω L j).2 with hRdef
  have hWF : PP.WFReg F.par j R := hRF.wf L ω hu j
  have hcells : R1.cells = R.cells := hI.1
  have hd : R1.cells.Pairwise (fun c c' => ¬ c.Meets c') := by
    rw [hcells]; exact hWF.cells_disjoint
  obtain ⟨-, hq⟩ := (PP.A5c.cand_loop _ R1 hd C).1 B hB
  rw [hcells] at hq
  obtain ⟨-, hlen, -, -⟩ :=
    PP.A4d.guard_facts F.par j R hWF (orc F γ ω L j) (hX.adm L ω hu j) B hq
  have hS : (orc F γ ω L j).guard B = guardS F γ ω L j B := rfl
  rw [hS] at hlen
  have hpa : (F.par.a (j + 1) : ℝ) = (F.P γ).a (j + 1) := by rw [hC.sched_P]
  rw [hpa] at hlen
  set A : ℝ := ((F.P γ).a (j + 1) : ℝ) with hA
  have hA1 : (1 : ℝ) ≤ A := by rw [hA]; exact_mod_cast a_pos hC (γ := γ) j
  -- the box
  set r' : ℕ := F.bp.Kcmp * (F.P γ).a (j + 1) +
    (reach F.bp (F.Pr γ ω) (j + 1) + F.bp.Cinv * (F.P γ).a (j + 1) + 3) with hr'
  have hbB : boxB F.bp (F.Pr γ ω) 0 (passZ F γ ω L j) (F.runAt γ ω L j).2 B =
      boxOf 0 L (guardS F γ ω L j B) r' := by
    show boxOf 0 L (guardS F γ ω L j B)
      (F.bp.Kcmp * (F.Pr γ ω).a (passZ F γ ω L j).st.k +
        (reach F.bp (F.Pr γ ω) (passZ F γ ω L j).st.k +
          F.bp.Cinv * (F.Pr γ ω).a (passZ F γ ω L j).st.k + 3)) = _
    rw [hk, QPRun.RuleFam.Pr_a]
  rw [hbB]
  refine (AZRadius.radius_le _ ω hu).trans (Real.sqrt_le_sqrt ?_)
  set Q := boxOf 0 L (guardS F γ ω L j B) r' with hQ
  have hw := QPKeys.boxOf_width L (guardS F γ ω L j B) r'
  have hQlen : ((Q.len : ℕ) : ℤ) = Q.hi - Q.lo + 1 := by
    simp only [Birth.Geometry.Ival.len, Birth.Geometry.Ival.hi]; push_cast; ring
  have hSle := (guardS F γ ω L j B).le
  have hSlen : (((guardS F γ ω L j B).len : ℕ) : ℤ) =
      (guardS F γ ω L j B).hi - (guardS F γ ω L j B).lo + 1 := by
    unfold PP.Iv.len; omega
  have hlenZ : ((Q.len : ℕ) : ℤ) ≤ (((guardS F γ ω L j B).len : ℕ) : ℤ) + 2 * (r' : ℤ) := by
    rw [hQlen, hSlen]; linarith only [hw]
  have hlenR : (Q.len : ℝ) ≤ ((guardS F γ ω L j B).len : ℝ) + 2 * (r' : ℝ) := by
    exact_mod_cast hlenZ
  -- the reach
  have hP : ∀ n, (F.Pr γ ω).a n = M.a n := fun n => by
    rw [QPRun.RuleFam.Pr_a, hC.sched_P, hC.sched_M]
  have hreach := QPKeys.reach_le M F.bp (F.Pr γ ω) hP (j + 1)
  have hMa : (M.a (j + 1) : ℝ) = A := by rw [hA, hC.sched_P, hC.sched_M]
  rw [hMa] at hreach
  have hq1 : 0 < M.qm - 1 := by linarith only [M.hqm]
  set c3 : ℝ := ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) with hc3
  have hreach' : (reach F.bp (F.Pr γ ω) (j + 1) : ℝ) ≤ c3 / (M.qm - 1) * A := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hq1]; linarith only [hreach]
  have hr'R : (r' : ℝ) ≤ (F.bp.Kcmp + F.bp.Cinv + c3 / (M.qm - 1) + 3) * A := by
    rw [hr']; push_cast
    linarith only [hreach', hA1]
  have hdim := hD.dim
  rw [← hc3] at hdim
  calc 3 * (Q.len : ℝ) + 1 ≤ 3 * (F.par.G * A + 2 * ((F.bp.Kcmp + F.bp.Cinv + c3 / (M.qm - 1) + 3) * A))
        + 1 := by linarith only [hlenR, hlen, hr'R]
    _ ≤ (3 * (F.par.G + 2 * F.bp.Kcmp + 2 * F.bp.Cinv + 2 * c3 / (M.qm - 1) + 6) + 1) * A := by
        have : 2 * c3 / (M.qm - 1) = 2 * (c3 / (M.qm - 1)) := by ring
        rw [this]; linarith only [hA1]
    _ ≤ F.Cdim * A := mul_le_mul_of_nonneg_right hdim (zero_le_one.trans hA1)

/-- **The hypothesis structure of CI2**: the CI2a inputs (`Inter`, `Herm`, `Scene`) and the
constant conditions (`EpsCI`, `DimC`). -/
structure CIHyp (M : CD.Params) (F : QPRun.RuleFam) (γ : ℝ) (c : CIPar) : Prop where
  inter : Inter F γ c
  herm : HermPhys F γ
  scene : Scene F γ c
  eps : EpsCI F γ c
  dim : DimC M F

/-- **CI-run** (CP2-I Theorem CP2-CI; RS 3.c.1 (CI-raise); MR §6): the gap half of (E-raise), the
interface `QPRaise.GapOwner` of KEYS. -/
theorem gapOwner {M : CD.Params} {F : QPRun.RuleFam} {P : DisorderLaw} {lam γ : ℝ} {c : CIPar}
    (hyp : CIHyp M F γ c) (hC : QPLadder.Consts M F P lam) (hK : KeyConsts F)
    (hRF : QPLadder.RunFacts F γ) (hX : RunExtra F γ) : GapOwner M F γ := by
  refine ⟨fun L ω hu hh j C B R1 hlog hI hr hCP hU hB hhard hgap => ?_⟩
  have ctx : TestCtx F γ ω L j C B R1 := ⟨hlog, hI, hr, hCP, hU, hB, hhard⟩
  have hL := QPKeys.L_pos_of_hard hh
  have hE := hyp.eps
  -- the failed context and the two labels
  have hH := (herm_of_phys hyp.herm).herm L ω hu hh j C B R1 ctx
  unfold GapTest at hgap
  obtain ⟨e, x, y, hxy, hlt⟩ := exists_bad_pair (clip L B) hH hgap
  -- the window `J`
  obtain ⟨x0, hx0, hxL, -, -, -, -, j0, j1, m0, m1, hwid⟩ := jb_geom hC hK hRF hX hu hL hI hU hB
  set lo := (JB F γ ω L j B).lo with hlo
  set hi := (JB F γ ω L j B).hi with hhi
  set n : ℕ := (hi - lo + 1).toNat with hn
  have hnZ : (n : ℤ) = hi - lo + 1 := by rw [hn]; omega
  let I : Interval L n := ⟨lo.toNat, by omega⟩
  have hIs : (I.start : ℤ) = lo := by show ((lo.toNat : ℕ) : ℤ) = lo; omega
  -- the frame (CP2 (7))
  obtain ⟨m, κ, inst, A, a, U, hG, hskew, hframe, hUeq, hS⟩ := hyp.inter.frame L ω hu hh j
  set UJ := QPRestrict.restrictU A (LLAStep.sites I) hskew with hUJ
  have frameJ : ∀ i < m, (UJ i : Op L) =
      NormedSpace.exp (ImbrieModel.IntervalAverage.restrictTo (A i) (LLAStep.sites I)).total :=
    fun _ _ => rfl
  set aa := (F.P γ).a (j + 1) with haa
  have ha1 : 1 ≤ aa := a_pos hC (γ := γ) j
  have hb2 : 2 ≤ c.Ks * aa := le_trans hE.Ks_ge (Nat.le_mul_of_pos_right _ ha1)
  have hw : ∀ z : ℤ, |field ω z| ≤ 1 ∧ |transverse ω z| ≤ 1 ∧ |bond ω z| ≤ 1 :=
    fun z => ⟨hu.2.1 z, hu.1 z, hu.2.2 z⟩
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range m, a i :=
    Finset.sum_nonneg fun i hi => hG.nonneg i (Finset.mem_range.mp hi)
  have room : 2 * (∑ i ∈ Finset.range m, a i) + c.ν ≤ c.μ := by linarith only [hS, hE.room]
  obtain ⟨c0, Bd, Ed, hBs, hBh, -, hbd, hEd, -⟩ :=
    QPRestrict.boundary_fwd_128 I (F.P γ).γ ω 0 hb2 hE.nu_ge hw hG room U UJ hframe frameJ
  obtain ⟨V, hV⟩ := QPRestrict.frame_fwd I hG UJ frameJ
  have hX' : physH F γ ω L j = (BoundedMBL.frameProduct U m : Op L) * boxHam (F.P γ).γ ω 0 L *
      star (BoundedMBL.frameProduct U m : Op L) := by
    unfold physH; rw [hUeq]
  rw [← hX'] at hbd
  -- the scene (CP2 (10), (11), (26), §6.3, (22))
  obtain ⟨sd⟩ := hyp.scene.scene L ω hu hh j C B R1 ctx n I hIs hnZ e
  -- the threshold and the budget
  set ε := (F.P γ).ε with hε
  set p0 := ε ^ (F.bp.κB * (aa : ℝ)) with hp0
  have hp0pos : 0 < p0 := Real.rpow_pos_of_pos hE.eps_pos _
  have hthr : thrB F.bp (F.Pr γ ω) ω 0 (passZ F γ ω L j) (F.runAt γ ω L j).2 B ≤
      Real.sqrt (F.Cdim * aa) * p0 := by
    have hk : (passZ F γ ω L j).st.k = j + 1 := by rw [gpassZ_k]; exact QPKeys.clock F γ ω L j
    show rad ω (boxB F.bp (F.Pr γ ω) 0 (passZ F γ ω L j) (F.runAt γ ω L j).2 B) *
      (F.Pr γ ω).ε ^ (F.bp.κB * ((F.Pr γ ω).a (passZ F γ ω L j).st.k : ℝ)) ≤ _
    rw [hk, QPRun.RuleFam.Pr_a]
    exact mul_le_mul_of_nonneg_right (rad_le hC hRF hX hyp.dim hu hI hB) hp0pos.le
  have hε1 : ε < 1 := lt_of_le_of_lt hE.eps_le (by
    have := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num)
    rwa [Real.exp_zero] at this)
  set pp := ε ^ ((F.bp.κB + 4) * (aa : ℝ)) with hpp
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have htail : ‖sd.Rl‖ ≤ c.Crem * n * pp := by
    refine sd.tail.trans ?_
    have := tail_exp (a := aa) (b := (F.P γ).a (j + 2)) hE.eps_pos hε1 hE.Gbar_nonneg hE.Gbar_le
      hE.B_ge (hE.sched j) hE.e28a (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left this (mul_nonneg hE.Crem_nonneg hn0)
  have hbound : ‖Ed‖ ≤ 128 * (((c.Ks * aa : ℕ) : ℝ) + 1) * Real.exp (4 * c.S) * pp := by
    refine hEd.trans ?_
    have hmax : max 1 |(F.P γ).γ| = 1 := max_eq_left hE.coup
    rw [hmax]
    have hs := strip_exp (a := aa) hE.eps_pos hε1 hE.Ks_ge ha1 (zero_le_one.trans hE.nu_ge) hE.e28b
    have he4 : Real.exp (4 * ∑ i ∈ Finset.range m, a i) ≤ Real.exp (4 * c.S) :=
      Real.exp_le_exp.mpr (by linarith only [hS])
    have hb0 : (0 : ℝ) ≤ 128 * 1 * (((c.Ks * aa : ℕ) : ℝ) + 1) :=
      mul_nonneg (mul_nonneg (by norm_num) zero_le_one) (add_nonneg (Nat.cast_nonneg _) zero_le_one)
    calc 128 * 1 * (((c.Ks * aa : ℕ) : ℝ) + 1) * Real.exp (4 * ∑ i ∈ Finset.range m, a i) *
          Real.exp (-c.ν * (((c.Ks * aa) / 2 : ℕ) : ℝ))
        ≤ 128 * 1 * (((c.Ks * aa : ℕ) : ℝ) + 1) * Real.exp (4 * c.S) * pp := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left he4 hb0) hs (Real.exp_pos _).le
          exact mul_nonneg hb0 (Real.exp_pos _).le
      _ = _ := by ring
  have hJ : (n : ℝ) ≤ (F.Ccmp : ℝ) * aa := by
    have : ((n : ℤ) : ℝ) = ((hi - lo + 1 : ℤ) : ℝ) := by rw [hnZ]
    push_cast at this hwid ⊢
    rw [this]; exact hwid
  have hbud := budget (a := aa) (Ks := c.Ks) hE.eps_pos hE.eps_le ha1 hE.Crem_nonneg
    (Nat.cast_nonneg _) hJ htail hbound hE.e29
  -- the comparison
  have hδ : 0 < QPMembers.gapThr F.Cdim ε F.bp.κB aa := QPMembers.gapThr_pos hE.eps_pos aa
  have key : ¬ HeavyTail.HasGap (boxHam (F.P γ).γ ω (0 + (I.start : ℤ)) n)
      (QPMembers.gapThr F.Cdim ε F.bp.κB aa) := by
    refine comparison I V (hV _) hBs hBh hbd sd.herm sd.decomp (slice_isHermitian _ hH e)
      sd.block hxy hδ ?_
    unfold QPMembers.gapThr
    rw [← hp0]
    linarith only [hlt, hthr, hbud, hp0pos]
  show ¬ HeavyTail.HasGap (boxHam (F.P γ).γ ω (lo - 1 + 1) (hi - (lo - 1)).toNat)
    (QPMembers.gapThr F.Cdim ε F.bp.κB aa)
  have e1 : lo - 1 + 1 = 0 + (I.start : ℤ) := by rw [hIs]; ring
  have e2 : (hi - (lo - 1)).toNat = n := by rw [hn]; exact congrArg Int.toNat (by ring)
  rw [e1, e2]
  exact key

end QPCI
