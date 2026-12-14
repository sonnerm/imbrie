import imbrie.QPRun
import imbrie.QPLadder
import imbrie.QPCompRunA
import imbrie.QPCompStageG
import imbrie.QXFinal

/-! # QPCompRunB · COMP2: `Compile` along the canonical run

Package COMP2 (`QP_workorder.md`, tag `COMP2`). `QPLadder.Compile M F γ` by induction on the step
`j` of the canonical run `F.runAt`: stage 0 is `QPCompRunA.stage_zero` (the prefix's register
step from `RS.emptyReg`), stage `j + 1` is COMP1's `QPCompStage.theoremR_stage` at `k = j`; the
invariants `HiddenTag` and `ReqLe (par.a (j+1))` are carried along.

The hypotheses of `theoremR_stage` are supplied from the run (`FC.LegalRunHyp`):
* `WFReg par j` from `QPFacts.runFacts` (field `wf`);
* the admissible oracle from `QPRaise.runExtra_of_legal` (field `adm`);
* the seed sizes `≤ d·a`, re-derived here (CP2_Register_Readout §3): at the prefix
  `|I_o| ≤ n_o + 2 < a_0 + 3 ≤ d·a_pre` (`pre_seed_len`, `Consts.d_pre`); at a regular stage
  `|snap(I(B_g))| ≤ (C_org/q_+) p_g ≤ C_org a ≤ d a` from the base bound `|B_g| ≤ 10 s p_g`
  (`PW.base_card'`), the cell count `qcount ≤ |B_g|` (`RS.rsI_qcount_le`) and Lemma N
  (`PP.A7_lemmaN`, third form) on the full register (`reg_seed_len`, `Consts.d_org`);
* the owners of the seeds and raises are the hypotheses of `Compile.reach` itself.

Headline: `compile_of` (any family with `Consts` and `LegalRunHyp`), `compile_FX` (the FIN family
`QXFinal.FX ρ_0 ε_x`, the field `QXFinal.Remaining.compile`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QPCompRun

open ImbrieModel PX PX.RS PX.RP QPRun QPLadder

/-! ## Seed sizes at the prefix -/

/-- `ivOf (I^{±1} ∩ Λ)` has at most `|I| + 2` sites. -/
theorem ivOf_buf_len {L : ℕ} (I : Birth.Geometry.Ival) : (ivOf (SB.buf (L := L) I)).len ≤ I.len + 2 := by
  by_cases h : (SB.buf (L := L) I).Nonempty
  · have hlo := rsI_ivOf_lo h
    have hhi := rsI_ivOf_hi h
    have h1 := (SB.w_mem_buf I _).mp (Finset.min'_mem _ h)
    have h2 := (SB.w_mem_buf I _).mp (Finset.max'_mem _ h)
    unfold PP.Iv.len Birth.Geometry.Ival.len
    unfold Birth.Geometry.Ival.hi at h1 h2
    rw [hlo, hhi]
    omega
  · unfold ivOf
    simp only [h, ↓reduceDIte]
    show ((0 : ℤ) - 0 + 1).toNat ≤ I.len + 2
    simp

/-- **A prefix seed has at most `a_0 + 3` sites** (CP2-R §3: a prefix origin is short, `|I| ≤ n_o`,
of degree `n_o ≤ max(1, a_0 − 1)`, and `I_o = I^{±1} ∩ Λ`). -/
theorem pre_seed_len (F : RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ) {s : PP.Seed}
    (hs : s ∈ F.seedsAt γ ω L 0) : s.iv.len ≤ (F.P γ).a 1 + 3 := by
  simp only [RuleFam.seedsAt, SB.seeds, List.mem_map] at hs
  obtain ⟨p, hp, rfl⟩ := hs
  obtain ⟨r, rfl⟩ := List.get_of_mem hp
  have hshort := (SB.lengths (F.Pr γ ω) (F.n γ) ω 0 L).2.2.1 r
  have hdeg := SB.sbhp_prun_deg _ _ _ _ _ _ _ _ _ _ hp
  have hK : SB.K (F.Pr γ ω) = (F.P γ).a 1 - 1 := rfl
  have hb := ivOf_buf_len (L := L) ((SB.origs (F.Pr γ ω) (F.n γ) ω 0 L).get r).seed.visit
  have hb' : (PX.RS.ivOf (SB.origOf L ((SB.origs (F.Pr γ ω) (F.n γ) ω 0 L).get r)).I).len ≤
      ((SB.origs (F.Pr γ ω) (F.n γ) ω 0 L).get r).seed.visit.len + 2 := hb
  unfold ImbrieModel.Prefix.Inventory.Short at hshort
  rw [hK] at hdeg
  show (PX.RS.ivOf (SB.origOf L ((SB.origs (F.Pr γ ω) (F.n γ) ω 0 L).get r)).I).len ≤ _
  omega

/-- The prefix seed sizes `≤ d·a_pre` (`Consts.d_pre`: `2a_0 + 5 ≤ d·a_pre`). -/
theorem pre_seed_size {M : CD.Params} {F : RuleFam} {P : DisorderLaw} {lam γ : ℝ}
    (hC : Consts M F P lam) (ω : Disorder) (L : ℕ) {s : PP.Seed} (hs : s ∈ F.seedsAt γ ω L 0) :
    (s.iv.len : ℝ) ≤ M.d * M.a 0 := by
  have h1 := pre_seed_len F γ ω L hs
  rw [hC.sched_P] at h1
  have h2 : (s.iv.len : ℝ) ≤ (F.par.a 1 : ℝ) + 3 := by exact_mod_cast h1
  have h3 := hC.d_pre
  rw [hC.sched_M]
  have h4 : (0 : ℝ) ≤ F.par.a 1 := Nat.cast_nonneg _
  linarith

/-! ## Seed sizes at a regular stage -/

/-- **A regular seed of stage `j + 1` has at most `d·a_{j+1}` sites** (CP2-R §3: the base `B_g` of
a selected record has at most `10 s p_g` cells, `a ≤ p_g < b ≤ q_+ a`; Lemma N on the full register
gives `|snap(I(B_g))| ≤ (C_org/q_+) p_g ≤ C_org a ≤ d a`). -/
theorem reg_seed_len {M : CD.Params} {F : RuleFam} {P : DisorderLaw} {lam γ C θ0 β' : ℝ}
    {K : Count.Consts} (hC : Consts M F P lam)
    (h : PX.FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) {s : PP.Seed} (hs : s ∈ F.seedsAt γ ω L (j + 1)) :
    (s.iv.len : ℝ) ≤ M.d * M.a (j + 1) := by
  simp only [RuleFam.seedsAt, seedList, List.mem_map, Finset.mem_toList] at hs
  obtain ⟨i, hi, rfl⟩ := hs
  obtain ⟨hGI, hRI, hWF⟩ := QPFacts.run_inv h hω L j
  have hV : (F.Pr γ ω).Valid := PX.SH.withRq_valid F.bp h.valid
  have hX := hGI.wf
  have hb1 := WeakA.layer_booking (F.Pr γ ω) ω 0 hV hX hi (hX.j2.ord i).2.2
  have hb2 := WeakA.layer_booking (F.Pr γ ω) ω 0 hV hX hi hb1.1
  have hcard := PW.base_card' (F.Pr γ ω) ω 0 hV hX i hi
  have hd := hWF.cells_disjoint
  have hq := rsI_qcount_le hRI.part hd hb2.1
  have hU := PP.unionOfCells_snap (F.runAt γ ω L j).2.cells hd
    (ivOf ((F.runAt γ ω L j).1.st.part.phys (Weak.base (F.runAt γ ω L j).1.st i)))
  have hk : (F.runAt γ ω L j).1.st.k = j + 1 := QPKeys.clock F γ ω L j
  have hsel := (WeakA.mem_sel_iff (F.Pr γ ω) hGI.gf).mp hi
  have hsel1 : (F.Pr γ ω).a (F.runAt γ ω L j).1.st.k ≤
      ((F.runAt γ ω L j).1.st.ord.entry i).grade := hsel.1
  have hsel2 : ((F.runAt γ ω L j).1.st.ord.entry i).grade <
      (F.Pr γ ω).a ((F.runAt γ ω L j).1.st.k + 1) := hsel.2
  rw [hk] at hsel1 hsel2
  have hPa : ∀ n, (F.Pr γ ω).a n = F.par.a n := fun n => hC.sched_P γ n
  rw [hPa] at hsel1 hsel2
  have hsc : (F.Pr γ ω).s = PP.sCells := h.sched.s
  rw [hsc] at hcard
  set n := ((F.runAt γ ω L j).1.st.ord.entry i).grade with hn
  have hq' : PP.qcount (F.runAt γ ω L j).2.cells
      (PP.snap (F.runAt γ ω L j).2.cells
        (ivOf ((F.runAt γ ω L j).1.st.part.phys (Weak.base (F.runAt γ ω L j).1.st i)))) ≤
      10 * PP.sCells * n := hq.trans hcard
  have hlen := (PP.A7_lemmaN F.par j (F.runAt γ ω L j).2 hWF 1
    (4 / 3 * ((PP.sCells : ℝ) + F.par.G / (F.par.qm * 1))) one_pos le_rfl le_rfl _ hU.1).2.2
    n hsel1 hq'
  have hqp := PP.A5Constants.qp_pos F.par
  have hG0 := PP.A5Constants.G_pos F.par
  have hqm := PP.A5Constants.qm_pos F.par
  have hCo : 0 ≤ F.par.Corg := by
    unfold PP.RegParams.Corg
    have h1 : 0 ≤ F.par.G / F.par.qm := (div_pos hG0 hqm).le
    have h2 : (0 : ℝ) ≤ PP.sCells := Nat.cast_nonneg _
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hqp.le
  have hn2 : (n : ℝ) ≤ F.par.qp * F.par.a (j + 1) :=
    (Nat.cast_le.mpr hsel2.le).trans (F.par.hi_ratio (j + 1))
  show ((PP.snap (F.runAt γ ω L j).2.cells
      (ivOf ((F.runAt γ ω L j).1.st.part.phys (Weak.base (F.runAt γ ω L j).1.st i)))).len : ℝ) ≤ _
  calc _ ≤ F.par.Corg / F.par.qp * n := hlen
    _ ≤ F.par.Corg / F.par.qp * (F.par.qp * F.par.a (j + 1)) :=
        mul_le_mul_of_nonneg_left hn2 (div_nonneg hCo hqp.le)
    _ = F.par.Corg * F.par.a (j + 1) := by field_simp
    _ ≤ M.d * F.par.a (j + 1) := mul_le_mul_of_nonneg_right hC.d_org (Nat.cast_nonneg _)
    _ = M.d * M.a (j + 1) := by rw [hC.sched_M]

/-! ## The run -/

/-- The log of stage `j + 1` is the log of the strong step at `RS.cfg par (j+1)` (clock `1 + j`). -/
theorem logAt_succ (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) :
    F.logAt γ ω L (j + 1) = (PP.strongRegLog (cfg F.par (j + 1)) (QPRaise.orc F γ ω L j)
      (F.runAt γ ω L j).2).2 := by
  show (regLogG (F.Pr γ ω) F.par (F.gate γ ω L) (gpassZ (F.Pr γ ω))
    (F.runAt γ ω L j).1 (F.runAt γ ω L j).2).2 = _
  unfold regLogG
  rw [QPKeys.clock]

/-- The register after step `j + 1` is the register after the strong step at `RS.cfg par (j+1)`. -/
theorem runAt_succ (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) :
    (F.runAt γ ω L (j + 1)).2 = (PP.strongRegLog (cfg F.par (j + 1)) (QPRaise.orc F γ ω L j)
      (F.runAt γ ω L j).2).1 := by
  rw [runAt_succ_reg]
  unfold regLogG
  rw [QPKeys.clock]

theorem compile_emptyReg : QPRun.compile emptyReg = ⟨∅, ∅⟩ := rfl

/-- **`Compile` along the canonical run** (CP2_Register_Readout Theorem R): for any family with
the constants `Consts` and the legal-run hypothesis at `γ`. Stage 0 is `stage_zero`, stage `j + 1`
is `theoremR_stage` at `k = j`. -/
theorem compile_of {M : CD.Params} {F : RuleFam} {P : DisorderLaw} {lam γ C θ0 β' : ℝ}
    {K : Count.Consts} (hC : Consts M F P lam)
    (h : PX.FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) : Compile M F γ := by
  refine ⟨fun L ω hω occ hseed hraise => ?_⟩
  have hRF := QPFacts.runFacts h
  have hRE := QPRaise.runExtra_of_legal h
  suffices H : ∀ j, CD.Reachable M occ (j + 1) (QPRun.compile (F.runAt γ ω L j).2) ∧
      QPCompStage.HiddenTag (F.runAt γ ω L j).2 ∧
      QPCompStage.ReqLe (F.par.a (j + 1)) (F.runAt γ ω L j).2 from
    fun j => (H j).1
  intro j
  induction j with
  | zero =>
    obtain ⟨hS, hHT, hRQ⟩ := stage_zero M F.par occ hC.sched_M hC.p_eq hC.A_le hC.Ag_ge hC.G_le
      (SB.oracle (F.Pr γ ω) (F.n γ) ω 0 L)
      (fun s hs _ => pre_seed_size hC ω L hs) (fun s hs hnz => hseed 0 s hs hnz)
    rw [compile_emptyReg] at hS
    rw [runAt_zero_reg]
    exact ⟨CD.Reachable.step CD.Reachable.zero hS, hHT, hRQ⟩
  | succ j ih =>
    obtain ⟨hR, hHT, hRQ⟩ := ih
    obtain ⟨hS, hHT', hRQ'⟩ := QPCompStage.theoremR_stage M F.par occ j hC.sched_M hC.p_eq hC.A_le hC.Ag_ge
      hC.G_le (F.runAt γ ω L j).2 (QPRaise.orc F γ ω L j) (hRF.wf L ω hω j) (hRE.adm L ω hω j)
      hHT hRQ (fun s hs _ => reg_seed_len hC h hω L j hs) (fun s hs hnz => hseed (j + 1) s hs hnz)
      (fun C' hC' => by
        refine hraise (j + 1) C' ?_
        unfold RuleFam.raisesAt
        rw [logAt_succ, List.mem_filterMap]
        exact ⟨_, hC', rfl⟩)
    rw [runAt_succ]
    exact ⟨CD.Reachable.step hR hS, hHT', hRQ'⟩

/-- **The field `compile` of `QXFinal.Remaining`** at the FIN family `FX ρ_0 ε_x`
(`QXFinal.consts_X`, `QXFinal.legal_X`). -/
theorem compile_FX (ρ0 : NNReal) {εx : ℝ} (hx : 0 < εx) (P : DisorderLaw)
    (hρ : P.densityBound ≤ ρ0) (γ : ℝ) (hγ : (QXFinal.FX ρ0 εx).InRange γ) :
    Compile QPConstEx.MT (QXFinal.FX ρ0 εx) γ :=
  compile_of (QXFinal.consts_X ρ0 hx P hρ) (QXFinal.legal_X ρ0 hγ)

/-- `compile_FX` in exactly the form of the field `QXFinal.Remaining.compile`. -/
theorem remaining_compile (P : DisorderLaw) {εx : ℝ} (hx : 0 < εx) :
    ∀ γ, (QXFinal.FX P.densityBound εx).InRange γ →
      Compile QPConstEx.MT (QXFinal.FX P.densityBound εx) γ :=
  fun γ hγ => compile_FX P.densityBound hx P le_rfl γ hγ

end QPCompRun
