import imbrie.QPCIScRun
import imbrie.QPRaise

/-! # QPCIRegGeo (package SCENE2): the register fields of `SceneHypR` at the run

Round QA (2026-12-07), package **SCENE2** (follow-up of SCENE). Log: `QP_SCENE2_log.md`.

At a failing test of stage `j + 1` (`AtTest F γ ω L j C B R1`), with `R = (runAt j).2` the
register before the step (`RInv`, `WFReg F.par j R`: `QPFacts.run_inv`) and `R1` the intermediate
register of the round (`rsB_Inv (R.g1 …) R1`: same cells, same cores):

* `cells_run` (field `cells`): `S_B ∩ Λ = clip (snap R.cells …)` is a union of state cells
  (`PCoh` + `PP.unionOfCells_snap`; CP2 §3, RS G5).
* `core_in_cand` (A2b `core_of_guard_meets` with only the core clauses (K3), tag schedule of the
  register that holds the cores; `R1` need not be `WFReg`) and **`table_off_run`** (field
  `table_off`): a current table whose core misses `B` has a frozen guard that misses `B`, hence acts
  off `B ∩ Λ` ((X2) `TCoh`). Neither "B is a union of cells" nor a cell-alignment is used: only the
  frozen guard.
* **`pend_in_run`** (field `pend_in`): an assigned pending record has `phys(base) ⊆ B ∩ Λ` — RS's
  H-7 (`RPZero.rpst_asgPend_base`) re-done for a failing candidate instead of a birth: the candidate
  contains the collar `preimage(C, ⌈K_0 a⌉)` (`PP.A5c.loop_spec`), and by (P2)+(P3) the base reaches
  at most `s(p − n_o) < s b ≤ ⌈K_0 a⌉` cells beyond `snap C` (`rsG_left`, `rsG_right`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS QPRaise

namespace QPCI.Reg

open QPCI.Sc

variable {F : QPRun.RuleFam} {γ C0 θ0 β' : ℝ} {K : Count.Consts}

/-! ## The test context, unpacked -/

/-- The intermediate register of a test has the cells and cores of the register before the step. -/
theorem r1_cells_cores {L : ℕ} {ω : Disorder} {j : ℕ} {C B : PP.Iv} {R1 : PP.Reg}
    (hat : AtTest F γ ω L j C B R1) :
    R1.cells = (F.runAt γ ω L j).2.cells ∧ R1.cores = (F.runAt γ ω L j).2.cores :=
  ⟨hat.2.2.2.1.1, hat.2.2.2.1.2.1⟩

/-- The candidate of a test is the output of `cand` at the configuration `F.par.cfg j`. -/
theorem test_cand {L : ℕ} {ω : Disorder} {j : ℕ} {C B : PP.Iv} {R1 : PP.Reg}
    (hat : AtTest F γ ω L j C B R1) : R1.cand (F.par.cfg j) C = .ok B :=
  hat.2.2.2.2.2.2.2.1

/-- `PCoh` at the test state, with the register before the step. -/
theorem pcoh_passZ (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) : PCoh (passZ F γ ω L j).st (F.runAt γ ω L j).2 :=
  ⟨(QPFacts.run_inv h hω L j).2.1.part.stored, (QPFacts.run_inv h hω L j).2.1.part.free⟩

theorem cells_disj (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) :
    (F.runAt γ ω L j).2.cells.Pairwise (fun c c' => ¬ c.Meets c') :=
  (QPFacts.run_inv h hω L j).2.2.cells_disjoint

/-! ## `cells`: `S_B ∩ Λ` is a union of state cells -/

/-- A state cell meeting the clip of a union of stored cells lies in it. -/
theorem cell_sub_of_union {L : ℕ} {X : State L} {R : PP.Reg} (hP : PCoh X R) {I : PP.Iv}
    (hU : PP.UnionOfCells R.cells I) (c : Fin X.part.n)
    (hc : (X.part.cell c ∩ clip L I).Nonempty) : X.part.cell c ⊆ clip L I := by
  obtain ⟨x, hx⟩ := hc
  rw [Finset.mem_inter] at hx
  by_cases hp : X.isPart c = true
  · obtain ⟨d, hdm, hcell⟩ := hP.stored c hp
    rw [hcell] at hx ⊢
    have hxd := mem_clip.1 hx.1
    have hxI := mem_clip.1 hx.2
    have hm : d.Meets I := by unfold PP.Iv.Meets; omega
    exact clip_mono (hU d hdm hm)
  · obtain ⟨i, hcell, -⟩ := hP.free c (Bool.eq_false_iff.2 hp)
    rw [hcell] at hx ⊢
    intro y hy
    rw [Finset.mem_singleton] at hy hx
    rw [hy, ← hx.1]
    exact hx.2

/-- **Field `cells`** of `SceneHypR`: `S_B ∩ Λ` is a union of cells of the test state. -/
theorem cells_run (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' K) {L : ℕ} {ω : Disorder}
    {j : ℕ} {C B : PP.Iv} {R1 : PP.Reg} (hat : AtTest F γ ω L j C B R1)
    (c : Fin (passZ F γ ω L j).st.part.n)
    (hc : ((passZ F γ ω L j).st.part.cell c ∩ NB F γ ω L j B).Nonempty) :
    (passZ F γ ω L j).st.part.cell c ⊆ NB F γ ω L j B :=
  cell_sub_of_union (pcoh_passZ h hat.1 L j)
    (PP.unionOfCells_snap _ (cells_disj h hat.1 L j) _).1 c hc

/-! ## `table_off`: frozen guards of cores outside the candidate miss it -/

/-- **A2b with the core clauses only**: a core of `R1` (cores those of a `WFReg par k` register)
whose frozen guard meets an `ok` candidate of `R1` lies in it. -/
theorem core_in_cand (par : PP.RegParams) (k : ℕ) (R R1 : PP.Reg) (hWF : PP.WFReg par k R)
    (hc : R1.cores = R.cores) (C B : PP.Iv) (h : R1.cand (par.cfg k) C = .ok B) :
    ∀ P ∈ R1.cores, P.guard.Meets B → P.iv.Sub B := by
  intro P hP hm
  by_contra hns
  have hfar := (PP.A4d.cand_closed (par.cfg k) R1 C B h).1 P hP hns
  apply hfar
  rw [hc] at hP
  obtain ⟨hsub, hlen⟩ := hWF.k3 P hP
  have hgap := PP.A2b.gap_le_len_of_meets B P.iv P.guard hsub hm
  obtain ⟨j, _, _, hj⟩ := hWF.tag_sched P hP
  have ht : 1 ≤ P.tag := by rw [hj]; exact par.a_pos j
  have hb := PP.A4d.sep_big par k P.tag ht
  have hG := PP.A5Constants.G_pos par
  have ht' : (1 : ℝ) ≤ P.tag := by exact_mod_cast ht
  have h1 : (B.gap P.iv : ℝ) ≤ P.guard.len := by exact_mod_cast hgap
  have hpos : (0 : ℝ) < (par.G + 2) * P.tag :=
    mul_pos (by linarith) (by linarith)
  have h2 : (B.gap P.iv : ℝ) < ((par.cfg k).sep P.tag : ℝ) + 1 := by
    linarith [hb.1, hb.2]
  have h3 : B.gap P.iv < (par.cfg k).sep P.tag + 1 := by exact_mod_cast h2
  omega

/-- (X2) at the test state: every table is supported on the clip of the frozen guard of a current
core of `R`, whose clip is its quantum interval (`I1MRule.tcoh_gpassZ`, re-done). -/
theorem tcoh_passZ (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) :
    TCoh (passZ F γ ω L j).st (F.runAt γ ω L j).2 := by
  have hR := (QPFacts.run_inv h hω L j).2.1
  rintro (a | ⟨i, hi⟩) K' ρ hk
  · exact hR.table a K' ρ hk
  · change AtomKind.pos _ _ _ _ = AtomKind.table K' ρ at hk
    cases hk

/-- **Field `table_off`** of `SceneHypR`: a table whose core misses `B ∩ Λ` acts off `B ∩ Λ`. -/
theorem table_off_run (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' K) {L : ℕ}
    {ω : Disorder} {j : ℕ} {C B : PP.Iv} {R1 : PP.Reg} (hat : AtTest F γ ω L j C B R1)
    (a : (passZ F γ ω L j).st.aIdx) (K' : Finset (Fin L)) (ρ : ℝ)
    (hk : ((passZ F γ ω L j).st.atom a).kind = .table K' ρ) (hK : ¬ (K' ∩ clip L B).Nonempty) :
    MFI.SupportedOn (clip L B)ᶜ ((passZ F γ ω L j).st.atom a).op := by
  obtain ⟨Pc, hPc, hKc, hne, hsup⟩ := tcoh_passZ h hat.1 L j a K' ρ hk
  refine MFI.SupportedOn.mono hsup ?_
  intro x hx
  rw [Finset.mem_compl]
  intro hxB
  have hx1 := mem_clip.1 hx
  have hx2 := mem_clip.1 hxB
  have hm : Pc.guard.Meets B := by unfold PP.Iv.Meets; omega
  have hcc := r1_cells_cores hat
  have hPc1 : Pc ∈ R1.cores := by rw [hcc.2]; exact hPc
  have hsub := core_in_cand F.par j _ R1 (QPFacts.run_inv h hat.1 L j).2.2 hcc.2 C B
    (test_cand hat) Pc hPc1 hm
  apply hK
  obtain ⟨y, hy⟩ := hne
  refine ⟨y, Finset.mem_inter.2 ⟨hy, ?_⟩⟩
  rw [hKc] at hy
  exact clip_mono hsub hy

/-! ## `pend_in`: an assigned pending record lies in the candidate -/

/-- The candidate of a test contains the collar `preimage(C, ⌈K_0 a⌉)` of `C` (the closure loop
only extends its start). -/
theorem collar_sub {L : ℕ} {ω : Disorder} {j : ℕ} {C B : PP.Iv} {R1 : PP.Reg}
    (hat : AtTest F γ ω L j C B R1) :
    (PP.preimage (F.runAt γ ω L j).2.cells C (cfg F.par (j + 1)).collar).Sub B := by
  have h := test_cand hat
  have hs := PP.A5c.loop_spec (F.par.cfg j) R1
    (PP.sortIvs ((R1.waiting.filter (fun w => decide (w.iv ≠ C))).map PP.Wait.iv))
    (PP.preimage R1.cells C (F.par.cfg j).collar) R1.cores.length
    (PP.preimage R1.cells C (F.par.cfg j).collar) none none ⟨le_rfl, le_rfl⟩
  unfold PP.Reg.cand at h
  dsimp only at h
  have h1 := (hs.1 B h).1
  rw [(r1_cells_cores hat).1] at h1
  exact h1

/-- RS H-7 for any candidate containing the collar of `C` (generic form). -/
theorem pend_in_gen {L : ℕ} (P : PX.Params) (par : PP.RegParams) {ω : Disorder} {o : ℤ}
    (Z : GState L) (R : PP.Reg) (j : ℕ) (C B : PP.Iv) (hS : Sched P par)
    (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c')) (hP : PCoh Z.st R) (hp : PendInter P Z)
    (hI : InterWF P ω o Z.inter) (hk : Z.st.k = j + 1)
    (hcol : (PP.preimage R.cells C (cfg par (j + 1)).collar).Sub B)
    (q : Z.st.pend.idx) (hq : AsgPend P Z C q) :
    Z.st.part.phys (Z.st.pend.entry q).base ⊆ clip L B := by
  obtain ⟨hgr, -, hIC⟩ := hq
  have hBk : PV.IsIval (Z.st.pend.entry q).base := (hI.j2.pend q).2.2.2.2
  obtain ⟨y0, hy0⟩ := (hp.p2.ival q).2
  have hsubI := hp.p2.sub q
  have hcount : ((Z.st.pend.entry q).base \ Z.st.part.meeting (Z.ori q).I).card <
      (cfg par (j + 1)).collar := by
    have hreach := hp.p3.reach q
    have hn := hp.p3.npos q
    have hs3 : P.s = 3 := hS.s
    have hb : P.b Z.st.k = par.a (j + 1 + 1) := by
      rw [hk]; exact hS.a (j + 1 + 1)
    rw [hb] at hgr
    rw [hs3] at hreach
    have hcol3 : 3 * par.a (j + 1 + 1) ≤ (cfg par (j + 1)).collar := by
      show 3 * par.a (j + 1 + 1) ≤ ⌈par.K0 * (par.a (j + 1) : ℝ)⌉₊
      have hK0 := par.K0_ge
      have hr := par.hi_ratio (j + 1)
      have ha : (0 : ℝ) ≤ par.a (j + 1) := Nat.cast_nonneg _
      have hs : ((PP.sCells : ℕ) : ℝ) = 3 := by simp only [PP.sCells, Nat.cast_ofNat]
      rw [hs] at hK0
      have h1 : ((3 * par.a (j + 1 + 1) : ℕ) : ℝ) ≤ par.K0 * (par.a (j + 1) : ℝ) := by
        push_cast
        linarith [mul_le_mul_of_nonneg_right hK0 ha]
      exact_mod_cast h1.trans (Nat.le_ceil _)
    omega
  intro x hx
  rw [mem_clip]
  by_contra hxB
  have hxP : ¬ ((PP.preimage R.cells C (cfg par (j + 1)).collar).lo ≤ (x.val : ℤ) ∧
      (x.val : ℤ) ≤ (PP.preimage R.cells C (cfg par (j + 1)).collar).hi) :=
    fun h' => hxB ⟨hcol.1.trans h'.1, h'.2.trans hcol.2⟩
  rcases not_and_or.1 hxP with h1 | h1
  · have := rsG_left hP hd _ hBk _ C hsubI hIC y0 hy0 _ x hx (not_le.1 h1)
    omega
  · have := rsG_right hP hd _ hBk _ C hsubI hIC y0 hy0 _ x hx (not_le.1 h1)
    omega

/-- **Field `pend_in`** of `SceneHypR` (RS H-7 for a failing candidate): an assigned pending
record has its base inside `B ∩ Λ`. -/
theorem pend_in_run (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' K) {L : ℕ}
    {ω : Disorder} {j : ℕ} {C B : PP.Iv} {R1 : PP.Reg} (hat : AtTest F γ ω L j C B R1)
    (q : (passZ F γ ω L j).st.pend.idx) (hq : AsgPend (F.Pr γ ω) (passZ F γ ω L j) C q) :
    (passZ F γ ω L j).st.part.phys ((passZ F γ ω L j).st.pend.entry q).base ⊆ clip L B :=
  pend_in_gen (F.Pr γ ω) F.par (passZ F γ ω L j) (F.runAt γ ω L j).2 j C B
    ⟨h.sched.s, h.sched.a⟩
    (cells_disj h hat.1 L j) (pcoh_passZ h hat.1 L j) (QPCI.passZ_pendInter h hat.1 L j)
    (QPCI.passZ_interWF h hat.1 L j) (QPCI.passZ_k F γ ω L j) (collar_sub hat) q hq

end QPCI.Reg
