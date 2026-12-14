import imbrie.QRM7W5b
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QXFinal3
import imbrie.PPDefs
import imbrie.PPLemmas
import imbrie.QPBXTCCls

/-! # QRM7BC: BIRTH-CELL (S2), `BirthCellR` at `F3g`

**Paper reason.** The guard `S` of a birth of clock `s` (with `B ∩ Λ ≠ ∅`) is, clipped to `Λ`, exactly one cell
of the partition of the state at clock `s + 1` (`RS.tCell_cell`), and the partitions of the run only coarsen
(`QPCodex.run_part_refines`, re-proved here as `bc_refines`). `B ⊆ S` (`LAdm.BS`). So all of `S ∪ B ∩ Λ` lies
in one cell of the partition at every later clock `j > s`, so in one `QUY1Tree.rootCell`.

**Clip-to-Λ repair (2026-12-09).** `rootCell X x = 0` for `x ≥ L`, and `PP.Reg.cand` builds `B0` from the
unclipped ℤ collar, so the cell sites of a birth near `∂Λ` may protrude. `BirthInLam` (all cell sites in `[0, L)`)
is therefore false and has been removed; `BirthCellR` is stated for cell sites `y < L` only (left protrusion is
harmless: `toNat` gives `0`, which lies in `S ∩ Λ`). Everything is unconditional:
* `bc_birth_meets`: `B ∩ Λ ≠ ∅` for every birth of the step (`C ⊆ B`, `C` meets `Λ` by `WΛ` / seeds);
* `birthLoLtR_F3g`: `B.lo < L`; `birthCellR_F3g`: clipped `BirthCellR` at `F3g`;
* `bc_cell_F3g`: the older core (sites of `[0, L)` only). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cover QXFinal3

namespace QRM7

open PP PX.FH QPBXTCCls

section Core

variable {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- The partitions of the run coarsen (copy of the private `QPCodex.run_part_refines`). -/
theorem bc_refines (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder} {L s j : ℕ}
    (hsj : s ≤ j) : (St F γ ω L s).part.Refines (St F γ ω L j).part := by
  induction j, hsj using Nat.le_induction with
  | base => exact Partition.Refines.refl _
  | succ j _ ih =>
    apply ih.trans
    have hg := safeZ_isGated (L := L) (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
      (PX.SH.withRq_valid F.bp h.valid).a_mono (F.runAt γ ω L j).1 (F.runAt γ ω L j).2
    exact hg.strong.coarsen

theorem bc_part_next (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) {L : ℕ} (s : ℕ) :
    (St F γ ω L (s + 1)).part = partG (F.Pr γ ω) F.par (F.gate γ ω L) (gpassZ (F.Pr γ ω))
      (F.runAt γ ω L s).1 (F.runAt γ ω L s).2 := by
  have hs : QUDelRun.takenStep F γ ω L s = QUDelRun.ruleStep F γ ω L s :=
    ((FC.rule_run_legalY_of h F.bp ω hω 0 (F.plus L) (F.D L)).1 s).1.1.2.2.2.2.2.1
  exact congrArg (fun g => g.out.st.part) hs

/-- **A birth of step `s` with `B ∩ Λ ≠ ∅`: the sites of its (clipped) guard lie in one root cell at every
clock `j > s`.** -/
theorem bc_guard_cell (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) {L s j : ℕ} (hsj : s < j)
    (q : PP.Iv × PP.Iv × PP.Iv)
    (hq : q ∈ bsG (F.Pr γ ω) F.par (F.gate γ ω L) (gpassZ (F.Pr γ ω)) (F.runAt γ ω L s).1
      (F.runAt γ ω L s).2)
    (hB : (clip L q.2.1).Nonempty) {x y : Fin L} (hx : x ∈ clip L q.2.2) (hy : y ∈ clip L q.2.2) :
    QUY1Tree.rootCell (St F γ ω L j) x.val = QUY1Tree.rootCell (St F γ ω L j) y.val := by
  let Y := (F.runAt γ ω L s).1
  let R := (F.runAt γ ω L s).2
  let Pr := F.Pr γ ω
  let gate := F.gate γ ω L
  have hS : Sched Pr F.par := PX.SJ.withRq_sched F.bp (F.P γ) ω 0 h.sched
  have hI : InterWF Pr ω 0 (gpassZ Pr Y).inter := QPCI.passZ_interWF h hω L s
  have hp : PendInter Pr (gpassZ Pr Y) := QPCI.passZ_pendInter h hω L s
  have hR : RInv F.par Y R := (QPFacts.run_inv h hω L s).2.1
  obtain ⟨n, hn⟩ := List.mem_iff_get.mp hq
  let t : TIdxG Pr F.par gate (gpassZ Pr) Y R := ⟨n, by rw [hn]; exact hB⟩
  have hcell : (partG Pr F.par gate (gpassZ Pr) Y R).cell (tCellG Pr F.par gate (gpassZ Pr) Y R t) =
      clip L q.2.2 := by
    have := RS.tCell_cell (rpstGate Pr gate Y) hS (rpst_interWF hI) (rpst_pendInter hp) hR t
    refine this.trans ?_
    show clip L ((bsG Pr F.par gate (gpassZ Pr) Y R).get n).2.2 = _
    rw [hn]
  have hnext : (St F γ ω L (s + 1)).part = partG Pr F.par gate (gpassZ Pr) Y R := bc_part_next h hω s
  have hco : (partG Pr F.par gate (gpassZ Pr) Y R).Refines (St F γ ω L j).part := by
    rw [← hnext]
    exact bc_refines h hsj
  obtain ⟨c, hsub⟩ := hco (tCellG Pr F.par gate (gpassZ Pr) Y R t)
  rw [hcell] at hsub
  rw [QUTreeLeaf.rootCell_val, QUTreeLeaf.rootCell_val,
    Partition.cellOf_eq _ (hsub hx), Partition.cellOf_eq _ (hsub hy)]

/-- **The waiting interval `C` of a birth meets `Λ`, hence so does its quantum interval `B ⊇ C`.** (Mirror of
`RS.rule_wΛ`: `C` contains an old waiting interval, which meets `Λ` by `WΛ`, or a nonzero seed, whose interval is
a nonempty physical cell.) -/
theorem bc_birth_meets (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) {L s : ℕ} (q : PP.Iv × PP.Iv × PP.Iv)
    (hq : q ∈ bsG (F.Pr γ ω) F.par (F.gate γ ω L) (gpassZ (F.Pr γ ω)) (F.runAt γ ω L s).1
      (F.runAt γ ω L s).2) : (clip L q.2.1).Nonempty := by
  let Y := (F.runAt γ ω L s).1
  let R := (F.runAt γ ω L s).2
  let Pr := F.Pr γ ω
  let gate := F.gate γ ω L
  have hS : Sched Pr F.par := PX.SJ.withRq_sched F.bp (F.P γ) ω 0 h.sched
  have hI : InterWF Pr ω 0 (gpassZ Pr Y).inter := QPCI.passZ_interWF h hω L s
  have hp : PendInter Pr (gpassZ Pr Y) := QPCI.passZ_pendInter h hω L s
  have hR : RInv F.par Y R := (QPFacts.run_inv h hω L s).2.1
  have hI' := rpst_interWF hI
  have hp' := rpst_pendInter hp
  have hF := rule_facts (rpstGate Pr gate Y) hS hI' hR
  have hq' : q ∈ bs Pr F.par (rpstGate Pr gate Y) Y R := hq
  have hC : (clip L q.1).Nonempty := by
    rcases hF.wait q hq' with ⟨w0, hw0, hsub⟩ | ⟨sd, hs, _, hsub⟩
    · exact (hR.wait w0 hw0).mono (clip_mono hsub)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hs
      have hi' : i ∈ Weak.sel Pr Y.st := Finset.mem_toList.1 hi
      have hne : (Y.st.part.phys (Weak.base Y.st i)).Nonempty :=
        (hp'.p2.ival (.inr (.inl ⟨i, hi'⟩))).2
      have hsnap := (PP.unionOfCells_snap R.cells (regInv_cells_disjoint hR.reg)
        (RS.ivOf (Y.st.part.phys (Weak.base Y.st i)))).2
      exact ((hne.mono (rsI_sub_clip_ivOf _)).mono (clip_mono hsnap)).mono (clip_mono hsub)
  exact hC.mono (clip_mono (hF.sub q hq').1)

/-- A birth of the actual history of `j` steps is a birth of some step `s < j`. -/
theorem bc_mem_hist {ω : Disorder} {L : ℕ} :
    ∀ (j : ℕ) {b : PX.FH.BirthRec}, b ∈ FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j →
      ∃ s < j, ∃ q ∈ bsG (F.Pr γ ω) F.par (F.gate γ ω L) (gpassZ (F.Pr γ ω)) (F.runAt γ ω L s).1
        (F.runAt γ ω L s).2, b = ⟨s, q.1, q.2.1, q.2.2⟩ := by
  intro j
  induction j with
  | zero => intro b hb; exact absurd hb List.not_mem_nil
  | succ j ih =>
    intro b hb
    change b ∈ I1OpRun.runHist (F.Pr γ ω) F.par (gpassZ (F.Pr γ ω)) (F.gate γ ω L)
      (F.runAt γ ω L) (j + 1) at hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨s, hs, q, hq, he⟩ := ih (b := b) hb
      exact ⟨s, by omega, q, hq, he⟩
    · obtain ⟨q, hq, he⟩ := List.mem_map.mp hb
      exact ⟨j, Nat.lt_succ_self j, q, hq, he.symm⟩

end Core

section F3gRun
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : Par} {γ : ℝ}

/-- **Unconditional core of S2.** At `F3g`, for a birth `b ∈ histF` with its quantum site `z` and any cell site
`y` of `b`, both in `[0, L)`, `y` and `z` are in the same root cell at the clock `j`. -/
theorem bc_cell_F3g (hγ : (F3g Crec P q).InRange γ) {ω : Disorder} (hω : AJGood.UnitBox ω) (L j : ℕ)
    (i : (St (F3g Crec P q) γ ω L j).ord.idx) {b : PX.FH.BirthRec}
    (hb : b ∈ histF (F3g Crec P q) γ L ω j i) {y z : ℤ} (hy : InCell b y) (hz : InIv b.B z)
    (hy0 : 0 ≤ y) (hyL : y < L) (hz0 : 0 ≤ z) (hzL : z < L) :
    QUY1Tree.rootCell (St (F3g Crec P q) γ ω L j) y.toNat =
      QUY1Tree.rootCell (St (F3g Crec P q) γ ω L j) z.toNat := by
  have hl := QXFinal.legal_X P.densityBound hγ
  have hLA := QPPiv9b.ladm_histF hl hω L j (key (F3g Crec P q) γ ω L j i)
  have hBS : b.B.Sub b.S := hLA.BS b hb
  have hb' : b ∈ FC.rHY (F3g Crec P q).bp ((F3g Crec P q).P γ) (F3g Crec P q).par
      ((F3g Crec P q).n γ) ω 0 ((F3g Crec P q).plus L) ((F3g Crec P q).D L) j :=
    (List.mem_filter.mp hb).1
  obtain ⟨s, hs, qq, hq, he⟩ := bc_mem_hist j hb'
  have hBe : b.B = qq.2.1 := by rw [he]
  have hSe : b.S = qq.2.2 := by rw [he]
  have hBS' : b.B.lo ≥ b.S.lo ∧ b.B.hi ≤ b.S.hi := hBS
  obtain ⟨yF, hyv⟩ : ∃ yF : Fin L, (yF.val : ℤ) = y := ⟨⟨y.toNat, by omega⟩, by simp; omega⟩
  obtain ⟨zF, hzv⟩ : ∃ zF : Fin L, (zF.val : ℤ) = z := ⟨⟨z.toNat, by omega⟩, by simp; omega⟩
  have hzB : zF ∈ clip L b.B := by rw [mem_clip, hzv]; exact ⟨hz.1, hz.2⟩
  have hzS : zF ∈ clip L b.S := by
    rw [mem_clip, hzv]
    have := hz.1; have := hz.2
    constructor <;> omega
  have hyS : yF ∈ clip L b.S := by
    rw [mem_clip, hyv]
    rcases hy with h1 | h1
    · exact ⟨h1.1, h1.2⟩
    · have := h1.1; have := h1.2
      constructor <;> omega
  have hne : (clip L qq.2.1).Nonempty := ⟨zF, hBe ▸ hzB⟩
  have := bc_guard_cell hl hω hs qq hq hne (x := yF) (y := zF) (hSe ▸ hyS) (hSe ▸ hzS)
  have e1 : y.toNat = yF.val := by omega
  have e2 : z.toNat = zF.val := by omega
  rw [e1, e2]
  exact this

/-- **A birth of `histF` has a site of `B` inside `Λ`** (`B ∩ Λ ≠ ∅`): `C ⊆ B` and `C` meets `Λ`
(`bc_birth_meets`). -/
theorem bc_B_site_F3g (hγ : (F3g Crec P q).InRange γ) {ω : Disorder} (hω : AJGood.UnitBox ω) (L j : ℕ)
    (i : (St (F3g Crec P q) γ ω L j).ord.idx) {b : PX.FH.BirthRec}
    (hb : b ∈ histF (F3g Crec P q) γ L ω j i) : ∃ z : Fin L, InIv b.B (z : ℤ) := by
  have hl := QXFinal.legal_X P.densityBound hγ
  have hb' : b ∈ FC.rHY (F3g Crec P q).bp ((F3g Crec P q).P γ) (F3g Crec P q).par
      ((F3g Crec P q).n γ) ω 0 ((F3g Crec P q).plus L) ((F3g Crec P q).D L) j :=
    (List.mem_filter.mp hb).1
  obtain ⟨s, hs, qq, hq, he⟩ := bc_mem_hist j hb'
  have hBe : b.B = qq.2.1 := by rw [he]
  obtain ⟨z, hz⟩ := bc_birth_meets hl hω qq hq
  exact ⟨z, by rw [hBe]; exact (mem_clip.mp hz)⟩

/-- **`B.lo < L`** for every birth of `histF` (from `B ∩ Λ ≠ ∅`). -/
theorem birthLoLtR_F3g (hγ : (F3g Crec P q).InRange γ) : BirthLoLtR (F3g Crec P q) γ := by
  intro L ω j i t hf b hb
  obtain ⟨z, hz⟩ := bc_B_site_F3g hγ hf.1 L j i hb
  have := z.isLt
  have := hz.1
  omega

/-- **S2 (clip-to-Λ): `BirthCellR` at `F3g`, unconditional.** Every cell site `y < L` of a birth of `histF`
(also `y < 0`, where `toNat` is `0`) has the root cell of `b.B.lo`. -/
theorem birthCellR_F3g (hγ : (F3g Crec P q).InRange γ) : BirthCellR (F3g Crec P q) γ := by
  intro L ω j i t hf b hb y hy hyL
  obtain ⟨zF, hzF⟩ := bc_B_site_F3g hγ hf.1 L j i hb
  have hl := QXFinal.legal_X P.densityBound hγ
  have hLA := QPPiv9b.ladm_histF hl hf.1 L j (key (F3g Crec P q) γ ω L j i)
  have hBS : b.B.Sub b.S := hLA.BS b hb
  have hBS' : b.B.lo ≥ b.S.lo ∧ b.B.hi ≤ b.S.hi := hBS
  have hBle := b.B.le
  have hzv := zF.isLt
  have hz1 := hzF.1
  have hz2 := hzF.2
  have hyS : b.S.lo ≤ y ∧ y ≤ b.S.hi := by
    rcases hy with h1 | h1
    · exact ⟨h1.1, h1.2⟩
    · have := h1.1; have := h1.2
      constructor <;> omega
  have hb' : b ∈ FC.rHY (F3g Crec P q).bp ((F3g Crec P q).P γ) (F3g Crec P q).par
      ((F3g Crec P q).n γ) ω 0 ((F3g Crec P q).plus L) ((F3g Crec P q).D L) j :=
    (List.mem_filter.mp hb).1
  obtain ⟨s, hs, qq, hq, he⟩ := bc_mem_hist j hb'
  have hBe : b.B = qq.2.1 := by rw [he]
  have hSe : b.S = qq.2.2 := by rw [he]
  obtain ⟨yF, hyv⟩ : ∃ yF : Fin L, (yF.val : ℤ) = max y 0 :=
    ⟨⟨y.toNat, by omega⟩, by simp⟩
  obtain ⟨z0, hz0v⟩ : ∃ z0 : Fin L, (z0.val : ℤ) = max b.B.lo 0 :=
    ⟨⟨b.B.lo.toNat, by omega⟩, by simp⟩
  have hz0B : z0 ∈ clip L b.B := by rw [mem_clip, hz0v]; constructor <;> omega
  have hz0S : z0 ∈ clip L b.S := by rw [mem_clip, hz0v]; constructor <;> omega
  have hyS' : yF ∈ clip L b.S := by rw [mem_clip, hyv]; constructor <;> omega
  have hne : (clip L qq.2.1).Nonempty := ⟨z0, hBe ▸ hz0B⟩
  have hl' := bc_guard_cell hl hf.1 hs qq hq hne (x := yF) (y := z0) (hSe ▸ hyS') (hSe ▸ hz0S)
  have e1 : y.toNat = yF.val := by omega
  have e2 : b.B.lo.toNat = z0.val := by omega
  rw [e1, e2]
  exact hl'

end F3gRun

end QRM7
