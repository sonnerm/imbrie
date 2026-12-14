import imbrie.I1FLemC
import imbrie.I1TPass
import imbrie.I1TStep
import imbrie.I1TCover
import imbrie.I1FRun
import imbrie.I1WRun

/-!
# I1TRun: `𝔚` covered clock by clock; W11 (c) and W12 from a cover (worker T5, A-3)

Sources: `i1_structure.md` (IS) §2 W11 (c) (l.66–92), W12 (l.59–64); the interface theorems
`I1FLemC.w11c`, `I1FRun.w12` (proved for every run of `I1FRun.Run`); the completed formal run
`I1WRun.wRun` (T1). Log: `imbrie/I1T_log.md` §5.

* Generic: from a cover `CovT` of a state `Y` (register `F`, gates `gt`) with (X2) `TabCoh`, the
  statements of W11 (c) and W12 for the PHYSICAL values of `Y`. Contexts of a block form are read in
  the interface state with the cores of `𝔚` (`BicommW`).
* **`covT_wRun_upto`**: `CovT` and (X2) up to a horizon of `wRun`, from the cover of the start, (X2) at
  the start, and `ClockOK` at every clock `< N`.
-/

set_option autoImplicit false

noncomputable section

namespace I1TRun

open MBL ImbrieModel PX.PW PX.RS I1WRun I1FRun I1TCover I1TPass

variable {L : ℕ}

/-! ## The interface state of the cores of `𝔚` -/

/-- The interface state with exactly the cores `cl` (and nothing else). -/
def stOf (cl : List (I1FRun.Core L)) : St L := ⟨cl.map Item.core, ∅, ∅, 1⟩

theorem cores_stOf (cl : List (I1FRun.Core L)) : cores (stOf cl) = cl := by
  unfold cores stOf
  rw [List.filterMap_map]
  induction cl with
  | nil => rfl
  | cons P cl ih =>
    rw [List.filterMap_cons]
    exact congrArg (List.cons P) ih

/-- **Contexts of `𝔚`**: `E` commutes with everything that commutes with the units of `n` (free sites,
non-collapsed tables, `Z` on collapsed cores), the units being those of the cores of `𝔚`. -/
def BicommW (Y : GState L) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ) (n : Finset (Fin L)) (E : Op L) : Prop :=
  I1FFam.Bicomm (stOf (coreList Y.st F gt)) n E

theorem bicommW_of {Y : GState L} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ} {s : St L}
    (hc : cores s = coreList Y.st F gt) {n : Finset (Fin L)} {E : Op L} (h : I1FFam.Bicomm s n E) :
    BicommW Y F gt n E := by
  refine I1FFam.bicomm_congr (fun i _ => ?_) (fun P _ => ?_) h
  · unfold free
    rw [hc, cores_stOf]
  · rw [hc, cores_stOf]

/-! ## Generic consequences of a cover -/

section Generic
variable {par : I1FRun.Params} {Y : GState L} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ}

theorem mem_cores_of {I : Finset Y.st.ord.idx} {Q : Finset Y.st.pend.idx} {s : St L}
    {ordA : List Y.st.aIdx} {imgA : Y.st.aIdx → I1FRun.Atom L} (hcov : CovD par Y F gt I Q s ordA imgA)
    {Pc : PP.Core} (hPc : Pc ∈ regIn (L := L) F) : coreOfReg Y.st gt Pc ∈ cores s := by
  rw [hcov.cores]
  exact List.mem_map_of_mem hPc

theorem tabSum_of_table (hT : TabCoh Y.st F) {k : Y.st.aIdx} {K : Finset (Fin L)} {ρ : ℝ}
    (hK : (Y.st.atom k).kind = .table K ρ) :
    tabSum Y.st K = I1OpPhys.phys Y.st (Y.st.atom k).op :=
  tabSum_eq_single ⟨ρ, hK⟩ fun j' hj' => hT.uniq j' k K hj' ⟨ρ, hK⟩

/-- Every atom or table of `Y` is, in physical values, an atom or a core of a covering run. -/
theorem item_of_covD {I : Finset Y.st.ord.idx} {Q : Finset Y.st.pend.idx} {s : St L}
    {ordA : List Y.st.aIdx} {imgA : Y.st.aIdx → I1FRun.Atom L} (hcov : CovD par Y F gt I Q s ordA imgA)
    (hT : TabCoh Y.st F) (k : Y.st.aIdx) :
    (∃ a ∈ atoms s, a.val = I1OpPhys.phys Y.st (Y.st.atom k).op) ∨
      (∃ P ∈ cores s, P.K = I1OpPhys.phys Y.st (Y.st.atom k).op) := by
  by_cases ht : (Y.st.atom k).IsTable
  · obtain ⟨K, ρ, hK⟩ := ht
    obtain ⟨hne, Pc, hPc, hcl⟩ := hT.reg k K ρ hK
    refine Or.inr ⟨coreOfReg Y.st gt Pc, mem_cores_of hcov (mem_regIn.mpr ⟨hPc, hcl ▸ hne⟩), ?_⟩
    show tabSum Y.st (clip L Pc.iv) = _
    rw [hcl]
    exact tabSum_of_table hT hK
  · have hk : k ∈ ordA := (hcov.memA k).mpr ht
    refine Or.inl ⟨imgA k, ?_, hcov.val k hk⟩
    rw [hcov.atoms]
    exact List.mem_map_of_mem hk

theorem free_of {I : Finset Y.st.ord.idx} {Q : Finset Y.st.pend.idx} {s : St L}
    {ordA : List Y.st.aIdx} {imgA : Y.st.aIdx → I1FRun.Atom L} (hcov : CovD par Y F gt I Q s ordA imgA)
    {i : Fin L} (hi : ∀ Pc ∈ F.cores, i ∉ clip L Pc.iv) : i ∈ free s := by
  unfold free
  rw [Finset.mem_filter, hcov.cores]
  refine ⟨Finset.mem_univ _, fun P hP => ?_⟩
  unfold coreList at hP
  obtain ⟨Pc, hPc, rfl⟩ := List.mem_map.mp hP
  exact hi Pc (mem_regIn.mp hPc).1

/-- **W12 for `𝔚` (from a cover)**: every record, pending record, atom and table is Hermitian in
physical values. -/
theorem w12_of_cov (h : CovT par Y F gt) (hT : TabCoh Y.st F) :
    (∀ i, (I1OpPhys.phys Y.st (Y.st.ord.entry i).op).IsHermitian) ∧
      (∀ q, (I1OpPhys.phys Y.st (Y.st.pend.entry q).op).IsHermitian) ∧
      (∀ k, (I1OpPhys.phys Y.st (Y.st.atom k).op).IsHermitian) := by
  refine ⟨fun i => ?_, fun q => ?_, fun k => ?_⟩
  · obtain ⟨s, _o, _i, hcov⟩ := h {i} ∅
    exact (w12 hcov.run).1 _ (hcov.recO i (Finset.mem_singleton_self i))
  · obtain ⟨s, _o, _i, hcov⟩ := h ∅ {q}
    exact (w12 hcov.run).1 _ (hcov.recP q (Finset.mem_singleton_self q))
  · obtain ⟨s, _o, _i, hcov⟩ := h ∅ ∅
    rcases item_of_covD hcov hT k with ⟨a, ha, he⟩ | ⟨P, hP, he⟩
    · rw [← he]
      exact (w12 hcov.run).2.2.1 a ha
    · rw [← he]
      exact (w12 hcov.run).2.2.2.1 P hP

/-- **W11 (c) for `𝔚` (from a cover)**: for every core `B` of `𝔚` meeting `Λ`, the physical table
`K_B` is Hermitian and acts on `S_B`; it commutes with `Z_i` at every free site and with the table of
every core inside `S_B ∖ B`, and acts trivially on the collapsed ones; it has a block form over
`(B, S_B ∖ B)` with contexts in the bicommutant of the units of `S_B ∖ B` and every gap of every block
`> g_B` when `χ_B ≠ 0`; and the stored `χ_B` is the gate of EVERY block form. -/
theorem w11c_of_cov (h : CovT par Y F gt) {Pc : PP.Core} (hPc : Pc ∈ regIn (L := L) F) :
    (tabSum Y.st (clip L Pc.iv)).IsHermitian ∧ I1FTens.Loc (clip L Pc.guard) (tabSum Y.st (clip L Pc.iv)) ∧
      (∀ i : Fin L, (∀ Pc' ∈ F.cores, i ∉ clip L Pc'.iv) → Commute (tabSum Y.st (clip L Pc.iv)) (I1FTens.Zs i)) ∧
      (∀ Pc' ∈ regIn (L := L) F, clip L Pc'.iv ⊆ clip L Pc.guard \ clip L Pc.iv →
        Commute (tabSum Y.st (clip L Pc.iv)) (tabSum Y.st (clip L Pc'.iv)) ∧
        ((gt Pc'.iv).1 = 0 → I1FTens.Loc (clip L Pc'.iv)ᶜ (tabSum Y.st (clip L Pc.iv)))) ∧
      (∃ bf : BlockForm (clip L Pc.iv) (clip L Pc.guard \ clip L Pc.iv) (tabSum Y.st (clip L Pc.iv)),
        (∀ y, BicommW Y F gt (clip L Pc.guard \ clip L Pc.iv) (bf.E y)) ∧
        ((gt Pc.iv).1 ≠ 0 → ∀ y a a', a ≠ a' → (gt Pc.iv).2 < |bf.lam y a - bf.lam y a'|)) ∧
      (∀ bf : BlockForm (clip L Pc.iv) (clip L Pc.guard \ clip L Pc.iv) (tabSum Y.st (clip L Pc.iv)),
        (gt Pc.iv).1 = par.ϑ (I1Gate.gateSum (pGate (clip L Pc.iv) (clip L Pc.guard \ clip L Pc.iv))
          (gt Pc.iv).2 bf.lam)) := by
  obtain ⟨s, ordA, imgA, hcov⟩ := h ∅ ∅
  obtain ⟨hh, hl, hz, hin, ⟨bf, hbic, hgap⟩, hgate⟩ := I1FLemC.w11c hcov.run (mem_cores_of hcov hPc)
  refine ⟨hh, hl, fun i hi => hz i (free_of hcov hi), fun Pc' hPc' hsub => ?_,
    ⟨bf, fun y => bicommW_of hcov.cores (hbic y), hgap⟩, hgate⟩
  exact hin (coreOfReg Y.st gt Pc') (mem_cores_of hcov hPc') hsub

end Generic

/-! ## Along `𝔚` -/

section Run
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **The hypotheses of one clock of `𝔚`**: the split agreement (input of worker T6), the pass
hypotheses, (G1) for the register, and the step hypotheses given (X2) at the state after the pass. -/
structure ClockOK (j : ℕ) : Prop where
  split : SplitAgree par (wRun W D ω o Y0 F0 H j).Y (wRun W D ω o Y0 F0 H j).F
    (wRun W D ω o Y0 F0 H j).gt
  pass : PassH W.P (wRun W D ω o Y0 F0 H j).Y (wRun W D ω o Y0 F0 H j).F (wRun W D ω o Y0 F0 H j).gt
  regDisj : RegDisj (wRun W D ω o Y0 F0 H j).F
  step : TabCoh (wPass W (wRun W D ω o Y0 F0 H j)).st (wRun W D ω o Y0 F0 H j).F →
    I1TStep.StepH W ω o (cfg W.par (wRun W D ω o Y0 F0 H j).Y.st.k) (wPass W (wRun W D ω o Y0 F0 H j))
      (wRun W D ω o Y0 F0 H j).F (I1OpRun.birthsAt H j)

/-- **`𝔚` is covered up to a horizon** (A-3): from the cover of the start (input of worker T6) and (X2)
at the start, under `ClockOK` at the clocks `< N`, every clock `≤ N` of `𝔚` is covered (`CovT`) and
satisfies (X2). -/
theorem covT_wRun_upto (hϑ : par.ϑ = W.ϑ)
    (hstart : CovT par (wRun W D ω o Y0 F0 H 0).Y (wRun W D ω o Y0 F0 H 0).F
      (wRun W D ω o Y0 F0 H 0).gt)
    (hT0 : TabCoh (wRun W D ω o Y0 F0 H 0).Y.st (wRun W D ω o Y0 F0 H 0).F) (N : ℕ)
    (hclk : ∀ j < N, ClockOK par W D ω o Y0 F0 H j) :
    ∀ j ≤ N, CovT par (wRun W D ω o Y0 F0 H j).Y (wRun W D ω o Y0 F0 H j).F
      (wRun W D ω o Y0 F0 H j).gt ∧ TabCoh (wRun W D ω o Y0 F0 H j).Y.st (wRun W D ω o Y0 F0 H j).F := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨hstart, hT0⟩
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hc := hclk j (by omega)
    have hZ : CovT par (wPass W (wRun W D ω o Y0 F0 H j)) (wRun W D ω o Y0 F0 H j).F
        (wRun W D ω o Y0 F0 H j).gt :=
      covT_cpassZ W.P ih'.1 hc.split ih'.2 hc.regDisj hc.pass
    have hTZ : TabCoh (wPass W (wRun W D ω o Y0 F0 H j)).st (wRun W D ω o Y0 F0 H j).F :=
      tabCoh_cpassZ W.P _ ih'.2
    have hst := hc.step hTZ
    exact ⟨I1TStep.covT_opStep D hϑ hZ hst, I1TStep.tabCoh_opStep D hTZ hst.toClockH⟩

end Run

end I1TRun
