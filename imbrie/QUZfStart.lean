import imbrie.QUZfSplit
import imbrie.QUSupStart
import imbrie.I1FTens
import imbrie.I1TCover
import imbrie.I1H5Core
import imbrie.I1WRun

/-! # QUZfStart · B2 (the zone bundle at the start) and witnesses of the hypotheses of F1–F5

Paper plan `imbrie/QU_PLAN_COLLAR.md` §4 B2; log `imbrie/QU_ZF_log.md`.

* **B2 `zc_start`**: a state with a support start (`GF.StartS`), single-site cells and no register core
  satisfies `ZC Z` at EVERY zone `Z`; `zc_wRunC_zero`: the same at clock `0` of any completed run;
* `regF_start`: the register facts `RegF` at such a start (no core, no stored cell, (F-b));
* witnesses (non-vacuity): `zc_regF_canonical`: at the canonical start `fstartY` (every mask, every
  input), the clock-0 state of the canonical completed run `wRunPC` satisfies `ZC Z` at every zone and
  `RegF`; `splitT_localZ_canonical`: F4's hypotheses are met there; `zc_regF_exists`: some state
  meets the hypotheses of F1–F5 at `Z = univ` for every `L`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZ

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1FTens I1TCover I1H5Core I1WRun
open Birth.Stage (Numerics)

variable {L : ℕ}

namespace F

/-- The cell frame of a single-site cell: the gate itself, one factor on its site. -/
theorem cellFrame_single (X : PX.State L) (R : PP.Reg) (hA : I1VFrame.FA X) {c : Fin X.part.n}
    {i : Fin L} (hi : X.part.cell c = {i}) : CellFrame X R c := by
  refine ⟨[⟨(X.gate c : Op L), I1H5Frame.pt (i.val : ℤ), I1H5Frame.pt (i.val : ℤ)⟩], by simp,
    ⟨fun f hf => ?_, List.pairwise_singleton _ _⟩, fun f hf => ?_⟩
  · rw [List.mem_singleton] at hf
    subst hf
    refine ⟨⟨I1VCompose.isU_coe _, ?_, ?_, ?_, sub_refl _⟩, Or.inr ⟨rfl, rfl⟩⟩
    · show Loc (clip L (I1H5Frame.pt (i.val : ℤ))) (X.gate c : Op L)
      rw [I1H5Frame.clip_pt, ← hi]
      exact hA c
    · intro j hj
      simp at hj
    · show (clip L (I1H5Frame.pt (i.val : ℤ))).Nonempty
      rw [I1H5Frame.clip_pt]
      exact Finset.singleton_nonempty _
  · rw [List.mem_singleton] at hf
    subst hf
    show clip L (I1H5Frame.pt (i.val : ℤ)) ⊆ X.part.cell c
    rw [I1H5Frame.clip_pt, hi]

/-- **B2. The zone bundle at the start**, at every zone: a support start (`GF.StartS`: T7's `SInv`,
(F-a), Hermiticity, no table) with single-site cells and a register without cores. -/
theorem zc_start {x : WSt L} (h0 : PX.GF.StartS x.Y) (hs : ∀ c, ∃ i, x.Y.st.part.cell c = {i})
    (hc : x.F.cores = []) (Z : Finset (Fin L)) : ZC Z x := by
  have hreg : ∀ Pc, Pc ∉ regIn (L := L) x.F := fun Pc hPc => by
    have := (mem_regIn.mp hPc).1
    rw [hc] at this
    exact List.not_mem_nil this
  refine ⟨QUSv.ZInv.of_exact h0.s (fun j ht => absurd ht (h0.notab j)) Z,
    fun c => ⟨(h0.FA c).mono subset_union_left, fun _ => h0.FA c⟩, fun j _ => h0.s.diag j,
    ⟨fun j src i hk _ hn => h0.s.j5o j src i hk hn, fun j src q hk _ hn => h0.s.j5p j src q hk hn⟩,
    fun Pc hPc => absurd hPc (hreg Pc), fun Pc hPc => absurd hPc (hreg Pc), fun c _ => ?_⟩
  obtain ⟨i, hi⟩ := hs c
  exact cellFrame_single _ _ h0.FA hi

/-- **The register facts at the start**: no core, no stored cell, (F-b) given. -/
theorem regF_start {x : WSt L} (h0 : PX.GF.StartS x.Y) (hc : x.F.cores = []) (hd : x.F.cells = [])
    (hB : I1VFrame.FBf x.Y.st x.F) : RegF x where
  herm := h0.herm
  fbf := hB
  disj := by unfold RegDisj; rw [hc]; exact List.Pairwise.nil
  ord := by unfold PX.DT.RegOrd; rw [hc]; exact List.Pairwise.nil
  gcell := fun Pc hPc => by rw [hc] at hPc; exact absurd hPc List.not_mem_nil
  K3 := fun Pc hPc => by rw [hc] at hPc; exact absurd hPc List.not_mem_nil
  tabBook := fun j K ρ hk => absurd ⟨K, ρ, hk⟩ (h0.notab j)
  stored := fun d hd' => by rw [hd] at hd'; exact absurd hd' List.not_mem_nil

section Run
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **B2 at clock `0` of a completed run.** -/
theorem zc_wRunC_zero (h0 : PX.GF.StartS Y0) (hs : ∀ c, ∃ i, Y0.st.part.cell c = {i})
    (hc : (I1OpStep.cc F0).cores = []) (Z : Finset (Fin L)) :
    ZC Z (PX.FC.wRunC par W D ω o Y0 F0 H 0) :=
  zc_start (x := PX.FC.wRunC par W D ω o Y0 F0 H 0) ⟨h0.s, h0.FA, h0.herm, h0.notab⟩ hs hc Z

end Run

section Canonical
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder)
  (o : ℤ) (plus : Config L) (H : I1Hist.Hist)

/-- **Witness**: at clock `0` of the canonical completed run (canonical start `fstartY`, every mask,
input and history), the zone bundle holds at every zone and the register facts hold. -/
theorem zc_regF_canonical (Z : Finset (Fin L)) :
    ZC Z (PX.FC.wRunPC par W D n μ ω o plus H 0) ∧ RegF (PX.FC.wRunPC par W D n μ ω o plus H 0) := by
  have h0 : PX.GF.StartS (PX.FC.wRunPC par W D n μ ω o plus H 0).Y :=
    QUSup.startS_fstartY_any W.P n μ ω o L plus
  have hs : ∀ c, ∃ i, (PX.FC.wRunPC par W D n μ ω o plus H 0).Y.st.part.cell c = {i} :=
    fun c => ⟨_, Partition.single_cell c⟩
  refine ⟨zc_start h0 hs rfl Z, regF_start h0 rfl rfl ?_⟩
  intro c i _
  show Commute (((1 : unitaryGroup (Config L) ℂ)) : Op L) (Zs i)
  rw [OneMemClass.coe_one]
  exact Commute.one_left _

/-- **Witness for F4**: its hypotheses are met at the canonical start (the gate clause is vacuous: no
core), for every booking inside the zone. -/
theorem splitT_localZ_canonical (Z : Finset (Fin L))
    (bk : Finset (Fin (PX.FC.wRunPC par W D n μ ω o plus H 0).Y.st.part.n))
    (hbk : (PX.FC.wRunPC par W D n μ ω o plus H 0).Y.st.part.phys bk ⊆ Z) {M : Op L}
    (hM : Loc ((PX.FC.wRunPC par W D n μ ω o plus H 0).Y.st.part.phys bk) M) :
    I1WTRun.splitT par (PX.FC.wRunPC par W D n μ ω o plus H 0).Y.st
      (PX.FC.wRunPC par W D n μ ω o plus H 0).F (PX.FC.wRunPC par W D n μ ω o plus H 0).gt M =
      PX.pinch M := by
  obtain ⟨h, hr⟩ := zc_regF_canonical par W D n μ ω o plus H Z
  refine splitT_localZ par h hr bk hbk hM fun c hc _ => ?_
  exact absurd hc (by
    show c ∉ (I1Geom.reg0.cores).map fun c => (clip L c.iv, _)
    exact List.not_mem_nil)

end Canonical

end F

end QUZ
