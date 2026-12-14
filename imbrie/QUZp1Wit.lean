import imbrie.QUZp1Out
import imbrie.I1WRun

/-! # QUZp1Wit · witnesses for the hypotheses of C2–C4 (block `QUZp1` of D2)

Log `imbrie/QU_ZP1_log.md`. At clock `0` of the canonical completed run `FC.wRunPC` (every mask, input,
history and zone):

* `passMeta_canonical`: `PassMeta Z x` holds (single-site cells make every zone a union of cells; the
  metadata, the bare clause and the absence of tables come from the support start `GF.StartS`);
* `zout_pass_canonical`: `zout_pass` applies (`ZC` from `QUZ.F.zc_regF_canonical`);
* `A_out_canonical`: the hypotheses of C3/C2's `A_out` are met for every admissible shell;
* `zonePassR_univ`: the zone after the pass is not forced small (at `Z = univ` it is `univ`). -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open Finset

namespace QUZ

open MBL ImbrieModel PX PX.PW PX.RS I1WRun
open Birth.Stage (Numerics)

variable {L : ℕ}

/-- At `Z = univ` nothing leaves the zone: the zone after the pass is `univ`. -/
theorem zonePassR_univ (P : Params) (Y : GState L) : zonePassR P Finset.univ Y = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro y
  refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j _ => Finset.subset_univ _⟩,
    fun i _ hi => absurd (Finset.subset_univ _) hi⟩

/-- With single-site cells every zone is a union of cells. -/
theorem cellInt_single {X : State L} (hs : ∀ c, ∃ i, X.part.cell c = {i}) (Z : Finset (Fin L)) :
    cellInt Z X = Z := by
  apply Finset.Subset.antisymm F.cellInt_sub
  intro y hy
  rw [F.mem_cellInt]
  obtain ⟨i, hi⟩ := hs (X.part.cellOf y)
  have hyc := X.part.mem_cellOf y
  rw [hi, Finset.mem_singleton] at hyc
  rw [hi]
  subst hyc
  simpa using hy

section Canonical
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder)
  (o : ℤ) (plus : Config L) (H : I1Hist.Hist)

/-- **Witness for `PassMeta`** at clock `0` of the canonical completed run, every zone. -/
theorem passMeta_canonical (Z : Finset (Fin L)) :
    PassMeta Z (PX.FC.wRunPC par W D n μ ω o plus H 0) := by
  have h0 : PX.GF.StartS (PX.FC.wRunPC par W D n μ ω o plus H 0).Y :=
    QUSup.startS_fstartY_any W.P n μ ω o L plus
  have hs : ∀ c, ∃ i, (PX.FC.wRunPC par W D n μ ω o plus H 0).Y.st.part.cell c = {i} :=
    fun c => ⟨_, Partition.single_cell c⟩
  exact ⟨(F.zc_regF_canonical par W D n μ ω o plus H Z).2, cellInt_single hs Z,
    fun i => (h0.s.ord i).2, fun j hp => (h0.s.pos j hp).2.2, h0.s.bare,
    fun j ht => absurd ht (h0.notab j)⟩

/-- **Witness for C4**: `zout_pass` applies at clock `0` of the canonical completed run, every zone. -/
theorem zout_pass_canonical (Z : Finset (Fin L)) :
    ZOut (zonePassR W.P Z (PX.FC.wRunPC par W D n μ ω o plus H 0).Y)
      (PX.FC.wPassC par W (PX.FC.wRunPC par W D n μ ω o plus H 0)).st :=
  zout_pass par W (F.zc_regF_canonical par W D n μ ω o plus H Z).1 (passMeta_canonical par W D n μ ω o plus H Z)

/-- **Witness for C3 (`A_out`)**: its hypotheses hold for every admissible shell at the canonical start. -/
theorem A_out_canonical (Z : Finset (Fin L)) {i : (PX.FC.wRunPC par W D n μ ω o plus H 0).Y.st.ord.idx}
    {t : ShellIx (PX.FC.wRunPC par W D n μ ω o plus H 0).Y.st.aIdx}
    (ht : t ∈ Weak.shells (PX.FC.wRunPC par W D n μ ω o plus H 0).Y.st i) :
    MFI.SupportedOn ((PX.FC.wRunPC par W D n μ ω o plus H 0).Y.st.part.phys
        (Weak.tBook (PX.FC.wRunPC par W D n μ ω o plus H 0).Y.st i t) ∪
        (cellInt Z (PX.FC.wRunPC par W D n μ ω o plus H 0).Y.st)ᶜ)
      ((I1WTRun.compPrimT par W.P (PX.FC.wRunPC par W D n μ ω o plus H 0).F
        (PX.FC.wRunPC par W D n μ ω o plus H 0).gt (PX.FC.wRunPC par W D n μ ω o plus H 0).Y.st).A i t) :=
  A_out par W.P (F.zc_regF_canonical par W D n μ ω o plus H Z).1 ht
    ((passMeta_canonical par W D n μ ω o plus H Z).bk i) (passMeta_canonical par W D n μ ω o plus H Z).pos

end Canonical

end QUZ
