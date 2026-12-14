import imbrie.QPS6eLgRSt
import imbrie.QUZp2Pass
import imbrie.I1WRun
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.QUZsStep
import imbrie.QUZfDefs
import imbrie.QPS6eIv
import imbrie.QPS6eRunZ

/-! # QRD3PGen · ports of `bareF_wRunC`, `hermSt_wRunC`, `DT.wRunC_FBf`, `regF_run` to the filtered run `runF`

Log `imbrie/QR_D3P_log.md`. Generic in the history, start, register, rule and any skeleton zero-filter
(`QPS6eRun.ZeroFilter`): a zero-filter changes only the pending operators of the pass state, and `BareF`, the
frame clause `FBf`, the register, the partition and the atoms do not read them; Hermiticity is kept by
`QPS6eLgR.herm_setPend` (a zeroed record is Hermitian).

* `bareF_runF`: `BareF` before and after the pass of every clock;
* `hermSt_runF`: `I1WHerm.HermSt` before and after the pass of every clock;
* `fbf_runF`: (F-b) at every clock;
* `regF_runF`: QUZf's `RegF` at every clock `< N` from the register facts of `runF` (the filtered run's register
  is that of `wRunC`, `QPS6eIv.runF_F`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRD3P

open MBL ImbrieModel PX PX.PW PX.RS I1WRun I1OpStep I1OpRun QUZ PX.FC

variable {L : ℕ}

section Run
variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist} {fl : ℕ → GState L → GState L}

/-- The state a clock's births act on is the pass state up to its pending operators. -/
theorem zS_eq (hfl : QPS6eRun.ZeroFilter fl) (k : ℕ) :
    ∃ A : (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H fl k)).st.pend.idx → Op L,
      QPS6eLgR.ZS (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H fl k)) A ∧
      QPS6eIv.zS par W D ω o Y0 F0 H fl k =
        QPFRowRing.setPend (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H fl k)) A := by
  obtain ⟨A, hA, e⟩ := hfl k (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H fl k))
  exact ⟨A, hA, e⟩

/-- **`BareF` along the filtered run**, before and after each pass. -/
theorem bareF_runF (hfl : QPS6eRun.ZeroFilter fl) (h0 : BareF Y0.st) (k : ℕ) :
    BareF (QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y.st ∧
      BareF (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H fl k)).st := by
  induction k with
  | zero => exact ⟨h0, bareF_pass W.P _ _ _ h0⟩
  | succ k ih =>
    obtain ⟨A, hA, he⟩ := zS_eq (par := par) (W := W) (D := D) (ω := ω) (o := o) (Y0 := Y0) (F0 := F0)
      (H := H) hfl k
    have hz : BareF (QPS6eIv.zS par W D ω o Y0 F0 H fl k).st := by
      rw [he]
      exact fun j src hk => ih.2 j src hk
    have h : BareF (QPS6eIv.runF par W D ω o Y0 F0 H fl (k + 1)).Y.st := by
      rw [QPS6eIv.runF_succ]
      exact bareF_step W.P D _ hz
    exact ⟨h, bareF_pass W.P _ _ _ h⟩

/-- **Hermiticity along the filtered run**, before and after each pass. -/
theorem hermSt_runF (hfl : QPS6eRun.ZeroFilter fl) (h0 : I1WHerm.HermSt Y0.st) (k : ℕ) :
    I1WHerm.HermSt (QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y.st ∧
      I1WHerm.HermSt (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H fl k)).st := by
  induction k with
  | zero =>
    have h : I1WHerm.HermSt (QPS6eIv.runF par W D ω o Y0 F0 H fl 0).Y.st := h0
    exact ⟨h, GF.SP2.herm_cpassC W.P _ _ _ h (fun i => GF.SP2.splitT_herm_ord par _ h i)⟩
  | succ k ih =>
    obtain ⟨A, hA, he⟩ := zS_eq (par := par) (W := W) (D := D) (ω := ω) (o := o) (Y0 := Y0) (F0 := F0)
      (H := H) hfl k
    have hz : I1WHerm.HermSt (QPS6eIv.zS par W D ω o Y0 F0 H fl k).st := by
      rw [he]
      exact QPS6eLgR.herm_setPend hA ih.2
    have h1 : I1WHerm.HermSt (QPS6eIv.runF par W D ω o Y0 F0 H fl (k + 1)).Y.st := by
      rw [QPS6eIv.runF_succ]
      exact I1WHerm.herm_out _ hz
    exact ⟨h1, GF.SP2.herm_cpassC W.P _ _ _ h1 (fun i => GF.SP2.splitT_herm_ord par _ h1 i)⟩

/-- **(F-b) at the free sites along the filtered run.** -/
theorem fbf_runF (hfl : QPS6eRun.ZeroFilter fl) (h0 : I1VFrame.FBf Y0.st (cc F0)) (k : ℕ) :
    I1VFrame.FBf (QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y.st (QPS6eIv.runF par W D ω o Y0 F0 H fl k).F := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    obtain ⟨A, hA, he⟩ := zS_eq (par := par) (W := W) (D := D) (ω := ω) (o := o) (Y0 := Y0) (F0 := F0)
      (H := H) hfl k
    rw [QPS6eIv.runF_succ, he]
    exact I1VFrame.FBf_opStep W.P D _ (birthsAt H k) _ _ ih

/-- The register after the clock is the commit of the register before it. -/
theorem runF_F_succ (k : ℕ) : (QPS6eIv.runF par W D ω o Y0 F0 H fl (k + 1)).F =
    cc (commitBs (cfg W.par (QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y.st.k)
      (QPS6eIv.runF par W D ω o Y0 F0 H fl k).F (birthsAt H k)) := by
  rw [QPS6eIv.runF_succ]
  rfl

/-- **Register facts along the filtered run** (QUZi's `regF_run` at `runF`): from a Hermitian start with (F-b),
an empty start register, no table at the start, and per clock `k < N` T5's `ClockH`, disjoint stored cells after
the commits, and guards inside cells. -/
theorem regF_runF (hfl : QPS6eRun.ZeroFilter fl) (N : ℕ) (hH0 : I1WHerm.HermSt Y0.st)
    (hfb : I1VFrame.FBf Y0.st (cc F0)) (hc0 : (cc F0).cores = []) (hd0 : (cc F0).cells = [])
    (ht0 : ∀ j, ¬ (Y0.st.atom j).IsTable)
    (hC : ∀ k < N, I1TStep.ClockH (QPS6eIv.runF par W D ω o Y0 F0 H fl k).F (birthsAt H k))
    (hcells : ∀ k < N, (QPS6eIv.runF par W D ω o Y0 F0 H fl (k + 1)).F.cells.Pairwise
      (fun c c' => ¬ c.Meets c'))
    (hgc : ∀ k < N, ∀ Pc ∈ (QPS6eIv.runF par W D ω o Y0 F0 H fl k).F.cores, (clip L Pc.iv).Nonempty →
      ∃ c, clip L Pc.guard ⊆ (QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y.st.part.cell c) :
    ∀ k < N, QUZ.RegF (QPS6eIv.runF par W D ω o Y0 F0 H fl k) := by
  have hord : ∀ k ≤ N, PX.DT.RegOrd (QPS6eIv.runF par W D ω o Y0 F0 H fl k).F ∧
      QUGSep.TabBook (QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y.st
        (QPS6eIv.runF par W D ω o Y0 F0 H fl k).F ∧
      I1TAdm.StoredOK (QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y.st
        (QPS6eIv.runF par W D ω o Y0 F0 H fl k).F := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨?_, fun j K ρ hk => absurd ⟨K, ρ, hk⟩ (ht0 j), fun d hd => ?_⟩
      · show PX.DT.RegOrd (cc F0)
        unfold PX.DT.RegOrd
        rw [hc0]
        exact List.Pairwise.nil
      · have hd' : d ∈ (cc F0).cells := hd
        rw [hd0] at hd'
        exact absurd hd' List.not_mem_nil
    | succ k ih =>
      intro hk
      obtain ⟨ho, htb, -⟩ := ih (by omega)
      have hCk := hC k (by omega)
      obtain ⟨A, hA, he⟩ := zS_eq (par := par) (W := W) (D := D) (ω := ω) (o := o) (Y0 := Y0) (F0 := F0)
        (H := H) hfl k
      refine ⟨?_, ?_, ?_⟩
      · rw [runF_F_succ]
        exact PX.DT.regOrd_commitBs hCk ho
      · rw [QPS6eIv.runF_succ, he]
        have htb' : QUGSep.TabBook
            (QPFRowRing.setPend (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H fl k)) A).st
            (QPS6eIv.runF par W D ω o Y0 F0 H fl k).F :=
          fun j K ρ hk' => QUGSep.tabBook_wPassC_of _ htb j K ρ hk'
        exact QUGSep.tabBook_step W.P D _ _ _ (birthsAt H k) hCk (by
          have := hcells k (by omega)
          rwa [runF_F_succ] at this) htb'
      · rw [QPS6eIv.runF_succ, he]
        exact (I1TAdm.partOK_partOf (L := L) _ (by
          have := hcells k (by omega)
          rwa [runF_F_succ] at this)).2
  intro k hk
  obtain ⟨ho, htb, hst⟩ := hord k hk.le
  exact ⟨(hermSt_runF hfl hH0 k).1, fbf_runF hfl hfb k, (hC k hk).regDisj, ho, hgc k hk, (hC k hk).K3, htb, hst⟩

end Run

end QRD3P
