import imbrie.I1FTens
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.I1TStep
import imbrie.QUZpPass
import imbrie.QUZfStep

/-! # QUZfRun · the zone invariant and the frame support clauses along a completed run (worker QUZ)

Round of 2026-12-08 00:25. Plan: `imbrie/QU_PLAN_COLLAR.md` E1. Log: `imbrie/QU_Z_log.md` §5.

QUSv's `zinv_run` carries `QUSv.ZInv` along `FC.wRunC` from a per-clock PASS hypothesis (`ZPassC`). Here
the pass is a theorem (`QUZp.zinv_wPassC`), so the run carries the PAIR

    `QUSv.ZInv (K k) (x k).Y.st  ∧  QUZp.FrS (K k) (x k).Y.st (x k).F`

along ANY completed run `FC.wRunC par W D ω o Y0 F0 H` (any history, sample, rule; zones `K k` before the
pass of clock `k`, `Km k ⊆ K k` after it), from:

* the start (`ZInv`, `FrS` at `K 0`; a Hermitian start);
* per clock, the hypotheses of the pass in zone form OTHER than `ZInv` and `FrS` (`hpass`: metadata, the
  cells given up, the bare-buffer clause `lk`: see `QUZp.passZ_of`);
* per clock, the booking clauses `QUSv.GuardSepZ` at the value box `Km k`, T5's register clauses
  `ClockH`, the coarsening, the new cells being the guards, the register clauses after the commits;
* the next zone inside the zone after the step.

No `opIn`, no (BL)/(BS), no `AdmC`, no frame resolution.

* `FrS.anti`; **`zfrs_run`** (the pair at every clock `≤ N`); **`zfrs_pass`** (the pair after the pass of
  every clock `< N`, at the zone `Km k`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUZf

open ImbrieModel PX PX.PW PX.RS I1OpStep I1OpRun I1WRun I1FTens I1TStep QUZp PX.FC

variable {L : ℕ}

/-- The support-level frame clauses are weaker for a smaller zone. -/
theorem _root_.QUZp.FrS.anti {Z Z' : Finset (Fin L)} {X : State L} {F : PP.Reg} (h : FrS Z X F)
    (hZ : Z' ⊆ Z) : FrS Z' X F := by
  refine ⟨h.fa.anti hZ, h.herm, ?_, ?_, h.gcell, h.k3⟩
  · rintro Pc hPc ⟨c, hKc, hcZ⟩
    exact h.tabIn Pc hPc ⟨c, hKc, hcZ.trans hZ⟩
  · intro Pc hPc c hc
    exact Loc.mono (h.tabOut Pc hPc c hc)
      (Finset.union_subset_union subset_rfl (Finset.compl_subset_compl.2 hZ))

section Run
variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist}

/-- **One clock**: from the pair before the pass to the pair after the pass (zone `Km`) and after the
step (zone `zoneStep Km bs`). -/
theorem zfrs_clock (hH0 : I1WHerm.HermSt Y0.st) {K Km : Finset (Fin L)} (k : ℕ)
    (hf : FrS K (wRunC par W D ω o Y0 F0 H k).Y.st (wRunC par W D ω o Y0 F0 H k).F)
    (hKm : Km ⊆ K)
    (hpass : ∃ Oh, PassZ par W.P (wRunC par W D ω o Y0 F0 H k).Y.st
      (wRunC par W D ω o Y0 F0 H k).F (wRunC par W D ω o Y0 F0 H k).gt K Km Oh)
    (hgs : QUSv.GuardSepZ W.P (wPassC par W (wRunC par W D ω o Y0 F0 H k)) (birthsAt H k) Km)
    (hcell : ∀ τ : TIx L (birthsAt H k),
      (sPart L (QUExt.regC par W D ω o Y0 F0 H k)).cell
        (sCell (QUExt.regC par W D ω o Y0 F0 H k) (birthsAt H k) τ) = clip L (I1VCompose.tS τ))
    (hR : ClockH (wRunC par W D ω o Y0 F0 H k).F (birthsAt H k))
    (hco : ∀ c0, ∃ c', (wPassC par W (wRunC par W D ω o Y0 F0 H k)).st.part.cell c0 ⊆
      (sPart L (QUExt.regC par W D ω o Y0 F0 H k)).cell c')
    (hgc : ∀ Pc ∈ (QUExt.regC par W D ω o Y0 F0 H k).cores, (clip L Pc.iv).Nonempty →
      ∃ c', clip L Pc.guard ⊆ (sPart L (QUExt.regC par W D ω o Y0 F0 H k)).cell c')
    (hk3 : ∀ Pc ∈ (QUExt.regC par W D ω o Y0 F0 H k).cores, Pc.iv.Sub Pc.guard) :
    (QUSv.ZInv Km (wPassC par W (wRunC par W D ω o Y0 F0 H k)).st ∧
        FrS Km (wPassC par W (wRunC par W D ω o Y0 F0 H k)).st (wRunC par W D ω o Y0 F0 H k).F) ∧
      (QUSv.ZInv (QUSv.zoneStep Km (birthsAt H k)) (wRunC par W D ω o Y0 F0 H (k + 1)).Y.st ∧
        FrS (QUSv.zoneStep Km (birthsAt H k)) (wRunC par W D ω o Y0 F0 H (k + 1)).Y.st
          (wRunC par W D ω o Y0 F0 H (k + 1)).F) := by
  obtain ⟨Oh, hP⟩ := hpass
  have hzp : QUSv.ZInv Km (wPassC par W (wRunC par W D ω o Y0 F0 H k)).st := zinv_wPassC par W hP
  have hHp := (QUDRBirth.hermSt_wRunC (par := par) (W := W) (D := D) (ω := ω) (o := o) (F0 := F0)
    (H := H) hH0 k).2
  have hfp : FrS Km (wPassC par W (wRunC par W D ω o Y0 F0 H k)).st
      (wRunC par W D ω o Y0 F0 H k).F :=
    (frs_pass W.P _ _ _ hf hHp).anti hKm
  refine ⟨⟨hzp, hfp⟩, ?_, ?_⟩
  · exact QUSv.zinv_step_box W.P D (wPassC par W (wRunC par W D ω o Y0 F0 H k))
      (QUExt.regC par W D ω o Y0 F0 H k) (birthsAt H k) hzp subset_rfl hgs hcell
  · exact frs_step W D (cfg W.par (wRunC par W D ω o Y0 F0 H k).Y.st.k) hzp subset_rfl hgs hcell hR
      hco hgc hk3 hfp

/-- **The zone invariant and the frame support clauses at every clock of a completed run.** -/
theorem zfrs_run (hH0 : I1WHerm.HermSt Y0.st) (K Km : ℕ → Finset (Fin L)) (N : ℕ)
    (h0z : QUSv.ZInv (K 0) (wRunC par W D ω o Y0 F0 H 0).Y.st)
    (h0f : FrS (K 0) (wRunC par W D ω o Y0 F0 H 0).Y.st (wRunC par W D ω o Y0 F0 H 0).F)
    (hKm : ∀ k, Km k ⊆ K k)
    (hpass : ∀ k < N, QUSv.ZInv (K k) (wRunC par W D ω o Y0 F0 H k).Y.st →
      FrS (K k) (wRunC par W D ω o Y0 F0 H k).Y.st (wRunC par W D ω o Y0 F0 H k).F →
      ∃ Oh, PassZ par W.P (wRunC par W D ω o Y0 F0 H k).Y.st
        (wRunC par W D ω o Y0 F0 H k).F (wRunC par W D ω o Y0 F0 H k).gt (K k) (Km k) Oh)
    (hgs : ∀ k < N, QUSv.GuardSepZ W.P (wPassC par W (wRunC par W D ω o Y0 F0 H k)) (birthsAt H k)
      (Km k))
    (hcell : ∀ k < N, ∀ τ : TIx L (birthsAt H k),
      (sPart L (QUExt.regC par W D ω o Y0 F0 H k)).cell
        (sCell (QUExt.regC par W D ω o Y0 F0 H k) (birthsAt H k) τ) = clip L (I1VCompose.tS τ))
    (hR : ∀ k < N, ClockH (wRunC par W D ω o Y0 F0 H k).F (birthsAt H k))
    (hco : ∀ k < N, ∀ c0, ∃ c', (wPassC par W (wRunC par W D ω o Y0 F0 H k)).st.part.cell c0 ⊆
      (sPart L (QUExt.regC par W D ω o Y0 F0 H k)).cell c')
    (hgc : ∀ k < N, ∀ Pc ∈ (QUExt.regC par W D ω o Y0 F0 H k).cores, (clip L Pc.iv).Nonempty →
      ∃ c', clip L Pc.guard ⊆ (sPart L (QUExt.regC par W D ω o Y0 F0 H k)).cell c')
    (hk3 : ∀ k < N, ∀ Pc ∈ (QUExt.regC par W D ω o Y0 F0 H k).cores, Pc.iv.Sub Pc.guard)
    (hnext : ∀ k < N, K (k + 1) ⊆ QUSv.zoneStep (Km k) (birthsAt H k)) :
    ∀ k ≤ N, QUSv.ZInv (K k) (wRunC par W D ω o Y0 F0 H k).Y.st ∧
      FrS (K k) (wRunC par W D ω o Y0 F0 H k).Y.st (wRunC par W D ω o Y0 F0 H k).F := by
  intro k
  induction k with
  | zero => intro _; exact ⟨h0z, h0f⟩
  | succ k ih =>
    intro hk
    obtain ⟨hz, hf⟩ := ih (by omega)
    have hlt : k < N := by omega
    obtain ⟨-, hz', hf'⟩ := zfrs_clock hH0 k hf (hKm k) (hpass k hlt hz hf) (hgs k hlt)
      (hcell k hlt) (hR k hlt) (hco k hlt) (hgc k hlt) (hk3 k hlt)
    exact ⟨hz'.anti (hnext k hlt), hf'.anti (hnext k hlt)⟩

/-- **The pair after the pass of every clock `< N`**, at the zone `Km k`. -/
theorem zfrs_pass (hH0 : I1WHerm.HermSt Y0.st) (K Km : ℕ → Finset (Fin L)) (N : ℕ)
    (h0z : QUSv.ZInv (K 0) (wRunC par W D ω o Y0 F0 H 0).Y.st)
    (h0f : FrS (K 0) (wRunC par W D ω o Y0 F0 H 0).Y.st (wRunC par W D ω o Y0 F0 H 0).F)
    (hKm : ∀ k, Km k ⊆ K k)
    (hpass : ∀ k < N, QUSv.ZInv (K k) (wRunC par W D ω o Y0 F0 H k).Y.st →
      FrS (K k) (wRunC par W D ω o Y0 F0 H k).Y.st (wRunC par W D ω o Y0 F0 H k).F →
      ∃ Oh, PassZ par W.P (wRunC par W D ω o Y0 F0 H k).Y.st
        (wRunC par W D ω o Y0 F0 H k).F (wRunC par W D ω o Y0 F0 H k).gt (K k) (Km k) Oh)
    (hgs : ∀ k < N, QUSv.GuardSepZ W.P (wPassC par W (wRunC par W D ω o Y0 F0 H k)) (birthsAt H k)
      (Km k))
    (hcell : ∀ k < N, ∀ τ : TIx L (birthsAt H k),
      (sPart L (QUExt.regC par W D ω o Y0 F0 H k)).cell
        (sCell (QUExt.regC par W D ω o Y0 F0 H k) (birthsAt H k) τ) = clip L (I1VCompose.tS τ))
    (hR : ∀ k < N, ClockH (wRunC par W D ω o Y0 F0 H k).F (birthsAt H k))
    (hco : ∀ k < N, ∀ c0, ∃ c', (wPassC par W (wRunC par W D ω o Y0 F0 H k)).st.part.cell c0 ⊆
      (sPart L (QUExt.regC par W D ω o Y0 F0 H k)).cell c')
    (hgc : ∀ k < N, ∀ Pc ∈ (QUExt.regC par W D ω o Y0 F0 H k).cores, (clip L Pc.iv).Nonempty →
      ∃ c', clip L Pc.guard ⊆ (sPart L (QUExt.regC par W D ω o Y0 F0 H k)).cell c')
    (hk3 : ∀ k < N, ∀ Pc ∈ (QUExt.regC par W D ω o Y0 F0 H k).cores, Pc.iv.Sub Pc.guard)
    (hnext : ∀ k < N, K (k + 1) ⊆ QUSv.zoneStep (Km k) (birthsAt H k)) :
    ∀ k < N, QUSv.ZInv (Km k) (wPassC par W (wRunC par W D ω o Y0 F0 H k)).st ∧
      FrS (Km k) (wPassC par W (wRunC par W D ω o Y0 F0 H k)).st
        (wRunC par W D ω o Y0 F0 H k).F := by
  intro k hlt
  obtain ⟨hz, hf⟩ := zfrs_run hH0 K Km N h0z h0f hKm hpass hgs hcell hR hco hgc hk3 hnext k
    (by omega)
  exact (zfrs_clock hH0 k hf (hKm k) (hpass k hlt hz hf) (hgs k hlt) (hcell k hlt) (hR k hlt)
    (hco k hlt) (hgc k hlt) (hk3 k hlt)).1

end Run

end QUZf
