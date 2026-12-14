import imbrie.QRLEFactsZoneAsmPass
import imbrie.QUZiForm
import imbrie.QUZfExact
import imbrie.QUZfRun
import imbrie.QUZp2Pass
import imbrie.QUZpSplit
import imbrie.I1TCover
import imbrie.I1WRun
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1TStep

/-! # QRLEFactsZoneAsmRun · the joint zone induction along any completed run

`zj_clock`: one clock of `FC.wRunC` (pass in zone form with `PassS`, then the step) from the triple `ZJ` at the
zone before the pass; `zj_run`: the triple at every clock `≤ N` and `ZInv` after every pass `≤ N`, from the
start and per-clock hypotheses. The start `zj_start` is exact. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QRLE
open QUZp

open ImbrieModel PX PX.PW PX.RS I1TCover I1WRun I1OpStep I1OpRun I1TStep PX.FC

variable {L : ℕ}

theorem j5Z_anti {Z Z' : Finset (Fin L)} {X : State L} (h : QUZ.J5Z Z X) (hZ : Z' ⊆ Z) :
    QUZ.J5Z Z' X :=
  ⟨fun j src i hk hi hout => h.ord j src i hk (hi.trans hZ) hout,
    fun j src q hk hi hout => h.pend j src q hk (hi.trans hZ) hout⟩

theorem ZJ.anti {Z Z' : Finset (Fin L)} {x : WSt L} (h : ZJ Z x) (hZ : Z' ⊆ Z) : ZJ Z' x :=
  ⟨h.z.anti hZ, h.f.anti hZ,
    ⟨fun j src i hk hi hout => h.j5.ord j src i hk (hi.trans hZ) hout,
      fun j src q hk hi hout => h.j5.pend j src q hk (hi.trans hZ) hout⟩⟩

section Run
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **One clock of the joint induction**: the triple at `R` before the pass of clock `k`, the pass data
`PassS` towards `M`, (J5) after the pass and the step hypotheses at the value box `V ⊆ M` give `ZInv M`
after the pass and the triple at `zoneStep V bs` after the step. -/
theorem zj_clock (hH0 : I1WHerm.HermSt Y0.st) (hb0 : QUZ.BareF Y0.st) (k : ℕ)
    {R M V : Finset (Fin L)} (hzj : ZJ R (wRunC par W D ω o Y0 F0 H k)) (hMR : M ⊆ R) (hVM : V ⊆ M)
    {Oh : Finset (Fin (wRunC par W D ω o Y0 F0 H k).Y.st.part.n)}
    (hP : PassS W.P (wRunC par W D ω o Y0 F0 H k).Y.st
      (I1WTRun.compPrimT par W.P (wRunC par W D ω o Y0 F0 H k).F (wRunC par W D ω o Y0 F0 H k).gt
        (wRunC par W D ω o Y0 F0 H k).Y.st) R M Oh)
    (hj5p : QUZ.J5Z M (wPassC par W (wRunC par W D ω o Y0 F0 H k)).st)
    (hgs : QUSv.GuardSepZ W.P (wPassC par W (wRunC par W D ω o Y0 F0 H k)) (birthsAt H k) V)
    (hcell : ∀ τ : TIx L (birthsAt H k),
      (sPart L (QUExt.regC par W D ω o Y0 F0 H k)).cell
        (sCell (QUExt.regC par W D ω o Y0 F0 H k) (birthsAt H k) τ) = clip L (I1VCompose.tS τ))
    (hR : ClockH (wRunC par W D ω o Y0 F0 H k).F (birthsAt H k))
    (hco : ∀ c0, ∃ c', (wPassC par W (wRunC par W D ω o Y0 F0 H k)).st.part.cell c0 ⊆
      (sPart L (QUExt.regC par W D ω o Y0 F0 H k)).cell c')
    (hgc : ∀ Pc ∈ (QUExt.regC par W D ω o Y0 F0 H k).cores, (clip L Pc.iv).Nonempty →
      ∃ c', clip L Pc.guard ⊆ (sPart L (QUExt.regC par W D ω o Y0 F0 H k)).cell c')
    (hk3 : ∀ Pc ∈ (QUExt.regC par W D ω o Y0 F0 H k).cores, Pc.iv.Sub Pc.guard)
    (hg4 : ∀ τ : TIx L (birthsAt H k), clip L (I1VCompose.tS τ) ⊆ V →
      ∀ q, AsgPend W.P (wPassC par W (wRunC par W D ω o Y0 F0 H k)) (tC τ) q →
        (wPassC par W (wRunC par W D ω o Y0 F0 H k)).st.part.phys
          ((wPassC par W (wRunC par W D ω o Y0 F0 H k)).st.pend.entry q).base ⊆ clip L (tB τ)) :
    QUSv.ZInv M (wPassC par W (wRunC par W D ω o Y0 F0 H k)).st ∧
      ZJ (QUSv.zoneStep V (birthsAt H k)) (wRunC par W D ω o Y0 F0 H (k + 1)) := by
  have hzp : QUSv.ZInv M (wPassC par W (wRunC par W D ω o Y0 F0 H k)).st := zinv_wPassS par W hP
  have hHp := (QUDRBirth.hermSt_wRunC (par := par) (W := W) (D := D) (ω := ω) (o := o) (F0 := F0)
    (H := H) hH0 k).2
  have hfp : QUZp.FrS M (wPassC par W (wRunC par W D ω o Y0 F0 H k)).st
      (wRunC par W D ω o Y0 F0 H k).F :=
    (QUZf.frs_pass W.P _ _ _ hzj.f hHp).anti hMR
  have hbp := (QUZ.bareF_wRunC par W D ω o Y0 F0 H hb0 k).2
  have hs : QUZ.StepZ W.P (cfg W.par (wRunC par W D ω o Y0 F0 H k).Y.st.k) V
      (wPassC par W (wRunC par W D ω o Y0 F0 H k)) (wRunC par W D ω o Y0 F0 H k).F (birthsAt H k) :=
    ⟨hR, hgs, hcell, hHp, hbp, hg4⟩
  refine ⟨hzp, ?_, ?_, ?_⟩
  · exact QUSv.zinv_step_box W.P D (wPassC par W (wRunC par W D ω o Y0 F0 H k))
      (QUExt.regC par W D ω o Y0 F0 H k) (birthsAt H k) hzp hVM hgs hcell
  · exact QUZf.frs_step W D (cfg W.par (wRunC par W D ω o Y0 F0 H k).Y.st.k) hzp hVM hgs hcell hR
      hco hgc hk3 hfp
  · exact QUZi.j5F_step W D _ (j5Z_anti hj5p hVM) hs

/-- **The joint induction**: the triple at `R k` for every clock `k ≤ N` and `ZInv (M k)` after every
pass `k ≤ N`. Pass-level hypotheses are asked for `k ≤ N`, step-level ones for `k < N`. -/
theorem zj_run (hH0 : I1WHerm.HermSt Y0.st) (hb0 : QUZ.BareF Y0.st) (R M V : ℕ → Finset (Fin L)) (N : ℕ)
    (h0 : ZJ (R 0) (wRunC par W D ω o Y0 F0 H 0))
    (hMR : ∀ k ≤ N, M k ⊆ R k) (hVM : ∀ k < N, V k ⊆ M k)
    (hpass : ∀ k ≤ N, ZJ (R k) (wRunC par W D ω o Y0 F0 H k) →
      ∃ Oh, PassS W.P (wRunC par W D ω o Y0 F0 H k).Y.st
        (I1WTRun.compPrimT par W.P (wRunC par W D ω o Y0 F0 H k).F (wRunC par W D ω o Y0 F0 H k).gt
          (wRunC par W D ω o Y0 F0 H k).Y.st) (R k) (M k) Oh)
    (hj5 : ∀ k < N, ZJ (R k) (wRunC par W D ω o Y0 F0 H k) →
      QUZ.J5Z (M k) (wPassC par W (wRunC par W D ω o Y0 F0 H k)).st)
    (hgs : ∀ k < N, QUSv.GuardSepZ W.P (wPassC par W (wRunC par W D ω o Y0 F0 H k)) (birthsAt H k) (V k))
    (hcell : ∀ k < N, ∀ τ : TIx L (birthsAt H k),
      (sPart L (QUExt.regC par W D ω o Y0 F0 H k)).cell
        (sCell (QUExt.regC par W D ω o Y0 F0 H k) (birthsAt H k) τ) = clip L (I1VCompose.tS τ))
    (hR : ∀ k < N, ClockH (wRunC par W D ω o Y0 F0 H k).F (birthsAt H k))
    (hco : ∀ k < N, ∀ c0, ∃ c', (wPassC par W (wRunC par W D ω o Y0 F0 H k)).st.part.cell c0 ⊆
      (sPart L (QUExt.regC par W D ω o Y0 F0 H k)).cell c')
    (hgc : ∀ k < N, ∀ Pc ∈ (QUExt.regC par W D ω o Y0 F0 H k).cores, (clip L Pc.iv).Nonempty →
      ∃ c', clip L Pc.guard ⊆ (sPart L (QUExt.regC par W D ω o Y0 F0 H k)).cell c')
    (hk3 : ∀ k < N, ∀ Pc ∈ (QUExt.regC par W D ω o Y0 F0 H k).cores, Pc.iv.Sub Pc.guard)
    (hg4 : ∀ k < N, ∀ τ : TIx L (birthsAt H k), clip L (I1VCompose.tS τ) ⊆ V k →
      ∀ q, AsgPend W.P (wPassC par W (wRunC par W D ω o Y0 F0 H k)) (tC τ) q →
        (wPassC par W (wRunC par W D ω o Y0 F0 H k)).st.part.phys
          ((wPassC par W (wRunC par W D ω o Y0 F0 H k)).st.pend.entry q).base ⊆ clip L (tB τ))
    (hnext : ∀ k < N, R (k + 1) ⊆ QUSv.zoneStep (V k) (birthsAt H k)) :
    (∀ k ≤ N, ZJ (R k) (wRunC par W D ω o Y0 F0 H k)) ∧
      ∀ k ≤ N, QUSv.ZInv (M k) (wPassC par W (wRunC par W D ω o Y0 F0 H k)).st := by
  have hrun : ∀ k ≤ N, ZJ (R k) (wRunC par W D ω o Y0 F0 H k) := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      have hlt : k < N := by omega
      have hz := ih (by omega)
      obtain ⟨Oh, hP⟩ := hpass k (by omega) hz
      exact (zj_clock par W D ω o Y0 F0 H hH0 hb0 k hz (hMR k (by omega)) (hVM k hlt) hP (hj5 k hlt hz)
        (hgs k hlt) (hcell k hlt) (hR k hlt) (hco k hlt) (hgc k hlt) (hk3 k hlt) (hg4 k hlt)).2.anti
        (hnext k hlt)
  refine ⟨hrun, fun k hk => ?_⟩
  have hz := hrun k hk
  obtain ⟨Oh, hP⟩ := hpass k hk hz
  exact zinv_wPassS par W hP

end Run

/-! ## The start -/

/-- **The triple at an exact start**, at every zone (the canonical start `fstartY`). -/
theorem zj_start {x : WSt L} (h0 : PX.GF.StartS x.Y) (hF : x.F.cores = [])
    (Z : Finset (Fin L)) : ZJ Z x := by
  have hreg : ∀ Pc, Pc ∉ regIn (L := L) x.F := fun Pc hPc => by
    have := (mem_regIn.mp hPc).1
    rw [hF] at this
    exact List.not_mem_nil this
  refine ⟨QUSv.ZInv.of_exact h0.s (fun j ht => absurd ht (h0.notab j)) Z,
    QUZp.FrS.of_exact h0.FA h0.herm (fun Pc hPc => absurd hPc (hreg Pc))
      (fun Pc hPc => by rw [hF] at hPc; exact absurd hPc List.not_mem_nil)
      (fun Pc hPc => by rw [hF] at hPc; exact absurd hPc List.not_mem_nil) Z,
    ⟨fun j src i hk _ hn => h0.s.j5o j src i hk hn, fun j src q hk _ hn => h0.s.j5p j src q hk hn⟩⟩

/-- `BareF` at an exact start. -/
theorem bareF_of_startS {Y0 : GState L} (h0 : PX.GF.StartS Y0) : QUZ.BareF Y0.st :=
  fun j src hk => ⟨h0.s.diag j, (h0.s.bare j src hk).1, (h0.s.bare j src hk).2⟩

end QRLE
