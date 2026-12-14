import imbrie.QUZp2Pass
import imbrie.QULeSupp
import imbrie.I1WRun
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.QUZsStep

/-! # QUZiForm · the zone invariant along the FORMAL run (`ZInv`, `DiagZ`, `J5Z`; block `QUZi` of D2)

Plan `imbrie/QU_PLAN_COLLAR.md` §4 C7, E2 item 1 ("`ZInv (K k)` of the local formal state"); log
`imbrie/QU_ZI_log.md`. QUZp2 left open: `DiagZ`, `J5Z` through the formal STEP (QUZs did them only inside
`ZC`). The formal step is the same `opStep` (`QULe.fZ_succ_st`), and QUZs's proofs of `dg_step`, `j5_step`
read only the fields `s`, `dg`, `j5` of `ZC`; `dgF_step`, `j5F_step` are those proofs with the three
fields as hypotheses (no gate, no frame). Then:

* **`zf_run`**: `ZInv`, `DiagZ`, `J5Z` at `K k` along `QPLR.fZ` (every clock `≤ N`), from the exact start,
  QUZp2's C7 (`zf_gpassF`, metadata `FormalMeta`) at the cellular interior of `K k`, and QUZs's `StepZ` at
  the formal intermediate state (the completed run's register). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZi

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1WRun I1OpStep I1OpRun QUZ
  QUZ.S

variable {L : ℕ}

section Step
variable (W : WPar) (D : Diag L) (c : PP.StepCfg) {V : Finset (Fin L)}
  {Zs : GState L} {F : PP.Reg} {bs : List (PP.Iv × PP.Iv × PP.Iv)}

/-- **`DiagZ` through the step**, from `ZInv`, `DiagZ` (QUZs's `dg_step` without the frame fields). -/
theorem dgF_step (hz : QUSv.ZInv V Zs.st) (hd : DiagZ V Zs.st) (hs : StepZ W.P c V Zs F bs) :
    DiagZ (QUSv.zoneStep V bs) (opStep W.P D c Zs F bs).1.st := by
  have hZV := QUSv.zoneStep_sub V bs
  rintro (j | τ) hj
  · have hsub := Zs.st.part.phys_subset_rebook (sPart L (cc (commitBs c F bs))) (Zs.st.atom j.1).book
    exact hd j.1 ((hsub.trans hj).trans hZV)
  · have hj' : (sPart L (cc (commitBs c F bs))).phys {sCell (cc (commitBs c F bs)) bs τ} ⊆
        QUSv.zoneStep V bs := hj
    rw [Partition.phys_singleton] at hj'
    have hV := guard_in_of_cell W c hs τ rfl hj'
    show ((stepData W.P D Zs (cc (commitBs c F bs)) bs).Ftab τ).IsDiag
    rw [ftab_eq_in W.P D Zs _ bs hz hs.gs hs.cellS τ hV]
    exact controlled_diag D (clip L (tB τ)) _ (I1VFrame.birthOp_herm W.P Zs hs.herm _ _)
      (flips_in W.P Zs bs hz hd hs.gs τ hV (hs.g4 τ hV))

/-- **`J5Z` through the step**, from `J5Z` (QUZs's `j5_step` without the frame fields). -/
theorem j5F_step (hj : J5Z V Zs.st) (hs : StepZ W.P c V Zs F bs) :
    J5Z (QUSv.zoneStep V bs) (opStep W.P D c Zs F bs).1.st := by
  have hZV := QUSv.zoneStep_sub V bs
  have hsub : ∀ K : Finset (Fin Zs.st.part.n),
      Zs.st.part.phys K ⊆ (sPart L (cc (commitBs c F bs))).phys
        (Zs.st.part.rebook (sPart L (cc (commitBs c F bs))) K) :=
    fun K => Zs.st.part.phys_subset_rebook _ K
  refine ⟨?_, ?_⟩
  · rintro (j | τ) src i hk hin hout
    · rcases i with i | q
      · exact I1MStep.commute_conj _ (bare_comm W D c hs j src hk)
          (hj.ord j.1 src i hk ((hsub _).trans (hin.trans hZV)) fun hs' => hout (hs'.trans (hsub _)))
      · exact I1MStep.commute_conj _ (bare_comm W D c hs j src hk)
          (hj.pend j.1 src q.1 hk ((hsub _).trans (hin.trans hZV))
            fun hs' => hout (hs'.trans (hsub _)))
    · change AtomKind.table _ _ = AtomKind.bare src at hk
      cases hk
  · rintro (j | τ) src q hk hin hout
    · exact I1MStep.commute_conj _ (bare_comm W D c hs j src hk)
        (hj.pend j.1 src q.1 hk ((hsub _).trans (hin.trans hZV)) fun hs' => hout (hs'.trans (hsub _)))
    · change AtomKind.table _ _ = AtomKind.bare src at hk
      cases hk

end Step

/-- The zone triple of the formal run. -/
structure ZF (Z : Finset (Fin L)) (X : State L) : Prop where
  s : QUSv.ZInv Z X
  dg : DiagZ Z X
  j5 : J5Z Z X

theorem ZF.anti {Z Z' : Finset (Fin L)} {X : State L} (h : ZF Z X) (hZ : Z' ⊆ Z) : ZF Z' X :=
  ⟨h.s.anti hZ, fun j hj => h.dg j (hj.trans hZ),
    ⟨fun j src i hk hi hout => h.j5.ord j src i hk (hi.trans hZ) hout,
      fun j src q hk hi hout => h.j5.pend j src q hk (hi.trans hZ) hout⟩⟩

section Run
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **The hypotheses of one clock of the formal zone run** (state `fZ k`, intermediate `gpassF (fZ k)`,
register of the completed run): C7's metadata at the cellular interior of `K k`, the pass zone, QUZs's
`StepZ` at `Km k`, the next zone. -/
structure ClockF (K Km : ℕ → Finset (Fin L)) (k : ℕ) : Prop where
  fm : FormalMeta (cellInt (K k) (QPLR.fZ W D Y0 F0 H k).st) (QPLR.fZ W D Y0 F0 H k)
  pass : Km k ⊆ zonePassR W.P (cellInt (K k) (QPLR.fZ W D Y0 F0 H k).st) (QPLR.fZ W D Y0 F0 H k)
  step : StepZ W.P (cfg W.par (PX.FC.wRunC par W D ω o Y0 F0 H k).Y.st.k) (Km k)
    (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H k)) (PX.FC.wRunC par W D ω o Y0 F0 H k).F (birthsAt H k)
  next : K (k + 1) ⊆ QUSv.zoneStep (Km k) (birthsAt H k)

/-- **The zone invariant along the formal run** (`QUZi.zf_run`): from `ZF (K 0)` at the start and the
clock hypotheses `ClockF`, `ZF (K k)` at every clock `k ≤ N` and `ZF (Km k)` after every formal pass. -/
theorem zf_run (hk1 : Y0.st.k = 1) (hs : H.Pairwise (fun β β' => β.k ≤ β'.k))
    (K Km : ℕ → Finset (Fin L)) (N : ℕ) (h0 : ZF (K 0) (QPLR.fZ W D Y0 F0 H 0).st)
    (hc : ∀ k < N, ClockF par W D ω o Y0 F0 H K Km k) :
    (∀ k ≤ N, ZF (K k) (QPLR.fZ W D Y0 F0 H k).st) ∧
      (∀ k < N, ZF (Km k) (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H k)).st) := by
  have hpass : ∀ k < N, ZF (K k) (QPLR.fZ W D Y0 F0 H k).st →
      ZF (Km k) (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H k)).st := fun k hk h => by
    have h' := h.anti (F.cellInt_sub (Z := K k) (X := (QPLR.fZ W D Y0 F0 H k).st))
    obtain ⟨a, b, c⟩ := zf_gpassF W.P h'.s h'.dg h'.j5 (hc k hk).fm (hc k hk).pass
    exact ⟨a, b, c⟩
  have hrun : ∀ k ≤ N, ZF (K k) (QPLR.fZ W D Y0 F0 H k).st := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      have hck := hc k (by omega)
      have hp := hpass k (by omega) (ih (by omega))
      have hz := QUSv.zinv_step_box W.P D (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H k))
        (QUExt.regC par W D ω o Y0 F0 H k) (birthsAt H k) hp.s subset_rfl hck.step.gs hck.step.cellS
      have hd := dgF_step W D _ hp.s hp.dg hck.step
      have hj := j5F_step W D _ hp.j5 hck.step
      rw [QULe.fZ_succ_st (par := par) (ω := ω) (o := o) hk1 hs k]
      exact (⟨hz, hd, hj⟩ : ZF _ _).anti hck.next
  exact ⟨hrun, fun k hk => hpass k hk (hrun k hk.le)⟩

end Run

end QUZi
