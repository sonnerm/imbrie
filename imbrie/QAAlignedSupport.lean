import imbrie.QAEncoderDirect
import imbrie.QAEncoderProtectedFrameRead
import imbrie.QAGaugeRosterND

/-! # Exact supports on the actual row and on its phase conjugate -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL PX PX.PW
namespace QAAligned

variable {L : ℕ} {ρ : QPFRow.FormalRow} {x y : ρ.κ → ℝ}

structure Checked (ρ : QPFRow.FormalRow) (y : ρ.κ → ℝ) (R : QUO2aRun.Prov ρ.L) : Prop where
  before : ∀ j ≤ ρ.clock, QUSv.ZInv Finset.univ (QPFRow.runG ρ R (fun _ _ => false) y j).Y.st
  after : ∀ j < ρ.clock, QUSv.ZInv Finset.univ
    (FC.wPassC ρ.par' (QPFRow.W ρ y) (QPFRow.runG ρ R (fun _ _ => false) y j)).st

theorem checked_own (h : QRD7.LocRunHypG ρ x) : Checked ρ x (QPFRow.ownG ρ x) := by
  have ht := QUGCdRun.h1_wRunC (par := ρ.par') (W := QPFRow.W ρ x) (D := ρ.F.D ρ.L)
    (ω := ρ.emb x) (o := 0) (F0 := I1Geom.reg0) (H := ρ.hist) h.1 rfl ρ.clock h.2
  constructor
  · intro j hj
    rw [QPFRow.runG_own]
    exact QUSv.ZInv.of_exact (ht j hj).1.1.s (ht j hj).1.2 _
  intro j hj
  rw [QPFRow.runG_own]
  have hc := h.2 j hj
  obtain ⟨hR,hT⟩ := (ht j hj.le).1
  let a := FC.wRunC ρ.par' (QPFRow.W ρ x) (ρ.F.D ρ.L) (ρ.emb x) 0 (QPFRow.start ρ x) I1Geom.reg0 ρ.hist j
  have hπ := GF.SP2.primOK_TC ρ.par' (QPFRow.W ρ x).P a.gt hR.s.passSupp hR.FA hR.herm hR.x2
    hc.gcell hc.reg.K3 hc.diag
  exact QUSv.ZInv.of_exact (GF.SP2.sinv_cpassC _ _ _ _ hπ hR.s) (QUDRSupp.tabSupp_cpassC _ _ _ _ hT) _

open Finset
theorem checked_shift {Y Z : GState L} {Ψ : QPGauge.Phase (Config L)} (hf : QPGauge.Factorised Y.st.part Ψ)
    (he : QUP3.PRel Ψ Y Z) (h : QUSv.ZInv univ Y.st) : QUSv.ZInv univ Z.st := by
  obtain ⟨gs,U,rfl,-⟩ := he
  have ho := fun i => QAProtected.Prices.booked_support hf _ (h.ordIn i (subset_univ _))
  have hp := fun i => QAProtected.Prices.booked_support hf _ (h.pendIn i (subset_univ _))
  have ha := fun i => QAProtected.Prices.booked_support hf _ (h.atomIn i (subset_univ _))
  exact ⟨fun i => (ho i).mono subset_union_left, fun i _ => ho i,
    fun i => (hp i).mono subset_union_left, fun i _ => hp i,
    fun i => (ha i).mono subset_union_left, fun i _ => ha i⟩

theorem checked_other (hy : QRD7.LocRunHypG ρ y)
    (hr : ∀ k ≤ ρ.clock, ∃ Ψ, QPD7.GRelF Ψ (QRD7.runAG ρ y k) ((pair ρ x y).rB k)) :
    Checked ρ y (pair ρ x y).R1 := by
  constructor
  · intro k hk
    obtain ⟨Ψ,hΨ⟩ := hr k hk
    exact checked_shift hΨ.2.1 hΨ.1.1 ((checked_own hy).before k hk)
  intro k hk
  obtain ⟨Ψ,hΨ⟩ := hr k hk.le
  exact checked_shift (Y := FC.wPassC ρ.par' (QPFRow.W ρ y) (QRD7.runAG ρ y k)) hΨ.2.1
    (QUP3.pass_rel ρ.par' (QPFRow.W ρ y) hΨ.1) ((checked_own hy).after k hk)

variable {R : QUO2aRun.Prov ρ.L}

theorem Checked.split (h : Checked ρ y R) {j : ℕ} (hj : j < ρ.clock) (V : Finset (Fin ρ.L)) :
    QAGauge.SplitNear V ρ.par' (QPFRow.W ρ y) (QPFRow.runG ρ R (fun _ _ => false) y j) := by
  intro i hi
  exact ((h.after j hj).atomIn (.inr ⟨i,hi⟩) (subset_univ _)).mono subset_union_left

theorem Checked.tabs (h : Checked ρ y R) (hr : QFInrRegDef.RowRegII ρ y ρ.clock)
    (hy : QRD7.LocRunHypG ρ y) {k : ℕ} (hk : k ≤ ρ.clock) (V : Finset (Fin ρ.L)) :
    let w := QPFRow.runG ρ R (fun _ _ => false) y k
    QAGauge.TabZone V w.Y.st w.F := by
  induction k with
  | zero => exact (QAGauge.ZoneND.start _ _ _ _ _ _).tabs
  | succ k ih =>
    have hg := QAGauge.row_stepGeo hr hy R (fun _ _ => false) hk
    let w := QPFRow.runG ρ R (fun _ _ => false) y k
    have ht : QAGauge.TabZone V (FC.wPassC ρ.par' (QPFRow.W ρ y) w).st w.F :=
      (ih (Nat.le_of_succ_le hk)).pass (QPFRow.W ρ y).P _ _
    exact ht.step (ρ.F.D ρ.L) hg.reg hg.refines hg.cell (fun _ => false)
      ((h.before (k+1) hk).anti (subset_univ _))

end QAAligned
