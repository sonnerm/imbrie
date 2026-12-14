import imbrie.QRLEFactsZoneAsmRun
import imbrie.QUZiForm
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1TStep
import imbrie.I1WRun

/-! # QFGeoZQRun · the joint zone induction carrying `ZJ ∧ DiagZ` (geo, QA workflow, task geo-r1-zq)

New file; no existing file edited. Plumbing: `QRLE.zj_clock` / `QRLE.zj_run` with the extra invariant
`QUZ.DiagZ` (atoms booked inside the zone are diagonal), as needed for the operator half
`QFGeoFrz.HLFZoneJ5PassGDStmt` (J5 and `DiagZ` through the completed pass).

* `diagZ_anti`: `DiagZ` is antitone in the zone.
* `zj_clockD`: `QRLE.zj_clock` plus `DiagZ` through the step (`QUZi.dgF_step` from `ZInv V`, `DiagZ V`, `StepZ`).
* `zj_runD`: `QRLE.zj_run` with the pass hypothesis `ZJ ∧ DiagZ → J5Z ∧ DiagZ` and the conclusion also
  giving `DiagZ (R k)`.

[Lean] statements are copies of `QRLEFactsZoneAsmRun` with the `DiagZ` clauses added. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QFGeoZQRun


open ImbrieModel PX PX.PW PX.RS I1WRun I1OpStep I1OpRun I1TStep PX.FC

variable {L : ℕ}

/-- `DiagZ` is antitone in the zone. -/
theorem diagZ_anti {Z Z' : Finset (Fin L)} {X : State L} (h : QUZ.DiagZ Z X) (hZ : Z' ⊆ Z) :
    QUZ.DiagZ Z' X := fun j hj => h j (hj.trans hZ)

section Run
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **One clock of the joint induction with `DiagZ`**: as `QRLE.zj_clock`, with `DiagZ M` after the pass as an
extra hypothesis; the conclusion also gives `DiagZ` at `zoneStep V bs` after the step. -/
theorem zj_clockD (hH0 : I1WHerm.HermSt Y0.st) (hb0 : QUZ.BareF Y0.st) (k : ℕ)
    {R M V : Finset (Fin L)} (hzj : QRLE.ZJ R (wRunC par W D ω o Y0 F0 H k)) (hMR : M ⊆ R) (hVM : V ⊆ M)
    {Oh : Finset (Fin (wRunC par W D ω o Y0 F0 H k).Y.st.part.n)}
    (hP : QRLE.PassS W.P (wRunC par W D ω o Y0 F0 H k).Y.st
      (I1WTRun.compPrimT par W.P (wRunC par W D ω o Y0 F0 H k).F (wRunC par W D ω o Y0 F0 H k).gt
        (wRunC par W D ω o Y0 F0 H k).Y.st) R M Oh)
    (hj5p : QUZ.J5Z M (wPassC par W (wRunC par W D ω o Y0 F0 H k)).st)
    (hdp : QUZ.DiagZ M (wPassC par W (wRunC par W D ω o Y0 F0 H k)).st)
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
      QRLE.ZJ (QUSv.zoneStep V (birthsAt H k)) (wRunC par W D ω o Y0 F0 H (k + 1)) ∧
      QUZ.DiagZ (QUSv.zoneStep V (birthsAt H k)) (wRunC par W D ω o Y0 F0 H (k + 1)).Y.st := by
  obtain ⟨hzp, hz'⟩ := QRLE.zj_clock par W D ω o Y0 F0 H hH0 hb0 k hzj hMR hVM hP hj5p hgs hcell hR hco
    hgc hk3 hg4
  refine ⟨hzp, hz', ?_⟩
  have hHp := (QUDRBirth.hermSt_wRunC (par := par) (W := W) (D := D) (ω := ω) (o := o) (F0 := F0)
    (H := H) hH0 k).2
  have hbp := (QUZ.bareF_wRunC par W D ω o Y0 F0 H hb0 k).2
  have hs : QUZ.StepZ W.P (PX.RS.cfg W.par (wRunC par W D ω o Y0 F0 H k).Y.st.k) V
      (wPassC par W (wRunC par W D ω o Y0 F0 H k)) (wRunC par W D ω o Y0 F0 H k).F (birthsAt H k) :=
    ⟨hR, hgs, hcell, hHp, hbp, hg4⟩
  -- (`cfg` of the run files is `PX.RS.cfg`)
  have hd := QUZi.dgF_step W D _ (hzp.anti hVM) (diagZ_anti hdp hVM) hs
  exact hd

/-- **The joint induction with `DiagZ`**: `ZJ (R k)` and `DiagZ (R k)` at every clock `k ≤ N`, `ZInv (M k)` after
every pass `k ≤ N`. The (J5)-through-the-pass hypothesis `hj5` also takes `DiagZ (R k)` and gives
`DiagZ (M k)` after the pass; `DiagZ (R 0)` at the start is `hd0`. -/
theorem zj_runD (hH0 : I1WHerm.HermSt Y0.st) (hb0 : QUZ.BareF Y0.st) (R M V : ℕ → Finset (Fin L)) (N : ℕ)
    (h0 : QRLE.ZJ (R 0) (wRunC par W D ω o Y0 F0 H 0))
    (hd0 : QUZ.DiagZ (R 0) (wRunC par W D ω o Y0 F0 H 0).Y.st)
    (hMR : ∀ k ≤ N, M k ⊆ R k) (hVM : ∀ k < N, V k ⊆ M k)
    (hpass : ∀ k ≤ N, QRLE.ZJ (R k) (wRunC par W D ω o Y0 F0 H k) →
      ∃ Oh, QRLE.PassS W.P (wRunC par W D ω o Y0 F0 H k).Y.st
        (I1WTRun.compPrimT par W.P (wRunC par W D ω o Y0 F0 H k).F (wRunC par W D ω o Y0 F0 H k).gt
          (wRunC par W D ω o Y0 F0 H k).Y.st) (R k) (M k) Oh)
    (hj5 : ∀ k < N, QRLE.ZJ (R k) (wRunC par W D ω o Y0 F0 H k) →
      QUZ.DiagZ (R k) (wRunC par W D ω o Y0 F0 H k).Y.st →
      QUZ.J5Z (M k) (wPassC par W (wRunC par W D ω o Y0 F0 H k)).st ∧
        QUZ.DiagZ (M k) (wPassC par W (wRunC par W D ω o Y0 F0 H k)).st)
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
    (∀ k ≤ N, QRLE.ZJ (R k) (wRunC par W D ω o Y0 F0 H k)) ∧
      (∀ k ≤ N, QUZ.DiagZ (R k) (wRunC par W D ω o Y0 F0 H k).Y.st) ∧
      ∀ k ≤ N, QUSv.ZInv (M k) (wPassC par W (wRunC par W D ω o Y0 F0 H k)).st := by
  have hrun : ∀ k ≤ N, QRLE.ZJ (R k) (wRunC par W D ω o Y0 F0 H k) ∧
      QUZ.DiagZ (R k) (wRunC par W D ω o Y0 F0 H k).Y.st := by
    intro k
    induction k with
    | zero => intro _; exact ⟨h0, hd0⟩
    | succ k ih =>
      intro hk
      have hlt : k < N := by omega
      obtain ⟨hz, hd⟩ := ih (by omega)
      obtain ⟨Oh, hP⟩ := hpass k (by omega) hz
      obtain ⟨hj5', hdp⟩ := hj5 k hlt hz hd
      obtain ⟨-, hz', hd'⟩ := zj_clockD par W D ω o Y0 F0 H hH0 hb0 k hz (hMR k (by omega)) (hVM k hlt) hP
        hj5' hdp (hgs k hlt) (hcell k hlt) (hR k hlt) (hco k hlt) (hgc k hlt) (hk3 k hlt) (hg4 k hlt)
      exact ⟨hz'.anti (hnext k hlt), diagZ_anti hd' (hnext k hlt)⟩
  refine ⟨fun k hk => (hrun k hk).1, fun k hk => (hrun k hk).2, fun k hk => ?_⟩
  obtain ⟨Oh, hP⟩ := hpass k hk (hrun k hk).1
  exact QRLE.zinv_wPassS par W hP

end Run

end QFGeoZQRun
