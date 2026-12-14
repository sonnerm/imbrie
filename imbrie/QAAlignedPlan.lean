import imbrie.QAAlignedSupport
import imbrie.QAAlignedRegion
import imbrie.QAEncoderDirectTrack
import imbrie.QAGaugeGuardRun
import imbrie.QAGaugeGuardStep

/-! # Accounting for marked shifts with variable providers -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL PX
namespace QAAligned

variable {o : QPBXTCCertP.OwnW} {j : ℕ}

section Row
variable {ρ : QPFRow.FormalRow} {x y : ρ.κ → ℝ} {G : Finset (Fin ρ.L)} {K V : ℕ → Finset (Fin ρ.L)}
  {Q : Finset ℤ} {z z' : QPT2Cat.crd Q → ℝ}

abbrev roster (ρ : QPFRow.FormalRow) (x y : ρ.κ → ℝ) (V : ℕ → Finset (Fin ρ.L))
    (G : Finset (Fin ρ.L)) (o : QPBXTCCertP.OwnW) : QAGauge.Track.Chosen (pair ρ x y) :=
  fun j => QAGauge.Track.chooseAt G (V j) o j

abbrev marks (ρ : QPFRow.FormalRow) (x y : ρ.κ → ℝ) (G : Finset (Fin ρ.L)) (o : QPBXTCCertP.OwnW)
    {Q : Finset ℤ} (z z' : QPT2Cat.crd Q → ℝ) :=
  QAGauge.Track.atStart ((pair ρ x y).rA 0).Y G o z z'

theorem plan_run (hR : QFInrRegDef.RowRegII ρ x ρ.clock) (hx : QRD7.LocRunHypG ρ x)
    (hz : Region ρ x (QPFRow.ownG ρ x) K V)
    (ho : QAGauge.Track.Scope ρ.hist ρ.clock o) (hj : j ≤ ρ.clock) :
    QAGauge.Track.PlanInv G (K j) o j
      (QAGauge.Track.pre (pair ρ x y) (roster ρ x y V G o) (marks ρ x y G o z z') j)
      ((pair ρ x y).rA j).F := by
  induction j with
  | zero => exact QAGauge.Track.PlanInv.start x y Q z z' G (K 0) o
  | succ j ih =>
    have hg := QAGauge.row_stepGeo hR hx (QPFRow.ownG ρ x) (fun _ _ => false) hj
    let T := pair ρ x y
    have hm := (ih (Nat.le_of_succ_le hj)).pass (hz.sub j hj) T.W.P (T.πA j)
      (I1JPass.IsLongF T.W.P (T.rA j).Y.st)
    exact hm.step hg.reg (ho.crossing j ρ.L) (hz.asg j hj) hg.cell (hz.step j hj) (T.cnj j) (T.tA j)

theorem controls {C θ0 β' : ℝ} {K : Count.Consts}
    (hR : QFInrRegDef.RowRegII ρ x ρ.clock)
    (hL : FC.LegalRunHyp (ρ.F.P ρ.γ) ρ.F.par (ρ.F.n ρ.γ) C θ0 β' K)
    {B : QAGauge.Track.Chosen (pair ρ x y)} {a : QAGauge.Track ((pair ρ x y).rA 0).Y}
    (ha : a.NonPos)
    (hf : ∀ j < ρ.clock, QAGauge.Track.Fits (QAGauge.Track.mid (pair ρ x y) B a j)
      (QAGauge.Track.stepA (pair ρ x y) j) (B j)) :
    Controls (pair ρ x y) ρ.clock B a := by
  refine ⟨?_, ha, fun _ _ => hR.valid.one_le_a0.trans (hR.valid.a_mono.monotone (Nat.zero_le _)), ?_, hf⟩
  · rintro (b | i) ⟨p, s, α, I, hk⟩
    · change AtomKind.bare b = _ at hk
      cases hk
    · have ht : (QPFRow.start ρ x).st.part.phys ((QPFRow.start ρ x).st.atom (.inr i)).book = I := by
        change AtomKind.pos _ (I1ZDefs.rlo _ i.1.2) _ (SB.buf _) = AtomKind.pos p s α I at hk
        injection hk with h1 h2 h3 h4
        exact (phys_single _).trans h4
      erw [hk, I1RLDefs.kindSupp, ht]
      exact Finset.subset_insert _ _
  · intro j _
    let w := QRD7.runAG ρ x j
    change QUGCeJ4.PosLt w.Y ((QPFRow.W ρ x).P.a w.Y.st.k)
    unfold w QRD7.runAG
    rw [QPFRow.runG_own]
    exact QUGCeJ4.posJ4_wRunC ρ.par' (QPFRow.W ρ x) (ρ.F.D ρ.L) (ρ.emb x) 0 (QPFRow.start ρ x)
      I1Geom.reg0 ρ.hist (fun _ => hL.valid.a_mono.monotone (Nat.le_succ _))
      (QPExt.posLt_fstartY hL (ρ.emb x) ρ.mask (ρ.emb x) 0 (ρ.F.plus ρ.L)) j

theorem plan_conditions {C θ0 β' : ℝ} {Kc : Count.Consts}
    (hR : QFInrRegDef.RowRegII ρ x ρ.clock)
    (hL : FC.LegalRunHyp (ρ.F.P ρ.γ) ρ.F.par (ρ.F.n ρ.γ) C θ0 β' Kc)
    (hx : QRD7.LocRunHypG ρ x)
    (hz : Region ρ x (QPFRow.ownG ρ x) K V)
    (ho : QAGauge.Track.Scope ρ.hist ρ.clock o) :
    Controls (pair ρ x y) ρ.clock (roster ρ x y V G o) (marks ρ x y G o z z') := by
  refine controls hR hL QAGauge.Track.atStart_nonPos ?_
  intro j hj
  let T := pair ρ x y
  have hg := QAGauge.row_stepGeo hR hx (QPFRow.ownG ρ x) (fun _ _ => false) hj
  have h := plan_run (y := y) (G := G) (z := z) (z' := z') hR hx hz ho hj.le
  have hm := h.pass (hz.sub j hj) T.W.P (T.πA j) (I1JPass.IsLongF T.W.P (T.rA j).Y.st)
  exact hm.fits hg.reg (hz.asg j hj) (ho.clear hj ρ.L)

theorem plan_visible (hR : QFInrRegDef.RowRegII ρ x ρ.clock) (hx : QRD7.LocRunHypG ρ x)
    (hz : Region ρ x (QPFRow.ownG ρ x) K V)
    (ho : QAGauge.Track.Scope ρ.hist ρ.clock o)
    (hc : ∀ j < ρ.clock, QAGauge.Track.Covers G (I1OpRun.birthsAt ρ.hist j))
    {u v : Config ρ.L} (hu : ∀ i, u i ≠ v i → i ∈ G ∧ i ∈ K ρ.clock) :
    QAGauge.Track.Visible (pair ρ x y) (roster ρ x y V G o) (marks ρ x y G o z z') ρ.clock u v := by
  intro j hj τ hn i hi
  let T := pair ρ x y
  have h := plan_run (y := y) (G := G) (z := z) (z' := z') hR hx hz ho hj.le
  have hm := h.pass (hz.sub j hj) T.W.P (T.πA j) (I1JPass.IsLongF T.W.P (T.rA j).Y.st)
  have hm' : ∀ m ≤ ρ.clock, j + 1 ≤ m → K m ⊆ K (j + 1) := by
    intro m hm hj'
    induction m, hj' using Nat.le_induction with
    | base => exact Finset.Subset.refl _
    | succ k _ ih => exact (hz.step k hm).trans ((QUSv.zoneStep_sub _ _).trans
        ((hz.sub k hm).trans (ih (Nat.le_of_succ_le hm))))
  exact hm.visible (hz.asg j hj) (hc j hj)
    (fun i hi => ⟨(hu i hi).1, hz.step j hj (hm' _ le_rfl hj (hu i hi).2)⟩) hn hi

theorem narrow {R : QUO2aRun.Prov ρ.L} (h : Checked ρ x R) (hz : Region ρ x R K V)
    (hj : j < ρ.clock) :
    QAGauge.Track.Narrow (QPFRow.W ρ x).P (FC.wPassC ρ.par' (QPFRow.W ρ x)
      (QPFRow.runG ρ R (fun _ _ => false) x j))
      (I1OpRun.birthsAt ρ.hist j) (V j) := by
  refine ⟨(h.after j hj).anti (Finset.subset_univ _), hz.asg j hj, ?_,
    (QRRA.hermSt_wRunR_any (QPS3.herm_start ρ x) j).2⟩
  exact QAGauge.Original.pass (QAGauge.original_run _ _ _ _ fun _ hk => h.split (hk.trans hj) _)
    (h.split hj _)

theorem sectors (hx : Checked ρ x (QPFRow.ownG ρ x)) (hy : Checked ρ y (pair ρ x y).R1)
    (hA : Region ρ x (QPFRow.ownG ρ x) K V) (hB : Region ρ y (pair ρ x y).R1 K V) :
    Sectors (pair ρ x y) ρ.clock (roster ρ x y V G o) G V :=
  ⟨fun _ hj => narrow hx hA hj, fun _ hj => narrow hy hB hj, fun _ _ _ h => ⟨h.2.1, h.1⟩⟩

end Row

end QAAligned
