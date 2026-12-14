import imbrie.QPGhERun
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2RL
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPRLT2

/-! # QRS6ERLT2 · `RLT2HypF`: root locality of values and gates for the FILTERED class run `frunF` (option (e))

Log: `QR_S6E_log.md`.

`QPRLT2.RLT2Hyp` has two fields for the class run `frun` at `ext Q ω`: `row_loc` (the row value `rowVal`
equals the full-data value `fullRow`) and `tests_loc` (every birth with box in `Q` passes `GapOK` at the
completed pass state of its clock). Under option (e) the class run is `QPGhE.frunF … zeroClsF`, its rows are
`valF` and the births act on the FILTERED state `zF`; `RLT2HypF` is the same pair of statements for them.

* `RLT2HypF` (statement);
* `frunF_gt_succ`;
* **`coverOblS_semF_of_rlF`**: the cover obligation of option (e), `CoverOblS (semF … zeroClsF) X`, from
  `RLT2HypF`, `RowsOK`, `PivOK` (the same inputs as route C's `coverOblS_semG`, with the filtered run). -/

set_option autoImplicit false

noncomputable section
open scoped Classical ENNReal Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2RL QPT2Cover QPT2Code QPRLT2
open ImbrieModel.QPT2Moment (sample)

namespace QRS6E

/-- **Lemma RL (values and gates) for the filtered class run of option (e)**: the twin of `QPRLT2.RLT2Hyp`
with `frun` replaced by `QPGhE.frunF … zeroClsF`, `rowVal` by the filtered value `valF` (`semF.row`), and the
completed pass state of a birth's clock by the filtered state `QPGhE.zF` the births act on. -/
structure RLT2HypF (T : T2Par) (F : RuleFam) (γ : ℝ) : Prop where
  row_loc : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ r : KRow, RowOK F γ L ω j i r →
        (QPGhE.semF T F γ (QPGhE.zeroClsF T F γ)).row L (key F γ ω L j i) c r
          (sample (crd (QuC (key F γ ω L j i))) ω) = fullRow T F γ L ω j r
  tests_loc : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k, ∀ q ∈ I1OpRun.birthsAt c.hist k,
        locBox T F γ L (QuC (key F γ ω L j i)) (Qu (key F γ ω L j i)) c ω k q ⊆ Qu (key F γ ω L j i) →
          I1WAgree.GapOK (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (ext (QuC (key F γ ω L j i)) ω) 0
            (QPGhE.zF T F γ L (key F γ ω L j i) c (QPGhE.zeroClsF T F γ)
              (sample (crd (QuC (key F γ ω L j i))) ω) k) q

variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {c : T2Class}

/-- **The gates of the filtered class run** at clock `k + 1` are set by the births of clock `k` at the filtered
state `zF` (not at the completed pass state). -/
theorem frunF_gt_succ (Φ : QPGhE.ClsFl) (x : crd (QuC e) → ℝ) (k : ℕ) :
    (QPGhE.frunF T F γ L e c Φ x (k + 1)).gt =
      I1WRun.setGates (QPGhE.Wc T F γ e x) (ofSample (QuC e) x) 0 (QPGhE.zF T F γ L e c Φ x k)
        (QPGhE.frunF T F γ L e c Φ x k).gt (I1OpRun.birthsAt c.hist k) := rfl

/-- **The cover obligation of option (e)** (`QPGhE.CoverOblS (semF … zeroClsF) X`) from `RLT2HypF`, `RowsOK` and
`PivOK`: the filtered twin of `QPGhE.coverOblS_semG`. `hfp` is the definition of `T`'s run parameters
(`rfl` at `T3`). -/
theorem coverOblS_semF_of_rlF {C θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hfp : T.ϑ = T.fp.ϑ) (hτ : 0 < F.bp.τ0) (X : ActualBX F γ)
    (R : RLT2HypF T F γ) (hR : RowsOK X) (hP : PivOK T X) :
    QPGhE.CoverOblS (QPGhE.semF T F γ (QPGhE.zeroClsF T F γ)) X := by
  intro L ω j i t hf p hp
  have hQS : Qu (key F γ ω L j i) ⊆ QuC (key F γ ω L j i) := Qu_subset_QuC _
  have hloc := locData_of_rec X hp
  have hw : QPGhE.Wc T F γ (key F γ ω L j i) (sample (crd (QuC (key F γ ω L j i))) ω) =
      wpar T F γ (ext (QuC (key F γ ω L j i)) ω) := (QPGateL.wpar_eq hfp _).symm
  refine ⟨⟨fun x hx => ?_, fun x hx hxQ => ?_, fun b hb => ?_, fun k q hq hbx => ?_⟩, fun r hr => ?_⟩
  · have hu := hf.1
    obtain ⟨e1, e2, e3⟩ := blockEq_ext _ ω x (hQS hx)
    exact ⟨e1 ▸ hu.2.1 x, e2 ▸ hu.1 x, e3 ▸ hu.2.2 x⟩
  · obtain ⟨-, e2, -⟩ := blockEq_ext _ ω x (hQS hxQ)
    show _ ≤ |transverse (ext (QuC (key F γ ω L j i)) ω) x|
    rw [← e2]
    exact mask_hard X L ω j i t hf p hp x hx hxQ
  · have hbh := piv_mem_hist X hp hb
    have hq : (b.C, b.B, b.S) ∈ I1OpRun.birthsAt (toClass p.2).hist b.k :=
      I1TAdm.mem_birthsAt.2 ⟨b, hbh, rfl, rfl⟩
    have hgap := R.tests_loc L ω j i t hf _ hloc b.k _ hq (hP L ω j i t hf p hp b hb _ hq rfl)
    refine ⟨?_, ?_⟩
    · show ((QPGhE.frunF T F γ L (key F γ ω L j i) (toClass p.2) (QPGhE.zeroClsF T F γ)
        (sample (crd (QuC (key F γ ω L j i))) ω) (b.k + 1)).gt b.B).1 = 1
      rw [frunF_gt_succ, hw]
      apply setGates_one
      · intro q hq' hqB
        exact I1WAgree.birthGate_one hϑ
          (R.tests_loc L ω j i t hf _ hloc b.k q hq' (hP L ω j i t hf p hp b hb q hq' hqB))
      · exact ⟨(b.C, b.B, b.S), hq, rfl⟩
    · rw [hw]
      exact hgap
  · rw [hw]
    refine R.tests_loc L ω j i t hf _ hloc k q hq ?_
    rw [QUBxRowsRef.locBox_eq]
    exact hbx
  · have hok := hR L ω j i t hf p hp r hr
    refine (R.row_loc L ω j i t hf _ hloc r hok).trans ?_
    exact (QPT2RL.actRow_eq_fullRow (T := T) h hϑ hτ hf.1 r hok.1).symm

end QRS6E
