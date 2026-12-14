import imbrie.QUCoreTab
import imbrie.QFGeoExit
import imbrie.QRM11W
import imbrie.QCPers

/-! # QFEgTab · the core table read in the provider run copy of a generic row

Round five, `enggeo`, worker T4-tab. Leaf (T1) of D-EG1: the port of `QRS4C.coreTab_frz_core` /
`QCPers.hasTab_runR` from Type I rows to a generic `QPFRow.FormalRow`.

* `stepKG`: the step datum `wStepR` uses at clock `k` of `QPFRow.runG` (port of `QCPers.stepK`).
* `hasTab_runG`: the core written canonically at clock `k` is still a table atom at clock `N`.
* `coreTab_runG`: its readout `QFGeoExit.rowC` is `QUCore.tabΛ` of the birth matrix.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP QPCyl QPRun QPEvents QPObs QPT1Def
open QPT1Price QPRLT1 QUO2aRun QUO2a QCRem QCTab I1OpStep I1OpRun I1WRun

namespace QFEgTab

/-- The step datum of clock `k` of the provider run copy of a generic row (the one `wStepR` uses). -/
abbrev stepKG (ρ : QPFRow.FormalRow) (R : QUO2aRun.Prov ρ.L) (cn : QUO2aRun.TabMode)
    (z : ρ.κ → ℝ) (k : ℕ) :
    GData (FC.wPassC ρ.par' (QPFRow.W ρ z) (QPFRow.runG ρ R cn z k)) :=
  stepDataT (QPFRow.W ρ z).P (FC.wPassC ρ.par' (QPFRow.W ρ z) (QPFRow.runG ρ R cn z k))
    (cc (commitBs (cfg (QPFRow.W ρ z).par (QPFRow.runG ρ R cn z k).Y.st.k)
      (QPFRow.runG ρ R cn z k).F (birthsAt ρ.hist k)))
    (birthsAt ρ.hist k)
    (fun i => R k ((birthsAt ρ.hist k).get i)
      (FC.wPassC ρ.par' (QPFRow.W ρ z) (QPFRow.runG ρ R cn z k)))

theorem hasTab_runG (ρ : QPFRow.FormalRow) (R : QUO2aRun.Prov ρ.L) (cn : QUO2aRun.TabMode)
    (z : ρ.κ → ℝ) (k N : ℕ) (hkN : k < N)
    (τ : TIx ρ.L (birthsAt ρ.hist k))
    (hcn : cn k ((birthsAt ρ.hist k).get τ.1) = true)
    (hlast : ∀ k', k < k' → k' < N → ∀ b ∈ birthsAt ρ.hist k',
      Disjoint (clip ρ.L (tB τ)) (clip ρ.L b.2.1)) :
    QCPers.HasTab (QPFRow.runG ρ R cn z N).Y.st (clip ρ.L (tB τ))
      (canonTab (clip ρ.L (tB τ)) ((stepKG ρ R cn z k).Atab τ)) :=
  QCPers.hasTab_wRunR ρ.par' (QPFRow.W ρ z) R cn (ρ.emb z) 0 (QPFRow.start ρ z)
    I1Geom.reg0 ρ.hist k
    (QCPers.hasTab_new _ _ _ _ _ (fun τ' => cn k ((birthsAt ρ.hist k).get τ'.1)) τ hcn) N hkN hlast

theorem coreTab_runG (ρ : QPFRow.FormalRow) (R : QUO2aRun.Prov ρ.L) (cn : QUO2aRun.TabMode)
    (z : ρ.κ → ℝ) (k : ℕ) (hk : k < ρ.clock)
    (τ : TIx ρ.L (birthsAt ρ.hist k))
    (hcn : cn k ((birthsAt ρ.hist k).get τ.1) = true)
    (hlast : ∀ k', k < k' → k' < ρ.clock → ∀ b ∈ birthsAt ρ.hist k',
      Disjoint (clip ρ.L (tB τ)) (clip ρ.L b.2.1))
    (hs : I1VFrame.BirthSep (QPFRow.W ρ z).P
      (FC.wPassC ρ.par' (QPFRow.W ρ z) (QPFRow.runG ρ R cn z k))
      (cc (commitBs (cfg (QPFRow.W ρ z).par (QPFRow.runG ρ R cn z k).Y.st.k)
        (QPFRow.runG ρ R cn z k).F (birthsAt ρ.hist k)))
      (birthsAt ρ.hist k)) :
    ∃ j₀ : (QPFRow.runG ρ R cn z ρ.clock).Y.st.aIdx,
      (∃ r, ((QPFRow.runG ρ R cn z ρ.clock).Y.st.atom j₀).kind = .table (clip ρ.L (tB τ)) r) ∧
      QFGeoExit.rowC ρ (QPFRow.runG ρ R cn z ρ.clock).Y.st.plus
          ((QPFRow.runG ρ R cn z ρ.clock).Y.st.atom j₀).op =
        QUCore.tabΛ (clip ρ.L (tB τ))
          (birthOp (QPFRow.W ρ z).P (FC.wPassC ρ.par' (QPFRow.W ρ z) (QPFRow.runG ρ R cn z k))
            (tC τ) (tB τ))
          (ρ.u (QPFRow.runG ρ R cn z ρ.clock).Y.st.plus)
          (ρ.u' (QPFRow.runG ρ R cn z ρ.clock).Y.st.plus) := by
  obtain ⟨j₀, hop, r, hkind⟩ := hasTab_runG ρ R cn z k ρ.clock hk τ hcn hlast
  have hA : (stepKG ρ R cn z k).Atab τ =
      birthOp (QPFRow.W ρ z).P (FC.wPassC ρ.par' (QPFRow.W ρ z) (QPFRow.runG ρ R cn z k))
        (tC τ) (tB τ) :=
    QCPers.atabT_eq _ _ _ _ (ρ.F.D ρ.L) _ hs τ
  refine ⟨j₀, ⟨r, hkind⟩, ?_⟩
  rw [hop, hA]
  rfl

/-- The sorted-eigenvalue map `eig` scales by `u > 0` on every matrix (`0` on both sides if not Hermitian). -/
theorem eig_smul_all {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) {u : ℝ} (hu : 0 < u)
    (a : ι) : QUGaugeBorel.eig ((u : ℂ) • A) a = u * QUGaugeBorel.eig A a := by
  by_cases h : A.IsHermitian
  · exact QRM11W.eig_smul h hu a
  · have h' : ¬ ((u : ℂ) • A).IsHermitian := fun hh => h ((QRM11W.isHermitian_smul_iff hu).1 hh)
    have e1 : QUGaugeBorel.eig A = 0 := dite_eq_right (fun h2 => absurd h2 h)
    have e2 : QUGaugeBorel.eig ((u : ℂ) • A) = 0 := dite_eq_right (fun h2 => absurd h2 h')
    rw [e1, e2]
    simp

theorem slice_smul {L : ℕ} (Q : Finset (Fin L)) (A : MBL.Op L) (u : ℂ) (e : BHFibers.Outside Q) :
    BHFibers.slice Q (u • A) e = u • BHFibers.slice Q A e := by
  ext x y
  simp [BHFibers.slice]

/-- **The table term scales** (no Hermiticity hypothesis needed: `eig` is `0` off Hermitian matrices). -/
theorem tabΛ_smul {L : ℕ} (Q : Finset (Fin L)) (A : MBL.Op L) {u : ℝ} (hu : 0 < u) (a b : Config L) :
    QUCore.tabΛ Q ((u : ℂ) • A) a b = u * QUCore.tabΛ Q A a b := by
  rw [QUCore.tabΛ_eq_eig, QUCore.tabΛ_eq_eig, slice_smul, slice_smul, eig_smul_all _ hu,
    eig_smul_all _ hu]
  ring

end QFEgTab
