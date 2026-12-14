import imbrie.QRM12N

/-! # QFEgHl · `hlast` of `QFEgTab.coreTab_runG` from clause 1 of `safeK`

Round five, `enggeo`, worker eg1-hl. Leaf (T1) of D-EG1: at geo's row `QRM12N.rowC` (history `c.hist`,
clock `h.t`) and the index `τ` of a core birth `b0` at clock `k`, the disjointness hypothesis `hlast` of
`QFEgTab.coreTab_runG` follows from clause 1 of `QPGeoFz.safeK F γ 2 c h b0`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP QPCyl QPRun QPEvents QPObs QPT1Def
open QPT1Price QPRLT1 QUO2aRun QUO2a QCRem QCTab I1OpStep I1OpRun I1WRun

namespace QFEgHl

/-- membership in `birthsAt` is membership of a record of that clock (generic history). -/
theorem mem_birthsAt {H : I1Hist.Hist} {j : ℕ} {b : PP.Iv × PP.Iv × PP.Iv}
    (hb : b ∈ birthsAt H j) :
    ∃ β ∈ H, β.k = j ∧ b = (β.C, β.B, β.S) := by
  unfold birthsAt at hb
  rw [List.mem_map] at hb
  obtain ⟨β, hβ, rfl⟩ := hb
  rw [List.mem_filter] at hβ
  exact ⟨β, hβ.1, by simpa using hβ.2, rfl⟩

/-- Disjoint closed integer intervals give disjoint clips. -/
theorem disjoint_clip_of_disjoint_Icc (L : ℕ) (I J : PP.Iv)
    (h : Disjoint (Finset.Icc I.lo I.hi) (Finset.Icc J.lo J.hi)) :
    Disjoint (clip L I) (clip L J) := by
  rw [Finset.disjoint_left] at h ⊢
  intro i hi hj
  rw [mem_clip] at hi hj
  exact h (Finset.mem_Icc.2 hi) (Finset.mem_Icc.2 hj)

/-- **`hlast` of `coreTab_runG` from clause 1 of `safeK`, at geo's row `rowC`.** -/
theorem hlast_of_safeK {F : RuleFam} {γ : ℝ} (T : QPT2Cat.T2Par) (sp : ℕ → ℝ) (L : ℕ) (e : CD.Key)
    (c : QPT2Cat.T2Class) (h : QPT2Cat.KRow)
    (b0 : PX.FH.BirthRec)
    (hcl : ∀ b' ∈ c.hist, b0.k < b'.k → b'.k < h.t →
      Disjoint (QPGeoFz.qS b') (QPGeoFz.qS b0))
    (k : ℕ) (hk : k = b0.k)
    (τ : TIx L (birthsAt (QRM12N.rowC T F γ sp L e c h).hist k))
    (hτ : (birthsAt (QRM12N.rowC T F γ sp L e c h).hist k).get τ.1 = (b0.C, b0.B, b0.S)) :
    ∀ k', k < k' → k' < (QRM12N.rowC T F γ sp L e c h).clock → ∀ b ∈ birthsAt
      (QRM12N.rowC T F γ sp L e c h).hist k',
      Disjoint (clip (QRM12N.rowC T F γ sp L e c h).L (tB τ))
        (clip (QRM12N.rowC T F γ sp L e c h).L b.2.1) := by
  intro k' hk' hk'c b hb
  obtain ⟨β, hβ, hβk, rfl⟩ := mem_birthsAt hb
  have hB : tB τ = b0.B := by
    unfold tB; rw [hτ]
  rw [hB]
  refine disjoint_clip_of_disjoint_Icc _ _ _ ?_
  have := hcl β hβ (by omega) (by simpa using (hβk ▸ hk'c))
  simpa [QPGeoFz.qS] using this.symm

end QFEgHl
