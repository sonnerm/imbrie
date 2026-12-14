import imbrie.QFEgLd

/-! # Bare field readout equals the free lead

Relates the bare field operator readout at a free site to `OwnW.lead`.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX QFEgLd

namespace QAGauge

theorem bare_eq_lead {L : ℕ} {e : CD.Key} {s : ℤ}
    (T : QPT2Cat.T2Par) (F : QPRun.RuleFam) (γ : ℝ) (sp : ℕ → ℝ) (h : QPT2Cat.KRow)
    (c : QPT2Cat.T2Class) (z : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ) (h0 : 0 ≤ s) (hlt : s.toNat < L) :
    QFGeoExit.rowC (QRM12N.rowC T F γ sp L e c h) (F.plus L)
      (bareTerm (QPT2Cat.ofSample (QPT2Cat.QuC e) z) 0 (.inl ⟨s.toNat,hlt⟩)) =
      QPBXTCCertP.OwnW.lead (QRM11.prov T F γ) L e c h (.free s) z := by
  rw [rowC_field,zero_add]
  change field (QPT2Cat.ofSample (QPT2Cat.QuC e) z) ((s.toNat : ℕ) : ℤ) * _ = QRM11.afree F L h s * _
  rw [Int.toNat_of_nonneg h0,field_ofSample,mul_comm]
  unfold QRM11.afree
  rw [dite_eq_left (show 0 ≤ s ∧ s < (L : ℤ) by omega)]

end QAGauge
