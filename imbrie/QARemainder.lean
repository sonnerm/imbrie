import imbrie.QAChanged

/-!
# Residual transfer for Type I core rows

Transfers a radial bound on the residual after subtracting the leading
core contribution to `QCPair.CoreRowRad`.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX.RS ImbrieModel.SLPolar

namespace QARemainder

section Radial
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r

/-- Transfer a bound on the explicit residual to the matrix row. -/
theorem radial_of (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty) (hd : (D₀).Nonempty)
    (hk : k < QPT1Price.jOf (F₀).par e)
    (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k))
    {y : Fin L} (hy : (QPRLT1.labL r.1.2.2.1 : Config L) y ≠ QPRLT1.labL r.1.2.2.2 y)
    (hyB : y ∈ clip L (I1OpStep.tB τ)) (R : (QPT1Price.coords e → ℝ) → ℝ)
    (heq : ∀ x ∈ D₀, QPRLK.Fr'' F₀ p₀ γ L e n r x - QACoreM4.lead F₀ p₀ γ e r τ x = R x)
    (β : QPT1Price.coords e → ℝ)
    (h :
      let S := QARadial.columns e (I1WRun.boxS (F₀).bp ((F₀).P γ) 0 L (k+1) (QFEtM4.qOf r τ).2.2)
      (∀ c ∈ S, 0 ≤ β c) ∧
      (∑ c ∈ S, β c) ≤ 1 / 5 * ((F₀).P γ).ε ^ ((F₀).bp.κB * ((F₀).par.a (k+1) : ℝ)) ∧
      ∀ x ∈ D₀, ∀ u : ℝ, 0 < u → dil S u x ∈ D₀ →
        |R (dil S u x) - R x| ≤ (∑ c ∈ S, β c * |x c|) * |u - 1|) :
    Nonempty (QCPair.CoreRowRad F₀ γ e n D₀ (QPRLK.Fr'' F₀ p₀ γ L e n r)) := by
  obtain ⟨M, hS, hm, he⟩ := QAChanged.coreM4_changed hs hγ hr hd hk τ hy hyB
  obtain ⟨hn, hb, hray⟩ := h
  refine ⟨⟨M.S, M.S_ne, M.m, M.m_le, M.d, M.K, M.K_herm, M.K_hom, M.ia, M.ib, M.N,
    M.N_nonneg, M.norm, M.test, β, ?_, ?_, ?_⟩⟩
  · rw [hS]
    exact hn
  · rw [hS, hm]
    exact hb
  · have hg : ∀ x ∈ D₀, QPRLK.Fr'' F₀ p₀ γ L e n r x - QPDR.eigΛ M.K M.ia M.ib x = R x := by
      intro x hx
      rw [he x hx]
      exact heq x hx
    rw [hS]
    intro x hx u hu hy
    rw [hg _ hy, hg _ hx]
    exact hray x hx u hu hy

end Radial
end QARemainder
