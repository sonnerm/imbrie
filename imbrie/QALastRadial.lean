import imbrie.QALastBirth
import imbrie.QAReadCompare

/-!
# Zero remainder for last-clock cores

For this class of Type I rows the single-core read is the entire function
on the row domain. The radial estimate follows with every coefficient zero.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX.RS

namespace QALastRadial

/-- A matrix representing the entire function already gives the requested
row with zero residual. -/
theorem zero {F : QPRun.RuleFam} {γ : ℝ} {e : CD.Key} {n : ℕ}
    {D : Set (QPT1Price.coords e → ℝ)} {f : (QPT1Price.coords e → ℝ) → ℝ}
    (hε : 0 < (F.P γ).ε) (M : QUDRBirth.CoreM4 F γ e n D)
    (he : ∀ x ∈ D, f x = QPDR.eigΛ M.K M.ia M.ib x) :
    Nonempty (QCPair.CoreRowRad F γ e n D f) := by
  refine ⟨⟨M.S, M.S_ne, M.m, M.m_le, M.d, M.K, M.K_herm, M.K_hom, M.ia, M.ib, M.N,
    M.N_nonneg, M.norm, M.test, fun _ => 0, fun _ _ => le_rfl, ?_, ?_⟩⟩
  · rw [Finset.sum_const_zero]
    positivity
  · intro x hx u _ hy
    simp [he x hx, he _ hy]

/-- The row's two labels agree away from one block born in the last step. -/
def Last (F : QPRun.RuleFam) (L : ℕ) (e : CD.Key) (r : QPRLK.RowKey'') : Prop :=
  ∃ k, QPT1Price.jOf F.par e = k + 1 ∧ ∃ τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k),
    ∀ i, i ∉ clip L (I1OpStep.tB τ) → (QPRLT1.labL r.1.2.2.1 : Config L) i = QPRLT1.labL r.1.2.2.2 i

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw}
  {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''}

local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1

theorem last_row (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hd : (QCDom.DStar F₀ p₀ γ L e n r).Nonempty) (hl : Last F₀ L e r) :
    Nonempty (QCPair.CoreRowRad F₀ γ e n (QCDom.DStar F₀ p₀ γ L e n r)
      (QPRLK.Fr'' F₀ p₀ γ L e n r)) := by
  obtain ⟨k, hM, τ, hoff⟩ := hl
  obtain ⟨M, _, _, hgap⟩ := QAReadCompare.coreM4 hs hγ hr hd (k := k) (by omega) τ hoff
    (fun _ hl hu => by omega)
  have hloc := QFTyIDr.locRunOfOp (Crec := Crec) P (QFTyIDr.opOnDr (Crec := Crec) P hs)
  apply zero (QUDRFin.legal_F3g P QUConst.qStar hγ).valid.ε_pos M
  intro x hx
  rw [QFTyIR3b.extC_of_locRun hloc γ hγ L e n r hr x hx.1, hgap x hx]
  exact QALastBirth.fe_last F₀ p₀ γ e r x rfl (hloc γ hγ L e n r hr x hx.1) hM τ hoff

/-- Remaining analytic hypotheses, restricted to the other rows. -/
def Other (C : QRPC.ConstRec) [QRPC.Adm C] (P : DisorderLaw) : Prop :=
  let F := QXFinal3.F3g C P QUConst.qStar
  ∀ γ, F.InRange γ → ∀ L e n (r : QPRLK.RowKey''),
    (QPD4.rowBaseC'' F p₀ γ L e n r).Nonempty → QPT1Price.jOf F.par e ≠ 0 →
    (QCDom.DStar F p₀ γ L e n r).Nonempty → ¬ Last F L e r →
    Nonempty (QCPair.FreeRowRad e (QCDom.DStar F p₀ γ L e n r) (QPRLK.Fr'' F p₀ γ L e n r)) ∨
    Nonempty (QCPair.CoreRowRad F γ e n (QCDom.DStar F p₀ γ L e n r) (QPRLK.Fr'' F p₀ γ L e n r))

theorem radD (hs : QFTyIR3.StripNeedC Crec P) (ho : Other Crec P) :
    QFTyITop.RadDLeaf Crec P := by
  intro γ hγ L e n r hr hj
  by_cases hd : (QCDom.DStar F₀ p₀ γ L e n r).Nonempty
  · by_cases hl : Last F₀ L e r
    · exact Or.inr (last_row hs hγ hr hd hl)
    · exact ho γ hγ L e n r hr hj hd hl
  · obtain ⟨d, hd', ha⟩ := QARadial.pivot hr
    exact Or.inl ⟨⟨⟨((d : ℤ), 0), Finset.mem_product.mpr ⟨hd', Finset.mem_univ _⟩⟩,
      QUPreAe.aOf r.1 d, ha, fun x hx => (hd ⟨x, hx⟩).elim⟩⟩

end QALastRadial
