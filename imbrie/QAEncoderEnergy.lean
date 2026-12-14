import imbrie.QAEncoderVariation
import imbrie.QAGaugeWeightHistory

/-! # A common price for the reference energies in an accepted shell -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open PX PX.PW

namespace QAShell
variable {L n j : ℕ} {κ : Type} {W ε : ℝ} {A r : ℕ → ℝ}
    {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
    {T : QUNv.TwoRun L} {K V : Finset (Fin L)} {p : Params} {Y : GState L}
    {E : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y}
    {i : (T.rA j).Y.st.ord.idx}


variable {N : ℕ} {B U : ℕ → Finset (Fin L)}

structure AtomsAt (T : QUNv.TwoRun L) (j : ℕ) (K : Finset (Fin L)) (ε : ℝ) : Prop where
  layers : ∀ m, QPConstEx.aT (j+1) ≤ m → ∀ R : Finset (Fin L), R.Nonempty → R ⊆ K → R.card ≤ 3456*m →
    QAGauge.Budget.Layer T j m R ε
  sizes : ∀ m, QPConstEx.aT (j+1) ≤ m → ∀ R : Finset (Fin L), R.Nonempty → R ⊆ K → R.card ≤ 3456*m →
    ∀ s : Finset (T.rA j).Y.st.aIdx, (∀ a ∈ s, I1RLDefs.aSupp (T.rA j).Y a ⊆ R) →
      ∑ a ∈ s, ‖((T.rA j).Y.st.atom a).op‖ ≤ (5 * (j:ℝ) + 4) * R.card

theorem atoms_at {V : ℕ → Finset (Fin L)}
    (h : QAGauge.Budget.History T N B U V ε) (hj : j < N) (hΓ : 0 ≤ T.W.P.Γ) (hg : T.W.P.Γ ≤ ε)
    (hm : QAGauge.Major (B j) (T.rA j).Y T.W.P.Γ) (hp : QAGauge.Budget.EarlierMajor T V j) :
    AtomsAt T j (B j) ε :=
  ⟨fun _ ha _ hne hu hc => h.layer hj hne hu ha hc,
    fun _ ha _ hne hu hc => h.mass hj hne hu ha hc hΓ hg hm hp⟩

theorem AtomsAt.energy (h : AtomsAt T j K ε)
    (he : 0 < ε) (hu : ε ≤ 1) (hsm : 8 * (32*QPConstExCI.DsT)^2 * ε ≤ 1)
    (hw : 0 ≤ W) (hd : ∀ c, 0 ≤ dv c) (hs : QAGauge.Triangle.Slow φ)
    (hr : ∀ k < j, 0 ≤ A (k+1) ∧ A (k+1) ≤ W ∧ 157 ≤ r (k+1))
    (hm : QAGauge.Monitor K W ε 157 S φ dv ((QAGauge.rateLedger T A r ε φ).a j) E)
    (hn : QPConstEx.aT (j+1) ≤ n)
    (hg : QAGauge.Triangle.Region K V (QULocShell.recClos (T.rA j).Y i) ((T.rA j).Y.st.ord.entry i).anchor j n) :
    variation E i ≤ 32 * QAGauge.Triangle.stockAt W ε 157 S φ dv n ((T.rA j).Y.st.ord.entry i).anchor ∧
    mass (T.rA j).Y i ≤ (5 * (j:ℝ) + 4) * (3025 * n) := by
  have hc := hg.size.trans (Nat.mul_le_mul_right n (by decide : 1729 ≤ 3456))
  have hne := rec_nonempty (T.rA j).Y i
  have hl := h.layers n hn _ hne hg.inside hc
  exact ⟨(variation_bound he hu hsm hw hd hs hr hm hg hl).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (QAGauge.Triangle.stockAt_nonneg hw he hd)),
    mass_of_norms hg (h.sizes n hn _ hne hg.inside hc)⟩

end QAShell
