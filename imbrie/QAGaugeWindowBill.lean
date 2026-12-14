import imbrie.QAGaugeWindowLowPair
import imbrie.QAGaugeWindowAnchor

/-! # Reducing the charge for short seeds

The input and output budgets can differ. A crowded short seed uses
the low-frequency bound and has no shell-motion hypothesis.
For every other short seed, its accepted shells use their actual
connectors, paid at the anchor of this seed.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX

namespace QAGauge

variable {L N j : ℕ} {T : QUNv.TwoRun L} {K V : Finset (Fin L)} {κ : Type}
  {W ε r W' r' : ℝ} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
  {e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y} {tb : κ → (T.rA j).Y.st.aIdx → ℝ}

def ShortBill (T : QUNv.TwoRun L) (ok : T.OK N) (j : ℕ) (hj : j < N)
    (e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y) (V : Finset (Fin L))
    (W ε r W' r' : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ)
    (tb : κ → (T.rA j).Y.st.aIdx → ℝ) : Prop :=
  ∀ i : QULocNF.SelN T.W.P (T.rA j).Y.st, ¬ QUNv.lF T.W.P (T.rA j).Y i.1 →
    residSet T.W.P (T.rA j).Y i ⊆ V →
    let P := T.W.P
    let Y := (T.rA j).Y
    let g := Y.st.ord.entry i.1
    let cost := correctionFee P g.grade * g.weight
    let target := pay W' ε r' S φ dv cost g.grade g.anchor
    if Weak.Crowded P Y.st i.1 then lowPrice T j e W ε r S φ dv tb i.1 ≤ target
    else
      2 * principalSize P Y i.1 * refNorm Y i.1 ≤ |cost| * P.Γ ^ g.grade ∧
      ∃ D a : ℝ, 0 ≤ D ∧ 0 ≤ a ∧
        AnchorMotion (QUNv.TwoRun.ctx ok j hj e) (T.πA j) (T.πB j) i.1 D a ∧
        2 * (multiplier P Y i.1 D * a) * refNorm Y i.1 +
          2 * principalSize P Y i.1 * refPrice Y i.1 W ε r S φ dv tb ≤ target

theorem ShortBill.residual (h : PairReady T j K V) (hv : V ⊆ K)
    (ok : T.OK N) (hj : j < N) (hP : T.W.P.Valid)
    (heq : T.W'.P.Γ = T.W.P.Γ) (hn : NonnegWeights T.Y0)
    (hM : Major K (T.rA j).Y T.W.P.Γ) (hA : Monitor K W ε r S φ dv tb e)
    (hb : ShortBill T ok j hj e V W ε r W' r' S φ dv tb) :
    ResidualCost T j e V W' ε r' S φ dv := by
  intro i hi hsub g
  have hf := hb i hi hsub
  by_cases hc : Weak.Crowded T.W.P (T.rA j).Y.st i.1
  · obtain ⟨h1,h2⟩ := h.crowded hv ok hj hP hM hA i hi hsub hc
    simp only [hc,↓reduceIte] at hf
    exact ⟨h1.trans hf,h2⟩
  simp only [hc,↓reduceIte] at hf
  obtain ⟨h1,D,a,hD,ha,hm,h2⟩ := hf
  let C := QUNv.TwoRun.ctx ok j hj e
  have hshort : i.1 ∈ QULocNF.shortN T.W.P (T.rA j).Y.st (QUNv.lF T.W.P (T.rA j).Y) :=
    Finset.mem_filter.mpr ⟨i.2,hi⟩
  have hs := (layer_sub _ _).trans ((resid_base_sub _ _ i).trans hsub)
  obtain ⟨h3,h4⟩ := AnchorMotion.comm C (T.πA j) (T.πB j) hP heq
    (NonnegWeights.run (T := T) hn hP j) hshort hc hD ha hm hA.toObserve
    (h.left.contact _ hs)
  exact ⟨h4.trans h2,h3.trans h1⟩

end QAGauge
