import imbrie.QAGaugeWindowReference
import imbrie.QAGaugeWindowGenerate
import imbrie.QAGaugeWindowSize

/-! # Residual charges for local commutators

The separate comparison for the split already estimates the
off-diagonal seed. Charge only the remaining commutator to the
factor in the residual weight.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL PX

namespace QAGauge

variable {L : ℕ} {κ : Type} {W ε r Γ : ℝ}
  {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}

theorem seedFits.add {x x' y y' : Op L} {a z : ℝ} {p : ℕ} {s : Fin L}
    (hz : 2 ≤ z) (hx : seedFits W ε r Γ S φ dv (2*a) p s x x')
    (hy : seedFits W ε r Γ S φ dv ((z-2)*a) p s y y') :
    seedFits W ε r Γ S φ dv (z*a) p s (x+y) (x'+y') := by
  have he : |2*a| + |(z-2)*a| = |z*a| := by
    rw [abs_mul,abs_mul,abs_mul,abs_two,abs_of_nonneg (sub_nonneg.mpr hz),abs_of_nonneg (zero_le_two.trans hz)]
    ring
  constructor
  · rw [add_sub_add_comm]
    refine (norm_add_le _ _).trans ((add_le_add hx.1 hy.1).trans_eq ?_)
    rw [pay_weight,pay_weight W ε r S φ dv ((z-2)*a),← add_mul,he,← pay_weight]
  · exact (norm_add_le _ _).trans ((add_le_add hx.2 hy.2).trans_eq (by rw [← add_mul,he]))

def correctionFee (P : Params) (n : ℕ) : ℝ := P.Cres * (1 + (n:ℝ))^5 - 2

theorem correctionFee_pos (P : Params) (hP : P.Valid) (n : ℕ) :
    2 ≤ P.Cres * (1 + (n:ℝ))^5 :=
  hP.Cres.trans (le_mul_of_one_le_right (zero_le_two.trans hP.Cres)
    (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))))

def ResidualCost (T : QUNv.TwoRun L) (j : ℕ)
    (e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y)
    (V : Finset (Fin L)) (W ε r : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) : Prop :=
  ∀ i : QULocNF.SelN T.W.P (T.rA j).Y.st, ¬ QUNv.lF T.W.P (T.rA j).Y i.1 →
    residSet T.W.P (T.rA j).Y i ⊆ V →
    let g := ((T.rA j).Y.st.ord.entry i.1)
    seedFits W ε r T.W.P.Γ S φ dv (correctionFee T.W.P g.grade * g.weight) g.grade g.anchor
      (correction T.W.P (T.rA j) T.par i.1) (correction T.W'.P (T.rB j) T.par' (QUNear.eoU e i.1))

variable {T : QUNv.TwoRun L} {N j : ℕ} {K V : Finset (Fin L)}
  {e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y} {δ r' : ℝ}

theorem ResidualCost.residual (ok : T.OK N) (hj : j < N)
    (hP : T.W.P.Valid) (hψA : QFEcSplit.PsiPD T.par.ψ) (hϑA : ∀ s, 0 ≤ T.W.ϑ s ∧ T.W.ϑ s ≤ 1)
    (hψ : QFEcSplit.PsiPD T.par'.ψ) (hϑ : ∀ s, 0 ≤ T.W'.ϑ s ∧ T.W'.ϑ s ≤ 1)
    {tb : κ → ((T.rA j).Y).st.aIdx → ℝ}
    (h : Monitor K W ε r S φ dv tb e) (hv : V ⊆ K) (hW : 0 ≤ W)
    (hε : 0 < ε) (he : ε ≤ 1) (hd : ∀ c, 0 ≤ dv c) (hr : r' ≤ r) (hδ : 0 ≤ δ)
    (hz : QUSv.ZInv K (T.rA j).Y.st) (hz' : QUSv.ZInv K (T.rB j).Y.st)
    (hs : splitFees T j V δ ε r' S φ dv) (hsz : SeedSizes T j V T.W.P.Γ)
    (hc : ResidualCost T j e V (W+δ) ε r' S φ dv) :
    smallResidual T j e V (W+δ) ε r' T.W.P.Γ S φ dv := by
  intro i hi hi'
  have hsub := (ord_resid_sub T.W.P (T.rA j).Y i).trans hi'
  have hbase := (resid_base_sub T.W.P (T.rA j).Y i).trans (hi'.trans hv)
  have hshort : i.1 ∈ QULocNF.shortN T.W.P (T.rA j).Y.st (QUNv.lF T.W.P (T.rA j).Y) :=
    Finset.mem_filter.mpr ⟨i.2,hi⟩
  let C := QUNv.TwoRun.ctx ok j hj e
  have hiB : ¬ QUNv.lF T.W'.P (T.rB j).Y (QUNear.eoU e i.1) := mt (QUNv.lng_eoU C i.1 i.2).mp hi
  have hbaseB : (T.rB j).Y.st.part.phys (Weak.base (T.rB j).Y.st (QUNear.eoU e i.1)) ⊆ K :=
    by
      have heq : (T.rB j).Y.st.part.phys (Weak.base (T.rB j).Y.st (QUNear.eoU e i.1)) =
          (T.rA j).Y.st.part.phys (Weak.base (T.rA j).Y.st i.1) := QUNv.base_eoU C i.1
      rw [heq]
      exact hbase
  have ho := h.transfer hW (le_add_of_nonneg_right hδ) hε he hr hd (tb' := tb) (fun _ _ => le_rfl)
  have hm := split_fits hψA hϑA hψ hϑ (h.transfer hW le_rfl hε he hr hd
    (tb' := tb) (fun _ _ => le_rfl)) hv hs _ hshort hsub (hsz.ord i.1 hsub)
  have hA := short_eq T.W.P (T.rA j) T.par i.1 (ok.okA j hj).book hz hi hbase
  have hB := short_eq T.W'.P (T.rB j) T.par' (QUNear.eoU e i.1) (ok.okB j hj).book hz' hiB hbaseB
  rw [QULocNF.RwN, ite_eq_right hi, hA, hB]
  exact seedFits.add (correctionFee_pos T.W.P hP _)
    (seedFits.sub ⟨ho.ord i.1 (hsub.trans hv),hsz.ord i.1 hsub⟩ hm) (hc i hi hi')

end QAGauge
