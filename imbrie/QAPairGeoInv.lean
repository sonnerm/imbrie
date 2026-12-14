import imbrie.QAPairGeoFee
import imbrie.QAPairInsert

/-! # A start estimate at any mask for an interval of independent samples -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QAPair
variable {L : ℕ} {e : CD.Key} {S : Finset (QPT1Price.coords e)} {x y : QPT1Price.coords e → ℝ}
  {W ε us C : ℝ}

theorem start_mask {F : QPRun.RuleFam} {γ : ℝ} {μ : ℤ → Bool} {σ : QRS4C.Sec}
    (hW : 0 ≤ W) (hε : 0 < ε) (h1 : ε ≤ 1) (hu : 0 ≤ us) (hC : 0 < C)
    (hfee : 1 ≤ W * ε ^ (us / C)) (hoff : ∀ j, j ∉ S → x j = y j)
    (hpref : ForMask F γ L e μ W ε us S (dist C) σ x y)
    (tb : QPT1Price.coords e → (FC.fstartY (F.Pr γ (QPRLT1.ofBox e x)) (F.n γ) μ (QPRLT1.ofBox e x) 0 L (F.plus L)).st.aIdx → ℝ) :
    QFEcFrz.Inv W ε us S (dist C) (fun k => |x k-y k|) ⟨1 + σ.a, σ.o, σ.p⟩ tb
      (QFEtStart.startIso F.bp (F.P γ) (F.n γ) μ (QPRLT1.ofBox e x) (QPRLT1.ofBox e y)
        (QPRLT1.ofBox e x) (QPRLT1.ofBox e y) 0 L (F.plus L)) := by
  refine QFEtStart.inv_startIso F.bp (F.P γ) (F.n γ) μ (QPRLT1.ofBox e x) (QPRLT1.ofBox e y)
    (QPRLT1.ofBox e x) (QPRLT1.ofBox e y)
    0 L (F.plus L) S (dist C) (fun k => |x k-y k|) tb
    (fun c b => if c.1 = QFEtStart.bareC b then (1 : ℝ) else 0)
    (fun _ _ => by split_ifs <;> norm_num) (QFEtStart.bare_move_cols e S x y hoff) ?_
    (fun c _ => QFEtStart.sum_bare_le c.1) hpref
  intro c _ b
  exact bare_env hW hε h1 hu hC hfee c b _ (fun _ hi => Finset.mem_union_right _ hi)

end QAPair
