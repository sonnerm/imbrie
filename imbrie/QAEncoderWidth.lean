import imbrie.QAEncoderWidthGeometry
import imbrie.QAGaugeGateRadius
import imbrie.QAShellScale

/-! # Controlling both widths by the same lower bound and a local coordinate charge -/

set_option autoImplicit false
noncomputable section
open scoped Classical NNReal
open ImbrieModel PX PX.PW PX.RS

namespace QAShell
variable {L j : ℕ} {R : PP.Reg} {Y Z : GState L} {C : ℝ} {Q : Finset ℤ}
  {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {S : Finset (QPT2Cat.crd Q)} {x y : QPT2Cat.crd Q → ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "ε₀" => QPConstEx.epsOf γ
local notation "d₀" => (fun c : QPT2Cat.crd Q => |x c - y c|)
local notation "φ₀" => (QAPair.dist C (L := L) (Q := Q))

open QAGauge.Triangle

def localMove {α : Type} (S : Finset α) (φ : α → Fin L → ℝ) (dv : α → ℝ)
    (s : Fin L) (n : ℕ) : ℝ :=
  ∑ c ∈ S, if φ c s ≤ 11/25 * n then dv c else 0

def inverseWidth (ρ : ℝ≥0) (ε : ℝ) (n : ℕ) : ℝ :=
  (QPConstEx.τT ρ * ε ^ (QPConstEx.κT * n))⁻¹

theorem width_scaled {ρ : ℝ≥0} {ε a b d : ℝ} {n : ℕ}
    (he : 0 < ε) (hu : ε ≤ 1) (ha : QPConstEx.τT ρ ≤ a) (hb : QPConstEx.τT ρ ≤ b)
    (hd : |b - a| ≤ d) :
    Width (a * ε ^ (QPConstEx.κT * n)) (b * ε ^ (QPConstEx.κT * n)) (inverseWidth ρ ε n) d := by
  have ht := QPConstEx.τT_pos ρ
  have hr := Real.rpow_pos_of_pos he (QPConstEx.κT * n)
  have hl : ε ^ (QPConstEx.κT * n) ≤ 1 :=
    Real.rpow_le_one he.le hu (by unfold QPConstEx.κT; positivity)
  have hτ := mul_pos ht hr
  refine ⟨mul_pos (ht.trans_le ha) hr,mul_pos (ht.trans_le hb) hr,?_,?_,?_,?_⟩
  · exact (one_le_inv₀ hτ).2 ((mul_le_of_le_one_right ht.le hl).trans (QPConstEx.τT_le_one _))
  · exact (inv_le_inv₀ (mul_pos (ht.trans_le ha) hr) hτ).2
      (mul_le_mul_of_nonneg_right ha hr.le)
  · exact (inv_le_inv₀ (mul_pos (ht.trans_le hb) hr) hτ).2
      (mul_le_mul_of_nonneg_right hb hr.le)
  · rw [← sub_mul,abs_mul,abs_of_pos hr]
    exact (mul_le_of_le_one_right (abs_nonneg _) hl).trans hd

omit [QRPC.Adm Crec] in
theorem width_read (h : ∀ c, c ∉ S → x c = y c)
    (e : I1RLDefs.LocIso (QUNear.UL L) Y Z) (hp : Z.st.part = Y.st.part) (i : Y.st.ord.idx) :
    let a := ((F₀).Pr γ (QPT2Cat.ofSample Q x)).rq L Y.st.part (Y.st.ord.entry i).book Y.st.k
    let b := ((F₀).Pr γ (QPT2Cat.ofSample Q y)).rq L Z.st.part
      (Z.st.ord.entry (QUNear.eoU e i)).book Z.st.k
    let I := RT.boxP (F₀).bp ((F₀).P γ) 0 L Y.st.part (Y.st.ord.entry i).book Y.st.k
    |b - a| ≤ localCost I S d₀ := by
  intro a b I
  have hh : b = RT.rqW (F₀).bp ((F₀).P γ) (QPT2Cat.ofSample Q y) 0 L
      Y.st.part (Y.st.ord.entry i).book Y.st.k := by
    unfold b
    rw [e.k_eq]
    exact QFGeoHA.rqW_congr _ _ hp _ _ (QUNv.eoU_book e i) _
  rw [hh]
  exact radius_columns h I

theorem width_here (hγ : (F₀).InRange γ)
    (h : ∀ c, c ∉ S → x c = y c)
    (hw : PP.WFReg QPConstEx.parT j R) (hc : PCoh Y.st R) (hk : Y.st.k = j+1)
    (hC : 100000 ≤ C) (e : I1RLDefs.LocIso (QUNear.UL L) Y Z) (hp : Z.st.part = Y.st.part)
    (i : Y.st.ord.idx) (hb : Y.st.part.IsBooking (Y.st.ord.entry i).book)
    (hs : (Y.st.ord.entry i).anchor ∈ Y.st.part.phys (Y.st.ord.entry i).book)
    (hn : QPConstEx.aT (j+1) ≤ (Y.st.ord.entry i).grade)
    (hb' : (Y.st.ord.entry i).book.card ≤ 3 * (Y.st.ord.entry i).grade)
    (ha : QPConstEx.τT P.densityBound ≤ ((F₀).Pr γ (QPT2Cat.ofSample Q x)).rq L
      Y.st.part (Y.st.ord.entry i).book Y.st.k)
    (hy : QPConstEx.τT P.densityBound ≤ ((F₀).Pr γ (QPT2Cat.ofSample Q y)).rq L
      Z.st.part (Z.st.ord.entry (QUNear.eoU e i)).book Z.st.k) :
    let g := Y.st.ord.entry i
    Width (Weak.win ((F₀).Pr γ (QPT2Cat.ofSample Q x)) Y.st i)
      (Weak.win ((F₀).Pr γ (QPT2Cat.ofSample Q y)) Z.st (QUNear.eoU e i))
      (inverseWidth P.densityBound ε₀ g.grade) (localMove S φ₀ d₀ g.anchor g.grade) := by
  intro g
  have hread := width_read (Crec := Crec) (P := P) (γ := γ) h e hp i
  obtain ⟨hε,he⟩ := QPConstEx.eps_of_inRange (QPConstEx.inRange_of_c hγ)
  have hu : ε₀ ≤ 1 := (he.le.trans (QPConstEx.εb_le_half _)).trans (by norm_num)
  unfold Weak.win
  rw [QUNv.eoU_grade e i]
  refine width_scaled hε hu ha hy (hread.trans ?_)
  refine Finset.sum_le_sum fun c _ => ?_
  split
  · next hz =>
      rw [ite_eq_left (stencil_dist (Crec := Crec) (P := P) (γ := γ) hw hc hk hC i hb hs hn hb' c hz)]
  · exact ite_nonneg (abs_nonneg _) le_rfl

end QAShell
