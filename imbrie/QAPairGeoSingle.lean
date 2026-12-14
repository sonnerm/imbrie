import imbrie.QAPairAway
import imbrie.QAPairDiff
import imbrie.QAPairGeoFee
import imbrie.QAPairInsert
import imbrie.QAPairMask
import imbrie.QAPairPhysical
import imbrie.QAPrefixBound

/-! # A single-column move with unbounded exterior data and adjustable slope -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAPair
variable {e : CD.Key} {S : Finset (QPT1Price.coords e)} {x y : QPT1Price.coords e → ℝ}
  {W us C : ℝ}
variable {Crec : QRPC.ConstRec} {P : DisorderLaw} {γ : ℝ} {μ : ℤ → Bool}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "ε₀" => QPConstEx.epsOf γ

theorem geo_single (hγ : (F₀).InRange γ) (L : ℕ) {k : QPT1Price.coords e}
    (h : Only x y k)
    (hx : PhysicalMask ((F₀).n γ).τ0 μ (CD.box e) x)
    (hy : PhysicalMask ((F₀).n γ).τ0 μ (CD.box e) y)
    (hW : 2 ≤ W) (hu : us ≤ 159) (hC : 1 ≤ C) :
    ForMask F₀ γ L e μ W ε₀ us {k} (dist C) (QAJet.prefixSec ε₀) x y := by
  obtain ⟨hτ, hε, he1, -, -⟩ := QAPrefixBound.ready hγ
  let p := (F₀).P γ
  let nm := (F₀).n γ
  have ht : nm.τ0 ≤ 1 := QPConstEx.τT_le_one P.densityBound
  let A : Move (QUJetPref.setup p nm 0) := {
    x := QPRLT1.ofBox e x
    y := QPRLT1.ofBox e y
    mask := μ
    z := k.1.1
    δ := |x k-y k|
    δ0 := abs_nonneg _
    τ0 := hτ
    τ1 := ht
    e0 := Real.rpow_pos_of_pos hε _
    e1 := he1
    χ0 := QUJetCalc.witness_abs_le
    χ1 := QUJetCalc.witness_abs_deriv_le
    tx := fun i hi => (hx i hi).1
    ty := fun i hi => (hy i hi).1
    tr := h.tr_le
    de := h.energy
    cut := fun _ => h.radius _
    away := h.away
    lower := fun a ha h0 _ _ => ⟨hx.lower a ha h0, hy.lower a ha h0⟩ }
  have hFT : (QPConstEx.FT P.densityBound).InRange γ := QPConstEx.inRange_of_c hγ
  obtain ⟨hε0, hεb⟩ := QPConstEx.eps_of_inRange hFT
  have hε1 : QPConstEx.epsOf γ ≤ 1 :=
    (hεb.le.trans (QPConstEx.εb_le_half _)).trans (by norm_num)
  have hεe : QPConstEx.epsOf γ ≤ QPConstEx.epsOf γ ^ QPConstEx.κT := by
    have := Real.rpow_le_rpow_of_exponent_ge hε0 hε1
      (by unfold QPConstEx.κT; norm_num : QPConstEx.κT ≤ 1)
    rwa [Real.rpow_one] at this
  have hc : |p.γ| = QPConstEx.epsOf γ ^ (162 : ℕ) := by
    have h1 : p.γ = |γ| := QPConstEx.PT_coupling γ
    rw [h1, abs_abs, ← QPConstEx.epsOf_pow γ, ← Real.rpow_natCast]
    norm_num
  have hb := physical A rfl hc hε hεe (hεb.le.trans (QPConstEx.εb_le_ePre _))
  have hb' : Bounds A W ε₀ us (QAJet.prefixSec ε₀) :=
    ⟨hb.W0.trans hW, hb.ε0, hb.slope1.trans hW, hb.slope.trans hW,
      hb.decay.trans (Real.rpow_le_rpow_of_exponent_ge hε0 hε1 hu),
      hb.ratio, hb.atoms, hb.ords, hb.pending⟩
  exact column A L hb' k (dist C) (fun j => |x j-y j|) rfl (dist_le hC k)

theorem geo_prefix (hγ : (F₀).InRange γ) (L : ℕ)
    (hx : PhysicalMask ((F₀).n γ).τ0 μ (CD.box e) x)
    (hy : PhysicalMask ((F₀).n γ).τ0 μ (CD.box e) y)
    (hW : 2 ≤ W) (hu : us ≤ 159) (hC : 1 ≤ C)
    (hoff : ∀ j, j ∉ S → x j = y j) :
    ForMask F₀ γ L e μ W ε₀ us S (dist C) (QAJet.prefixSec ε₀) x y := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    have he : x = y := funext fun j => hoff j (by simp)
    rw [he]
    exact emptyG ..
  | @insert k S hk ih =>
    let z := Function.update x k (y k)
    have hz : z k = y k := Function.update_self _ _ _
    have he : ∀ j, j ≠ k → z j = x j := fun _ hj => Function.update_of_ne hj _ _
    have hm := hx.splice hy k
    have hn : ∀ j ∈ S, z j = x j := fun j hj => he j (by rintro rfl; contradiction)
    refine combineG hk hz hn (geo_single hγ L (fun j hj => (he j hj).symm)
      hx hm hW hu hC) (ih hm ?_)
    intro j hj
    by_cases h : j = k
    · subst j; exact hz
    · exact (he j h).trans (hoff j (by simp [h, hj]))

end QAPair
