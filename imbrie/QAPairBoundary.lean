import imbrie.QAPairDiff
import imbrie.QAPairEdge
import imbrie.QAPairPhysical
import imbrie.QAPrefixBound

/-! # A full physical two-point bound for a single left-boundary move -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAPair
variable {e : CD.Key} {r : QPT1Price.RowKey} {x y : QPT1Price.coords e → ℝ} {k : QPT1Price.coords e}

variable {Crec : QRPC.ConstRec} {P : DisorderLaw} {γ : ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar

theorem boundary {S : Finset (QPT1Price.coords e)} (hγ : (F₀).InRange γ) (L : ℕ)
    (h : AtSite S (CD.lo e) x y) (hs : Side x y)
    (hx : x ∈ QPDR.Prod (QPDRA.Ar ((F₀).n γ).τ0 e r))
    (hy : y ∈ QPDR.Prod (QPDRA.Ar ((F₀).n γ).τ0 e r))
    (φ : QPT1Price.coords e → Fin L → ℝ)
    (hφ : ∀ k ∈ S, ∀ i, φ k i ≤ |(((i.val : ℤ) - k.1.1 : ℤ) : ℝ)|) :
    QFEtStart.PrefTwo F₀ γ L e r 2 (QPConstEx.epsOf γ) 159 S φ (QAJet.prefixSec (QPConstEx.epsOf γ))
      x y := by
  obtain ⟨hτ, hε, he1, -, -⟩ := QAPrefixBound.ready hγ
  let p := (F₀).P γ
  let nm := (F₀).n γ
  have ht : nm.τ0 ≤ 1 := QPConstEx.τT_le_one P.densityBound
  let A : Move (QUJetPref.setup p nm 0) := {
    x := QPRLT1.ofBox e x
    y := QPRLT1.ofBox e y
    mask := QPRLT1.maskL e r
    z := CD.lo e
    δ := ∑ j ∈ S, |x j-y j|
    δ0 := Finset.sum_nonneg fun _ _ => abs_nonneg _
    τ0 := hτ
    τ1 := ht
    e0 := Real.rpow_pos_of_pos hε _
    e1 := he1
    χ0 := QUJetCalc.witness_abs_le
    χ1 := QUJetCalc.witness_abs_deriv_le
    tx := fun i _ => tr_one hx i
    ty := fun i _ => tr_one hy i
    tr := fun i => h.price (fun w => transverse (QPRLT1.ofBox e w) i) (fun _ _ _ hh => hh.tr_le i)
    de := fun s => h.price (fun w => bareEnergy (QPRLT1.ofBox e w) 0 s) (fun _ _ _ hh => hh.energy s)
    cut := fun I => h.price (fun w => rad 0 (QPRLT1.ofBox e w) I) (fun _ _ _ hh => hh.radius _)
    away := h.away
    lower := h.lower hs ht hx hy }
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
  apply columns A L hb S φ (fun j => |x j-y j|) rfl
  intro j hj i
  have h1 := hφ j hj i
  rw [h.1 j hj] at h1
  exact h1

end QAPair
