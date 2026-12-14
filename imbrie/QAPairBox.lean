import imbrie.QAPairDiff
import imbrie.QAPairAway
import imbrie.QAPairPhysical
import imbrie.QAPrefixBound

/-! # A full physical two-point bound for one non-collar box coordinate -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAPair
variable {e : CD.Key} {r : QPT1Price.RowKey} {x y : QPT1Price.coords e → ℝ} {k : QPT1Price.coords e}

variable {Crec : QRPC.ConstRec} {P : DisorderLaw} {γ : ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar

theorem single (hγ : (F₀).InRange γ) (L : ℕ)
    (h : Only x y k) (hk : k.1.1 ≠ CD.lo e)
    (hx : x ∈ QPDR.Prod (QPDRA.Ar ((F₀).n γ).τ0 e r))
    (hy : y ∈ QPDR.Prod (QPDRA.Ar ((F₀).n γ).τ0 e r))
    (φ : QPT1Price.coords e → Fin L → ℝ)
    (hφ : ∀ i, φ k i ≤ |(((i.val : ℤ) - k.1.1 : ℤ) : ℝ)|) :
    QFEtStart.PrefTwo F₀ γ L e r 2 (QPConstEx.epsOf γ) 159 {k} φ
      (QAJet.prefixSec (QPConstEx.epsOf γ)) x y := by
  obtain ⟨hτ, hε, he1, -, -⟩ := QAPrefixBound.ready hγ
  let p := (F₀).P γ
  let nm := (F₀).n γ
  have ht : nm.τ0 ≤ 1 := QPConstEx.τT_le_one P.densityBound
  let A : Move (QUJetPref.setup p nm 0) := {
    x := QPRLT1.ofBox e x
    y := QPRLT1.ofBox e y
    mask := QPRLT1.maskL e r
    z := k.1.1
    δ := |x k-y k|
    δ0 := abs_nonneg _
    τ0 := hτ
    τ1 := ht
    e0 := Real.rpow_pos_of_pos hε _
    e1 := he1
    χ0 := QUJetCalc.witness_abs_le
    χ1 := QUJetCalc.witness_abs_deriv_le
    tx := fun i _ => tr_one hx i
    ty := fun i _ => tr_one hy i
    tr := h.tr_le
    de := h.energy
    cut := fun _ => h.radius _
    away := h.away
    lower := fun a ha _ hn _ => h.lower hk ht hx hy a ha hn }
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
  exact column A L hb k φ (fun j => |x j-y j|) rfl hφ

end QAPair
