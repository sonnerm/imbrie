import imbrie.QAGaugeWindowStart
import imbrie.QAPrefixBound

/-! # Masked size bound at every actual geometric start -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QAGauge
variable {L : ℕ} {Crec : QRPC.ConstRec} {P : DisorderLaw} {γ : ℝ}

local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "ε₀" => QPConstEx.epsOf γ

theorem geo_major_start (hγ : (F₀).InRange γ) {μ : ℤ → Bool}
    {ω : Disorder} (hw : ∀ i, 0 ≤ i → |transverse ω i| ≤ 1) (V : Finset (Fin L)) :
    Major V (FC.fstartY ((F₀).Pr γ ω) ((F₀).n γ) μ ω 0 L ((F₀).plus L)) ((F₀).P γ).Γ := by
  obtain ⟨hτ,hε,he1,-,-⟩ := QAPrefixBound.ready hγ
  let p := (F₀).Pr γ ω
  let nm := (F₀).n γ
  have ht : nm.τ0 ≤ 1 := QPConstEx.τT_le_one P.densityBound
  have hag : ∀ I, Birth.Records.AgreeOn I ω ω :=
    fun _ => ⟨fun _ _ => ⟨rfl,rfl⟩,fun _ _ _ => rfl⟩
  let A : QAPair.Move (QUJetPref.setup p nm 0) := {
    x := ω
    y := ω
    mask := μ
    z := 0
    δ := 0
    δ0 := le_rfl
    τ0 := hτ
    τ1 := ht
    e0 := Real.rpow_pos_of_pos hε _
    e1 := he1
    χ0 := QUJetCalc.witness_abs_le
    χ1 := QUJetCalc.witness_abs_deriv_le
    tx := hw
    ty := hw
    tr := fun _ => by rw [sub_self,abs_zero]
    de := fun _ => by rw [sub_self,abs_zero]
    cut := fun _ => by rw [sub_self,abs_zero]
    away := fun _ _ => hag _
    lower := fun _ _ _ hh _ => (hh (hag _)).elim }
  have hFT : (QPConstEx.FT P.densityBound).InRange γ := QPConstEx.inRange_of_c hγ
  obtain ⟨hε0,hεb⟩ := QPConstEx.eps_of_inRange hFT
  have hε1 : ε₀ ≤ 1 := (hεb.le.trans (QPConstEx.εb_le_half _)).trans (by norm_num)
  exact start_sizes A (prefix_base (p := p) (n := nm) hε0
    (prefix_margin hε0 hε1 hτ (hεb.le.trans (QPConstEx.εb_le_ePre _)))) ((F₀).plus L) V

end QAGauge
