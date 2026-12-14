import imbrie.QAEncoderLocal

/-! # The physical clock and high comparison give all local charges -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QAShell
variable {L j : ℕ} {κ : Type} {W : ℝ}
    {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
    {T : QUNv.TwoRun L} {V : Finset (Fin L)}
    {E : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y}

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "ε₀" => QPConstEx.epsOf γ
local notation "r₀" => (fun _ : ℕ => (157:ℝ))

variable {N : ℕ} {B A₀ U : ℕ → Finset (Fin L)}

theorem size_gamma {p : Params} (hf : p = {QPConstEx.PT p.ε with rq := p.rq})
    (he : 0 < p.ε) (hu : p.ε ≤ 1) : 0 ≤ p.Γ ∧ p.Γ ≤ p.ε := by
  have hB : p.B = 162 := congrArg Params.B hf
  unfold Params.Γ
  rw [hB]
  exact ⟨Real.rpow_nonneg he.le _,
    (Real.rpow_le_rpow_of_exponent_ge he hu (by norm_num : (1:ℝ) ≤ 162-1)).trans_eq
      (Real.rpow_one _)⟩

theorem local_actual (hγ : (F₀).InRange γ) (htiny : Tiny ε₀)
    (he : T.W.P.ε = ε₀) (h : QAGauge.Budget.History T N B A₀ U ε₀) (hj : j < N)
    (hp : T.W.P.Valid) (hf : T.W.P = {QPConstEx.PT T.W.P.ε with rq := T.W.P.rq})
    (h4 : J4 T.W.P (T.rA j).Y.st) (hh : (T.rA j).Y.st.k = j+1)
    (ha : QLPass.AllDiam (617 * QPConstEx.aT (j+1)) (T.rA j).Y) (hb : I1RPShell.Book (T.rA j).Y)
    (hR : ∀ z ∈ V, ∀ w : Fin L, QAGauge.Triangle.within z w (833 * QPConstEx.aT (j+1)) → w ∈ B j)
    (hW : 1 ≤ W) (hd : ∀ c, 0 ≤ dv c) (hs : QAGauge.Triangle.Slow φ)
    (hm : QAGauge.Monitor (B j) (QADual.reserve W ε₀ j) ε₀ 157 S φ dv
      ((QAGauge.rateLedger T (QADual.reserve W ε₀) r₀ ε₀ φ).a j) E)
    (hmj : QAGauge.Major (B j) (T.rA j).Y T.W.P.Γ) (hm' : QAGauge.Budget.EarlierMajor T U j) :
    LocalBound T j (B j) V E (QADual.reserve W ε₀ j) S φ dv P.densityBound := by
  have hw := zero_le_one.trans hW
  have hge := QADual.reserve_ge hw htiny.pos htiny.one
  have hmo := QADual.reserve_mono hw htiny.pos htiny.one
  have h' : QAGauge.Budget.History T N B A₀ U T.W.P.ε := he.symm ▸ h
  have hx : Tiny T.W.P.ε := he.symm ▸ htiny
  obtain ⟨h₁,h₂⟩ := size_gamma hf hx.pos hx.one
  have ho := atoms_at h' hj h₁ h₂ hmj hm'
  refine ho.local_bound (A := QADual.reserve W ε₀) (r := r₀) hp hf hx ?_ ?_ h4 hh ha hb hR
    (hW.trans (hge j)) hd hs (fun k hk => ⟨hw.trans (hge _),hmo hk,le_rfl⟩) ?_ hmj
  · rw [he]
    exact QAGauge.raw_small P QUConst.qStar (by norm_num [QUConst.qStar]) hγ
  · rw [he]
    exact fun _ hn _ hk => inverseWidth_five hγ hn hk
  · rw [he]
    exact hm

end QAShell
