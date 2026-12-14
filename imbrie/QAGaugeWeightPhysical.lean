import imbrie.QAGaugeG6
import imbrie.QAGaugeWeightBox

/-! # Physical weighted inventories at both ends of a pass -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.RP

namespace QAGauge.Budget

variable {L : ℕ} {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "ε₀" => QPConstEx.epsOf γ

theorem physical_bank (hγ : (F₀).InRange γ) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (hL : 0 < L) (m : ℕ) (V : Finset (Fin L)) :
    AtomBank ((F₀).runAt γ ω L m).1.st V ε₀ ∧
    AtomBank (Physical F₀ γ ω m) V ε₀ ∧ PendBank (Physical F₀ γ ω m) V ε₀ := by
  let F := F₀
  let W := F.Pr γ ω
  let Y := (F.runAt γ ω L m).1
  let Z := gpassZ W Y
  have h := QXFinal.legal_X P.densityBound hγ
  have hG := (QPFacts.run_inv h hu L m).1
  have hV : W.Valid := PX.SJ.withRq_valid F.bp (F.P γ) ω 0 h.valid
  have hp := gpassZ_laws (L := L) W ω 0 _ _ hV
    (PX.SJ.withRq_small F.bp (F.P γ) ω 0 h.small_θ)
    (PX.SJ.withRq_compat F.bp (F.P γ) ω 0 h.compat) hu
  have hd (j : ℕ) : W.Dprev j ≤ QPConstExCI.DsT := by
    have hsame : W.Dprev j = (F.P γ).Dprev j := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Params.Dprev,Params.Dprev,ih]; rfl
    exact hsame.trans_le (dprev_bound P QUConst.qStar hγ j)
  have hi := hp.inter Y hG
  have hJ := hp.j10 Y hG
  obtain ⟨hε,he⟩ := QPConstEx.eps_of_inRange (QPConstEx.inRange_of_c hγ)
  have hs := he.le.trans (QPConstEx.εb_le_δT _)
  have hsm := raw_small P QUConst.qStar (QUConst.condQ_qStarg (Crec := Crec) P).S_pos hγ
  refine ⟨atom_bank hG.wf.j0 hG.hist hL ?_ hε hs hsm,
    atom_bank hi.j0 (hp.hist Y hG) hL ?_ hε hs hsm,pend_bank hi.j0 (hp.hist Y hG) ?_ hε hs⟩
  · intro y p
    exact (hG.wf.j10.Npos y p).trans (pow_le_pow_left₀ (PX.Dprev_nonneg W _) (hd _) _)
  · intro y p
    exact (hJ.Npos y p).trans (pow_le_pow_left₀ (PX.Dprev_nonneg W _) (hd _) _)
  · intro y p
    refine (hJ.Nres y p).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (raw_pow_le (PX.Dprev_nonneg W _) (hd _) QPConstExCI.one_le_DsT le_rfl)
      (zero_le_two.trans QPConstEx.CresT_ge_two)

end QAGauge.Budget
