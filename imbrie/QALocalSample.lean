import imbrie.QALocalStock
import imbrie.QAGaugeG6

/-! # Inventory at the physical witness before and after the pass -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.RP

namespace QAProtected.Local
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₂" => QXFinal3.T3g Crec P QUConst.qStar

theorem physical_stock (hγ : (F₀).InRange γ) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (L m : ℕ) :
    Stock ((F₀).runAt γ ω L m).1.st ∧ Stock (QAGauge.Physical F₀ γ ω (L := L) m) := by
  let F := F₀
  let W := F.Pr γ ω
  let Y := (F.runAt γ ω L m).1
  let Z := gpassZ W Y
  have h := QUDRFin.legal_F3g P QUConst.qStar hγ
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
    exact hsame.trans_le (QAGauge.dprev_bound P QUConst.qStar hγ j)
  constructor
  · exact stock hG.wf.j0 hG.hist (PX.Dprev_nonneg W Y.st.k) (hd _) hG.wf.j10.ord hG.wf.j10.Nres
  · have hi := hp.inter Y hG
    have hJ := hp.j10 Y hG
    refine stock hi.j0 (hp.hist Y hG) (PX.Dprev_nonneg W (Z.st.k+1)) (hd _) ?_ hJ.Nres
    intro z p s hs
    have hh := hJ.ordw z p s ∅ hs (by simp)
    rw [Finset.sum_empty, add_zero] at hh
    exact hh

theorem witness_stock (hγ : (F₀).InRange γ) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (L j m : ℕ) (hm : m ≤ j) :
    let Z := QULi.fW F₀ γ L ω (SB.mask ((F₀).n γ) ω) (QPD4.hR F₀ γ ω L j) m
    Stock Z.st ∧ Stock (I1JPass.gpassF ((F₀).Pr γ ω) Z).st := by
  intro Z
  have h := QUDRFin.legal_F3g P QUConst.qStar hγ
  have hτ := QPConstEx.τT_pos P.densityBound
  have hR' := QUDelRun.runFacts (T := T₂) h (T₂).fp.ϑ_one hτ (L := L) hu
  have he : Z.st = ((F₀).runAt γ ω L m).1.st :=
    (QULg.st_full (T := T₂) h (T₂).fp.ϑ_one hτ hu L j m hm).trans (hR'.st_eq j m hm).symm
  have he' : (I1JPass.gpassF ((F₀).Pr γ ω) Z).st = QAGauge.Physical F₀ γ ω m :=
    QAGauge.physical_full (T := T₂) h (T₂).fp.ϑ_one hτ hu L j m hm
  rw [he,he']
  exact physical_stock hγ hu L m

end QAProtected.Local
