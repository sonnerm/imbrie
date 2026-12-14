import imbrie.QAAlignedFloor
import imbrie.QAEncoderDirectCover
import imbrie.QAEncoderProtectedInitialize
import imbrie.QAEncoderProtectedSoft
import imbrie.QAGaugeWindowReady

/-! # Preparation of the aligned pass at the current clock -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.PW
namespace QAAligned

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {Y : GState L} {V : Finset (Fin L)} {ω : Disorder}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar
local notation "ε₀" => QPConstEx.epsOf γ

variable {e : CD.Key} {k N : ℕ} {t : QUNv.TwoRun L}

theorem crowd (ok : t.OK N) (hk : k < N) (h : QAGauge.Triangle.GateRead t e k)
    (hn : QAGauge.NonnegWeights t.Y0)
    (hd : I1TCover.RegDisj (t.rA k).F) (hg : ∀ s, 0 ≤ t.W.ϑ s ∧ t.W.ϑ s ≤ 1)
    (hu : t.W.P.ε ≤ 1/4) (hx : t.W.P.ε ≤ t.W.P.δaux)
    (hf : PriceFloor (QAGauge.radiusFloor t.W.P.ε) t.W.P (t.rA k).Y) :
    QADual.CrowdHere t.par t.W.P (t.rA k) (QAGauge.postBox L e k) := by
  intro ho a hc hv
  have hw := QAGauge.NonnegWeights.run (T := t) hn h.valid k
  refine QAGauge.completed_PT t.par h.family h.valid hu hx h.grades ho hw (ok.okA k hk).book
    (QRLE.units_disj _ _ hd) ?_ hf a hc hv
  intro v hm
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hm
  exact QFEcSplit.gateAll_rA t hg k z.iv

theorem price_weaken {Y : GState L} {p : PX.Params} {a b : ℝ} (h : a ≤ b)
    (hf : PriceFloor b p Y) : PriceFloor a p Y := fun i => h.trans (hf i)

omit [QRPC.Adm Crec] in
theorem prepare {e : CD.Key} {c : QPT2Cat.T2Class} (hγ : (F₀).InRange γ) (r : QPT2Cat.KRow)
    (x y : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ) :
    let ρ := QPFRow.rowII T₀ F₀ γ L e c r
    let T := pair ρ x y
    T.OK ρ.clock → k < ρ.clock → QAGauge.Triangle.GateRead T e k →
    QAGauge.PairReady T k (inner L e k) (QAGauge.postBox L e k) →
    QUSv.ZInv (inner L e k) (T.rA k).Y.st →
    QUSv.ZInv (inner L e k) (T.rB k).Y.st →
    PriceFloor (QPConstEx.τT P.densityBound) T.W.P (T.rA k).Y →
    QAProtected.Prices.Prepares T k (inner L e k) (QAGauge.postBox L e k) := by
  intro ρ T ok hk h hd ha hz hf
  have hn : QAGauge.NonnegWeights T.Y0 :=
    QAGauge.NonnegWeights.start (QPFRow.W ρ x).P (ρ.F.n ρ.γ) ρ.mask (ρ.emb x) 0 (ρ.F.plus ρ.L)
  obtain ⟨hu,hm⟩ := QAGauge.small_geo hγ
  have heq : T.W'.P.Γ = T.W.P.Γ :=
    (rfl : T.W'.P.Γ = ε₀ ^ (162 - 1 : ℝ)).trans (rfl : ε₀ ^ (162 - 1 : ℝ) = T.W.P.Γ)
  exact ⟨h.valid,hn,heq,QFEcSplit.psiPD_fpT,QFEcSplit.fpT_gate,QFEcSplit.psiPD_fpT,
    QFEcSplit.fpT_gate,post_sub L e k,ha,hz,h.grades,rfl,rfl,QAProtected.Prices.small_eps hγ,h.floor,
    crowd ok hk h hn hd.left.disj QFEcSplit.fpT_gate hu h.small (price_weaken hm hf)⟩

end QAAligned
