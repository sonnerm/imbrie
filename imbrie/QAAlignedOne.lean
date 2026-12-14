import imbrie.QAEncoderProtectedSource
import imbrie.QAEncoderScope
import imbrie.QAEncoderUniform
import imbrie.QAGaugeAlignedPinch
import imbrie.QAGaugeGateRead
import imbrie.QAGaugeWeightAnchors
import imbrie.QAShellScope
import imbrie.QAShellSharp

/-! # Comparison of one complete pass using the two rates -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel
namespace QAAligned

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ} {L : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "ε₀" => QPConstEx.epsOf γ

variable {e : CD.Key} {k N : ℕ} {t : QUNv.TwoRun L}
  {E : I1RLDefs.LocIso (QUNear.UL L) (t.rA k).Y (t.rB k).Y}
  {S : Finset (QPT2Cat.crd (QPT2Cat.QuC e))} {d : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ}

local notation "φ₀" => (QAPair.dist (L := L) (Q := QPT2Cat.QuC e) 100000)
local notation "K₀" => inner L e
local notation "V₀" => QAGauge.postBox L e
local notation "W₀" => ((4:ℝ)/ε₀)

theorem reach (e : CD.Key) (k : ℕ) :
    ∀ z ∈ QAGauge.postBox L e k, ∀ w : Fin L, QAGauge.Triangle.within z w (833 * QPConstEx.aT (k+1)) → w ∈ inner L e k := by
  intro z hz w hw
  unfold QAGauge.Triangle.within at hw
  refine QULk.reachMargin 0 (QULd.pF 4000) (QUGSep.gk QPConstEx.parT) QULq.gdB L e 0 k z hz w ?_ ?_
  all_goals unfold QULd.pF; omega

theorem one_pass (hγ : (F₀).InRange γ) (hu : QAShell.UniformSmall P)
    (ok : t.OK N) (hk : k < N) (he : t.W.P.ε = ε₀)
    (hr : QAGauge.Triangle.GateRead t e k) (hclock : (t.rA k).Y.st.k = k+1)
    (ha : QAProtected.Prices.Access (t.rA k).Y (617 * QPConstEx.aT (k+1)))
    (hp : QAProtected.Prices.Prepares t k (K₀ k) (V₀ k))
    (hd : QAGauge.PairReady t k (K₀ k) (V₀ k))
    (hs : QAProtected.Prices.SplitsOn t.par (t.rA k) (V₀ k))
    (hs' : QAProtected.Prices.SplitsOn t.par' (t.rB k) (V₀ k))
    (hg : Gates t e k)
    (h0 : t.Y0'.st.part = t.Y0.st.part)
    (hist : QAGauge.Budget.History t N K₀ V₀ V₀ ε₀) (hn : ∀ i, 0 ≤ d i)
    (sp : QAGauge.Budget.Spatial ε₀ S φ₀ d)
    (hw : QAShell.WidthsOn t k E (V₀ k) P.densityBound ε₀ S φ₀ d)
    (past : QAProtected.Prices.Past t V₀ W₀ ε₀ S φ₀ d k)
    (pre : QAProtected.Prices.Prior t K₀ W₀ ε₀ S φ₀ d k E) :
    ∃ E', QAProtected.Prices.Passed t V₀ W₀ ε₀ S φ₀ d k E' := by
  obtain ⟨ht,hc⟩ := hu hγ
  have hf := hr.family
  rw [he] at hf
  have hb := (ok.okA k hk).book
  have hsc := QAShell.scope_of_history hγ ht hc hist hk hf hr.grades hclock hr.diam hb hr.roster
    (reach e k) hn sp (QAGauge.Budget.mild le_rfl) pre.major (QAProtected.Prices.earlier_major past)
  have hloc := QAShell.local_of_scope hγ hsc hr.valid hr.grades hclock (QAGauge.Triangle.dist_slow le_rfl) pre.high
  have hdis : QAShell.Distances t.W.P (t.rA k).Y k S φ₀ (V₀ k) := by
    intro a _ z _
    exact QAShell.sharp (P := t.W.P) (Y := (t.rA k).Y) hr.wf hr.coh hr.valid
      (congrArg PX.Params.s hf) hp.ratio hr.roster hr.pending hr.grades hr.floor hclock
      (congrArg PX.Params.a hf) (le_refl (100000 : ℝ)) z.1.1 a
  have hε := ht.pos
  have hW : ∀ i, 0 ≤ QAGauge.Budget.high ε₀ i := by
    intro i
    unfold QAGauge.Budget.high QADual.reserve
    positivity
  have hgate : QAGauge.Triangle.GateShift t k (V₀ k) (QAGauge.Triangle.toll k * (QAGauge.Budget.high ε₀ (k+1)/4)) (QAGauge.Budget.anchorW ε₀ k) S φ₀ d :=
    hg hb ha hd.left.disj hd.right.disj hn
      (mul_nonneg (QADual.toll_bounds k).1 (div_nonneg (hW _) (by norm_num)))
      (fun _ => mul_nonneg (hW k) (Real.rpow_nonneg hε.le _))
  obtain ⟨hm,han⟩ := QAShell.pass_of_scope hsc ok hr.valid hr.grades hd (QAShell.part_of_reg h0 pre.reg)
    (QFEcSplit.gateAll_rA t hp.ϑ k) (QFEcSplit.gateAll_rB t hp.ϑ' k) hp.left hp.right pre.high
    hw hloc hdis hgate
  have hres := hsc.residual_of_anchors ok hr.valid hp.heq hp.nn hd pre.high ⟨E,pre.low⟩ hw han
  have hpr : QAProtected.Prices.Priced t ok k hk E (V₀ k) W₀ S φ₀ d := by
    constructor
    · rw [he]; exact hres
    · rw [he]; exact hm
  have hw0 : 0 ≤ W₀ := by positivity
  have hpre : QAProtected.Prices.Prior t K₀ W₀ t.W.P.ε S φ₀ d k E := by rw [he]; exact pre
  have hpass := QAProtected.Prices.pass_pair (T := t) (K := K₀) (V := V₀) ok hk hp hw0 hn
    (fun u => QAProtected.Prices.split_zero (T := t) (j := k) ha hs hs' E t.W.P.ε u S φ₀ d) hpre hpr
  rw [he] at hpass
  exact hpass

end QAAligned
