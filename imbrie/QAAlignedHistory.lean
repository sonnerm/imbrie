import imbrie.QAAlignedFloors
import imbrie.QAAlignedSample
import imbrie.QAEncoderDirectCanon
import imbrie.QAEncoderDirectCover
import imbrie.QAGaugeDomain
import imbrie.QAGaugeDomainKept
import imbrie.QAGaugeWeightHistory
import imbrie.QAGaugeRosterND

/-! # Weight history on the selected rows -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW
namespace QAAligned

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {Y : GState L} {V : Finset (Fin L)} {ω : Disorder}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar
local notation "ε₀" => QPConstEx.epsOf γ

theorem source {ρ : QPFRow.FormalRow} {x : ρ.κ → ℝ}
    (hu : AJGood.UnitBox (ρ.emb x)) (hR : QFInrRegDef.RowRegII ρ x ρ.clock)
    (y : ρ.κ → ℝ) :
    QAGauge.Budget.Source (pair ρ x y) ρ.clock := by
  refine ⟨hu,?_,fun k _ => QFEgLd.bareOK_runG ρ (QPFRow.ownG ρ x) (fun _ _ => false) x k,
    fun k _ => QAGauge.post_bare ρ (QPFRow.ownG ρ x) (fun _ _ => false) x k,
    fun k _ => finiteA (y := y) hR k,?_⟩
  · rintro (i|a) ⟨_,_,he⟩
    · change AtomKind.bare _ = _ at he; cases he
    · change AtomKind.pos _ _ _ _ = _ at he; cases he
  · intro k _ τ h
    exact Bool.false_ne_true h |>.elim

theorem history (hγ : (F₀).InRange γ) (cut : QPBXTCStop.CutFam F₀ γ)
    (hl : QULt.ClsStepB T₀ F₀ γ 0 4000) :
    QAGauge.Box.Kept F₀ γ cut fun L e _ c => ∀ r ∈ c.rows,
      let ρ := QPFRow.rowII T₀ F₀ γ L e c r
      let D := QAGauge.Box.dom T₀ F₀ γ L e c
      ∀ x ∈ D, ∀ y, QAGauge.Budget.History (pair ρ x y) ρ.clock (inner L e)
        (QAGauge.postBox L e) (QAGauge.postBox L e) ε₀ := by
  intro L ω j i t hcap u hu hne keep hlt r hr ρ D x hx y
  let pv := fun _ : PX.FH.BirthRec => true
  let e := QPT2Cover.key F₀ γ ω L j i
  let c := QPBXTCCert.recC F₀ γ L ω j i pv keep u
  have hR : ∀ z, QFInrRegDef.RowRegII ρ z ρ.clock := fun z =>
    baseReg <| QFInrRegII.regRecII_F3g P QUConst.qStar hγ L ω j i t hcap pv keep u (fun _ => 0) r z ρ.clock
      (Nat.le_succ_of_le (hlt r hr).le)
  refine ⟨source (ρ := ρ) (x := x) hx.2 (hR x) y,
    all_weights hγ cut hl L ω j i t hcap pv u hu hne keep r hr x y,
    fun k _ m hm => (inner_anti L e hm).trans (next_sub L e m),
    fun _ _ => Finset.Subset.refl _,
    fun k hk => all_floors P QUConst.qStar hγ cut hl L ω j i t hcap pv u hu hne keep r hr x y k hk.le,
    all_sample P QUConst.qStar hγ cut hl L ω j i t hcap pv u hu hne keep r hr x y⟩

end QAAligned
