import imbrie.QAGaugeMirror
import imbrie.QAEncoderProtectedShift

/-! # Sampled states for the entire pre-pass window -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAProtected
namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e

variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}
local notation "T₀" => QARoster.pair F₀ p₀ γ L e (Prod.fst r) x y
local notation "V₀" => Local.windows Crec P L e
local notation "TG" => shifted F₀ p₀ γ L e n r x y
local notation "Z₀" => QULk.KgT 0 (QULd.pF 833) (QUGSep.gk QPConstEx.parT) QULq.gdB L e J₀
local notation "T₂" => QXFinal3.T3g Crec P QUConst.qStar

theorem physical_samples (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty) (hj : j < J₀) :
    ∃ (ω : Disorder) (_ : AJGood.UnitBox ω) (Z W : PX.PW.GState L),
      Nonempty (I1RLDefs.LocIso (Z₀ j) ((TG).rA j).Y Z) ∧ Z.st = ((F₀).runAt γ ω L j).1.st ∧
      Nonempty (I1RLDefs.LocIso (V₀ j) ((TG).zA j) W) ∧ W.st = QAGauge.Physical F₀ γ ω (L := L) j := by
  obtain ⟨ω,N,hW,_,hL⟩ := QFTyIDr.wit_of_rowBaseC hr
  have he : J₀ = N := QPT1Price.jOf_eq hW.2.2.2.2.1
  subst N
  have ht := QUZi.ivmidZ_F3Bg P QUConst.qStar hγ hW hL (cp := 833) (r0 := 0)
    le_rfl (by decide) (by decide)
  obtain ⟨e0,_⟩ := ht.1 j (Nat.le_succ_of_le hj.le)
  obtain ⟨e1,_⟩ := ht.2.1 j (Nat.lt_succ_of_lt hj)
  have hl := QUDRFin.legal_F3g P QUConst.qStar hγ
  let D := (F₀).D L
  let x₀ := QPT2Moment.sample (QPT1Price.coords e) ω
  obtain ⟨a⟩ := QUZx.sameRoster_runLD (par' := p₀) (r := r.1) hl D D x x₀ j
  obtain ⟨b⟩ := QUZx.sameRoster_passD (par' := p₀) (r := r.1) hl D D x x₀ j
  obtain ⟨⟨a'⟩,⟨b'⟩⟩ := QULe.sameRoster_run (par := p₀) (W := QPT1Def.WT F₀ p₀ γ (QPRLT1.ofBox e x₀)) (D := D)
    (ω := QPRLT1.ofBox e x₀) (o := 0)
    (Y0 := PX.FC.fstartY ((F₀).Pr γ (QPRLT1.ofBox e x₀)) ((F₀).n γ) (QPRLT1.maskL e r.1) (QPRLT1.ofBox e x₀) 0 L ((F₀).plus L))
    (F0 := I1Geom.reg0) (H := QPRLT1.decH r.1.1) rfl (QPRLT1.decH_sorted r.1.1)
    (PX.SJ.withRq_valid (F₀).bp ((F₀).P γ) (QPRLT1.ofBox e x₀) 0 hl.valid)
    (QULh.minv_start hl (QPRLT1.ofBox e x₀) (QPRLT1.maskL e r.1) (QPRLT1.ofBox e x₀) 0 ((F₀).plus L)).pendGF j
  let Z := QULi.fW F₀ γ L ω (PX.SB.mask ((F₀).n γ) ω) (QPD4.hR F₀ γ ω L J₀) j
  let W := I1JPass.gpassF ((F₀).Pr γ ω) Z
  refine ⟨ω,hW.1,Z,W,⟨?_⟩,?_,⟨?_⟩,?_⟩
  · change I1RLDefs.LocIso (Z₀ j) ((T₀).rA j).Y Z
    rw [Local.own]
    exact (I1RLDefs.LocIso.ofRIso a _).trans ((I1RLDefs.LocIso.ofRIso a' _).trans
      (e0.mono (QULk.KgT_sub_KT _ _ _ _ _ _ _ j)).symm)
  · have hτ := QPConstEx.τT_pos P.densityBound
    have hR' := QUDelRun.runFacts (T := T₂) hl (T₂).fp.ϑ_one hτ (L := L) hW.1
    exact (QULg.st_full (T := T₂) hl (T₂).fp.ϑ_one hτ hW.1 L J₀ j hj.le).trans
      (hR'.st_eq J₀ j hj.le).symm
  · change I1RLDefs.LocIso (V₀ j) ((T₀).zA j) W
    unfold QUNv.TwoRun.zA
    rw [Local.own,Local.window_step hj]
    exact (I1RLDefs.LocIso.ofRIso b _).trans ((I1RLDefs.LocIso.ofRIso b' _).trans e1.symm)
  · exact QAGauge.physical_full (T := T₂) hl (T₂).fp.ϑ_one (QPConstEx.τT_pos P.densityBound) hW.1 L J₀ j hj.le

end Prices
end QAProtected
