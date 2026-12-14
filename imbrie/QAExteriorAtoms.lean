import imbrie.QAExteriorData

/-! # Diameter transfer and full support at arbitrary exterior intervals -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QAExterior

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {b : FH.BirthRec}

local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1

variable (h : Window Crec P γ L e n r b)
include h

theorem after_diam (ω : Disorder) (j : ℕ) (hj : j < b.k) :
    QLPass.AllDiam (762 * QPConstEx.aT (j+1)) (QRLE.zS T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j) := by
  obtain ⟨ω₀,t,hW,_,_⟩ := QFTyIDr.wit_of_rowBaseC h.row
  have hL := QUDRFin.legal_F3g P QUConst.qStar h.range
  have ht := QUSur.jOf_wit hL hW
  have hjt : j ≤ t + 1 := by have := h.last; omega
  have hd := QULr.allDiam_postLg P QUConst.qStar hL hW hjt
  obtain ⟨g,H,hA,hh⟩ := restricted h
  let μ := QPT2Cat.maskFn (QPT2Cat.Qu e) (QALocalBirth.cls r.1)
  obtain ⟨e1⟩ := QRLE.sameRoster_passZ2 (T := T₀) (L := L) hL (FH.Hist.restrict (QPT1Price.Qiv e) H)
    μ ω (QPLR.wL e ω₀) j
  obtain ⟨e2⟩ := (QULt.sameRoster2 (T := T₀) hL hA (QPT1Price.Qiv e) (L := L) ω μ j).2
  have hfp : (T₀).fp.ϑ = (T₀).ϑ := rfl
  rw [QRLE.zS, QRLE.zst_mSide]
  unfold QRM11L.zD QRM11L.runD QRM11L.startD
  rw [QRLE.WT_eq_wpar T₀ F₀ γ ω hfp, hh]
  refine QULk.allDiam_of_rIso e2 (QULk.allDiam_of_rIso e1 ?_)
  rw [← hh]
  exact hd

variable {x : QPT1Price.coords e → ℝ}
  (hl : QUGCdRun.LocRunHyp (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
    ((QXFinal3.F3g Crec P QUConst.qStar).D L) x)

include hl

local notation "A₀" => QRLE.rS T₀ F₀ γ L e (QALocalBirth.cls (Prod.fst r)) (QPRLT1.ofBox e x)

theorem before_supp {j : ℕ} (hj : j < b.k) :
    QUSv.ZInv Finset.univ (A₀ j).Y.st ∧ I1VFrame.FA (A₀ j).Y.st ∧
      I1WHerm.HermSt (A₀ j).Y.st := by
  have hh := QUGCdRun.h1_wRunC (par := p₀) (W := QPT1Def.WT F₀ p₀ γ (QPRLT1.ofBox e x))
    (D := (F₀).D L) (ω := QPRLT1.ofBox e x) (o := 0) (F0 := I1Geom.reg0)
    (H := QPRLT1.decH r.1.1) hl.start rfl
    (QPT1Price.jOf (F₀).par e) hl.clock j (hj.le.trans h.last)
  rw [show A₀ j = QRM11L.runD T₀ F₀ γ L e (QALocalBirth.cls r.1) (QPRLT1.ofBox e x) j from
    QRLE.run_mSide _ _ _ _ _ _ _ _]
  exact ⟨QUSv.ZInv.of_exact hh.1.1.s hh.1.2 _,hh.1.1.FA,hh.1.1.herm⟩

theorem primitive {j : ℕ} (hj : j < b.k) :
    QRLE.PrimSide (QRLE.KmR F₀ γ L b j) (QRLE.KR F₀ γ L b j) Finset.univ (A₀ j) := by
  obtain ⟨g,H,hA,hh⟩ := restricted h
  obtain ⟨_,hfa,hm⟩ := before_supp h hl hj
  exact ⟨fun cl => (hfa cl).mono Finset.subset_union_left,fun cl _ => hfa cl,
    fun _ _ => Finset.subset_univ _,fun a _ => hm.atom a,
    (QRLE.reg_of_restrict T₀ F₀ γ L e (QALocalBirth.cls r.1) (QPT1Price.Qiv e) hA hh
      (QPRLT1.ofBox e x) j).1,
    fun i hi => QRLE.splitRd_cls T₀ F₀ γ L e (QALocalBirth.cls r.1) (QPRLT1.ofBox e x) hA hh j _
      (QRLE.rS_eq T₀ F₀ γ L e (QALocalBirth.cls r.1) (QPRLT1.ofBox e x) j) b i hi⟩

end QAExterior
