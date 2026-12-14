import imbrie.QAExteriorAtoms
import imbrie.QAExteriorStrong
import imbrie.QAExteriorWide

/-! # Exterior support and assignment data for each actual run -/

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

theorem margin {j : ℕ} (hj : j < b.k) :
    QUGSep.Margin (QRLE.KR F₀ γ L b (j+1)) (QRLE.KmR F₀ γ L b j)
      (3 * QUGSep.gk (F₀).par j) :=
  wide_margin (wide_of_aT F₀ γ rfl rfl rfl rfl QULd.gk_parT) b h.left j hj

theorem side {x : QPT1Price.coords e → ℝ}
    (hl : QUGCdRun.LocRunHyp F₀ p₀ γ L e r.1 ((F₀).D L) x)
    {j : ℕ} (hj : j < b.k) :
    StrongSide (QPT1Def.WT F₀ p₀ γ (QPRLT1.ofBox e x)).P (QRLE.zS T₀ F₀ γ L e (QALocalBirth.cls r.1) (QPRLT1.ofBox e x) j)
      (QRLE.regN p₀ 0 (QPRLT1.decH r.1.1) (QRLE.mSide T₀ F₀ γ L e (QALocalBirth.cls r.1) (QPRLT1.ofBox e x)) j)
      (I1OpRun.birthsAt (QPRLT1.decH r.1.1) j)
      (QUGSep.nbhd (QRLE.KR F₀ γ L b (j+1)) (QUGSep.gk (F₀).par j)) (QRLE.KmR F₀ γ L b j) := by
  have hj' := hj.trans_le h.last
  have hh := QUGCdRun.h1_wRunC (par := p₀) (W := QPT1Def.WT F₀ p₀ γ (QPRLT1.ofBox e x)) (D := (F₀).D L)
    (ω := QPRLT1.ofBox e x) (o := 0) (F0 := I1Geom.reg0) (H := QPRLT1.decH r.1.1) hl.start rfl
    (QPT1Price.jOf (F₀).par e) hl.clock j hj'.le
  have hc := hl.clock j hj'
  have hZs := (QUGCdOut.h1_pass hh.1.1 hh.1.2 hc).1
  have ho : QUGCdRun.OpHo (QPT1Def.WT F₀ p₀ γ (QPRLT1.ofBox e x))
      (QUGCdStmt.passD F₀ p₀ γ L e r.1 ((F₀).D L) x j)
      (QPRLT1.runL F₀ p₀ γ L e r.1 x j).F (I1OpRun.birthsAt (QPRLT1.decH r.1.1) j) :=
    ⟨hc.CB, fun k K ρ hk Pc hPc hcl =>
      GF.SP2.x2_cpassC _ _ _ _ _ hh.1.1.x2 k K ρ hk Pc hPc hcl,
      I1MPass.suppP_of hZs, hc.orig, hc.opIn, hc.one, hc.G4, hc.pendFin⟩
  have hd := after_diam h (QPRLT1.ofBox e x) j hj
  have hi := inter h (QPRLT1.ofBox e x) j
  rw [QRLE.zS,QRLE.zst_mSide] at hd hi ⊢
  have he : QRLE.regN p₀ 0 (QPRLT1.decH r.1.1)
      (QRLE.mSide T₀ F₀ γ L e (QALocalBirth.cls r.1) (QPRLT1.ofBox e x)) j =
      QUGCdStmt.regD F₀ p₀ γ L e r.1 ((F₀).D L) x j := by
    unfold QRLE.regN
    rw [show QRLE.run p₀ 0 (QPRLT1.decH r.1.1)
        (QRLE.mSide T₀ F₀ γ L e (QALocalBirth.cls r.1) (QPRLT1.ofBox e x)) j =
        QRM11L.runD T₀ F₀ γ L e (QALocalBirth.cls r.1) (QPRLT1.ofBox e x) j from QRLE.run_mSide T₀ F₀ γ L e (QALocalBirth.cls r.1) (QPRLT1.ofBox e x) j]
    rfl
  rw [he]
  refine ⟨hZs,(hh.2 hj').2,?_,QUGCdRun.supp_birthOp_o hc.reg (FC.tabCoh_cpassC _ _ _ hh.1.1.tab) ho⟩
  refine read_of_margin (lengths h j hj.le) hc.reg.BS (margin h hj) hi hd ?_ hc.G4
  rw [show QUGSep.gk (F₀).par j = 216 * QPConstEx.aT (j+1) from QULd.gk_parT j]
  omega

end QAExterior
