import imbrie.QAExteriorClock
import imbrie.QAExteriorSide
import imbrie.QPRLT1
import imbrie.QRLE

/-! # Equality of the completed states on any interval with unchanged reads -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.RS QPRLT1 QRLE

namespace QAExterior

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {b : FH.BirthRec}

local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1

variable (h : Window Crec P γ L e n r b)
include h


variable {x y : QPT1Price.coords e → ℝ}
local notation "c₀" => QALocalBirth.cls (Prod.fst r)
local notation "X₀" => mSide T₀ F₀ γ L e c₀ (ofBox e x)
local notation "Y₀" => mSide T₀ F₀ γ L e c₀ (ofBox e y)
variable (hx : QUGCdRun.LocRunHyp (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
    ((QXFinal3.F3g Crec P QUConst.qStar).D L) x)
  (hy : QUGCdRun.LocRunHyp (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
    ((QXFinal3.F3g Crec P QUConst.qStar).D L) y)
  (hag : QRM11L.AgreeRd (QXFinal3.F3g Crec P QUConst.qStar) γ L b (ofBox e x) (ofBox e y))
include hx hy hag

theorem clock {j : ℕ} (hj : j < b.k) :
    Clock p₀ 0 (decH r.1.1) X₀ Y₀ (KR F₀ γ L b j) (KmR F₀ γ L b j)
      (KR F₀ γ L b (j+1)) (QUGSep.nbhd (KR F₀ γ L b (j+1)) (QUGSep.gk (F₀).par j)) j := by
  obtain ⟨g,H,hA,hh⟩ := restricted h
  have hL := QUDRFin.legal_F3g P QUConst.qStar h.range
  have hrq := rq_cls (T := T₀) (L := L) (e := e) hL hA (QPT1Price.Qiv e) hh
    (rqArith_of_aT _ γ rfl rfl rfl rfl rfl rfl rfl (fun k => QULd.gk_parT k))
    b h.left (ofBox e x) (ofBox e y) hag j hj.le
  have hm : QUGSep.Margin (KR F₀ γ L b (j+1)) (KmR F₀ γ L b j) (QUGSep.gk (F₀).par j) := by
    intro t ht u h1 h2
    exact margin h hj t ht u (by omega) (by omega)
  exact
    { vz := ⟨sameVal_mSide _ _, (before_supp h hx hj).1, (before_supp h hy hj).1,
        Finset.subset_univ _, Finset.subset_univ _, clos h _ j hj.le, clos h _ j hj.le, hrq⟩
      near := near h _ j hj.le
      near' := near h _ j hj.le
      prim := primitive h hx hj
      prim' := primitive h hy hj
      inter := inter h _ j
      inter' := inter h _ j
      box := QUGSep.boxOK_of_margin (lengths h j hj.le) hm
      sep := fun _ _ hne => I1TStep.disj_S (hx.clock j (hj.trans_le h.last)).reg hne
      a := side h hx hj
      a' := side h hy hj
      radius := radius h hag j hj.le }

theorem runs (i : ℕ) (hi : i ≤ b.k) :
    LocInv (KR F₀ γ L b i) (run p₀ 0 (decH r.1.1) X₀ i) (run p₀ 0 (decH r.1.1) Y₀ i) := by
  induction i with
  | zero =>
    obtain ⟨_,_,_,_,hpos⟩ := QFTyIDr.wit_of_rowBaseC h.row
    exact start_mSide e c₀ (sampAgree_of_agreeRd hpos (kR0_sub_zbox b) hag)
  | succ j ih =>
    refine advance ((F₀).D L) rfl rfl rfl rfl (wRel_mSide _ _ _ _ _ _ _ _) fltLoc_id ?_
      (kmR_sub_kR b j) (clock h hx hy hag hi) (ih (Nat.le_of_succ_le hi))
    intro q hq
    obtain ⟨β,hβ,_,rfl⟩ := I1TAdm.mem_birthsAt.mp hq
    exact nested h β hβ

theorem interval :
    QLRun.LocEq (clip L b.S) (runL F₀ p₀ γ L e r.1 x b.k).Y (runL F₀ p₀ γ L e r.1 y b.k).Y := by
  have hY := (runs h hx hy hag b.k le_rfl).y
  have he := locY_mono hY ((clip_sub_kmR b).trans (kmR_sub_kR b b.k))
  rw [show run p₀ 0 (decH r.1.1) X₀ b.k = QRM11L.runD T₀ F₀ γ L e c₀ (ofBox e x) b.k from
        run_mSide T₀ F₀ γ L e c₀ (ofBox e x) b.k,
      show run p₀ 0 (decH r.1.1) Y₀ b.k = QRM11L.runD T₀ F₀ γ L e c₀ (ofBox e y) b.k from
        run_mSide T₀ F₀ γ L e c₀ (ofBox e y) b.k] at he
  exact he.1

end QAExterior
