import imbrie.QAGaugeWindowLetters
import imbrie.I1QWord
import imbrie.QULocNF
import imbrie.QUNvItem
import imbrie.QUNvNF

/-! # Rebuilding the fresh estimates from their local seed and shell bounds -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL PX PX.PW I1QWord QULocNF QUNv

namespace QAGauge

variable {L : ℕ} {κ : Type} {W W' ε r Γ θ : ℝ}
  {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
  {Y Y' : GState L} {P P' : Params}
  (C : PCtx P P' Y Y') (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st)
  {V : Finset (Fin L)} {cr : κ → AccN P Y.st (lF P Y) → ℝ}
  (h : WordRates W W' ε r Γ θ) (hd : ∀ c, 0 ≤ dv c)
  (hs : Seeds C π π' V W ε r Γ S φ dv) (hl : Letters C π π' V Γ S dv cr)
  (hw : WordSums P Y V W ε r Γ θ S φ cr)

include h hd hl in
theorem pricedNest {B : Type} {K : B → Finset (Fin Y.st.part.n)}
    (v : WordT B (AccN P Y.st (lF P Y)) K (tbN P Y.st (lF P Y)))
    (sw : B → ℝ) (sg : B → ℕ) {α : ℝ} {F F' : Op L} {s : Fin L}
    (hα : |α| ≤ 1 / (v.1.factorial : ℝ))
    (hf : seedFits W ε r Γ S φ dv (sw v.2.1.1) (sg v.2.1.1) s F F')
    (hv : Y.st.part.phys (WordT.book v) ⊆ V)
    (hc : shellSum W ε r Γ θ S φ cr (WordT.grade sg (tgN P Y.st (lF P Y)) v) s v.2.1.2) :
    ‖(α : ℂ) • nestN P' Y'.st (lF P' Y') π' F' (fun i => eAccU C (v.2.1.2 i)) -
      (α : ℂ) • nestN P Y.st (lF P Y) π F v.2.1.2‖ ≤
    pay W' ε r S φ dv (WordT.weight sw (twN P Y.st (lF P Y)) v)
      (WordT.grade sg (tgN P Y.st (lF P Y)) v) s := by
  rw [nestN_eq,nestN_eq]
  have hx := word_move (s := s) (M := ah π) (M' := fun a => ah π' (eAccU C a))
    (tw := twN P Y.st (lF P Y)) (tg := tgN P Y.st (lF P Y)) (F := F) (F' := F') (α := α)
    h hd hl.nonneg v sw sg hα hf (Letters.inside C π π' hl v hv) hc
  exact hx

include h hd hs hl hw

theorem build_ord (v : OWordN P Y.st (lF P Y)) :
    freshO C π π' V W' ε r S φ dv (.inr v) := by
  intro hv
  have hh := QPS2.ocoefN_le v.2.1.1 v.1
  have he : Y.st.part.phys (WordT.book v) ⊆ V := (Finset.subset_insert _ _).trans hv
  have h0 := Seeds.ordinary C π π' hs v.2.1.1 ((seed_ord_sub v).trans hv)
  change ‖(ocoefN P' Y'.st (lF P' Y') (eOS C v.2.1.1) v.1 : ℂ) •
      nestN P' Y'.st (lF P' Y') π' (osOpN P' Y'.st (lF P' Y') π' (eOS C v.2.1.1))
        (fun i => eAccU C (v.2.1.2 i)) -
      (ocoefN P Y.st (lF P Y) v.2.1.1 v.1 : ℂ) •
      nestN P Y.st (lF P Y) π (osOpN P Y.st (lF P Y) π v.2.1.1) v.2.1.2‖ ≤ _
  rw [ocoefN_eOS]
  exact pricedNest C π π' h hd hl v (oswN P Y.st (lF P Y)) (fun i => (Y.st.ord.entry i.1.1).grade)
    (α := ocoefN P Y.st (lF P Y) v.2.1.1 v.1)
    (F := osOpN P Y.st (lF P Y) π v.2.1.1)
    (F' := osOpN P' Y'.st (lF P' Y') π' (eOS C v.2.1.1))
    (s := (Y.st.ord.entry v.2.1.1.1.1).anchor)
    ((le_of_eq (abs_of_nonneg hh.1)).trans hh.2) h0 he (hw.ordinary v hv)

theorem build_wait (hb : QULe.PendBB Y.st) (v : QWordN P Y.st (lF P Y)) :
    freshP C π π' V W' ε r S φ dv (.inl (.inr (.inr v))) := by
  intro hv
  have hh : (0 : ℝ) ≤ 1 / v.1.factorial := div_nonneg zero_le_one (Nat.cast_nonneg _)
  have he := pword_inside hv
  have h0 := hs.pend v.2.1.1 ((seed_wait_sub hb v).trans hv)
  change ‖(((1 : ℝ) / v.1.factorial : ℝ) : ℂ) •
      nestN P' Y'.st (lF P' Y') π' (Y'.st.pend.entry (QUNear.epU C.e C.hne C.hne' v.2.1.1)).op
        (fun i => eAccU C (v.2.1.2 i)) -
      (((1 : ℝ) / v.1.factorial : ℝ) : ℂ) •
      nestN P Y.st (lF P Y) π (Y.st.pend.entry v.2.1.1).op v.2.1.2‖ ≤ _
  exact pricedNest C π π' h hd hl v (fun q => (Y.st.pend.entry q).weight)
    (fun q => (Y.st.pend.entry q).grade) (α := 1 / v.1.factorial)
    (F := (Y.st.pend.entry v.2.1.1).op)
    (F' := (Y'.st.pend.entry (QUNear.epU C.e C.hne C.hne' v.2.1.1)).op)
    (s := (Y.st.pend.entry v.2.1.1).anchor)
    (le_of_eq (abs_of_nonneg hh)) h0 he (hw.waiting v hv)

theorem build_res (v : PWDN P Y.st (lF P Y)) :
    freshP C π π' V W' ε r S φ dv (.inr v) := by
  intro hv
  have hh := QFEcMod.zcoef_le (lF P Y v.2.1.1.1) v.1
  have he := pword_inside hv
  have h0 := hs.res v.2.1.1 ((seed_res_sub v).trans hv)
  have hc : (if lF P' Y' (QUNear.eoU C.e v.2.1.1.1) then (1 : ℝ) / v.1.factorial
      else 1 / (v.1 + 1).factorial) =
      (if lF P Y v.2.1.1.1 then (1 : ℝ) / v.1.factorial else 1 / (v.1 + 1).factorial) := by
    exact if_congr (lng_eoU C v.2.1.1.1 v.2.1.1.2) rfl rfl
  change ‖((if lF P' Y' (QUNear.eoU C.e v.2.1.1.1) then (1 : ℝ) / v.1.factorial
          else 1 / (v.1 + 1).factorial : ℝ) : ℂ) •
      nestN P' Y'.st (lF P' Y') π' (RN P' Y'.st (lF P' Y') π' (QUNear.eoU C.e v.2.1.1.1))
        (fun i => eAccU C (v.2.1.2 i)) -
      ((if lF P Y v.2.1.1.1 then (1 : ℝ) / v.1.factorial else 1 / (v.1 + 1).factorial : ℝ) : ℂ) •
      nestN P Y.st (lF P Y) π (RN P Y.st (lF P Y) π v.2.1.1.1) v.2.1.2‖ ≤ _
  rw [hc]
  exact pricedNest C π π' h hd hl v (fun i => RwN P Y.st (lF P Y) i.1)
    (fun i => (Y.st.ord.entry i.1).grade)
    (α := if lF P Y v.2.1.1.1 then (1 : ℝ) / v.1.factorial else 1 / (v.1 + 1).factorial)
    (F := RN P Y.st (lF P Y) π v.2.1.1.1)
    (F' := RN P' Y'.st (lF P' Y') π' (QUNear.eoU C.e v.2.1.1.1))
    (s := (Y.st.ord.entry v.2.1.1.1).anchor)
    ((le_of_eq (abs_of_nonneg hh.1)).trans hh.2) h0 he (hw.residual v hv)

theorem build_fresh (hb : QULe.PendBB Y.st) : Fresh C π π' V W' ε r S φ dv := by
  refine ⟨?_,build_ord C π π' h hd hs hl hw,?_,build_wait C π π' h hd hs hl hw hb,
    build_res C π π' h hd hs hl hw⟩
  · intro i hi hv
    refine (hs.split i hi hv).1.trans (Finset.sum_le_sum fun c _ => ?_)
    exact mul_le_mul_of_nonneg_right (QFEcMod.env_anti h.pos h.eps h.rate h.price h.le _ _
      (QFEcFrz.sFloor_le _ (Finset.mem_insert_self _ _))) (hd c)
  · intro i _ hi
    refine (hs.res i hi).1.trans (Finset.sum_le_sum fun c _ => ?_)
    exact mul_le_mul_of_nonneg_right (QFEcPassW.env_mono_W h.pos.le h.le _ _ _ _) (hd c)

end QAGauge
