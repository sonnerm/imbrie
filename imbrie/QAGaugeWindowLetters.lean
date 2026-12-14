import imbrie.QAGaugeWindowPrepare
import imbrie.QULocNF
import imbrie.QUNvItem
import imbrie.QUNvNF

/-! # Extracting the visible seeds and shells from output supports -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX PX.PW QULocNF QUNv

namespace QAGauge

variable {L : ℕ} {κ : Type} {W W' ε r Γ θ : ℝ}
  {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
  {Y Y' : GState L} {P P' : Params}
  (C : PCtx P P' Y Y') (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st)
  {V : Finset (Fin L)} {cr : κ → AccN P Y.st (lF P Y) → ℝ}

local notation "acc" => AccN P Y.st (lF P Y)
local notation "tg" => tgN P Y.st (lF P Y)
local notation "tw" => twN P Y.st (lF P Y)
local notation "tb" => tbN P Y.st (lF P Y)

structure Letters (V : Finset (Fin L)) (Γ : ℝ) (S : Finset κ)
    (dv : κ → ℝ) (cr : κ → acc → ℝ) : Prop where
  nonneg : ∀ c a, 0 ≤ cr c a
  norm : ∀ a, Y.st.part.phys (tb a) ⊆ V →
    letterFits Γ S dv tw tg cr (ah π) (fun a => ah π' (eAccU C a)) a

theorem Letters.inside (h : Letters C π π' V Γ S dv cr)
    {B : Type} {K : B → Finset (Fin Y.st.part.n)} (v : I1QWord.WordT B acc K tb)
    (hv : Y.st.part.phys (I1QWord.WordT.book v) ⊆ V) (i : Fin v.1) :
    letterFits Γ S dv tw tg cr (ah π) (fun a => ah π' (eAccU C a)) (v.2.1.2 i) := by
  apply h.norm
  refine Finset.Subset.trans (Y.st.part.phys_mono ?_) hv
  exact fun _ ha => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i,Finset.mem_univ _,ha⟩)

structure WordSums (P : Params) (Y : GState L) (V : Finset (Fin L)) (W ε r Γ θ : ℝ)
    (S : Finset κ) (φ : κ → Fin L → ℝ) (cr : κ → AccN P Y.st (lF P Y) → ℝ) : Prop where
  ordinary : ∀ v : OWordN P Y.st (lF P Y), oSuppN P Y (lF P Y) (.inr v) ⊆ V →
    shellSum W ε r Γ θ S φ cr (oGradeN P Y.st (lF P Y) (.inr v))
      (oAnchorN P Y.st (lF P Y) (.inr v)) v.2.1.2
  waiting : ∀ v : QWordN P Y.st (lF P Y), pSuppN P Y (lF P Y) (.inl (.inr (.inr v))) ⊆ V →
    shellSum W ε r Γ θ S φ cr (pGradeN P Y.st (lF P Y) (.inl (.inr (.inr v))))
      (pAnchorN P Y.st (lF P Y) (.inl (.inr (.inr v)))) v.2.1.2
  residual : ∀ v : PWDN P Y.st (lF P Y), pSuppN P Y (lF P Y) (.inr v) ⊆ V →
    shellSum W ε r Γ θ S φ cr (pGradeN P Y.st (lF P Y) (.inr v))
      (pAnchorN P Y.st (lF P Y) (.inr v)) v.2.1.2

theorem seed_ord_sub (v : OWordN P Y.st (lF P Y)) :
    I1RLDefs.oSupp Y v.2.1.1.1.1 ⊆ oSuppN P Y (lF P Y) (.inr v) :=
  Finset.insert_subset_insert _ (Y.st.part.phys_mono Finset.subset_union_left)

theorem seed_wait_sub (h : QULe.PendBB Y.st) (v : QWordN P Y.st (lF P Y)) :
    I1RLDefs.pSupp Y v.2.1.1 ⊆ pSuppN P Y (lF P Y) (.inl (.inr (.inr v))) := by
  have hv : (Y.st.pend.entry v.2.1.1).base ⊆ I1QWord.WordT.book v := Finset.subset_union_left
  exact Finset.insert_subset_insert _ (Finset.union_subset_union (Finset.union_subset_union
    (Y.st.part.phys_mono ((h v.2.1.1).trans hv)) (Y.st.part.phys_mono hv)) (Finset.Subset.refl _))

theorem seed_res_sub (v : PWDN P Y.st (lF P Y)) :
    residSet P Y v.2.1.1 ⊆ pSuppN P Y (lF P Y) (.inr v) := by
  have hv : Weak.base Y.st v.2.1.1.1 ⊆ I1QWord.WordT.book v := Finset.subset_union_left
  exact Finset.insert_subset_insert _ (Finset.union_subset_union (Finset.union_subset_union
    (Y.st.part.phys_mono ((I1MSupp.book_sub_base' Y.st _).trans hv)) (Y.st.part.phys_mono hv))
    (Finset.Subset.refl _))

theorem pword_inside {q : PIdxN P Y.st (lF P Y)} (h : pSuppN P Y (lF P Y) q ⊆ V) :
    Y.st.part.phys (pBookN P Y.st (lF P Y) q) ⊆ V :=
  Finset.subset_union_left.trans (Finset.subset_union_left.trans ((Finset.subset_insert _ _).trans h))

end QAGauge
