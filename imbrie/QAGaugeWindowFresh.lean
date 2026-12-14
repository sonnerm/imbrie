import imbrie.QAGaugeWindowRates
import imbrie.QUNvNF
import imbrie.QULocNF

/-! # Local pass bounds need only the newly created items

Promotion uses the booking of the input record, and ordinary and pending
words use their normal-form names. The unchanged items cost no rate drop.
-/

set_option autoImplicit false
noncomputable section
open scoped Matrix.Norms.L2Operator
open PX PX.PW QUNv QULocNF

namespace QAGauge

variable {L : ℕ} {κ : Type} {Y Y' : GState L} {P P' : Params}
  (C : PCtx P P' Y Y') (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st)
  {K V : Finset (Fin L)} {W W' ε r r' : ℝ}
  {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {tb : κ → Y.st.aIdx → ℝ}

def pay (W ε r : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ)
    (w : ℝ) (p : ℕ) (s : Fin L) : ℝ :=
  ∑ c ∈ S, QPS2.env W ε r w p 0 (φ c s) * dv c

def freshO (U : Finset (Fin L)) (W ε r : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ)
    (i : OIdxN P Y.st (lF P Y)) : Prop :=
  oSuppN P Y (lF P Y) i ⊆ U →
  ‖oOpN P' Y'.st (lF P' Y') π' (cO C i) - oOpN P Y.st (lF P Y) π i‖ ≤
    pay W ε r S φ dv (oWeightN P Y.st (lF P Y) i) (oGradeN P Y.st (lF P Y) i) (oAnchorN P Y.st (lF P Y) i)

def freshP (U : Finset (Fin L)) (W ε r : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ)
    (q : PIdxN P Y.st (lF P Y)) : Prop :=
  pSuppN P Y (lF P Y) q ⊆ U →
  ‖pOpN P' Y'.st (lF P' Y') π' (cP C q) - pOpN P Y.st (lF P Y) π q‖ ≤
    pay W ε r S φ dv (pWeightN P Y.st (lF P Y) q) (pGradeN P Y.st (lF P Y) q) (pAnchorN P Y.st (lF P Y) q)

structure Fresh (U : Finset (Fin L)) (W ε r : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) : Prop where
  promote : ∀ i ∈ shortN P Y.st (lF P Y), I1RLDefs.oSupp Y i ⊆ U →
    ‖π'.gd (QUNear.eoU C.e i) - π.gd i‖ ≤
      ∑ c ∈ S, QPS2.env W ε r (Y.st.ord.entry i).weight (Y.st.ord.entry i).grade 0
        (QRS4C.sFloor (φ c) (I1RLDefs.oSupp Y i)) * dv c
  ord : ∀ v, freshO C π π' U W ε r S φ dv (.inr v)
  residual : ∀ i : SelN P Y.st, ¬ lF P Y i.1 → freshP C π π' U W ε r S φ dv (.inl (.inr (.inl i)))
  pending : ∀ v, freshP C π π' U W ε r S φ dv (.inl (.inr (.inr v)))
  residualWord : ∀ v, freshP C π π' U W ε r S φ dv (.inr v)

local notation "Z" => FC.cpassC P Y π (lF P Y)

theorem Monitor.long (i : SelN P Y.st) (hl : lF P Y i.1) (hsub : V ⊆ K)
    (h : Monitor K W ε r S φ dv tb C.e) :
    freshP C π π' V W ε r S φ dv (.inl (.inr (.inl i))) := by
  intro hi
  have hu : I1RLDefs.oSupp Y i.1 ⊆ K := by
    refine Finset.Subset.trans ?_ (hi.trans hsub)
    exact Finset.insert_subset_insert _ (Finset.subset_union_left.trans Finset.subset_union_left)
  change ‖RN P' Y'.st (lF P' Y') π' (QUNear.eoU C.e i.1) - RN P Y.st (lF P Y) π i.1‖ ≤
    pay W ε r S φ dv (RwN P Y.st (lF P Y) i.1) _ _
  rw [RN,ite_eq_left ((lng_eoU C i.1 i.2).2 hl),RN,ite_eq_left hl,RwN,ite_eq_left hl]
  exact h.ord i.1 hu

theorem Monitor.fresh (hW : 0 ≤ W) (hWW : W ≤ W') (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hr : r' ≤ r) (hd : ∀ c, 0 ≤ dv c) (hsub : V ⊆ K)
    (h : Monitor K W ε r S φ dv tb C.e) (hf : Fresh C π π' V W' ε r' S φ dv) :
    Monitor V W' ε r' S φ dv (QFEcFrz.ledgPass (P := P) π (lF P Y) tb) (passIsoN C π π') := by
  have hm := h.transfer hW hWW hε hε1 hr hd (tb' := tb) (fun _ _ => le_rfl)
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro (j|i) hx
    · erw [op_atomE,QUNear.eaU_apply,passIsoN_ea]
      refine (hm.atom j (hx.trans hsub)).trans (Finset.sum_le_sum fun c _ => ?_)
      exact mul_le_mul_of_nonneg_right
        (show QFEcFrz.aBd W' ε r' φ Y tb c j ≤ QFEcFrz.aBd W' ε r' φ Z
            (QFEcFrz.ledgPass (P := P) π (lF P Y) tb) c (.inl j) from le_rfl) (hd c)
    · have hn : ¬ ((Z).st.atom (.inr i)).IsTable := by
        rintro ⟨_,_,he⟩
        cases he
      have he : I1RLDefs.aSupp Z (.inr i) = I1RLDefs.oSupp Y i.1 := by
        change Y.st.part.phys (Y.st.ord.entry i.1).book ∪
          insert (Y.st.ord.entry i.1).anchor (Y.st.part.phys (Y.st.ord.entry i.1).book) = _
        rw [Finset.union_eq_right.2 (Finset.subset_insert _ _)]
        rfl
      rw [he] at hx
      erw [op_atomE,QUNear.eaU_apply,passIsoN_ea]
      simp only [QFEcFrz.aBd_ntab hn,he]
      exact hf.promote i.1 i.2 hx
  · intro q hq
    have hp : ∀ n, freshP C π π' V W' ε r' S φ dv n := by
      rintro ((q|i|w)|v)
      · intro hq'
        exact hm.pend ⟨q,Finset.subset_univ _,C.hne q⟩ (hq'.trans hsub)
      · by_cases hl : lF P Y i.1
        · exact hm.long C π π' i hl hsub
        · exact hf.residual i hl
      · exact hf.pending w
      · exact hf.residualWord v
    rw [pSupp_pendE] at hq
    unfold Track.waiting
    rw [op_pendE,op_pendE,passIsoN_ep]
    simp only [weight_pendE,grade_pendE,anchor_pendE]
    exact hp _ hq
  · intro i hi
    have ho : ∀ n, freshO C π π' V W' ε r' S φ dv n := by
      rintro (i|w)
      · intro hi'
        exact hm.ord i.1 (hi'.trans hsub)
      · exact hf.ord w
    rw [oSupp_ordE] at hi
    rw [op_ordE,op_ordE,eoU_apply,passIsoN_eo]
    simp only [weight_ordE,grade_ordE,anchor_ordE]
    exact ho _ hi

end QAGauge
