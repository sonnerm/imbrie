import imbrie.QAGaugeWindowWord
import imbrie.QULocNF
import imbrie.QUNvNF

/-! # Seed estimates on the post-pass box

Only split and short residual seeds are new. The input ordinary and
pending estimates transfer at full weight. The off-diagonal ordinary
seed uses the sum of the weights of the original and split operators.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL PX PX.PW QULocNF QUNv

namespace QAGauge

variable {L : ℕ} {κ : Type} {W W' ε r Γ θ : ℝ}
  {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}

theorem seedFits.sub {x x' y y' : Op L} {a : ℝ} {p : ℕ} {s : Fin L}
    (hx : seedFits W ε r Γ S φ dv a p s x x') (hy : seedFits W ε r Γ S φ dv a p s y y') :
    seedFits W ε r Γ S φ dv (2*a) p s (x-y) (x'-y') := by
  constructor
  · rw [sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ((add_le_add hx.1 hy.1).trans_eq ?_)
    unfold pay
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [QPS2.env,QPS2.env,abs_mul,abs_two]
    ring
  · refine (norm_sub_le _ _).trans ((add_le_add hx.2 hy.2).trans_eq ?_)
    rw [abs_mul,abs_two]
    ring

variable {Y Y' : GState L} {P P' : Params}
  (C : PCtx P P' Y Y') (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st)
  {K V : Finset (Fin L)} {tb : κ → Y.st.aIdx → ℝ}

def residSet (P : Params) (Y : GState L) (i : SelN P Y.st) : Finset (Fin L) :=
  pSuppN P Y (lF P Y) (.inl (.inr (.inl i)))

theorem ord_resid_sub (P : Params) (Y : GState L) (i : SelN P Y.st) :
    I1RLDefs.oSupp Y i.1 ⊆ residSet P Y i :=
  Finset.insert_subset_insert _ (Finset.subset_union_left.trans Finset.subset_union_left)

structure Seeds (U : Finset (Fin L)) (W ε r Γ : ℝ) (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) : Prop where
  ord : ∀ i, I1RLDefs.oSupp Y i ⊆ U →
    seedFits W ε r Γ S φ dv (Y.st.ord.entry i).weight (Y.st.ord.entry i).grade
      (Y.st.ord.entry i).anchor (Y.st.ord.entry i).op (Y'.st.ord.entry (QUNear.eoU C.e i)).op
  split : ∀ i ∈ shortN P Y.st (lF P Y), I1RLDefs.oSupp Y i ⊆ U →
    seedFits W ε r Γ S φ dv (Y.st.ord.entry i).weight (Y.st.ord.entry i).grade
      (Y.st.ord.entry i).anchor (π.gd i) (π'.gd (QUNear.eoU C.e i))
  pend : ∀ q, I1RLDefs.pSupp Y q ⊆ U →
    seedFits W ε r Γ S φ dv (Y.st.pend.entry q).weight (Y.st.pend.entry q).grade
      (Y.st.pend.entry q).anchor (Y.st.pend.entry q).op (Y'.st.pend.entry (QUNear.epU C.e C.hne C.hne' q)).op
  res : ∀ i : SelN P Y.st, residSet P Y i ⊆ U →
    seedFits W ε r Γ S φ dv (RwN P Y.st (lF P Y) i.1) (Y.st.ord.entry i.1).grade
      (Y.st.ord.entry i.1).anchor (RN P Y.st (lF P Y) π i.1) (RN P' Y'.st (lF P' Y') π' (QUNear.eoU C.e i.1))

theorem Seeds.ordinary (h : Seeds C π π' V W ε r Γ S φ dv) (s : OSeedN P Y.st (lF P Y))
    (hs : I1RLDefs.oSupp Y s.1.1 ⊆ V) :
    seedFits W ε r Γ S φ dv (oswN P Y.st (lF P Y) s) (Y.st.ord.entry s.1.1).grade
      (Y.st.ord.entry s.1.1).anchor (osOpN P Y.st (lF P Y) π s)
      (osOpN P' Y'.st (lF P' Y') π' (eOS C s)) := by
  obtain ⟨⟨i,k⟩,hv⟩ := s
  cases k
  · exact h.ord i hs
  · exact h.split i hv hs
  · exact (h.ord i hs).sub (h.split i hv hs)
  · exact False.elim hv
  · exact False.elim hv

structure NewSeeds (U : Finset (Fin L)) (W ε r Γ : ℝ) (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) : Prop where
  ordN : ∀ i, I1RLDefs.oSupp Y i ⊆ U → ‖(Y.st.ord.entry i).op‖ ≤
    |(Y.st.ord.entry i).weight| * Γ ^ (Y.st.ord.entry i).grade
  pendN : ∀ q, I1RLDefs.pSupp Y q ⊆ U → ‖(Y.st.pend.entry q).op‖ ≤
    |(Y.st.pend.entry q).weight| * Γ ^ (Y.st.pend.entry q).grade
  split : ∀ i ∈ shortN P Y.st (lF P Y), I1RLDefs.oSupp Y i ⊆ U →
    seedFits W ε r Γ S φ dv (Y.st.ord.entry i).weight (Y.st.ord.entry i).grade
      (Y.st.ord.entry i).anchor (π.gd i) (π'.gd (QUNear.eoU C.e i))
  res : ∀ i : SelN P Y.st, ¬ lF P Y i.1 → residSet P Y i ⊆ U →
    seedFits W ε r Γ S φ dv (RwN P Y.st (lF P Y) i.1) (Y.st.ord.entry i.1).grade
      (Y.st.ord.entry i.1).anchor (RN P Y.st (lF P Y) π i.1) (RN P' Y'.st (lF P' Y') π' (QUNear.eoU C.e i.1))

theorem Monitor.prepare (h : Monitor K W ε r S φ dv tb C.e) (hv : V ⊆ K)
    (hs : NewSeeds C π π' V W ε r Γ S φ dv) : Seeds C π π' V W ε r Γ S φ dv := by
  refine ⟨fun i hi => ⟨h.ord i (hi.trans hv),hs.ordN i hi⟩,hs.split,
    fun q hq => ⟨h.pend ⟨q,Finset.subset_univ _,C.hne q⟩ (hq.trans hv),hs.pendN q hq⟩,?_⟩
  intro i hi
  by_cases hl : lF P Y i.1
  · rw [RN,ite_eq_left hl,RN,ite_eq_left ((lng_eoU C i.1 i.2).2 hl),RwN,ite_eq_left hl]
    have hi' := (ord_resid_sub P Y i).trans hi
    exact ⟨h.ord i.1 (hi'.trans hv),hs.ordN i.1 hi'⟩
  · exact hs.res i hl hi

end QAGauge
