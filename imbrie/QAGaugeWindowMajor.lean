import imbrie.QAGaugeWindowPrepare
import imbrie.QFEcJw
import imbrie.QULocNF
import imbrie.QUNvItem
import imbrie.QUNvNF

/-! # Sizes of the original records on the interior

The one-sample size induction uses only the shell and short residual
sizes in the post-pass box. The old operators keep the same majorant
after every rotation.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL PX PX.PW QULocNF QUNv

namespace QAGauge

variable {L : ℕ} {Y : GState L} {P : Params} {V K : Finset (Fin L)} {Γ Γ' : ℝ}

structure Major (V : Finset (Fin L)) (Y : GState L) (Γ : ℝ) : Prop where
  ord : ∀ i, I1RLDefs.oSupp Y i ⊆ V →
    ‖(Y.st.ord.entry i).op‖ ≤ |(Y.st.ord.entry i).weight| * Γ ^ (Y.st.ord.entry i).grade
  pend : ∀ q, I1RLDefs.pSupp Y q ⊆ V →
    ‖(Y.st.pend.entry q).op‖ ≤ |(Y.st.pend.entry q).weight| * Γ ^ (Y.st.pend.entry q).grade
  positive : ∀ a, (Y.st.atom a).IsPos → Y.st.part.phys (Y.st.atom a).book ⊆ V →
    ‖(Y.st.atom a).op‖ ≤ |(Y.st.atom a).weight| * Γ ^ (Y.st.atom a).grade

theorem Major.strip (h : Major V Y Γ) : Major V (I1OpStep.strip Y) Γ :=
  ⟨h.ord,h.pend,h.positive⟩

theorem Major.mono (h : Major V Y Γ) (hΓ : 0 ≤ Γ) (hl : Γ ≤ Γ') (hk : K ⊆ V) :
    Major K Y Γ' :=
  ⟨fun i hi => (h.ord i (hi.trans hk)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΓ hl _) (abs_nonneg _)),
   fun q hq => (h.pend q (hq.trans hk)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΓ hl _) (abs_nonneg _)),
   fun a hp ha => (h.positive a hp (ha.trans hk)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΓ hl _) (abs_nonneg _))⟩

structure MajorNew (V : Finset (Fin L)) (P : Params) (Y : GState L)
    (π : I1WPass.Prim Y.st) (Γ : ℝ) : Prop where
  shell : ∀ a, Y.st.part.phys (tbN P Y.st (lF P Y) a) ⊆ V →
    ‖ah π a‖ ≤ |twN P Y.st (lF P Y) a| * Γ ^ tgN P Y.st (lF P Y) a
  residual : ∀ i : SelN P Y.st, ¬ lF P Y i.1 → residSet P Y i ⊆ V →
    ‖RN P Y.st (lF P Y) π i.1‖ ≤ |RwN P Y.st (lF P Y) i.1| * Γ ^ (Y.st.ord.entry i.1).grade

variable {π : I1WPass.Prim Y.st}

theorem Major.res (h : Major V Y Γ) (hc : MajorNew V P Y π Γ)
    (i : SelN P Y.st) (hi : residSet P Y i ⊆ V) :
    ‖RN P Y.st (lF P Y) π i.1‖ ≤ |RwN P Y.st (lF P Y) i.1| * Γ ^ (Y.st.ord.entry i.1).grade := by
  by_cases hl : lF P Y i.1
  · rw [RN,ite_eq_left hl,RwN,ite_eq_left hl]
    exact h.ord i.1 ((ord_resid_sub P Y i).trans hi)
  · exact hc.residual i hl hi

theorem Major.os (h : Major V Y Γ) (hg : ∀ i, ‖π.gd i‖ ≤ ‖(Y.st.ord.entry i).op‖)
    (s : OSeedN P Y.st (lF P Y)) (hs : I1RLDefs.oSupp Y s.1.1 ⊆ V) :
    ‖osOpN P Y.st (lF P Y) π s‖ ≤ |oswN P Y.st (lF P Y) s| * Γ ^ (Y.st.ord.entry s.1.1).grade := by
  obtain ⟨⟨i,k⟩,hv⟩ := s
  cases k
  · exact h.ord i hs
  · exact (hg i).trans (h.ord i hs)
  · change ‖(Y.st.ord.entry i).op - π.gd i‖ ≤ |2 * (Y.st.ord.entry i).weight| * _
    refine (norm_sub_le _ _).trans ((add_le_add (h.ord i hs) ((hg i).trans (h.ord i hs))).trans_eq ?_)
    rw [abs_mul,abs_two]
    ring
  · exact False.elim hv
  · exact False.elim hv

theorem MajorNew.word (h : MajorNew V P Y π Γ) (hΓ : 0 ≤ Γ)
    {B : Type} {K : B → Finset (Fin Y.st.part.n)}
    (v : I1QWord.WordT B (AccN P Y.st (lF P Y)) K (tbN P Y.st (lF P Y)))
    (sw : B → ℝ) (sg : B → ℕ) {α : ℝ} {F : Op L}
    (hα : |α| ≤ 1 / (v.1.factorial : ℝ))
    (hF : ‖F‖ ≤ |sw v.2.1.1| * Γ ^ sg v.2.1.1)
    (hv : Y.st.part.phys (I1QWord.WordT.book v) ⊆ V) :
    ‖(α : ℂ) • nestN P Y.st (lF P Y) π F v.2.1.2‖ ≤
      |I1QWord.WordT.weight sw (twN P Y.st (lF P Y)) v| * Γ ^ I1QWord.WordT.grade sg (tgN P Y.st (lF P Y)) v := by
  refine QFEcJw.smul_nest_le (fun a : AccN P Y.st (lF P Y) => ah π a) v.2.1.2 F α Γ (sw v.2.1.1) hΓ hα
    (fun i => twN P Y.st (lF P Y) (v.2.1.2 i)) (fun i => tgN P Y.st (lF P Y) (v.2.1.2 i))
    (sg v.2.1.1) ?_ hF
  intro i
  refine h.shell _ (Finset.Subset.trans (Y.st.part.phys_mono ?_) hv)
  exact fun _ ha => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i,Finset.mem_univ _,ha⟩)

end QAGauge
