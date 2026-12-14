import imbrie.QAGaugeWindowReference

/-! # Comparing the local references of a short residual

Both samples use the same layer of physical sites. The reference
and its difference can be bounded by sums over precisely the atoms
meeting this layer. The induction already controls each of them.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open PX PX.PW

namespace QAGauge

variable {L : ℕ} {Y Y' : GState L} {P P' : Params} {i : Y.st.ord.idx}
  {K : Finset (Fin L)}

def touching (Y : GState L) (i : Y.st.ord.idx) : Finset Y.st.aIdx :=
  Finset.univ.filter (fun j => ¬ Disjoint (layerSites Y.st i) (Y.st.part.phys (Y.st.atom j).book))

theorem layer_match (C : QUNv.PCtx P P' Y Y') (i : Y.st.ord.idx) :
    layerSites Y'.st (QUNear.eoU C.e i) = layerSites Y.st i := by
  unfold layerSites
  rw [I1RPAcc.phys_layer Y',I1RPAcc.phys_layer Y,QUNv.eoU_book]
  exact I1RPAcc.sLayer_eq C.e C.hY.clos C.hY'.clos (Finset.subset_univ _)

theorem refOn_partner (C : QUNv.PCtx P P' Y Y') (i : Y.st.ord.idx) :
    refOn Y'.st (layerSites Y'.st (QUNear.eoU C.e i)) =
      ∑ j ∈ touching Y i, (Y'.st.atom (QUNear.eaU C.e j)).op := by
  rw [layer_match C i]
  symm
  refine Finset.sum_equiv (QUNear.eaU C.e) (fun j => ?_) (fun _ _ => rfl)
  simp only [touching,Finset.mem_filter,Finset.mem_univ,true_and,QUNear.eaU_apply,C.e.ea_book]

theorem layer_sub (Y : GState L) (i : Y.st.ord.idx) :
    layerSites Y.st i ⊆ Y.st.part.phys (Weak.base Y.st i) :=
  Y.st.part.phys_mono (I1MSupp.layer_sub_base _ _)

variable {κ : Type} {W ε r : ℝ} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
  {tb : κ → Y.st.aIdx → ℝ}

def refPrice (Y : GState L) (i : Y.st.ord.idx) (W ε r : ℝ) (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (tb : κ → Y.st.aIdx → ℝ) : ℝ :=
  ∑ j ∈ touching Y i, ∑ c ∈ S, QFEcFrz.aBd W ε r φ Y tb c j * dv c

theorem Observe.layer (C : QUNv.PCtx P P' Y Y') (h : Observe K W ε r S φ dv tb C.e)
    (hi : ∀ j ∈ touching Y i, I1RLDefs.aSupp Y j ⊆ K) :
    ‖refOn Y'.st (layerSites Y'.st (QUNear.eoU C.e i)) - refOn Y.st (layerSites Y.st i)‖ ≤
      refPrice Y i W ε r S φ dv tb := by
  rw [refOn_partner C i]
  change ‖_ - ∑ j ∈ touching Y i, (Y.st.atom j).op‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j hj => h.atom j (hi j hj)))

end QAGauge
