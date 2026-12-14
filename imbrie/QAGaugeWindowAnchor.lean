import imbrie.QAGaugeWindowMass
import imbrie.QAGaugeWindowWeights

/-! # Motion at the anchor of a noncrowded principal

The retraction acts at a common radius. In the term multiplying a
change of reference we can therefore always take the original size,
on either sample. In the term multiplying the change of the shells
we use the reference of the original sample.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open PX PX.PW

namespace QAGauge

variable {L : ℕ} {Y Y' : GState L} {P P' : Params} {i : Y.st.ord.idx}
  {D a : ℝ} {κ : Type} {K V : Finset (Fin L)} {W ε r : ℝ} {S : Finset κ}
  {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {tb : κ → Y.st.aIdx → ℝ}
  (C : QUNv.PCtx P P' Y Y') (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st)

def AnchorMotion (i : Y.st.ord.idx) (D a : ℝ) : Prop :=
  ∀ x ∈ QUNv.fib P Y i, 2 * min (radius x) ‖rawShell π' (QUNv.eAccU C x) - rawShell π x‖ ≤
    allowance P Y D a x.1.2

theorem anchor_cap (hP : P.Valid) (heq : P'.Γ = P.Γ) (hn : NonnegWeights Y)
    (x : QULocNF.AccN P Y.st (QUNv.lF P Y)) (hc : ¬ Weak.Crowded P Y.st x.1.1) :
    ‖QUNv.ah π x‖ ≤ radius x ∧ ‖QUNv.ah π' (QUNv.eAccU C x)‖ ≤ radius x ∧
    ‖QUNv.ah π' (QUNv.eAccU C x) - QUNv.ah π x‖ ≤ 2 * min (radius x) ‖rawShell π' (QUNv.eAccU C x) - rawShell π x‖ := by
  have hg : 0 ≤ P.Γ := Real.rpow_nonneg hP.ε_pos.le _
  have hr : 0 ≤ radius x := mul_nonneg (hn.shell hP x) (pow_nonneg hg _)
  have he : radius (QUNv.eAccU C x) = radius x := by
    change QULocNF.twN P' Y'.st (QUNv.lF P' Y') (QUNv.eAccU C x) * P'.Γ ^ QULocNF.tgN P' Y'.st (QUNv.lF P' Y') (QUNv.eAccU C x) = _
    rw [(QUNv.eAccU_data C x).2.1,(QUNv.eAccU_data C x).1,heq]
    rfl
  have hcb : ¬ Weak.Crowded P' Y'.st (QUNv.eAccU C x).1.1 := by
    rw [QUNv.eAccU_fst]
    exact mt (I1RPShell.crowded_iff C.e C.hm ⟨x.1.1,Finset.subset_univ _⟩).mp hc
  rw [shell_retr π x hc hr,shell_retr π' _ hcb (he.symm ▸ hr),he]
  have hx := I1Retract.norm_retr_le hr (rawShell π x)
  have hy := I1Retract.norm_retr_le hr (rawShell π' (QUNv.eAccU C x))
  rw [mul_min_of_nonneg _ _ zero_le_two]
  exact ⟨hx,hy,le_min ((norm_sub_le _ _).trans ((add_le_add hy hx).trans_eq (two_mul _).symm))
    (I1Retract.norm_retr_sub_le hr _ _)⟩

def principalSize (P : Params) (Y : GState L) (i : Y.st.ord.idx) :=
  multiplier P Y i P.Γ * (|(Y.st.ord.entry i).weight| * P.Γ ^ (Y.st.ord.entry i).grade)

theorem AnchorMotion.agg (hP : P.Valid) (heq : P'.Γ = P.Γ) (hn : NonnegWeights Y)
    (hi : i ∈ QULocNF.shortN P Y.st (QUNv.lF P Y)) (hc : ¬ Weak.Crowded P Y.st i)
    (hD : 0 ≤ D) (ha : 0 ≤ a) (h : AnchorMotion C π π' i D a) :
    let A := I1WPass.Aghat P Y.st π i
    let B := I1WPass.Aghat P' Y'.st π' (QUNear.eoU C.e i)
    ‖A‖ ≤ principalSize P Y i ∧ ‖B‖ ≤ principalSize P Y i ∧
    ‖B-A‖ ≤ multiplier P Y i D * a := by
  have he := shellMass_le hi hc hP
  have hb (x : QULocNF.AccN P Y.st (QUNv.lF P Y)) (hx : x ∈ QUNv.fib P Y i) :=
    anchor_cap C π π' hP heq hn x (by rw [(Finset.mem_filter.1 hx).2]; exact hc)
  dsimp only
  rw [QUNv.Aghat_partner C π' i hi,QUNv.Aghat_eq_sum π i hi,← Finset.sum_sub_distrib]
  refine ⟨(norm_sum_le _ _).trans ((Finset.sum_le_sum fun x hx => (hb x hx).1).trans he),
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x hx => (hb x hx).2.1).trans he),?_⟩
  exact (norm_sum_le _ _).trans
    (charge_sum hi hD ha (fun x hx => (hb x hx).2.2.trans (h x hx)))

theorem AnchorMotion.comm (hP : P.Valid) (heq : P'.Γ = P.Γ) (hn : NonnegWeights Y)
    (hi : i ∈ QULocNF.shortN P Y.st (QUNv.lF P Y)) (hc : ¬ Weak.Crowded P Y.st i)
    (hD : 0 ≤ D) (ha : 0 ≤ a) (h : AnchorMotion C π π' i D a)
    (hm : Observe K W ε r S φ dv tb C.e) (ht : ∀ j ∈ touching Y i, I1RLDefs.aSupp Y j ⊆ K) :
    let A := I1WPass.Aghat P Y.st π i
    let B := I1WPass.Aghat P' Y'.st π' (QUNear.eoU C.e i)
    let R := refOn Y.st (layerSites Y.st i)
    let R' := refOn Y'.st (layerSites Y'.st (QUNear.eoU C.e i))
    ‖PX.comm A R‖ ≤ 2 * principalSize P Y i * refNorm Y i ∧
    ‖PX.comm B R' - PX.comm A R‖ ≤ 2 * (multiplier P Y i D * a) * refNorm Y i +
      2 * principalSize P Y i * refPrice Y i W ε r S φ dv tb := by
  intro A B R R'
  obtain ⟨hx,hy,hu⟩ := AnchorMotion.agg C π π' hP heq hn hi hc hD ha h
  have hr := Observe.layer C hm ht
  have hs := (norm_nonneg A).trans hx
  have hf := (norm_nonneg (B-A)).trans hu
  constructor
  · exact (QUNearAlg.norm_cm_le A R).trans (mul_le_mul (mul_le_mul_of_nonneg_left hx zero_le_two)
      (ref_le Y i) (norm_nonneg _) (mul_nonneg zero_le_two hs))
  rw [norm_sub_rev]
  have ht' := QUNearAlg.norm_cm_sub_le B A R' R
  rw [norm_sub_rev A B,norm_sub_rev R R'] at ht'
  exact ht'.trans (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left hu zero_le_two)
      (ref_le Y i) (norm_nonneg _) (mul_nonneg zero_le_two hf))
    (mul_le_mul (mul_le_mul_of_nonneg_left hy zero_le_two) hr
      (norm_nonneg _) (mul_nonneg zero_le_two hs)))

end QAGauge
