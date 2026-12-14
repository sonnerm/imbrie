import imbrie.QAGaugeWindowSoftSum
import imbrie.QAGaugeWindowProfile
import imbrie.QAGaugeWindowCap
import imbrie.QAGaugeWindowWeights

/-! # Let the frozen partner pay only a weaker shell bound

The partner can use a larger norm budget than the original sample.
For a crowded shell the motion itself closes this extra norm budget.
For any other shell clipping enforces the bound at the original rate.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open PX PX.PW

namespace QAGauge

variable {L : ℕ} {Y Y' : GState L} {P P' : Params}

def testDiff (P : Params) (Y : GState L) (a : QULocNF.AccN P Y.st (QUNv.lF P Y)) (d : ℝ) : ℝ :=
  if Weak.Crowded P Y.st a.1.1 then d else 2 * min (radius a) d

variable (C : QUNv.PCtx P P' Y Y') (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st)
  {κ : Type} {V : Finset (Fin L)} {S : Finset κ} {dv : κ → ℝ} {φ : κ → Fin L → ℝ}
  {W W' ε r θ Γ : ℝ}

structure MotionTest (V : Finset (Fin L)) (W ε r θ Γ : ℝ)
    (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) : Prop where
  ratio : P.Γ ≤ Γ
  reserve : ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ℓ ≤ 1 ∧ Γ ≤ ℓ * ε ^ r ∧
    ∀ a, ℓ ^ QULocNF.tgN P Y.st (QUNv.lF P Y) a ≤ 1/2
  room : ∀ a, Y.st.part.phys (QULocNF.tbN P Y.st (QUNv.lF P Y) a) ⊆ V →
    Weak.Crowded P Y.st a.1.1 →
    ‖rawShell π' (QUNv.eAccU C a) - rawShell π a‖ + radius a ≤
      |QULocNF.twN P Y.st (QUNv.lF P Y) a| * Γ ^ QULocNF.tgN P Y.st (QUNv.lF P Y) a
  priced : ∀ a, Y.st.part.phys (QULocNF.tbN P Y.st (QUNv.lF P Y) a) ⊆ V →
    testDiff P Y a ‖rawShell π' (QUNv.eAccU C a) - rawShell π a‖ ≤
      ∑ c ∈ S, QPS2.env (θ * W) ε r (QULocNF.twN P Y.st (QUNv.lF P Y) a)
        (QULocNF.tgN P Y.st (QUNv.lF P Y) a) 0
        (leastProfile P Y (φ c) a) * dv c

variable (hP : P.Valid) (heq : P'.Γ = P.Γ)
  (hn : NonnegWeights Y)
  (h₀ : ∀ a, Y.st.part.phys (QULocNF.tbN P Y.st (QUNv.lF P Y) a) ⊆ V →
    Weak.Crowded P Y.st a.1.1 → ‖rawShell π a‖ ≤ radius a)
  (h : MotionTest C π π' V W ε r θ Γ S φ dv)

include hP heq hn h₀ h

theorem MotionTest.cap (a : QULocNF.AccN P Y.st (QUNv.lF P Y))
    (ha : Y.st.part.phys (QULocNF.tbN P Y.st (QUNv.lF P Y) a) ⊆ V) :
    ‖QUNv.ah π a‖ ≤ radius a ∧
    ‖QUNv.ah π' (QUNv.eAccU C a)‖ ≤
      |QULocNF.twN P Y.st (QUNv.lF P Y) a| * Γ ^ QULocNF.tgN P Y.st (QUNv.lF P Y) a ∧
    ‖QUNv.ah π' (QUNv.eAccU C a) - QUNv.ah π a‖ ≤
      testDiff P Y a ‖rawShell π' (QUNv.eAccU C a) - rawShell π a‖ := by
  have hg : 0 ≤ P.Γ := Real.rpow_nonneg hP.ε_pos.le _
  have hw := hn.shell hP a
  have hr : 0 ≤ radius a := mul_nonneg hw (pow_nonneg hg _)
  have he : radius (QUNv.eAccU C a) = radius a := by
    change QULocNF.twN P' Y'.st (QUNv.lF P' Y') (QUNv.eAccU C a) *
      P'.Γ ^ QULocNF.tgN P' Y'.st (QUNv.lF P' Y') (QUNv.eAccU C a) = _
    rw [(QUNv.eAccU_data C a).2.1,(QUNv.eAccU_data C a).1,heq]
    rfl
  have hc : Weak.Crowded P' Y'.st (QUNv.eAccU C a).1.1 ↔ Weak.Crowded P Y.st a.1.1 := by
    rw [QUNv.eAccU_fst]
    exact I1RPShell.crowded_iff C.e C.hm ⟨a.1.1,Finset.subset_univ _⟩
  by_cases hb : Weak.Crowded P Y.st a.1.1
  · rw [shell_uncapped π a hb,shell_uncapped π' _ (hc.mpr hb),testDiff,ite_eq_left hb]
    exact ⟨h₀ _ ha hb, (norm_le_norm_sub_add _ _).trans
      ((add_le_add le_rfl (h₀ _ ha hb)).trans (h.room a ha hb)),le_rfl⟩
  · rw [shell_retr π a hb hr,shell_retr π' _ (mt hc.mp hb) (he.symm ▸ hr),he,
      testDiff,ite_eq_right hb,abs_of_nonneg hw]
    have hx := I1Retract.norm_retr_le hr (rawShell π a)
    have hy := I1Retract.norm_retr_le hr (rawShell π' (QUNv.eAccU C a))
    refine ⟨hx,hy.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg h.ratio _) hw),?_⟩
    rw [mul_min_of_nonneg _ _ zero_le_two]
    exact le_min ((norm_sub_le _ _).trans ((add_le_add hy hx).trans_eq (two_mul _).symm))
      (I1Retract.norm_retr_sub_le hr _ _)

theorem MotionTest.letters (hr : WordRates W W' ε r Γ θ) :
    (∀ a, Y.st.part.phys (QULocNF.tbN P Y.st (QUNv.lF P Y) a) ⊆ V →
      ‖QUNv.ah π a‖ ≤
        |QULocNF.twN P Y.st (QUNv.lF P Y) a| * P.Γ ^ QULocNF.tgN P Y.st (QUNv.lF P Y) a) ∧
    ∃ cr, Letters C π π' V Γ S dv cr ∧ WordSums P Y V W ε r Γ θ S φ cr := by
  let g := QULocNF.tgN P Y.st (QUNv.lF P Y)
  let μ := fun c => leastProfile P Y (φ c)
  let f := fun c a => QPS2.flr ε r 0 (μ c a) (g a)
  let cr := fun c a => θ * W * f c a / Γ ^ g a
  have hp : 0 < Γ := lt_of_lt_of_le (Real.rpow_pos_of_pos hP.ε_pos _) h.ratio
  have hc : ∀ c a, 0 ≤ cr c a := fun _ _ => div_nonneg
    (mul_nonneg (mul_nonneg hr.margin hr.price) (QPS2.flr_nonneg hr.pos.le _ _ _ _)) (pow_nonneg hp.le _)
  have hbase : ∀ a, Y.st.part.phys (QULocNF.tbN P Y.st (QUNv.lF P Y) a) ⊆ V →
      ‖QUNv.ah π a‖ ≤
        |QULocNF.twN P Y.st (QUNv.lF P Y) a| * P.Γ ^ QULocNF.tgN P Y.st (QUNv.lF P Y) a := by
    intro a ha
    rw [abs_of_nonneg (hn.shell hP a)]
    exact (MotionTest.cap C π π' hP heq hn h₀ h a ha).1
  refine ⟨hbase,cr,⟨hc,?_⟩,SoftSum.words hr hc (μ := μ) ⟨h.reserve,fun _ _ => profile_extent _ _ _,?_⟩⟩
  · intro a ha
    obtain ⟨-,hy,hd⟩ := MotionTest.cap C π π' hP heq hn h₀ h a ha
    refine ⟨(hbase a ha).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.rpow_nonneg hP.ε_pos.le _) h.ratio _) (abs_nonneg _)),hy,?_⟩
    refine (hd.trans (h.priced a ha)).trans_eq ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    change θ * W * |QULocNF.twN P Y.st (QUNv.lF P Y) a| * f c a * dv c =
      θ * W * f c a / Γ ^ g a * dv c * (|QULocNF.twN P Y.st (QUNv.lF P Y) a| * Γ ^ g a)
    field_simp
  · intro c _ a _
    exact (mul_div_cancel₀ (θ * W * f c a) (pow_pos hp (g a)).ne').le

end QAGauge
