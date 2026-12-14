import imbrie.QAShellObserved
import imbrie.QAGaugeWindowAnchor
import imbrie.QAGaugeWindowAllowance

/-! # Transfer of the individual shell comparisons to the two pass conditions -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open PX PX.PW QAGauge

namespace QAShell
variable {L j N : ℕ} {κ : Type} {W : ℝ} {S : Finset κ}
  {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {V K : Finset (Fin L)} {T : QUNv.TwoRun L}
  {P P' : Params} {Y Z : GState L}

def InPass (P : Params) (Y : GState L) (V : Finset (Fin L)) (a : QULocNF.AccN P Y.st (QUNv.lF P Y)) :=
  Y.st.part.phys (QULocNF.tbN P Y.st (QUNv.lF P Y) a) ⊆ V

theorem from_base (hb : I1RPShell.Book Y) (i : QULocNF.SelN P Y.st)
    (hv : residSet P Y i ⊆ V) {a : QULocNF.AccN P Y.st (QUNv.lF P Y)} (ha : a ∈ QUNv.fib P Y i.1) :
    InPass P Y V a := by
  have ht : a.1.2 ∈ Weak.shells Y.st a.1.1 :=
    (Finset.mem_filter.mp ((I1JNat.mem_accSet P Y.st (QUNv.lF P Y) a.1).mp a.2).2).1
  have hs := Y.st.part.phys_mono (I1MSupp.tBook_sub_base (hb.ord a.1.1) ht)
  have ha' : a.1.1 = i.1 := (Finset.mem_filter.1 ha).2
  have hx : Y.st.part.phys (Weak.base Y.st a.1.1) ⊆ V := by
    rw [ha']
    intro x h
    exact hv (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  exact hs.trans hx

variable (C : QUNv.PCtx P P' Y Z) (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Z.st)

def diff (a : QULocNF.AccN P Y.st (QUNv.lF P Y)) := ‖rawShell π' (QUNv.eAccU C a) - rawShell π a‖

def Anchors (V : Finset (Fin L)) (W : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) :=
  ∀ i : QULocNF.SelN P Y.st, residSet P Y i ⊆ V → ¬ Weak.Crowded P Y.st i.1 →
    AnchorMotion C π π' i.1 P.ε
      (QAGauge.Triangle.anchorPrice P Y (W * P.ε ^ (-((Y.st.ord.entry i.1).grade:ℝ)/5)) S φ dv i.1)

def Distances (P : Params) (Y : GState L) (j : ℕ) (S : Finset κ)
    (φ : κ → Fin L → ℝ) (V : Finset (Fin L)) :=
  ∀ a, InPass P Y V a → ∀ c ∈ S, leastProfile P Y (φ c) a ≤ max (QULocNF.tgN P Y.st (QUNv.lF P Y) a : ℝ)
    (φ c (Y.st.ord.entry a.1.1).anchor + (37/10000) * (QPConstEx.aT (j+1):ℝ))

theorem paid (h : Tiny P.ε) (hb : I1RPShell.Book Y)
    (hw : 0 ≤ W) (hd : ∀ c, 0 ≤ dv c)
    (hr : ∀ a : QULocNF.AccN P Y.st (QUNv.lF P Y), QPConstEx.aT (j+1) ≤ (Y.st.ord.entry a.1.1).grade ∧
        (Y.st.ord.entry a.1.1).grade ≤ 2*QPConstEx.aT (j+1))
    (hs : Distances P Y j S φ V)
    (f : QULocNF.AccN P Y.st (QUNv.lF P Y) → ℝ)
    (hf : ∀ a, 0 ≤ f a)
    (ha : ∀ a, InPass P Y V a → Accepted P Y (QADual.reserve W P.ε j) S φ dv a
      (diff C π π' a) (f a))
    (hg : ∀ a, InPass P Y V a → f a ≤ 1/4 *
      QAGauge.Triangle.profilePrice P Y (QAGauge.Triangle.toll j * (QADual.reserve W P.ε (j+1)/4)) S φ dv a)
    (hk : ∀ a, InPass P Y V a → ¬ Weak.Crowded P Y.st a.1.1 → f a ≤ 1/4 *
      allowance P Y P.ε (QAGauge.Triangle.anchorPrice P Y
        (QADual.reserve W P.ε j * P.ε ^ (-((Y.st.ord.entry a.1.1).grade:ℝ)/5))
          S φ dv a.1.1) a.1.2) :
    AbsMotion C π π' V (QADual.reserve W P.ε (j+1)/4) 157 (QAGauge.Triangle.toll j) S φ dv ∧
      Anchors C π π' V (QADual.reserve W P.ε j) S φ dv := by
  have he := h.pos
  have hx := hw.trans (QADual.reserve_ge hw he h.one j)
  have hsum {x y z : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1/4 * z) (hz : y ≤ 1/8 * z) :
      2 * (x+y) ≤ z := by linarith
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a hv hc
    refine ((ha a hv).1 hc).trans_eq ?_
    rw [rate,Real.rpow_mul_natCast he.le]
    ring
  · intro a hv
    exact (ha a hv).2.trans (hsum (hf a) (hg a hv)
      (ticket_profile h hw hd a (hr a).2 (hs a hv)))
  · intro i hv hc a hz
    have hv' := from_base hb i hv hz
    have hi : a.1.1 = i.1 := (Finset.mem_filter.1 hz).2
    have hc' : ¬ Weak.Crowded P Y.st a.1.1 := hi.symm ▸ hc
    have hn : 1 ≤ (Y.st.ord.entry a.1.1).grade := (QPConstEx.aT_pos _).trans_le (hr a).1
    have ht := (ha a hv').2.trans (hsum (hf a) (hk a hv' hc') (ticket_anchor a h hc' hx hd hn))
    rw [testDiff,ite_eq_right hc',hi] at ht
    exact ht

end QAShell
