import imbrie.PWCountLink
import imbrie.PXSkelRun

/-! # PW · C-c: the pass carries the inventory (`gweak_j10G`)

`out_le` (`PWCount`) on `gskel` (`PWCountLink`) with `D = Dprev k`, `θ = P.θc θ0`,
`K' = K.crowd (c2 θ)`, then `Dnext K' (Dprev k) a′_k ≤ Dprev (k+1)` and back to `ℝ`
(structure of `NRun.j10_succ`, PXSkelRun). -/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace PX.PW.J10Pass

open ImbrieModel

theorem one_le_Dprev (P : Params) (hP : P.Valid) (hC : 0 ≤ P.Cinvt) (k : ℕ) :
    1 ≤ P.Dprev k := by
  induction k with
  | zero => simp [Params.Dprev]
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ P.ashell k := by exact_mod_cast hP.one_le_ashell k
    have h2 : 0 ≤ Real.log (Real.exp 1 * P.ashell k) := by
      apply Real.log_nonneg
      have := Real.add_one_le_exp (1 : ℝ)
      nlinarith
    have h3 : 1 ≤ Real.exp (P.Cinvt * Real.log (Real.exp 1 * P.ashell k) / P.ashell k) := by
      apply Real.one_le_exp
      positivity
    show 1 ≤ P.Dprev k * Real.exp (P.Cinvt * Real.log (Real.exp 1 * P.ashell k) / P.ashell k)
    nlinarith

/-- `N⁺` after the pass is at most `N⁺` plus the promoted weight (as `inter_Npos`, without
`0 ≤ N⁺`). -/
theorem gskel_Npos_le {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ) {Y : GState L}
    (h0 : J0 ω o Y.st) (hG : Y.st.GradedFinite) (y : Fin L) (p : ℕ) :
    ENNReal.ofReal ((gpass P Y).st.Npos y p) ≤
      ENNReal.ofReal (Y.st.Npos y p) + Skel.promoted P Y.st y p := by
  have hw : ∀ i, 0 ≤ (Y.st.ord.entry i).weight := fun i => (h0.ord i).2.2.le
  show ENNReal.ofReal (Y.st.Npos y p + ∑ i ∈ (Weak.short P Y.st).filter
      (fun i => (Y.st.ord.entry i).anchor = y ∧ (Y.st.ord.entry i).grade = p),
        (Y.st.ord.entry i).weight) ≤ _
  refine ENNReal.ofReal_add_le.trans (le_of_eq ?_)
  congr 1
  unfold Skel.promoted
  rw [tsum_eq_sum (s := Weak.short P Y.st) (fun i hi => by
    rw [ite_neg']; intro h; exact hi ((mem_short_iff P hG i).2 ⟨h.1, h.2.1⟩))]
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hw i, sum_filter]
  refine sum_congr rfl fun i hi => ?_
  have hs := (mem_short_iff P hG i).1 hi
  by_cases h : (Y.st.ord.entry i).anchor = y ∧ (Y.st.ord.entry i).grade = p
  · rw [ite_pos' h, ite_pos' ⟨hs.1, hs.2, h⟩]
  · rw [ite_neg' h, ite_neg' fun h' => h h'.2.2]

theorem gweak_j10G {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ) (θ0 : ℝ) (K : Count.Consts)
    (hP : P.Valid) (hS : P.Small θ0) (hK : P.Compat K) {Y : GState L}
    (hX : WellFormed P ω o Y.st) (hH : GHist P ω o Y.st) (hpw : PendWF P Y)
    (hG : Y.st.GradedFinite) (hJ : J10G P Y) : J10GI P (gpass P Y) := by
  set K' := K.crowd (Count.c2 (P.θc θ0)) with hK'
  have hOk := Params.Compat.ok hP hK
  have hcinv : Count.Cinvt K' ≤ P.Cinvt := Params.Compat.cinvt_crowd hOk hS hK
  have h15 : (0 : ℝ) ≤ Count.Cinvt K' := by
    unfold Count.Cinvt; exact le_trans (by norm_num) (le_max_left _ _)
  have hC : 0 ≤ P.Cinvt := h15.trans hcinv
  set k := Y.st.k with hk
  have hD1 : 1 ≤ P.Dprev k := one_le_Dprev P hP hC k
  have hD0 : 0 ≤ P.Dprev k := zero_le_one.trans hD1
  have hDn0 : ∀ j, 0 ≤ P.Dprev j := fun j => Dprev_nonneg P j
  have hDδ : ENNReal.ofReal (P.Dprev k) * (gskel P ω o K hP hK hX hpw).δ ≤
      ENNReal.ofReal (P.θc θ0) := by
    show ENNReal.ofReal (P.Dprev k) *
      (if P.kc = ⊤ then 0 else ENNReal.ofReal P.δaux) ≤ ENNReal.ofReal (P.θc θ0)
    unfold Params.θc
    split_ifs with hkc
    · simp
    · rw [← ENNReal.ofReal_mul hD0]
      exact ENNReal.ofReal_le_ofReal (Params.Dprev_mul_δaux_le hP hS hC hkc k)
  have hab : (gskel P ω o K hP hK hX hpw).a ≤ (gskel P ω o K hP hK hX hpw).b := by
    show P.a k ≤ P.b k
    have := hP.a_mono (Nat.lt_succ_self k)
    exact this.le
  have ha : 1 ≤ (gskel P ω o K hP hK hX hpw).ashell := hP.one_le_ashell k
  have hDnext : Count.Dnext K' (P.Dprev k) (gskel P ω o K hP hK hX hpw).ashell ≤
      P.Dprev (k + 1) := by
    show P.Dprev k * Real.exp (Count.Cinvt K' * Real.log (Real.exp 1 * (P.ashell k : ℕ)) /
        (P.ashell k : ℕ)) ≤ P.Dprev k * Real.exp (P.Cinvt * Real.log (Real.exp 1 *
          (P.ashell k : ℕ)) / (P.ashell k : ℕ))
    have h1 : (1 : ℝ) ≤ P.ashell k := by exact_mod_cast hP.one_le_ashell k
    have h2 : 0 ≤ Real.log (Real.exp 1 * P.ashell k) := by
      apply Real.log_nonneg
      have := Real.add_one_le_exp (1 : ℝ)
      nlinarith
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hD0
    have : 0 ≤ Real.log (Real.exp 1 * P.ashell k) / P.ashell k := by positivity
    calc Count.Cinvt K' * Real.log (Real.exp 1 * P.ashell k) / P.ashell k
        = Count.Cinvt K' * (Real.log (Real.exp 1 * P.ashell k) / P.ashell k) := by ring
      _ ≤ P.Cinvt * (Real.log (Real.exp 1 * P.ashell k) / P.ashell k) :=
          mul_le_mul_of_nonneg_right hcinv this
      _ = _ := by ring
  have hDp : ∀ p : ℕ, Count.Dnext K' (P.Dprev k) (gskel P ω o K hP hK hX hpw).ashell ^ p ≤
      P.Dprev (k + 1) ^ p := fun p => by
    refine pow_le_pow_left₀ ?_ hDnext p
    show 0 ≤ P.Dprev k * Real.exp _
    positivity
  have hpow : ∀ p : ℕ, ENNReal.ofReal (P.Dprev k) ^ p = ENNReal.ofReal (P.Dprev k ^ p) :=
    fun p => (ENNReal.ofReal_pow hD0 p).symm
  have hC0 : ∀ p : ℕ, 0 ≤ P.Cres * (1 + (p : ℝ)) ^ 5 := fun p => by
    have := hP.Cres; positivity
  have hKC : K.Cres = P.Cres := hK.2.2.2.1
  have hout := fun y p => (gskel P ω o K hP hK hX hpw).out_le hOk ha hab hD1
    (Params.θc_nonneg hS) (Params.θc_lt_one hS) hDδ
    (fun y n => ENNReal.ofReal (Y.st.Nres y n)) (fun y n => ENNReal.ofReal (Y.st.Npos y n))
    (fun y n => gskel_hord P ω o K hP hK hX hpw hJ y n)
    (fun z j => by
      rw [hpow]
      exact (gskel_hpos P ω o K hP hK hX hpw hH z j).trans
        (ENNReal.ofReal_le_ofReal (hJ.j10.Npos z j)))
    (fun y n => gskel_hres P ω o K hP hK hX hpw hH y n)
    (fun y n => by
      rw [hpow, hKC, ← ENNReal.ofReal_mul (hC0 n)]
      exact ENNReal.ofReal_le_ofReal (hJ.j10.Nres y n))
    (fun y n hn => by rw [hpow]; exact ENNReal.ofReal_le_ofReal (hJ.resHi y n hn))
    (fun y n => by rw [hpow]; exact ENNReal.ofReal_le_ofReal (hJ.j10.Npos y n))
    y p
  have hnn : ∀ p : ℕ, 0 ≤ P.Dprev (k + 1) ^ p := fun p => pow_nonneg (hDn0 _) p
  refine ⟨fun y p s t hs ht => ?_, fun y p => ?_, fun y p => ?_, fun y p => ?_⟩
  · have h1 := gskel_ordw P ω o K hP hK hX hpw hG y p s t hs ht
    have h2 := (hout y p).1
    refine (ENNReal.ofReal_le_ofReal_iff (hnn p)).1 (h1.trans (h2.trans ?_))
    exact ENNReal.ofReal_le_ofReal (hDp p)
  · have h1 : ENNReal.ofReal ((gpass P Y).st.Npos y p) ≤ ENNReal.ofReal (Y.st.Npos y p) +
        (gskel P ω o K hP hK hX hpw).promoted y p := by
      rw [show (gskel P ω o K hP hK hX hpw).promoted = Skel.promoted P Y.st from
        skel_promoted P ω o K hP hK hX.j0 hX.j2 hX.j3 hX.j4]
      exact gskel_Npos_le P ω o hX.j0 hG y p
    have h2 := (hout y p).2.2.2
    refine (ENNReal.ofReal_le_ofReal_iff (hnn p)).1 (h1.trans (h2.trans ?_))
    exact ENNReal.ofReal_le_ofReal (hDp p)
  · have h1 := gskel_Nres P ω o K hP hK hX hpw hG hH y p
    have h2 := (hout y p).2.1
    have hr : ENNReal.ofReal (P.Cres * (1 + (p : ℝ)) ^ 5 * P.Dprev (k + 1) ^ p) =
        ENNReal.ofReal (K.Cres * (1 + (p : ℝ)) ^ 5) * ENNReal.ofReal (P.Dprev (k + 1) ^ p) := by
      rw [ENNReal.ofReal_mul (hC0 p), hKC]
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hC0 p) (hnn p))).1 ?_
    rw [hr]
    refine h1.trans (h2.trans ?_)
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hDp p))
  · intro hb
    have h1 := gskel_Nres P ω o K hP hK hX hpw hG hH y p
    have h2 := (hout y p).2.2.1 hb
    refine (ENNReal.ofReal_le_ofReal_iff (hnn p)).1 (h1.trans (h2.trans ?_))
    exact ENNReal.ofReal_le_ofReal (hDp p)

end PX.PW.J10Pass
