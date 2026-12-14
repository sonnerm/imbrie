import imbrie.QRCLEdge
import imbrie.I1ZRoster
import imbrie.I1ZDefs
import imbrie.I1YSkel

/-! # QRCLStart · item 7 of `QRCL_workorder.md`: `StartFlip`

At a decoupled site `z`, the canonical start `startStYm` is flip-invariant: atoms (bare terms and positive
atoms), ordinary and pending records (all `Qd`, hence `0`, a decoupled letter, or supported off `z`), gates
(`1`) and the prefix frame `U` (`exp` of the sums of generators, each `Qd`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRCL

open MBL Matrix ImbrieModel PX PX.SB I1ZRoster I1ZDefs I1YSkel
open Birth.Stage (Numerics)

variable {L : ℕ}

/-- The value of a `Qd`-sector is flip-invariant at a decoupled site. -/
theorem flipInv_value_of_qd {ω : Disorder} {o : ℤ} {z : Fin L} (hz : QUSup.Dec ω o z) {b : Bool}
    (x : Prefix.Term L b) (y : RT L) (h : QUSup.Qd ω o x y) : QRCS.FlipInv z x.value := by
  rcases QUSup.value_of_qd ω o x y h with h0 | ⟨z', -, -, hf, hr⟩ | ⟨-, hs⟩
  · rw [h0]; exact QRCS.flipInv_zero z
  · intro s t
    simp only [Prefix.Term.value, GraphRotation.op, QRCS.fz]
    rw [hf]
    have e : (t + Pi.single z 1 = s + Pi.single z 1 + Pi.single z' 1) ↔
        (t = s + Pi.single z' 1) := by
      constructor
      · intro h'
        have : t = s + Pi.single z' 1 := by
          have h2 : t + Pi.single z 1 = (s + Pi.single z' 1) + Pi.single z 1 := by
            rw [h']; abel
          exact add_right_cancel h2
        exact this
      · intro h'; rw [h']; abel
    have hr' := hr (s + Pi.single z 1) s
    simp only [e]
    rw [hr']
  · refine QRCS.flipInv_of_supp hs ?_
    intro hm
    simp only [QUSup.offBuf, Finset.mem_filter] at hm
    exact hm.2.2 hz

/-- Bare atoms are flip-invariant at a decoupled site. -/
theorem flipInv_bareTerm {ω : Disorder} {o : ℤ} {z : Fin L} (hz : QUSup.Dec ω o z)
    (b : Fin L ⊕ Fin (L + 1)) : QRCS.FlipInv z (bareTerm ω o b) := by
  cases b with
  | inl i =>
    refine QRCS.flipInv_diagonal _ fun s => ?_
    by_cases h : i = z
    · subst h
      have := hz.1
      simp [this]
    · rw [QRCS.fz_ne z s h]
  | inr k =>
    refine QRCS.flipInv_diagonal _ fun s => ?_
    by_cases hb : bond ω (o + (k.val : ℤ) - 1) = 0
    · simp [hb]
    · have hl : leftSpin (QRCS.fz z s) k = leftSpin s k := by
        refine QUSup.leftSpin_add s _ k fun i hi => ?_
        by_contra h
        apply hb
        have hiz : i = z := by
          by_contra hne
          exact h (by simp [Pi.single_eq_of_ne hne])
        subst hiz
        have e : o + (k.val : ℤ) - 1 = o + (i.val : ℤ) := by omega
        rw [e]
        exact hz.2.2
      have hr : rightSpin (QRCS.fz z s) k = rightSpin s k := by
        refine QUSup.rightSpin_add s _ k fun i hi => ?_
        by_contra h
        apply hb
        have hiz : i = z := by
          by_contra hne
          exact h (by simp [Pi.single_eq_of_ne hne])
        subst hiz
        have e : o + (k.val : ℤ) - 1 = o + (i.val : ℤ) - 1 := by omega
        rw [e]
        exact hz.2.1
      simp only [hl, hr]

/-- The sum of the values of `Qd`-sectors is flip-invariant. -/
theorem flipInv_total_gens {ω : Disorder} {o : ℤ} {z : Fin L} (_hz : QUSup.Dec ω o z)
    (gs : List (Prefix.Generator L)) (h : ∀ g ∈ gs, QRCS.FlipInv z g.value) :
    QRCS.FlipInv z (Prefix.total gs) := by
  induction gs with
  | nil => simpa using QRCS.flipInv_zero z
  | cons g gs ih =>
    rw [Prefix.total_cons]
    exact QRCS.flipInv_add (h g (by simp)) (ih fun g' hg' => h g' (by simp [hg']))

theorem lq_mem_qd {b : Bool} {Q : Prefix.Term L b → RT L → Prop} {xs : List (Prefix.Term L b)}
    {ys : List (RT L)} (h : LQ Q xs ys) : ∀ x ∈ xs, ∃ y, Q x y := by
  induction h with
  | nil => intro x hx; simp at hx
  | cons hxy _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, hxy.2⟩
    · exact ih x hx

/-- The prefix frame of the run is flip-invariant at a decoupled site. -/
theorem flipInv_run_U (P : PX.Params) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (L : ℕ)
    (z : Fin L) (hz : QUSup.Dec ω o z) (N k : ℕ) :
    QRCS.FlipInv z ((Prefix.run P.χ n N μ P.γ ω o L k).U : Op L) := by
  induction k with
  | zero => exact QRCS.flipInv_one z
  | succ k ih =>
    have hR := (run_Q (QUSup.runClosed_dec (L := L) ω o P.χ n μ P.γ) N k).reg
    show QRCS.FlipInv z (((Prefix.rotation (Prefix.generators P.χ n ω o (k + 1)
      (Prefix.run P.χ n N μ P.γ ω o L k)) *
        (Prefix.run P.χ n N μ P.γ ω o L k).U : unitaryGroup _ ℂ) : Op L))
    refine QRCS.flipInv_mul ?_ ih
    change QRCS.FlipInv z (NormedSpace.exp (Prefix.total _))
    refine QRCS.flipInv_exp (flipInv_total_gens hz _ ?_)
    intro g hg
    simp only [Prefix.generators, List.mem_map] at hg
    obtain ⟨x', ⟨x, hx, rfl⟩, rfl⟩ := hg
    obtain ⟨y, hy⟩ := lq_mem_qd hR x (List.mem_filter.1 hx).1
    exact flipInv_value_of_qd hz _ y (QUSup.qd_invert ω o P.χ n _ y y (QUSup.qd_off ω o x y y hy))

/-- **Item 7**: the canonical start is flip-invariant at every decoupled site. -/
theorem startFlip : StartFlip := by
  intro P n μ ω o L plus z hz
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (b | i)
    · exact flipInv_bareTerm hz b
    · exact flipInv_value_of_qd hz _ (posRT _ i.1) (QUSup.pos_qd P n μ ω o L i.1)
  · intro i
    exact flipInv_value_of_qd hz _ (ordRT _ i.1) (QUSup.ord_qd P n μ ω o L i.1)
  · intro q
    exact flipInv_value_of_qd hz _ (pendRT _ q.1) (QUSup.pend_qd P n μ ω o L q.1)
  · intro c
    exact QRCS.flipInv_one z
  · exact flipInv_run_U P n μ ω o L z hz _ _

end QRCL
