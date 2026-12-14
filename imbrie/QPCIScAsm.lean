import imbrie.QPCIScLift
import imbrie.QPCITest
import imbrie.ext.common.SiteOps

/-! # QPCIScAsm (package SCENE): `SceneData` from a split of the replay (abstract)

Round QA (2026-12-07), package **SCENE**. Log: `QP_SCENE_log.md`.

`sceneData_of_split`: the frozen interface `QPCI.SceneData X I K β η` holds as soon as
`X = S* (A + W_u + T₁ + T₀) S` in a frame `S = S_R S_N` factored over a set of sites `N`
(`S_N` supported on `N`, `S_R` on `Nᶜ`) with `Q ⊆ N ⊆ J = sites I`, `N` disjoint from the strips, and

* `A` (the birth matrix): Hermitian, supported on `N`, flips only in `Q` (`K` is its slice);
* `W_u` (everything retained besides `A`): Hermitian, block diagonal in the configurations of `N`
  (`AgreeOn N`) and trivial on `Q` (`QTriv Q`);
* `T₁` (the tail): `‖T₁‖ ≤ η`;
* `T₀`: its partial trace on `J` (in physical coordinates) is a real scalar.

No witness classification is needed: in the S-frame every diagonal atom not acting on `Q`, and
every operator supported off `N`, is of the `W_u` form, wherever it sits relative to `J`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Matrix MBL MFI
open scoped Matrix.Norms.L2Operator

namespace QPCI.Sc

open ImbrieModel.LLAStep ImbrieModel.IntervalAverage ImbrieModel.BHFibers
open ImbrieModel.FrozenSector (Interval)

variable {L : ℕ}

theorem SupportedOn.mono {S T : Finset (Fin L)} {A : Op L} (h : SupportedOn S A) (hST : S ⊆ T) :
    SupportedOn T A := fun j hj P => h j (fun hs => hj (hST hs)) P

theorem commute_disj {S T : Finset (Fin L)} {A B : Op L} (hA : SupportedOn S A)
    (hB : SupportedOn T B) (hd : Disjoint S T) : Commute A B :=
  HeavyTail.commute_of_localized S T A B (localize_eq_of_supported hA) (localize_eq_of_supported hB)
    (fun _ hj hj' => absurd hj' (Finset.disjoint_left.mp hd hj))
    (fun _ hj hj' => absurd hj' (Finset.disjoint_left.mp hd hj))

theorem SupportedOn.sub' {S : Finset (Fin L)} {A B : Op L} (hA : SupportedOn S A)
    (hB : SupportedOn S B) : SupportedOn S (A - B) :=
  fun j hj P => (hA j hj P).sub_right (hB j hj P)

theorem norm_conj_le (S : unitaryGroup (Config L) ℂ) (T : Op L) :
    ‖star (S : Op L) * T * (S : Op L)‖ ≤ ‖T‖ := by
  have h : star (S : Op L) = ((star S : unitaryGroup (Config L) ℂ) : Op L) := rfl
  rw [h, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

theorem lift_window' {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (I : Interval L n)
    {K : Matrix κ κ ℂ} {M : Op n} {M' : Op L} (hM : M' = embed I M) (w : Config L)
    (l : QPCI.Lift K M') (hl : ∀ u x, l.map u x ≠ 0 → ∀ i, i ∉ sites I → x i = w i) :
    Nonempty (QPCI.Lift K M) := by
  subst hM; exact lift_window I w l hl

/-- **`SceneData` from a split of the replay** (CP2 (10), (11), (26), (22) abstract). -/
theorem sceneData_of_split {n : ℕ} (I : Interval L n) {Q N : Finset (Fin L)} {β : ℕ} {η : ℝ}
    (hQN : Q ⊆ N) (hNJ : N ⊆ sites I) (hNs : Disjoint N (strip I β))
    (SN SR : unitaryGroup (Config L) ℂ) (hSN : SupportedOn N (SN : Op L))
    (hSR : SupportedOn Nᶜ (SR : Op L)) {X A Wu T1 T0 : Op L}
    (hX : X = star ((SR : Op L) * SN) * (A + Wu + T1 + T0) * ((SR : Op L) * SN))
    (hA : A.IsHermitian) (hAN : SupportedOn N A) (hAQ : FibOn Q A)
    (hWu : Wu.IsHermitian) (hWuN : AgreeOn N Wu) (hWuQ : QTriv Q Wu)
    (hT1 : ‖T1‖ ≤ η) (c : ℝ)
    (hT0 : localize (sites I) (star ((SR : Op L) * SN) * T0 * ((SR : Op L) * SN)) = (c : ℂ) • 1)
    (e : Outside Q) : Nonempty (QPCI.SceneData X I (slice Q A e) β η) := by
  set J := sites I with hJ
  set S : Op L := (SR : Op L) * SN with hS
  set sN : Op L := (SN : Op L)
  set sR : Op L := (SR : Op L)
  have hNcQ : Disjoint Nᶜ Q := by
    rw [Finset.disjoint_left]; intro j hj hq; exact (Finset.mem_compl.1 hj) (hQN hq)
  have hRA : Commute sR A := by
    refine commute_disj hSR hAN ?_
    rw [Finset.disjoint_left]; intro j hj hn; exact (Finset.mem_compl.1 hj) hn
  have hRR : star sR * sR = 1 := Unitary.coe_star_mul_self SR
  have hNN : star sN * sN = 1 := Unitary.coe_star_mul_self SN
  -- the frame of the pieces
  have eA : star S * A * S = star sN * A * sN := by
    rw [hS, star_mul]
    calc star sN * star sR * A * (sR * sN) = star sN * (star sR * (A * sR)) * sN := by
          simp only [mul_assoc]
      _ = star sN * A * sN := by rw [← hRA.eq, ← mul_assoc (star sR) sR A, hRR, one_mul]
  have eW : star S * Wu * S = star sN * (star sR * Wu * sR) * sN := by
    rw [hS, star_mul]; simp only [mul_assoc]
  have hSNJ : SupportedOn J sN := SupportedOn.mono hSN hNJ
  set Y := localize J (star sR * Wu * sR) with hYdef
  set Rl := localize J (star S * T1 * S) with hRl
  have hAJ : SupportedOn J (star sN * A * sN) :=
    SupportedOn.mul' (SupportedOn.mul' (SupportedOn.star' hSNJ) (SupportedOn.mono hAN hNJ)) hSNJ
  have hYJ : SupportedOn J Y := supportedOn_localize J _
  set P := star sN * (A + Y) * sN with hP
  have hPJ : SupportedOn J P :=
    SupportedOn.mul' (SupportedOn.mul' (SupportedOn.star' hSNJ)
      (SupportedOn.add' (SupportedOn.mono hAN hNJ) hYJ)) hSNJ
  have hloc : localize J X = P + (c : ℂ) • 1 + Rl := by
    rw [hX, mul_add, add_mul, mul_add, add_mul, mul_add, add_mul,
      ImbrieModel.IntervalAverage.localize_add, ImbrieModel.IntervalAverage.localize_add,
      ImbrieModel.IntervalAverage.localize_add, hT0, eA, eW,
      ImbrieModel.IntervalAverage.localize_eq_of_supported hAJ,
      ImbrieModel.IntervalAverage.localize_conj hSNJ, hP, mul_add, add_mul]
    abel
  obtain ⟨M₁, hM₁⟩ := ImbrieModel.LLAStep.embedSurjective_statement L n I P hPJ
  -- Hermiticity
  have hYh : Y.IsHermitian := by
    change star Y = Y
    rw [hYdef, ← ImbrieModel.IntervalAverage.localize_star, star_mul, star_mul, star_star,
      show star Wu = Wu from hWu.eq, mul_assoc]
  have hPh : P.IsHermitian := by
    change star P = P
    rw [hP, star_mul, star_mul, star_star, show star (A + Y) = A + Y from (hA.add hYh).eq,
      mul_assoc]
  have hM₁h : M₁.IsHermitian := by
    apply embed_injective I
    change embed I (star M₁) = embed I M₁
    rw [embed_star, hM₁]
    exact hPh.eq
  -- the block lift
  have hRN : AgreeOn N (star sR * Wu * sR) := by
    have h1 : AgreeOn N sR := agreeOn_of_supported hSR
    have h2 : AgreeOn N (star sR) := agreeOn_of_supported (SupportedOn.star' hSR)
    exact (h2.mul hWuN).mul h1
  have hRQ : QTriv Q (star sR * Wu * sR) := by
    have h1 : QTriv Q sR := qTriv_of_supported hSR hNcQ
    have h2 : QTriv Q (star sR) := qTriv_of_supported (SupportedOn.star' hSR) hNcQ
    have a1 : AgreeOn Q sR := (agreeOn_of_supported hSR).mono hQN
    have a2 : AgreeOn Q (star sR) := (agreeOn_of_supported (SupportedOn.star' hSR)).mono hQN
    exact (h2.mul hWuQ a2).mul h1 (a2.mul (hWuN.mono hQN))
  refine ⟨⟨M₁, c, Rl, ?_, hM₁h, ?_, ?_⟩⟩
  · rw [hloc, hM₁]
  · calc ‖Rl‖ ≤ ‖star S * T1 * S‖ := WeakLink.norm_localize_le _ _
      _ ≤ ‖T1‖ := norm_conj_le (SR * SN) T1
      _ ≤ η := hT1
  · intro b hb hbs
    set bL := embed I b with hbL
    have hbLh : bL.IsHermitian := by
      change star bL = bL; rw [hbL, ← embed_star, show star b = b from hb.eq]
    have hsN : Disjoint (strip I β) N := hNs.symm
    have hbNc : SupportedOn Nᶜ bL := SupportedOn.mono hbs (by
      intro j hj; rw [Finset.mem_compl]; intro hn; exact Finset.disjoint_left.mp hsN hj hn)
    have hbJ : SupportedOn J bL := SupportedOn.mono hbs (Finset.filter_subset _ _)
    have hbQ : Disjoint (strip I β) Q := by
      rw [Finset.disjoint_left]; intro j hj hq; exact Finset.disjoint_left.mp hsN hj (hQN hq)
    have hcomm : Commute sN bL := commute_disj hSN hbNc (by
      rw [Finset.disjoint_left]; intro j hj hc; exact (Finset.mem_compl.1 hc) hj)
    have hE : star sN * (A + (Y - bL)) * sN = embed I (M₁ - b) := by
      have hsub : embed I (M₁ - b) = embed I M₁ - embed I b := map_sub (embedHom I) M₁ b
      rw [hsub, hM₁, ← hbL, hP]
      have : star sN * bL * sN = bL := by
        rw [mul_assoc, ← hcomm.eq, ← mul_assoc, hNN, one_mul]
      conv_rhs => rw [← this]
      noncomm_ring
    obtain ⟨l, hl⟩ := fib_lift hQN hNJ hAN hAQ (hYh.sub hbLh)
      ((hRN.localize hNJ).sub (agreeOn_of_supported hbNc))
      ((hRQ.localize (hQN.trans hNJ)).sub (qTriv_of_supported hbs hbQ)) (SupportedOn.sub' hYJ hbJ) e
      (fun _ => 0)
    obtain ⟨l', hl'⟩ := lift_conj SN hSN hNJ (fun _ => 0) l hl
    exact lift_window' I hE (fun _ => 0) l' hl'

end QPCI.Sc
