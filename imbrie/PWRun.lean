import imbrie.PXRunT5

/-! # PW · Interaction bound for one state (`RunAux.bounded_state`)

Provides `RunAux.bounded_state`: `Bounded lam (∑' p, weakTerm P K lam k p)` for the clock
interaction of a single well-formed state of clock `k` given its shell inventory. -/

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset

namespace PX.PW

open MBL ImbrieModel

variable {P : Params} {ω : Disorder} {o : ℤ}

namespace RunAux

/-- **`Bounded λ ℓ_k`** for the interaction of one state `X` of clock `k` (`Run.bounded`, stated
for a single state: it only reads (J0), (J1)–(J3), the shell inventory `hsh` of `X`). -/
theorem bounded_state (θ0 : ℝ) (K : Count.Consts) (hP : P.Valid) (hS : P.Small θ0)
    (hK : P.Compat K) {L : ℕ} (X : State L) (hX : WellFormed P ω o X) (k : ℕ) (hclk : X.k = k)
    (hsh : ∀ (y : Fin L) (p : ℕ), ∑ x ∈ (Weak.accSet P X).filter (fun x =>
        (X.ord.entry x.1).anchor = y ∧ Weak.tGrade P X x.1 x.2 = p), Weak.tWeight P X x.1 x.2 ≤
      Count.Psh (K.crowd P.cfac) p * P.Dprev k ^ p)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hs1 : Summable fun p => weakTerm P K lam k p) :
    (clockInter X hP hX).Bounded lam (∑' p, weakTerm P K lam k p) := by
  intro i
  have hΓ := Params.Γ_nonneg hP
  have hCph : (K.Cph : ℝ) = P.Cph := hK.2.1
  -- one term
  set h : X.ord.idx × ShellIx X.aIdx → ℝ := fun x =>
    Real.exp (lam * P.Cph * Weak.tGrade P X x.1 x.2) * P.Γ ^ Weak.tGrade P X x.1 x.2 *
      Weak.tWeight P X x.1 x.2 with hh
  have hh0 : ∀ x, 0 ≤ h x := fun x => by
    have := (WeakA.tWeight_pos P ω o hP hX.j0 x.1 x.2).le
    simp only [hh]; positivity
  set F := (Weak.accSet P X).filter
    (fun x => i ∈ X.part.phys (Weak.tBook X x.1 x.2)) with hF
  -- facts about an accepted shell
  have hfacts : ∀ x ∈ Weak.accSet P X,
      PKOutputs.IsInterval (X.part.phys (Weak.tBook X x.1 x.2)) ∧
      ((X.part.phys (Weak.tBook X x.1 x.2)).card : ℝ) ≤ P.Cph * Weak.tGrade P X x.1 x.2 ∧
      (X.ord.entry x.1).anchor ∈ X.part.phys (Weak.tBook X x.1 x.2) ∧
      P.ashell k ≤ Weak.tGrade P X x.1 x.2 := by
    intro x hx
    obtain ⟨hsh, hacc⟩ := accIx_mem P (⟨x, hx⟩ : Weak.AccIx P X)
    obtain ⟨hshells, hA⟩ := mem_filter.1 hacc
    refine ⟨X.part.phys_interval (T2c' P hX.j2 hX.j3 hshells).1, hA,
      X.part.phys_mono subset_union_left (hX.j2.ord x.1).2.1, ?_⟩
    have hsel : P.a X.k ≤ (X.ord.entry x.1).grade :=
      (WeakA.mem_selSet_of_mem_sel P (WeakA.mem_short_sel P hsh)).1
    have := (Weak.ashell_le_reset' P X hP hsel).trans (Weak.reset_le_tGrade P _ x.1 x.2)
    rwa [hclk] at this
  -- step 1: the weighted sum is at most `Σ_{x ∈ F} h x`
  have step1 : (∑ x, if i ∈ (clockInter X hP hX).region x then
      (clockInter X hP hX).weight lam x else 0) ≤ ∑ x ∈ F, h x := by
    rw [hF, sum_filter, ← sum_coe_sort (Weak.accSet P X)]
    refine sum_le_sum fun x _ => ?_
    show (if i ∈ X.part.phys (Weak.tBook X x.1.1 x.1.2) then _ else 0) ≤
      (if i ∈ X.part.phys (Weak.tBook X x.1.1 x.1.2) then h x.1 else 0)
    split_ifs
    · obtain ⟨-, hcard, -, -⟩ := hfacts x.1 x.2
      unfold BoundedMBL.Interaction.weight clockInter
      simp only [hh]
      have hn : ‖star (X.S : Op L) * Weak.Ahat P X x.1.1 x.1.2 * (X.S : Op L)‖
          ≤ ‖Weak.Ahat P X x.1.1 x.1.2‖ := by
        have := norm_unitary_conj (star X.S) (Weak.Ahat P X x.1.1 x.1.2)
        simpa only [Unitary.coe_star, star_star] using this
      have hA := Weak.norm_Ahat_le P X hP (WeakB.acc_facts P x).1 (WeakB.acc_facts P x).2
        (NormR.tM_nonneg P ω o hP hX.j0 x.1.1 x.1.2)
      unfold Weak.tM Params.M at hA
      have he : Real.exp (lam * (X.part.phys (Weak.tBook X x.1.1 x.1.2)).card) ≤
          Real.exp (lam * P.Cph * Weak.tGrade P X x.1.1 x.1.2) := by
        rw [Real.exp_le_exp, mul_assoc]
        exact mul_le_mul_of_nonneg_left hcard hlam
      calc Real.exp (lam * (X.part.phys (Weak.tBook X x.1.1 x.1.2)).card) *
            ‖star (X.S : Op L) * Weak.Ahat P X x.1.1 x.1.2 * (X.S : Op L)‖
          ≤ Real.exp (lam * P.Cph * Weak.tGrade P X x.1.1 x.1.2) *
            (Weak.tWeight P X x.1.1 x.1.2 * P.Γ ^ Weak.tGrade P X x.1.1 x.1.2) :=
            mul_le_mul he (hn.trans hA) (norm_nonneg _) (Real.exp_pos _).le
        _ = _ := by ring
    · exact le_rfl
  refine step1.trans ?_
  -- step 2: by grade, then by anchor
  set G := F.image fun x => Weak.tGrade P X x.1 x.2 with hG
  have hmapsG : ∀ x ∈ F, Weak.tGrade P X x.1 x.2 ∈ G := fun x hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hmapsG]
  have hper : ∀ p ∈ G, (∑ x ∈ F with Weak.tGrade P X x.1 x.2 = p, h x) ≤
      weakTerm P K lam k p := by
    intro p hp
    obtain ⟨x0, hx0, hx0p⟩ := mem_image.1 hp
    have hap : P.ashell k ≤ p := hx0p ▸ (hfacts x0 (mem_filter.1 hx0).1).2.2.2
    set Fp := F.filter fun x => Weak.tGrade P X x.1 x.2 = p with hFp
    set W := connSitesN K.Cph i p with hW
    have hmaps : ∀ x ∈ Fp, (X.ord.entry x.1).anchor ∈ W := by
      intro x hx
      rw [hFp, hF, mem_filter, mem_filter] at hx
      obtain ⟨⟨hxa, hi⟩, hxp⟩ := hx
      obtain ⟨hI, hcard, hy, -⟩ := hfacts x hxa
      have hd := interval_dist_nat hI hi hy
      have hc : (X.part.phys (Weak.tBook X x.1 x.2)).card ≤ K.Cph * p := by
        rw [← hxp]
        have : ((X.part.phys (Weak.tBook X x.1 x.2)).card : ℝ) ≤
            ((K.Cph * Weak.tGrade P X x.1 x.2 : ℕ) : ℝ) := by
          push_cast; rw [hCph]; exact hcard
        exact_mod_cast this
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [Nat.dist_comm]
      exact hd.trans hc
    have e1 : ∑ x ∈ Fp, h x = Real.exp (lam * P.Cph * p) * P.Γ ^ p *
        ∑ x ∈ Fp, Weak.tWeight P X x.1 x.2 := by
      rw [mul_sum]
      refine sum_congr rfl fun x hx => ?_
      simp only [hh]
      rw [(mem_filter.1 hx).2]
    have e2 : ∑ x ∈ Fp, Weak.tWeight P X x.1 x.2 ≤ (W.card : ℝ) * (Count.Psh (K.crowd P.cfac) p *
        P.Dprev k ^ p) := by
      rw [← sum_fiberwise_of_maps_to hmaps]
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun y _ => ?_
      refine le_trans ?_ (hsh y p)
      refine sum_le_sum_of_subset_of_nonneg ?_
        (fun x _ _ => (WeakA.tWeight_pos P ω o hP hX.j0 x.1 x.2).le)
      intro x hx
      rw [mem_filter] at hx ⊢
      rw [hFp, hF, mem_filter, mem_filter] at hx
      exact ⟨hx.1.1.1, hx.2, hx.1.2⟩
    have hW2 : (W.card : ℝ) ≤ 2 * P.Cph * p := by
      have := connSitesN_card_le K.Cph p i
      rw [← hCph]
      exact_mod_cast this
    have hPsh := Psh_cfac_nonneg hP K hK p
    have hDq := Params.Γ_Dprev_le θ0 K hP hS hK k p
    have hD0 : 0 ≤ P.Dprev k ^ p := pow_nonneg (Dprev_nonneg P k) p
    rw [e1]
    unfold weakTerm
    simp only [hap, ↓reduceIte]
    have hE := (Real.exp_pos (lam * P.Cph * p)).le
    have hS0 : 0 ≤ ∑ x ∈ Fp, Weak.tWeight P X x.1 x.2 :=
      sum_nonneg fun x _ => (WeakA.tWeight_pos P ω o hP hX.j0 x.1 x.2).le
    calc Real.exp (lam * P.Cph * p) * P.Γ ^ p * ∑ x ∈ Fp, Weak.tWeight P X x.1 x.2
        ≤ Real.exp (lam * P.Cph * p) * P.Γ ^ p * ((2 * P.Cph * p) * (Count.Psh (K.crowd P.cfac) p *
            P.Dprev k ^ p)) := by
          refine mul_le_mul_of_nonneg_left (e2.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right hW2 (mul_nonneg hPsh hD0)
      _ = 2 * P.Cph * p * Real.exp (lam * P.Cph * p) * Count.Psh (K.crowd P.cfac) p *
            (P.Γ ^ p * P.Dprev k ^ p) := by ring
      _ ≤ 2 * P.Cph * p * Real.exp (lam * P.Cph * p) * Count.Psh (K.crowd P.cfac) p *
            P.qstar ^ p := by
          have := hP.Cph
          exact mul_le_mul_of_nonneg_left hDq (by positivity)
  refine (sum_le_sum hper).trans ?_
  exact hs1.sum_le_tsum G fun p _ => weakTerm_nonneg hP K hK lam k p

end RunAux

end PX.PW
