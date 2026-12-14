import imbrie.I1FFam
import imbrie.I1FRun
import imbrie.I1FTens
import imbrie.I1FCalc

/-!
# I1FSplit: the completed split `𝒯_k` keeps the reference abelian (IS 4.4, "Split")

Part of the proof of W11 (`i1_structure.md` 4.2, 4.4) for every model of `I1FRun` (log
`imbrie/I1F_log.md`).

* `adFun` and `T_B`: multiplication by anything that commutes with `K` and is trivial on `B` goes
  through `T_B` (`Tcore_mul_left/right`); `T_B` preserves supports when `K` is supported there
  (`Tcore_loc`, Lemma T-sup) and is the identity on operators supported off its guard (`Tcore_id`);
  `T_B = τ_B` when `χ_B = 0`.
* `Tcore_commute_K`: the step `(β), l = j` of IS 4.4: an operator block diagonal in the contexts of
  `B` is sent by `T_B` into the commutant of `K_B` (through formula (P), which needs the gaps when
  `χ_B ≠ 0`).
* `Tmap_claims`: claims `(α)`, `(β)`, `(δ)` of IS 4.4 for the whole split: `𝒯_k(Φ)` commutes with the
  `Z` of every free site and with every table, and is trivial on every collapsed core.
* `Tmap_loc`: Lemma T-sup for the whole split.
-/

set_option autoImplicit false

noncomputable section

namespace I1FSplit

open MBL I1FTens I1FCalc I1FRun I1FFam Polynomial

variable {L : ℕ}

/-! ## The functional calculus of `ad K` on operators of `Op L` -/

theorem loc_aeval {n : Finset (Fin L)} {K : Op L} (hK : Loc n K) (p : ℂ[X]) : Loc n (aeval K p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, Algebra.algebraMap_eq_smul_one]
    exact (loc_one n).smul a
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact ih.mul hK

theorem adFun_mul_left {K C : Op L} (φ : ℝ → ℂ) (hC : Commute C K) (X : Op L) :
    adFun K φ (C * X) = C * adFun K φ X := by
  unfold adFun
  split_ifs with hK
  · exact (canQ_isRes hK).calcR_mul_left _ φ (by rw [resOp_canQ hK]; exact hC) X
  · rw [mul_zero]

theorem adFun_mul_right {K C : Op L} (φ : ℝ → ℂ) (hC : Commute C K) (X : Op L) :
    adFun K φ (X * C) = adFun K φ X * C := by
  unfold adFun
  split_ifs with hK
  · exact (canQ_isRes hK).calcR_mul_right _ φ (by rw [resOp_canQ hK]; exact hC) X
  · rw [zero_mul]

theorem adFun_of_commute {K X : Op L} (φ : ℝ → ℂ) (hK : K.IsHermitian) (hX : Commute X K) :
    adFun K φ X = φ 0 • X := by
  simp only [adFun, hK, ↓reduceDIte]
  exact (canQ_isRes hK).calcR_of_commute _ φ (by rw [resOp_canQ hK]; exact hX)

theorem adFun_loc {n : Finset (Fin L)} {K X : Op L} (φ : ℝ → ℂ) (hK : Loc n K) (hX : Loc n X) :
    Loc n (adFun K φ X) := by
  classical
  unfold adFun
  split_ifs with hKh
  · have hV : ∀ a, hKh.eigenvalues a ∈ Finset.univ.image hKh.eigenvalues :=
      fun a => Finset.mem_image_of_mem _ (Finset.mem_univ a)
    rw [calcR_eq_sproj _ φ X hV]
    refine loc_sum _ _ fun μ hμ => loc_sum _ _ fun ν hν => ?_
    rw [(canQ_isRes hKh).sproj_eq_aeval _ hV hμ, (canQ_isRes hKh).sproj_eq_aeval _ hV hν,
      resOp_canQ hKh]
    exact (((loc_aeval hK _).mul hX).mul (loc_aeval hK _)).smul _
  · exact loc_zero n

/-! ## `T_B` -/

section Tcore
variable (par : Params) (P : Core L)

theorem Tcore_mul_left {C : Op L} (hCK : Commute C P.K) (hCB : Loc P.Bᶜ C) (W : Op L) :
    Tcore par P (C * W) = C * Tcore par P W := by
  unfold Tcore
  rw [adFun_mul_left _ hCK, tau_mul_left hCB, mul_add, mul_smul_comm, mul_smul_comm]

theorem Tcore_mul_right {C : Op L} (hCK : Commute C P.K) (hCB : Loc P.Bᶜ C) (W : Op L) :
    Tcore par P (W * C) = Tcore par P W * C := by
  unfold Tcore
  rw [adFun_mul_right _ hCK, tau_mul_right hCB, add_mul, smul_mul_assoc, smul_mul_assoc]

theorem Tcore_commute {C W : Op L} (hCK : Commute C P.K) (hCB : Loc P.Bᶜ C) (hCW : Commute C W) :
    Commute C (Tcore par P W) := by
  show C * Tcore par P W = Tcore par P W * C
  rw [← Tcore_mul_left par P hCK hCB, ← Tcore_mul_right par P hCK hCB, hCW.eq]

/-- Lemma T-sup: `T_B` preserves supports that contain the support of `K_B`. -/
theorem Tcore_loc {X : Finset (Fin L)} (hK : Loc X P.K) {W : Op L} (hW : Loc X W) :
    Loc X (Tcore par P W) := by
  unfold Tcore
  exact ((adFun_loc _ hK hW).smul _).add (hW.tau_mem.smul _)

theorem Tcore_of_collapsed (hχ : P.χ = 0) (W : Op L) : Tcore par P W = tau P.B W := by
  unfold Tcore
  rw [hχ, Complex.ofReal_zero, zero_smul, zero_add, sub_zero, Complex.ofReal_one, one_smul]

/-- Lemma T-sup, second half: `T_B` is the identity on operators supported off its guard. -/
theorem Tcore_id (hKh : P.K.IsHermitian) (hKS : Loc P.S P.K) (hBS : P.B ⊆ P.S)
    {X : Finset (Fin L)} (hd : Disjoint P.S X) {W : Op L} (hW : Loc X W) : Tcore par P W = W := by
  unfold Tcore
  have hc : Commute W P.K := hW.commute hKS hd.symm
  rw [adFun_of_commute _ hKh hc, tau_eq_self (hW.mono fun j hj => Finset.mem_compl.mpr
    fun hjB => Finset.disjoint_left.mp hd (hBS hjB) hj)]
  simp only [zero_div, par.ψ_zero, Complex.ofReal_one, one_smul]
  rw [← add_smul, Complex.ofReal_sub, Complex.ofReal_one, add_sub_cancel, one_smul]

end Tcore

/-! ## The step `(β), l = j`: formula (P) -/

/-- An operator whose off-diagonal terms vanish is the sum of its diagonal corners. -/
theorem calcR_diag {ι : Type*} [Fintype ι] {Q : ι → Op L} (lam : ι → ℝ) (φ : ℝ → ℂ) (X : Op L)
    (hoff : ∀ i j, i ≠ j → φ (lam i - lam j) • (Q i * X * Q j) = 0) :
    calcR Q lam φ X = φ 0 • ∑ i, Q i * X * Q i := by
  classical
  unfold calcR
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => hoff i j (Ne.symm hj))
    (fun h => absurd (Finset.mem_univ i) h), sub_self]

theorem commute_diag_resOp {ι : Type*} [Fintype ι] {Q : ι → Op L} (hQ : IsRes Q) (lam : ι → ℝ)
    (X : Op L) : Commute (∑ i, Q i * X * Q i) (resOp Q lam) := by
  classical
  have h : ∀ j, Commute (∑ i, Q i * X * Q i) (Q j) := fun j => by
    show (∑ i, Q i * X * Q i) * Q j = Q j * ∑ i, Q i * X * Q i
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_eq_single j, Finset.sum_eq_single j]
    · rw [mul_assoc, hQ.idem, ← mul_assoc, ← mul_assoc, hQ.idem]
    · intro i _ hi
      rw [← mul_assoc, ← mul_assoc, hQ.orth j i (Ne.symm hi), zero_mul, zero_mul]
    · intro h'
      exact absurd (Finset.mem_univ j) h'
    · intro i _ hi
      rw [mul_assoc, hQ.orth i j hi, mul_zero]
    · intro h'
      exact absurd (Finset.mem_univ j) h'
  exact Commute.sum_right _ _ _ fun j _ => (h j).smul_right _

/-- The conditional eigenprojectors of a block form, as one resolution of `K`. -/
theorem blockRes {B c : Finset (Fin L)} {K : Op L} (bf : BlockForm B c K) (hd : Disjoint B c) :
    IsRes (fun p : I1FEmb.Cfg c × I1FEmb.Cfg B => bf.F p.1 p.2 * bf.E p.1) ∧
      (∀ p : I1FEmb.Cfg c × I1FEmb.Cfg B, star (bf.F p.1 p.2 * bf.E p.1) = bf.F p.1 p.2 * bf.E p.1) ∧
      K = resOp (fun p : I1FEmb.Cfg c × I1FEmb.Cfg B => bf.F p.1 p.2 * bf.E p.1) (fun p => bf.lam p.1 p.2) := by
  have hFE : ∀ y y' a, Commute (bf.F y a) (bf.E y') := fun y y' a =>
    (bf.F_atomic y a).loc.commute (bf.E_atomic y').loc hd
  refine ⟨⟨fun p => ?_, fun p q h => ?_, ?_⟩, fun p => ?_, ?_⟩
  · rw [(hFE p.1 p.1 p.2).symm.mul_mul_mul_comm, (bf.F_res _).idem, bf.E_res.idem]
  · rw [(hFE q.1 p.1 q.2).symm.mul_mul_mul_comm]
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => h (Prod.ext h1 h2)
      rw [← h1, (bf.F_res _).orth _ _ h2, zero_mul]
    · rw [bf.E_res.orth _ _ h1, mul_zero]
  · rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_mul, (bf.F_res _).sum, one_mul, bf.E_res.sum]
  · rw [star_mul, (bf.E_atomic _).herm, (bf.F_atomic _ _).herm, (hFE _ _ _).eq]
  · rw [resOp, Fintype.sum_prod_type]
    exact bf.eq

/-- **The step `(β), l = j` of IS 4.4.** If `W` commutes with the contexts `E_y` of a block form of
`K_B`, then `T_B(W)` commutes with `K_B` (with `χ_B ≠ 0` this is formula (P) and needs the gaps). -/
theorem Tcore_commute_K (par : Params) (P : Core L) (bf : BlockForm P.B (P.S \ P.B) P.K)
    (hg : 0 < P.g) (hgap : P.χ ≠ 0 → ∀ y a a', a ≠ a' → P.g < |bf.lam y a - bf.lam y a'|)
    {W : Op L} (hW : ∀ y, Commute W (bf.E y)) : Commute (Tcore par P W) P.K := by
  obtain ⟨hres, hstar, hK⟩ := blockRes bf Finset.disjoint_sdiff
  have hFE : ∀ y y' a, Commute (bf.F y a) (bf.E y') := fun y y' a =>
    (bf.F_atomic y a).loc.commute (bf.E_atomic y').loc Finset.disjoint_sdiff
  -- the `τ_B` part
  have htau : Commute (tau P.B W) P.K := by
    have h : Commute (tau P.B W)
        (resOp (fun p : I1FEmb.Cfg (P.S \ P.B) × I1FEmb.Cfg P.B => bf.F p.1 p.2 * bf.E p.1)
          (fun p => bf.lam p.1 p.2)) := by
      refine Commute.sum_right _ _ _ fun p _ => Commute.smul_right ?_ _
      refine Commute.mul_right ?_ ?_
      · exact ((bf.F_atomic _ _).loc.commute (tau_loc P.B W) disjoint_compl_right).symm
      · exact (tau_commute ((bf.E_atomic _).loc.mono fun j hj =>
          Finset.mem_compl.mpr fun hjB => (Finset.mem_sdiff.mp hj).2 hjB) (hW _).symm).symm
    rwa [← hK] at h
  unfold Tcore
  refine Commute.add_left ?_ (htau.smul_left _)
  by_cases hχ : P.χ = 0
  · rw [hχ, Complex.ofReal_zero, zero_smul]
    exact Commute.zero_left _
  · refine Commute.smul_left ?_ _
    have hgap' := hgap hχ
    rw [adFun_eq hres hstar _ hK, calcR_diag _ _ _ fun p q hpq => ?_]
    · have hc := (commute_diag_resOp hres (fun p => bf.lam p.1 p.2) W).smul_left
        ((fun x => (par.ψ (x / P.g) : ℂ)) 0)
      rwa [← hK] at hc
    · show (par.ψ ((bf.lam p.1 p.2 - bf.lam q.1 q.2) / P.g) : ℂ) •
        (bf.F p.1 p.2 * bf.E p.1 * W * (bf.F q.1 q.2 * bf.E q.1)) = 0
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
        have hψ : par.ψ ((bf.lam p.1 p.2 - bf.lam q.1 q.2) / P.g) = 0 := by
          apply par.ψ_vanish
          rw [abs_div, abs_of_pos hg, le_div_iff₀ hg, one_mul, ← h1]
          exact (hgap' p.1 p.2 q.2 h2).le
        rw [hψ, Complex.ofReal_zero, zero_smul]
      · have e : bf.F p.1 p.2 * bf.E p.1 * W * (bf.F q.1 q.2 * bf.E q.1) =
            bf.F p.1 p.2 * W * bf.F q.1 q.2 * (bf.E p.1 * bf.E q.1) := by
          simp only [mul_assoc]
          rw [← mul_assoc (bf.E p.1) W, ← (hW p.1).eq, mul_assoc W (bf.E p.1),
            ← mul_assoc (bf.E p.1) (bf.F q.1 q.2), ← (hFE q.1 p.1 q.2).eq, mul_assoc]
        rw [e, bf.E_res.orth _ _ h1, mul_zero, smul_zero]

/-! ## Claims `(α)`, `(β)`, `(δ)` for the whole split -/

section Claims
variable {par : Params} {s : St L}

/-- The controls of a core come before it in the list of cores. -/
theorem control_before (hI : Inv par s) {done todo : List (Core L)} {P P0 : Core L}
    (hcs : done ++ P :: todo = cores s) (hP0 : P0 ∈ cores s) (hctl : P0.B ⊆ P.S \ P.B) :
    P0 ∈ done := by
  have hP : P ∈ cores s := hcs ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨x, hx⟩ := hI.ne P0 hP0
  have hxS : x ∈ P.S := (Finset.mem_sdiff.mp (hctl hx)).1
  have hxB : x ∉ P.B := (Finset.mem_sdiff.mp (hctl hx)).2
  rw [← hcs, List.mem_append, List.mem_cons] at hP0
  rcases hP0 with h | rfl | h
  · exact h
  · exact absurd hx hxB
  · have hg := hI.geo
    rw [← hcs, List.pairwise_append, List.pairwise_cons] at hg
    rcases hg.2.1.1 P0 h with h' | h'
    · exact absurd (Finset.disjoint_left.mp h' hxS) (fun h'' => h'' (hI.sub P0 (hcs ▸
        List.mem_append_right _ (List.mem_cons_of_mem _ h)) hx))
    · exact absurd hx (Finset.mem_sdiff.mp (h' hxS)).2

/-- The split, one core at a time, keeps `(α)`, `(β)`, `(δ)`. -/
theorem Tlist_claims (hI : Inv par s) :
    ∀ (todo done : List (Core L)) (W : Op L), done ++ todo = cores s →
      (∀ i ∈ free s, Commute W (Zs i)) → (∀ P ∈ done, Commute W P.K) →
      (∀ P ∈ done, P.χ = 0 → Loc P.Bᶜ W) →
      (∀ i ∈ free s, Commute (Tlist par todo W) (Zs i)) ∧
        (∀ P ∈ cores s, Commute (Tlist par todo W) P.K) ∧
        (∀ P ∈ cores s, P.χ = 0 → Loc P.Bᶜ (Tlist par todo W)) := by
  intro todo
  induction todo with
  | nil =>
    intro done W hcs hα hβ hδ
    rw [List.append_nil] at hcs
    subst hcs
    exact ⟨hα, hβ, hδ⟩
  | cons P Ps ih =>
    intro done W hcs hα hβ hδ
    have hP : P ∈ cores s := hcs ▸ List.mem_append_right _ List.mem_cons_self
    have hne_done : ∀ P' ∈ done, P' ≠ P ∧ Disjoint P'.S P.B := by
      intro P' hP'
      have hg := hI.geo
      rw [← hcs, List.pairwise_append] at hg
      have hR := hg.2.2 P' hP' P List.mem_cons_self
      have hdis : Disjoint P'.S P.B := by
        rcases hR with h | h
        · exact h.mono_right (hI.sub P hP)
        · exact Finset.disjoint_of_subset_left h Finset.sdiff_disjoint
      refine ⟨fun he => ?_, hdis⟩
      subst he
      obtain ⟨x, hx⟩ := hI.ne P' hP
      exact Finset.disjoint_left.mp hdis (hI.sub P' hP hx) hx
    refine ih (done ++ [P]) (Tcore par P W) (by rw [List.append_assoc]; exact hcs) ?_ ?_ ?_
    · intro i hi
      have hiB : i ∉ P.B := by
        simp only [free, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hi P hP
      exact (Tcore_commute par P (hI.KZ P hP i hi).symm ((loc_Zs i).mono
        (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hiB))) (hα i hi).symm).symm
    · intro P' hP'
      rw [List.mem_append, List.mem_singleton] at hP'
      rcases hP' with hP' | rfl
      · have hP'c : P' ∈ cores s := hcs ▸ List.mem_append_left _ hP'
        obtain ⟨hne, hdis⟩ := hne_done P' hP'
        exact (Tcore_commute par P (hI.KK P' hP'c P hP)
          (hI.Ktriv P hP P' hP'c (Ne.symm hne) (Or.inr hdis)) (hβ P' hP').symm).symm
      · obtain ⟨bf, hbic, hgap⟩ := hI.blk P' hP
        refine Tcore_commute_K par P' bf (hI.g_pos P' hP) hgap fun y => hbic y W ?_
        intro G hG
        cases hG with
        | z hi hn => exact hα _ hi
        | k hP0 hn hχ => exact hβ _ (control_before hI hcs hP0 hn)
        | c hP0 hn hχ hj =>
          exact (hδ _ (control_before hI hcs hP0 hn) hχ).commute (loc_Zs _)
            (Finset.disjoint_singleton_right.mpr fun h => (Finset.mem_compl.mp h) hj)
    · intro P' hP' hχ
      rw [List.mem_append, List.mem_singleton] at hP'
      rcases hP' with hP' | rfl
      · have hP'c : P' ∈ cores s := hcs ▸ List.mem_append_left _ hP'
        obtain ⟨hne, _⟩ := hne_done P' hP'
        exact Tcore_loc par P (hI.Ktriv P' hP'c P hP hne (Or.inl hχ)) (hδ P' hP' hχ)
      · rw [Tcore_of_collapsed par P' hχ]
        exact tau_loc P'.B W

/-- **Claims `(α)`, `(β)`, `(δ)` of `i1_structure.md` 4.4**: the split of any operator commutes
with the `Z` of every free site and with every table, and is trivial on every collapsed core. -/
theorem Tmap_claims (hI : Inv par s) (W : Op L) :
    (∀ i ∈ free s, Commute (Tmap par s W) (Zs i)) ∧
      (∀ P ∈ cores s, Commute (Tmap par s W) P.K) ∧
      (∀ P ∈ cores s, P.χ = 0 → Loc P.Bᶜ (Tmap par s W)) :=
  Tlist_claims hI (cores s) [] _ rfl (fun _ hi => pinch_commute_Zs hi W)
    (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)

/-- **Lemma T-sup** for the split: supported on a union of cells, the split stays there. -/
theorem Tmap_loc (hI : Inv par s) {X : Finset (Fin L)}
    (hcell : ∀ P ∈ cores s, P.S ⊆ X ∨ Disjoint P.S X) {W : Op L} (hW : Loc X W) :
    Loc X (Tmap par s W) := by
  have key : ∀ (Ps : List (Core L)), (∀ P ∈ Ps, P ∈ cores s) → ∀ W, Loc X W →
      Loc X (Tlist par Ps W) := by
    intro Ps
    induction Ps with
    | nil => intro _ W hW; exact hW
    | cons P Ps ih =>
      intro hPs W hW
      have hP := hPs P List.mem_cons_self
      refine ih (fun P' hP' => hPs P' (List.mem_cons_of_mem _ hP')) _ ?_
      rcases hcell P hP with h | h
      · exact Tcore_loc par P ((hI.K_loc P hP).mono h) hW
      · rw [Tcore_id par P (hI.K_herm P hP) (hI.K_loc P hP) (hI.sub P hP) h hW]
        exact hW
  exact key (cores s) (fun _ h => h) _ hW.pinch_mem

end Claims

end I1FSplit
