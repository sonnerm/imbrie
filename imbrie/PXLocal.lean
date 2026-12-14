import imbrie.PMLimit
import imbrie.BHInverse
import imbrie.ext.bounded_mbl.WeightedSpins

/-! # PXLocal: site tails give interval weak locality (PX spec §7, T5)

* `interval_tail`: for any unitary `V` with site tails `tail V j b r ≤ c e^{-μ r}`, every interval
  `I` (possibly empty) and every `O` supported on `I`,
  `‖V O V* − Π_{I^{(s)}}(V O V*)‖ ≤ (4c/(1−e^{−μ})) ‖O‖ e^{−μ s}` (no factor of `|I|`; `0` if `I = ∅`).
* `weak_fwd_of_tails`, `weak_inv_of_tails`: the two fields of `PKOutputs.Outputs` verbatim.
* `frame_site_tails`, `frame_weak`: a `frameProduct` of bounded interval generators.
* `stageOutputs`: packaging into `PMLimit.StageOutputs`.

Orientation: `tail V j b r` measures `lbit V j b = V* σ V`. The commutator of `V O V*` with
`σ_j` is `V [O, V* σ_j V] V*`, so the field `weak_inv` (`U O U*`) uses the tails of `U` and the
field `weak_fwd` (`U* O U`) uses the tails of `star U`.
-/

open MBL MBL.Imbrie Matrix NormedSpace BoundedMBL
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace PX.Local
open ImbrieModel ImbrieModel.PKOutputs ImbrieModel.BHComponents ImbrieModel.PMLimit

variable {L : ℕ}

/-! ### Frozen statements: definitions -/

/-- Site tails of `V` at all sites, Pauli axes and radii, with prefactor `c` and rate `μ`. -/
def SiteTails (V : unitaryGroup (Config L) ℂ) (c μ : ℝ) : Prop :=
  ∀ (i : Fin L) (a : Fin 3) (r : ℕ), tail V i a r ≤ c * Real.exp (-μ * r)

/-- The field `weak_fwd` of `PKOutputs.Outputs Kw μ H`, verbatim. -/
def WeakFwd (U : unitaryGroup (Config L) ℂ) (Kw μ : ℝ) : Prop :=
  ∀ I : Finset (Fin L), IsInterval I → ∀ O : Op L, MFI.SupportedOn I O → ∀ s : ℕ,
    opNorm (star (U : Op L) * O * (U : Op L) - localize (thicken I s) (star (U : Op L) * O * (U : Op L))) ≤
      Kw * I.card * opNorm O * Real.exp (-μ * s)

/-- The field `weak_inv` of `PKOutputs.Outputs Kw μ H`, verbatim. -/
def WeakInv (U : unitaryGroup (Config L) ℂ) (Kw μ : ℝ) : Prop :=
  ∀ I : Finset (Fin L), IsInterval I → ∀ O : Op L, MFI.SupportedOn I O → ∀ s : ℕ,
    opNorm ((U : Op L) * O * star (U : Op L) - localize (thicken I s) ((U : Op L) * O * star (U : Op L))) ≤
      Kw * I.card * opNorm O * Real.exp (-μ * s)

/-- Gap from `j` to the interval `[lo, hi]`, minus one (the largest radius of a ball about `j`
missing `[lo, hi]`). -/
def gap (lo hi j : Fin L) : ℕ := if j < lo then (lo : ℕ) - j - 1 else (j : ℕ) - hi - 1

/-! ### Frozen statements: geometry (delegated) -/

private theorem not_thicken_cases {I : Finset (Fin L)} (hI : IsInterval I) {lo hi : Fin L}
    (hlo : lo ∈ I) (hhi : hi ∈ I) {s : ℕ} {j : Fin L} (hj : j ∉ thicken I s) :
    (j.val + s < lo.val) ∨ (hi.val + s < j.val) := by
  by_contra hcon
  push Not at hcon
  apply hj
  rw [mem_thicken]
  by_cases h1 : j < lo
  · refine ⟨lo, hlo, ?_⟩
    have := Fin.lt_def.1 h1
    unfold Nat.dist
    omega
  by_cases h2 : hi < j
  · refine ⟨hi, hhi, ?_⟩
    have := Fin.lt_def.1 h2
    unfold Nat.dist
    omega
  exact ⟨j, hI lo hi j hlo hhi (not_lt.1 h1) (not_lt.1 h2), by simp [Nat.dist]⟩

/-- A site outside `I^{(s)}` sees `I` beyond a ball of radius `gap ≥ s`. -/
theorem gap_spec {I : Finset (Fin L)} (hI : IsInterval I) {lo hi : Fin L} (hlo : lo ∈ I)
    (hhi : hi ∈ I) (hbd : ∀ x ∈ I, lo ≤ x ∧ x ≤ hi) {s : ℕ} {j : Fin L}
    (hj : j ∉ thicken I s) : s ≤ gap lo hi j ∧ Disjoint I (ball j (gap lo hi j)) := by
  have hc := not_thicken_cases hI hlo hhi hj
  have hlh := Fin.le_def.1 (hbd lo hlo).2
  unfold gap
  constructor
  · split_ifs with h
    · have := Fin.lt_def.1 h
      omega
    · have := Fin.le_def.1 (not_lt.1 h)
      omega
  · rw [Finset.disjoint_left]
    intro x hx hxb
    rw [mem_ball_iff] at hxb
    obtain ⟨b1, b2⟩ := hbd x hx
    have b1' := Fin.le_def.1 b1
    have b2' := Fin.le_def.1 b2
    unfold Nat.dist at hxb
    split_ifs at hxb with h
    · have := Fin.lt_def.1 h
      omega
    · have := Fin.le_def.1 (not_lt.1 h)
      omega

/-- At most two exterior sites at each gap. -/
theorem sum_gap_pow_le {I : Finset (Fin L)} (hI : IsInterval I) {lo hi : Fin L} (hlo : lo ∈ I)
    (hhi : hi ∈ I) (hbd : ∀ x ∈ I, lo ≤ x ∧ x ≤ hi) (s : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑ j ∈ (thicken I s)ᶜ, q ^ gap lo hi j ≤ 2 * (q ^ s / (1 - q)) := by
  classical
  have hlh := Fin.le_def.1 (hbd lo hlo).2
  have key : ∀ F : Finset (Fin L), (∀ j ∈ F, s ≤ gap lo hi j) →
      (∀ j ∈ F, ∀ k ∈ F, gap lo hi j = gap lo hi k → j = k) →
      ∑ j ∈ F, q ^ gap lo hi j ≤ q ^ s / (1 - q) := by
    intro F hF hinj
    calc ∑ j ∈ F, q ^ gap lo hi j = ∑ n ∈ F.image (fun j => gap lo hi j), q ^ n :=
          (Finset.sum_image hinj).symm
      _ ≤ ∑ n ∈ Finset.Ico s L, q ^ n := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
            rw [Finset.mem_Ico]
            refine ⟨hF j hj, ?_⟩
            have := lo.isLt
            have := j.isLt
            unfold gap
            split_ifs <;> omega
          · intros
            positivity
      _ ≤ _ := geom_sum_Ico_le_of_lt_one hq0 hq1
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun j => j < lo), two_mul]
  refine add_le_add (key _ ?_ ?_) (key _ ?_ ?_)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_compl] at hj
    have hc := not_thicken_cases hI hlo hhi hj.1
    have := Fin.lt_def.1 hj.2
    unfold gap
    simp only [hj.2, ite_true]
    omega
  · intro j hj k hk hjk
    simp only [Finset.mem_filter, Finset.mem_compl] at hj hk
    have := Fin.lt_def.1 hj.2
    have := Fin.lt_def.1 hk.2
    unfold gap at hjk
    simp only [hj.2, hk.2, ite_true] at hjk
    apply Fin.ext
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_compl] at hj
    have hc := not_thicken_cases hI hlo hhi hj.1
    have := Fin.le_def.1 (not_lt.1 hj.2)
    unfold gap
    simp only [hj.2, ite_false]
    omega
  · intro j hj k hk hjk
    simp only [Finset.mem_filter, Finset.mem_compl] at hj hk
    have hc := not_thicken_cases hI hlo hhi hj.1
    have hc' := not_thicken_cases hI hlo hhi hk.1
    have := Fin.le_def.1 (not_lt.1 hj.2)
    have := Fin.le_def.1 (not_lt.1 hk.2)
    unfold gap at hjk
    simp only [hj.2, hk.2, ite_false] at hjk
    apply Fin.ext
    omega

/-! ### Frozen statements: the root -/

/-- Commutator of a conjugated observable with a far Pauli. -/
theorem bracket_le (V : unitaryGroup (Config L) ℂ) {I : Finset (Fin L)} {O : Op L}
    (hO : MFI.SupportedOn I O) (j : Fin L) (b : Fin 3) {n : ℕ} (hd : Disjoint I (ball j n)) :
    opNorm (inEigenbasis V O * siteOp j (pauli b) - siteOp j (pauli b) * inEigenbasis V O) ≤
      2 * opNorm O * tail V j b n := by
  rw [opNorm_inEigenbasis_bracket]
  have hc : Commute O (localize (ball j n) (lbit V j b)) :=
    commute_of_fixed_disjoint hd (IntervalAverage.localize_eq_of_supported hO)
      (MBL.Imbrie.localize_idem _ _)
  have e : O * lbit V j b - lbit V j b * O =
      O * (lbit V j b - localize (ball j n) (lbit V j b)) -
        (lbit V j b - localize (ball j n) (lbit V j b)) * O := by
    rw [mul_sub, sub_mul, hc.eq]
    abel
  rw [e]
  exact norm_comm_le _ _

/-- **Site tails ⇒ interval locality** (7.25–7.28), one direction, without a factor `|I|`. -/
theorem interval_tail (V : unitaryGroup (Config L) ℂ) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ)
    (h : SiteTails V c μ) (I : Finset (Fin L)) (hI : IsInterval I) (O : Op L)
    (hO : MFI.SupportedOn I O) (s : ℕ) :
    opNorm (inEigenbasis V O - localize (thicken I s) (inEigenbasis V O)) ≤
      (if I = ∅ then 0 else 4 * c / (1 - Real.exp (-μ)) * opNorm O * Real.exp (-μ * s)) := by
  classical
  have hO0 : 0 ≤ opNorm O := by rw [MFI.opNorm_eq]; exact norm_nonneg _
  split_ifs with hE
  · subst hE
    have est := Anderson.opNorm_sub_localize_le (thicken ∅ s) (inEigenbasis V O) (fun _ => 0)
      (fun j _ => by
        have h0 : ∀ b, tail V j b L = 0 := fun b => by
          simp [tail, MFI.localize_ball_of_le j (le_refl L), MFI.opNorm_eq]
        constructor <;>
        · refine (bracket_le V hO j _ (n := L) (Finset.disjoint_empty_left _)).trans ?_
          rw [h0]; simp)
    simpa using est
  · have hne : I.Nonempty := Finset.nonempty_iff_ne_empty.2 hE
    have hlo := I.min'_mem hne
    have hhi := I.max'_mem hne
    have hbd : ∀ x ∈ I, I.min' hne ≤ x ∧ x ≤ I.max' hne :=
      fun x hx => ⟨I.min'_le x hx, I.le_max' x hx⟩
    set lo := I.min' hne
    set hi := I.max' hne
    set q := Real.exp (-μ) with hq
    have hq0 : 0 ≤ q := (Real.exp_pos _).le
    have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have pw : ∀ r : ℕ, Real.exp (-μ * r) = q ^ r := fun r => by
      rw [hq, ← Real.exp_nat_mul]; congr 1; ring
    have est := Anderson.opNorm_sub_localize_le (thicken I s) (inEigenbasis V O)
      (fun j => 2 * opNorm O * c * q ^ gap lo hi j) (fun j hj => by
        obtain ⟨_, hd⟩ := gap_spec hI hlo hhi hbd hj
        have hb : ∀ b, 2 * opNorm O * tail V j b (gap lo hi j) ≤ 2 * opNorm O * c * q ^ gap lo hi j :=
          fun b => by
            have := h j b (gap lo hi j)
            rw [pw] at this
            rw [mul_assoc (2 * opNorm O)]
            exact mul_le_mul_of_nonneg_left this (by positivity)
        exact ⟨(bracket_le V hO j _ hd).trans (hb _), (bracket_le V hO j _ hd).trans (hb _)⟩)
    refine est.trans ?_
    rw [← Finset.mul_sum, pw]
    have sum := sum_gap_pow_le hI hlo hhi hbd s hq0 hq1
    have h1q : 0 < 1 - q := by linarith
    calc 2 * opNorm O * c * ∑ j ∈ (thicken I s)ᶜ, q ^ gap lo hi j
        ≤ 2 * opNorm O * c * (2 * (q ^ s / (1 - q))) :=
          mul_le_mul_of_nonneg_left sum (by positivity)
      _ = 4 * c / (1 - q) * opNorm O * q ^ s := by field_simp; ring

theorem weak_inv_of_tails (U : unitaryGroup (Config L) ℂ) {c μ Kw' : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ)
    (h : SiteTails U c μ) (hK : 4 * c / (1 - Real.exp (-μ)) ≤ Kw') : WeakInv U Kw' μ := by
  intro I hI O hO s
  have est := interval_tail U hc hμ h I hI O hO s
  change opNorm (inEigenbasis U O - localize (thicken I s) (inEigenbasis U O)) ≤ _
  refine est.trans ?_
  have hO0 : 0 ≤ opNorm O := by rw [MFI.opNorm_eq]; exact norm_nonneg _
  have h1q : 0 < 1 - Real.exp (-μ) := by
    have := Real.exp_lt_one_iff.mpr (show -μ < 0 by linarith); linarith
  have hK0 : 0 ≤ 4 * c / (1 - Real.exp (-μ)) := by positivity
  split_ifs with hE
  · subst hE; simp
  · have hcard : (1 : ℝ) ≤ I.card := by
      exact_mod_cast Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hE)
    have he := (Real.exp_pos (-μ * s)).le
    calc 4 * c / (1 - Real.exp (-μ)) * opNorm O * Real.exp (-μ * s)
        ≤ Kw' * 1 * opNorm O * Real.exp (-μ * s) := by
          rw [mul_one]; gcongr
      _ ≤ Kw' * I.card * opNorm O * Real.exp (-μ * s) := by
          gcongr
          exact hK0.trans hK

theorem weak_fwd_of_tails (U : unitaryGroup (Config L) ℂ) {c μ Kw' : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ)
    (h : SiteTails (star U) c μ) (hK : 4 * c / (1 - Real.exp (-μ)) ≤ Kw') : WeakFwd U Kw' μ := by
  intro I hI O hO s
  have e : star (U : Op L) * O * (U : Op L) = (star U : unitaryGroup (Config L) ℂ) * O *
      star ((star U : unitaryGroup (Config L) ℂ) : Op L) := by
    rw [Unitary.coe_star, star_star]
  rw [e]
  exact weak_inv_of_tails (star U) hc hμ h hK I hI O hO s

/-! ### Frozen statements: products of bounded interval generators -/

/-- **Task 2, tails** (7.23, 7.24). -/
theorem frame_site_tails {κ : ℕ → Type} [∀ j, Fintype (κ j)]
    (A : (j : ℕ) → Interaction L (κ j)) (U : ℕ → unitaryGroup (Config L) ℂ) (ℓ : ℕ → ℝ) (K : ℕ)
    {lam β : ℝ} (hβ : 2 * β < lam) (hsum : ∑ j ∈ Finset.range K, ℓ j ≤ β)
    (ints : ∀ j < K, (A j).Intervals) (hℓ : ∀ j < K, 0 ≤ ℓ j)
    (bounds : ∀ j < K, (A j).Bounded lam (ℓ j))
    (frame : ∀ j < K, (U j : Op L) = exp (A j).total)
    (skew : ∀ j < K, star (A j).total = -(A j).total) :
    SiteTails (frameProduct U K) (2 * Real.exp lam) (lam - 2 * β) ∧
      SiteTails (star (frameProduct U K)) (8 * Real.exp lam / (1 - Real.exp (-(lam - 2 * β))))
        (lam - 2 * β) := by
  have hν : 0 < lam - 2 * β := by linarith
  have fwd : SiteTails (frameProduct U K) (2 * Real.exp lam) (lam - 2 * β) := fun i a r =>
    frameProduct_lbit_tail A U ℓ K hν (by linarith) ints hℓ bounds frame skew i a r
  refine ⟨fwd, fun i a r => ?_⟩
  have := ImbrieModel.BHInverse.inverse_tail (star (frameProduct U K)) (c := 2 * Real.exp lam)
    (b := lam - 2 * β) (by positivity) hν (by rw [star_star]; exact fwd) i a r
  refine this.trans (le_of_eq ?_)
  ring

/-- **Task 2, weak fields** with `Kw = 32 e^λ/(1−e^{−μ})²`, `μ = λ − 2β`, uniformly in `K`, `L`. -/
theorem frame_weak {κ : ℕ → Type} [∀ j, Fintype (κ j)]
    (A : (j : ℕ) → Interaction L (κ j)) (U : ℕ → unitaryGroup (Config L) ℂ) (ℓ : ℕ → ℝ) (K : ℕ)
    {lam β : ℝ} (hβ : 2 * β < lam) (hsum : ∑ j ∈ Finset.range K, ℓ j ≤ β)
    (ints : ∀ j < K, (A j).Intervals) (hℓ : ∀ j < K, 0 ≤ ℓ j)
    (bounds : ∀ j < K, (A j).Bounded lam (ℓ j))
    (frame : ∀ j < K, (U j : Op L) = exp (A j).total)
    (skew : ∀ j < K, star (A j).total = -(A j).total) :
    WeakFwd (frameProduct U K) (32 * Real.exp lam / (1 - Real.exp (-(lam - 2 * β))) ^ 2) (lam - 2 * β) ∧
      WeakInv (frameProduct U K) (32 * Real.exp lam / (1 - Real.exp (-(lam - 2 * β))) ^ 2)
        (lam - 2 * β) := by
  obtain ⟨fwd, inv⟩ := frame_site_tails A U ℓ K hβ hsum ints hℓ bounds frame skew
  have hν : 0 < lam - 2 * β := by linarith
  have hq : 0 < 1 - Real.exp (-(lam - 2 * β)) := by
    have := Real.exp_lt_one_iff.mpr (show -(lam - 2 * β) < 0 by linarith); linarith
  have hq1 : 1 - Real.exp (-(lam - 2 * β)) ≤ 1 := by
    have := Real.exp_pos (-(lam - 2 * β)); linarith
  have he := Real.exp_pos lam
  refine ⟨weak_fwd_of_tails _ (by positivity) hν inv (le_of_eq ?_),
    weak_inv_of_tails _ (by positivity) hν fwd ?_⟩
  · field_simp; ring
  · rw [div_le_div_iff₀ hq (by positivity)]
    have : 0 ≤ Real.exp lam * (1 - Real.exp (-(lam - 2 * β))) := by positivity
    nlinarith

/-! ### Packaging (Task 3) -/

/-- **Task 3.** A partition into intervals with gates on the parts, a product `U_K` of bounded
interval generators and a bound `δ` on the off-diagonal part give a `StageOutputs`. -/
def stageOutputs (H : Op L) (parts : List (Component L)) (supported : Supported parts)
    (interval : ∀ x ∈ parts, IsInterval x.1)
    (pairwise : parts.Pairwise fun x y => Disjoint x.1 y.1)
    (cover : ∀ i : Fin L, ∃ x ∈ parts, i ∈ x.1) (nonempty : ∀ x ∈ parts, x.1.Nonempty)
    {κ : ℕ → Type} [∀ j, Fintype (κ j)]
    (A : (j : ℕ) → Interaction L (κ j)) (U : ℕ → unitaryGroup (Config L) ℂ) (ℓ : ℕ → ℝ) (K : ℕ)
    {lam β : ℝ} (hβ0 : 0 ≤ β) (hβ : 2 * β < lam) (hsum : ∑ j ∈ Finset.range K, ℓ j ≤ β)
    (ints : ∀ j < K, (A j).Intervals) (hℓ : ∀ j < K, 0 ≤ ℓ j)
    (bounds : ∀ j < K, (A j).Bounded lam (ℓ j))
    (frame : ∀ j < K, (U j : Op L) = exp (A j).total)
    (skew : ∀ j < K, star (A j).total = -(A j).total) {δ : ℝ}
    (error : opNorm (offDiag (inEigenbasis (gates parts * frameProduct U K) H)) ≤ δ) :
    StageOutputs (32 * Real.exp lam / (1 - Real.exp (-(lam - 2 * β))) ^ 2) (lam - 2 * β) H δ where
  two_le_Kw := by
    have hq : 0 < 1 - Real.exp (-(lam - 2 * β)) := by
      have := Real.exp_lt_one_iff.mpr (show -(lam - 2 * β) < 0 by linarith); linarith
    have hq1 : (1 - Real.exp (-(lam - 2 * β))) ^ 2 ≤ 1 := by
      have := Real.exp_pos (-(lam - 2 * β)); nlinarith
    have he : 1 ≤ Real.exp lam := Real.one_le_exp (by linarith)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  μ_pos := by linarith
  U := frameProduct U K
  parts := parts
  supported := supported
  interval := interval
  pairwise := pairwise
  cover := cover
  nonempty := nonempty
  error := error
  weak_fwd := (frame_weak A U ℓ K hβ hsum ints hℓ bounds frame skew).1
  weak_inv := (frame_weak A U ℓ K hβ hsum ints hℓ bounds frame skew).2

end PX.Local
