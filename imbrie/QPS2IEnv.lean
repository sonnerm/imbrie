import imbrie.QPS2ICol
import imbrie.QPS2Inv
import imbrie.I1RLDefs
import imbrie.I1QWord
import imbrie.QULocNF
import imbrie.QUNearDef
import imbrie.QUNvNF
import imbrie.QUO2aRun

/-! # QPS2IEnv · envelopes and sectors through the pass (S2 induction, milestone 1, (I2)–(I3))

`QA_ROADMAP.md` item S2; log `QP_S2I_log.md` §1. The new coefficients of the pass (`QPS2ICol.outA/outO/outP`)
are explicit. Here: what they satisfy.

* `flr ε u Pb φ p = ε^{u · max(p, P_b, φ)}` (the envelope's floor factor); **`flr_shift`**: `Γ^a flr(p) ≤
  flr(p + a)` when `Γ ≤ ε^u` (grades added to an item cost nothing in the envelope if each grade carries a
  factor `ε^u` at least).
* **`word_env`** (truth check of (I2) for a word, every kind): seed coefficient within its envelope, shells
  with majorants `Ms ≤ |α_x| Γ^{p_x}`, seed size `N ≤ |α_s| Γ^{p_s}` ((J6)), relative shell coefficients with
  `Γ^{p_x} cr_x ≤ θ W flr(p_x)`, and `Γ ≤ λ ε^u` with `λ ≤ 1/2`, `p_x ≥ 1`: then the word's coefficient is
  `≤ (1 + θ) W (κ 2^m |α_s| ∏|α_x|) flr(p_s + Σ p_x)`. The SEED part has NO loss (the `2^m` of the bound is the
  `2^m` of the word weight), the shell part costs `θ · m λ^{m-1} ≤ θ`, uniformly in the word length.
  `word_weight_ge`: `κ 2^m |α_s| ∏|α_x| ≤ |WordT.weight|` whenever `κ ≤ 1/m!` (every word kind of
  `QULocNF`: `1/m!`, `1/(m+1)!`, `m/(m+1)!`).
* **`sector_lin`**: the per-column sector bound through any linear update `u' ≤ K u + v`: if every input
  item's total outgoing weight `Σ_{ι'} K ι' ι` is `≤ κ`, the new sector is `≤ κ · (old sector) + Σ v`. This is
  `QPS2.energy_exchange` for an arbitrary kernel; the kernels of the pass are (atoms → shells: the pointed
  reader weight, `QPS2Reader`), (shells → words, seeds → words: the word inventory). Their column sums are
  the named inventory hypotheses (log §5).
* **`itemInv_pass`**: the assembly. `ItemInv W` before (any correspondence `c.e`), `QUNv.Hyp` for the
  combined bounds, and the envelope and sector inequalities of the EXPLICIT new coefficients at `W'` give
  `ItemInv W'` after the completed pass along `passIsoN`. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QPS2

open ImbrieModel PX PX.PW I1RLDefs I1QWord QULocNF QUNear QUNv
open QUO2aRun (Bix)

variable {L : ℕ}

/-! ## 1. The floor factor -/

/-- The floor factor of the envelope, `ε^{u · max(p, P_b, φ)}`. -/
def flr (ε u : ℝ) (Pb : ℕ) (φ : ℝ) (p : ℕ) : ℝ := ε ^ (u * max (max (p : ℝ) (Pb : ℝ)) φ)

theorem flr_nonneg {ε : ℝ} (hε : 0 ≤ ε) (u : ℝ) (Pb : ℕ) (φ : ℝ) (p : ℕ) : 0 ≤ flr ε u Pb φ p :=
  Real.rpow_nonneg hε _

theorem env_eq_flr (W ε u α : ℝ) (p Pb : ℕ) (φ : ℝ) : env W ε u α p Pb φ = W * |α| * flr ε u Pb φ p := rfl

/-- **Added grades cost nothing** when each grade carries at least `ε^u`. -/
theorem flr_shift {ε u Γ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hu : 0 ≤ u) (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ ε ^ u)
    (Pb : ℕ) (φ : ℝ) (a p : ℕ) : Γ ^ a * flr ε u Pb φ p ≤ flr ε u Pb φ (p + a) := by
  have h1 : Γ ^ a ≤ ε ^ (u * a) := by
    rw [Real.rpow_mul hε.le, Real.rpow_natCast]; exact pow_le_pow_left₀ hΓ0 hΓ a
  calc Γ ^ a * flr ε u Pb φ p ≤ ε ^ (u * a) * flr ε u Pb φ p :=
        mul_le_mul_of_nonneg_right h1 (flr_nonneg hε.le _ _ _ _)
    _ = ε ^ (u * a + u * max (max (p : ℝ) (Pb : ℝ)) φ) := by rw [flr, ← Real.rpow_add hε]
    _ ≤ flr ε u Pb φ (p + a) := by
        unfold flr
        apply Real.rpow_le_rpow_of_exponent_ge hε hε1
        have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
        have hm : max (max ((p + a : ℕ) : ℝ) (Pb : ℝ)) φ ≤ a + max (max (p : ℝ) (Pb : ℝ)) φ := by
          push_cast
          refine max_le (max_le ?_ ?_) ?_
          · have := le_max_left (p : ℝ) (Pb : ℝ)
            have := le_max_left (max (p : ℝ) (Pb : ℝ)) φ
            linarith
          · have := le_max_right (p : ℝ) (Pb : ℝ)
            have := le_max_left (max (p : ℝ) (Pb : ℝ)) φ
            linarith
          · have := le_max_right (max (p : ℝ) (Pb : ℝ)) φ
            linarith
        nlinarith

/-- `m λ^{m-1} ≤ 1` for `0 ≤ λ ≤ 1/2`. -/
theorem m_pow_le_one {lam : ℝ} (h0 : 0 ≤ lam) (h : lam ≤ 1 / 2) (m : ℕ) : (m : ℝ) * lam ^ (m - 1) ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have h1 : lam ^ k ≤ (1 / 2) ^ k := pow_le_pow_left₀ h0 h k
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have h3 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ((k + 1 : ℕ) : ℝ) * lam ^ k ≤ ((k + 1 : ℕ) : ℝ) * (1 / 2) ^ k := mul_le_mul_of_nonneg_left h1 h3
      _ ≤ 2 ^ k * (1 / 2) ^ k := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num

/-! ## 2. The envelope of a word -/

/-- **The envelope of a word** (see the header). -/
theorem word_env {m : ℕ} {Ms tw cr : Fin m → ℝ} {tg : Fin m → ℕ}
    {κ seedc N αs W θ lam Γ ε u φ : ℝ} {ps Pb : ℕ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hu : 0 ≤ u) (hΓ0 : 0 ≤ Γ) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 2)
    (hΓ : Γ ≤ lam * ε ^ u) (htg : ∀ i, 1 ≤ tg i)
    (hMs0 : ∀ i, 0 ≤ Ms i) (hMs : ∀ i, Ms i ≤ |tw i| * Γ ^ tg i)
    (hs0 : 0 ≤ seedc) (hs : seedc ≤ W * |αs| * flr ε u Pb φ ps)
    (hN0 : 0 ≤ N) (hN : N ≤ |αs| * Γ ^ ps)
    (hcr0 : ∀ i, 0 ≤ cr i) (hcr : ∀ i, Γ ^ tg i * cr i ≤ θ * W * flr ε u Pb φ (tg i))
    (hκ : 0 ≤ κ) (hW : 0 ≤ W) (hθ : 0 ≤ θ) :
    κ * 2 ^ m * (∏ i, Ms i) * (seedc + (∑ i, cr i) * N) ≤
      (1 + θ) * W * (κ * 2 ^ m * |αs| * ∏ i, |tw i|) * flr ε u Pb φ (ps + ∑ i, tg i) := by
  have heu : 0 ≤ ε ^ u := Real.rpow_nonneg hε.le u
  have hΓε : Γ ≤ ε ^ u := hΓ.trans (by nlinarith)
  set T : ℝ := ∏ i, |tw i| with hT
  have hT0 : 0 ≤ T := Finset.prod_nonneg fun i _ => abs_nonneg _
  set F : ℝ := flr ε u Pb φ (ps + ∑ i, tg i) with hF
  have hF0 : 0 ≤ F := flr_nonneg hε.le _ _ _ _
  have hP : ∏ i, Ms i ≤ T * Γ ^ (∑ i, tg i) := by
    calc ∏ i, Ms i ≤ ∏ i, (|tw i| * Γ ^ tg i) :=
          Finset.prod_le_prod₀ (fun i _ => hMs0 i) (fun i _ => hMs i)
      _ = T * Γ ^ (∑ i, tg i) := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hP0 : 0 ≤ ∏ i, Ms i := Finset.prod_nonneg fun i _ => hMs0 i
  -- part 1: the seed
  have h1 : (∏ i, Ms i) * seedc ≤ T * W * |αs| * F := by
    have hsh := flr_shift hε hε1 hu hΓ0 hΓε Pb φ (∑ i, tg i) ps
    calc (∏ i, Ms i) * seedc ≤ (T * Γ ^ (∑ i, tg i)) * (W * |αs| * flr ε u Pb φ ps) :=
          mul_le_mul hP hs hs0 (mul_nonneg hT0 (pow_nonneg hΓ0 _))
      _ = T * W * |αs| * (Γ ^ (∑ i, tg i) * flr ε u Pb φ ps) := by ring
      _ ≤ T * W * |αs| * F := by
          have : 0 ≤ T * W * |αs| := by positivity
          exact mul_le_mul_of_nonneg_left hsh this
  -- part 2: the shells
  have hone : ∀ i, Γ ^ (ps + ∑ j, tg j) * cr i ≤ lam ^ (m - 1) * (θ * W * F) := by
    intro i
    have hle : tg i ≤ ∑ j, tg j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    set R : ℕ := ps + ∑ j, tg j - tg i with hR
    have hsplit : ps + ∑ j, tg j = R + tg i := by omega
    have hRm : m - 1 ≤ R := by
      have hsum : ∑ j, tg j = tg i + ∑ j ∈ univ.erase i, tg j :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      have hcard : (univ.erase i).card ≤ ∑ j ∈ univ.erase i, tg j := by
        have := Finset.card_nsmul_le_sum (univ.erase i) tg 1 (fun j _ => htg j)
        simpa using this
      have : (univ.erase i).card = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    have hΓR : Γ ^ R ≤ lam ^ R * (ε ^ u) ^ R := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hΓ0 hΓ R
    have hlamR : lam ^ R ≤ lam ^ (m - 1) := pow_le_pow_of_le_one hlam0 (by linarith) hRm
    have hsh := flr_shift hε hε1 hu heu le_rfl Pb φ R (tg i)
    rw [show tg i + R = ps + ∑ j, tg j by omega] at hsh
    have hθW : 0 ≤ θ * W := mul_nonneg hθ hW
    calc Γ ^ (ps + ∑ j, tg j) * cr i = Γ ^ R * (Γ ^ tg i * cr i) := by rw [hsplit, pow_add]; ring
      _ ≤ (lam ^ R * (ε ^ u) ^ R) * (θ * W * flr ε u Pb φ (tg i)) :=
          mul_le_mul hΓR (hcr i) (mul_nonneg (pow_nonneg hΓ0 _) (hcr0 i))
            (mul_nonneg (pow_nonneg hlam0 _) (pow_nonneg heu _))
      _ = lam ^ R * (θ * W) * ((ε ^ u) ^ R * flr ε u Pb φ (tg i)) := by ring
      _ ≤ lam ^ R * (θ * W) * F :=
          mul_le_mul_of_nonneg_left hsh (mul_nonneg (pow_nonneg hlam0 _) hθW)
      _ ≤ lam ^ (m - 1) * (θ * W) * F :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlamR hθW) hF0
      _ = lam ^ (m - 1) * (θ * W * F) := by ring
  have h2 : (∏ i, Ms i) * ((∑ i, cr i) * N) ≤ T * |αs| * (θ * W * F) := by
    have hcs : 0 ≤ ∑ i, cr i := Finset.sum_nonneg fun i _ => hcr0 i
    calc (∏ i, Ms i) * ((∑ i, cr i) * N)
        ≤ (T * Γ ^ (∑ i, tg i)) * ((∑ i, cr i) * (|αs| * Γ ^ ps)) :=
          mul_le_mul hP (mul_le_mul_of_nonneg_left hN hcs) (mul_nonneg hcs hN0)
            (mul_nonneg hT0 (pow_nonneg hΓ0 _))
      _ = T * |αs| * ∑ i, Γ ^ (ps + ∑ j, tg j) * cr i := by
          rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_add]; ring
      _ ≤ T * |αs| * ∑ _i : Fin m, lam ^ (m - 1) * (θ * W * F) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hone i) (by positivity)
      _ = T * |αs| * (((m : ℝ) * lam ^ (m - 1)) * (θ * W * F)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ T * |αs| * (1 * (θ * W * F)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (m_pow_le_one hlam0 hlam m)
            (by positivity)) (by positivity)
      _ = T * |αs| * (θ * W * F) := by ring
  have hk : 0 ≤ κ * 2 ^ m := by positivity
  calc κ * 2 ^ m * (∏ i, Ms i) * (seedc + (∑ i, cr i) * N)
      = κ * 2 ^ m * ((∏ i, Ms i) * seedc + (∏ i, Ms i) * ((∑ i, cr i) * N)) := by ring
    _ ≤ κ * 2 ^ m * (T * W * |αs| * F + T * |αs| * (θ * W * F)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hk
    _ = (1 + θ) * W * (κ * 2 ^ m * |αs| * T) * F := by ring

/-- **The word weight dominates the word bound's prefactor** for every coefficient `|κ| ≤ 1/m!`. -/
theorem word_weight_ge {n : ℕ} {S A : Type} {K : S → Finset (Fin n)} {tb : A → Finset (Fin n)}
    (sw : S → ℝ) (tw : A → ℝ) (w : WordT S A K tb) {κ : ℝ}
    (hκ : κ ≤ 1 / (w.1.factorial : ℝ)) :
    κ * 2 ^ w.1 * |sw w.2.1.1| * ∏ i, |tw (w.2.1.2 i)| ≤ |WordT.weight sw tw w| := by
  unfold WordT.weight
  rw [abs_mul, abs_mul, Finset.abs_prod]
  have hf : (0 : ℝ) < w.1.factorial := by exact_mod_cast Nat.factorial_pos _
  have h2 : |(2 ^ w.1 / w.1.factorial : ℝ)| = 2 ^ w.1 / w.1.factorial := abs_of_nonneg (by positivity)
  rw [h2]
  have hP : 0 ≤ |sw w.2.1.1| * ∏ i, |tw (w.2.1.2 i)| :=
    mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun i _ => abs_nonneg _)
  have : κ * 2 ^ w.1 ≤ 2 ^ w.1 / w.1.factorial := by
    rw [div_eq_mul_one_div, mul_comm (2 ^ w.1 : ℝ)]
    exact mul_le_mul_of_nonneg_right hκ (by positivity)
  calc κ * 2 ^ w.1 * |sw w.2.1.1| * ∏ i, |tw (w.2.1.2 i)|
      = κ * 2 ^ w.1 * (|sw w.2.1.1| * ∏ i, |tw (w.2.1.2 i)|) := by ring
    _ ≤ 2 ^ w.1 / w.1.factorial * (|sw w.2.1.1| * ∏ i, |tw (w.2.1.2 i)|) :=
        mul_le_mul_of_nonneg_right this hP
    _ = _ := by ring

/-- The coefficients of the normal form are at most `1/m!` (`ocoefN`: `1/m!`, `1/(m+1)!`, `m/(m+1)!`). -/
theorem ocoefN_le {P : Params} {X : PX.State L} {lng : X.ord.idx → Prop} (s : OSeedN P X lng) (m : ℕ) :
    0 ≤ ocoefN P X lng s m ∧ ocoefN P X lng s m ≤ 1 / (m.factorial : ℝ) := by
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos _
  have hf1 : (0 : ℝ) < (m + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hfs : ((m + 1).factorial : ℝ) = (m + 1) * m.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hoff : (m : ℝ) / (m + 1).factorial ≤ 1 / m.factorial := by
    rw [hfs, div_le_div_iff₀ (by positivity) hf]
    nlinarith
  have hres : (1 : ℝ) / (m + 1).factorial ≤ 1 / m.factorial := by
    rw [hfs, div_le_div_iff₀ (by positivity) hf]
    nlinarith
  obtain ⟨⟨i, k⟩, hs⟩ := s
  cases k <;> simp only [ocoefN]
  all_goals first
    | exact ⟨by positivity, le_rfl⟩
    | exact ⟨by positivity, hoff⟩
    | exact ⟨by positivity, hres⟩

/-! ## 3. Sectors through a linear update -/

/-- **The sector exchange for an arbitrary kernel.** -/
theorem sector_lin {ι ι' : Type*} (s : Finset ι') (T : Finset ι) (u : ι → ℝ) (u' : ι' → ℝ)
    (K : ι' → ι → ℝ) (v : ι' → ℝ) {κ : ℝ} (hu : ∀ i ∈ T, 0 ≤ u i)
    (hK : ∀ i ∈ T, ∑ i' ∈ s, K i' i ≤ κ) (hle : ∀ i' ∈ s, u' i' ≤ ∑ i ∈ T, K i' i * u i + v i') :
    ∑ i' ∈ s, u' i' ≤ κ * ∑ i ∈ T, u i + ∑ i' ∈ s, v i' := by
  calc ∑ i' ∈ s, u' i' ≤ ∑ i' ∈ s, (∑ i ∈ T, K i' i * u i + v i') := Finset.sum_le_sum hle
    _ = ∑ i ∈ T, (∑ i' ∈ s, K i' i) * u i + ∑ i' ∈ s, v i' := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
    _ ≤ ∑ i ∈ T, κ * u i + ∑ i' ∈ s, v i' :=
        add_le_add (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hK i hi) (hu i hi)) le_rfl
    _ = κ * ∑ i ∈ T, u i + ∑ i' ∈ s, v i' := by rw [Finset.mul_sum]

/-! ## 4. The assembly: `ItemInv` after the completed pass -/

section Pass
variable {Y Y' : GState L} {P P' : Params} (c : PCtx P P' Y Y') (π : I1WPass.Prim Y.st)
  (π' : I1WPass.Prim Y'.st)

/-- **`ItemInv` after the completed pass**: the column form (I1) of `pass_cols` along `passIsoN`, with the
explicit new coefficients; their envelopes and sectors at the new constant `W'` are the hypotheses
`hEA … hSP` (scalar inequalities on explicit quantities: `word_env`, `sector_lin` reduce them to the
majorant, floor and inventory conditions). -/
theorem itemInv_pass {W' ε u : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {cols : Finset Bix}
    {d : Bix → ℝ} (U : Bix → PCol P Y) (S : PSz P Y) (hU : ∀ b, (U b).Nonneg) (hS : S.Nonneg)
    (h : Hyp c π π' ((PCol.lin cols d U).bds S))
    (hEA : ∀ b ∈ cols, ∀ j, outA π U S b j ≤ env W' ε u ((PX.FC.cpassC P Y π (lF P Y)).st.atom j).weight
      ((PX.FC.cpassC P Y π (lF P Y)).st.atom j).grade (Pf b)
      (aPhi φ b ((PX.FC.cpassC P Y π (lF P Y)).st.atom j)))
    (hEO : ∀ b ∈ cols, ∀ i, outO π U S b i ≤
      env W' ε u ((PX.FC.cpassC P Y π (lF P Y)).st.ord.entry i).weight
      ((PX.FC.cpassC P Y π (lF P Y)).st.ord.entry i).grade (Pf b)
      (φ b ((PX.FC.cpassC P Y π (lF P Y)).st.ord.entry i).anchor))
    (hEP : ∀ b ∈ cols, ∀ q : PSub (UL L) (PX.FC.cpassC P Y π (lF P Y)), outP π U S b q.1 ≤
      env W' ε u ((PX.FC.cpassC P Y π (lF P Y)).st.pend.entry q.1).weight
      ((PX.FC.cpassC P Y π (lF P Y)).st.pend.entry q.1).grade (Pf b)
      (φ b ((PX.FC.cpassC P Y π (lF P Y)).st.pend.entry q.1).anchor))
    (hSA : ∀ b ∈ cols, ∑ j, outA π U S b j ≤ W' * ε ^ (u * (Pf b : ℝ)))
    (hSO : ∀ b ∈ cols, ∀ s : Finset (PX.FC.cpassC P Y π (lF P Y)).st.ord.idx,
      ∑ i ∈ s, outO π U S b i ≤ W' * ε ^ (u * (Pf b : ℝ)))
    (hSP : ∀ b ∈ cols, ∀ s : Finset (PSub (UL L) (PX.FC.cpassC P Y π (lF P Y))),
      ∑ q ∈ s, outP π U S b q.1 ≤ W' * ε ^ (u * (Pf b : ℝ))) :
    ItemInv W' ε u Pf φ cols d (PX.FC.cpassC P Y π (lF P Y)) (PX.FC.cpassC P' Y' π' (lF P' Y')) := by
  obtain ⟨hA, hO, hP⟩ := pass_cols c π π' cols d U S h
  exact ⟨passIsoN c π π', outA π U S, outO π U S, fun b q => outP π U S b q.1,
    fun b j => bA_nonneg (hU b) _, fun b i => bO_nonneg (hU b) hS _, fun b q => bP_nonneg (hU b) hS _,
    hA, hO, hP, hEA, hEO, hEP, hSA, hSO, hSP⟩

/-- **The input side**: `ItemInv` before the pass, along the context's own correspondence `c.e`, gives the
old-item hypotheses of `QUNv.Hyp` for any columns `U` whose old-item coefficients are the invariant's. -/
theorem hyp_old_of_itemInv {cols : Finset Bix} {d : Bix → ℝ} (ua : Bix → Y.st.aIdx → ℝ) (uo : Bix → Y.st.ord.idx → ℝ)
    (up : Bix → PSub (UL L) Y → ℝ)
    (hA : ∀ j, ‖(Y'.st.atom (eaU c.e j)).op - (Y.st.atom j).op‖ ≤ ∑ b ∈ cols, ua b j * d b)
    (hO : ∀ i, ‖(Y'.st.ord.entry (eoU c.e i)).op - (Y.st.ord.entry i).op‖ ≤ ∑ b ∈ cols, uo b i * d b)
    (hP : ∀ q : PSub (UL L) Y, ‖(Y'.st.pend.entry (c.e.ep q).1).op - (Y.st.pend.entry q.1).op‖ ≤
      ∑ b ∈ cols, up b q * d b) :
    (∀ j, ‖(Y'.st.atom (eaU c.e j)).op - (Y.st.atom j).op - 0‖ ≤ ∑ b ∈ cols, ua b j * d b) ∧
    (∀ i, ‖(Y'.st.ord.entry (eoU c.e i)).op - (Y.st.ord.entry i).op‖ ≤ ∑ b ∈ cols, uo b i * d b) ∧
    (∀ q, ‖(Y'.st.pend.entry (epU c.e c.hne c.hne' q)).op - (Y.st.pend.entry q).op‖ ≤
      ∑ b ∈ cols, up b ⟨q, Finset.subset_univ _, c.hne q⟩ * d b) :=
  ⟨fun j => by rw [sub_zero]; exact hA j, hO, fun q => hP ⟨q, Finset.subset_univ _, c.hne q⟩⟩

end Pass

end QPS2
