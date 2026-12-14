import imbrie.PRCodeCount
import imbrie.PROwnerCount
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # PR: `fixgeom:certificate-count` (manuscript 2703–2797) and issue C8

1. **Placements (the C8 point).** `retained_card_le`: at a *retained* binary node (not nested
   with gap at most `g₀ = A min(m)^p`, or nested with containing length at most `c₀ = G' min(m)`,
   the three cases of 2716–2731) the relative placements number at most `2 min(ℓ) + 2g₀ + c₀`.
   `unpruned_codes_superexp`: with the unpruned node rule (`Pb u 1 ≥ u`, a contained
   unit leaf anywhere in a container of length `u`, which the reserve permits) the codes of
   weight `W` are not bounded by `exp (E W)` for any `E`.
2. **Count.** `CountRun` carries the properties of pruned witnesses the count uses;
   `count_le` / `count_exp` give `#{T : N T = N₀} ≤ exp (E_cert N₀)`.
-/

noncomputable section

namespace PR

open Finset Real Code

/-! ## 1. Placements -/

/-- `I₂ = [d, d+ℓ₂-1]` and `I₁ = [0, ℓ₁-1]` are nested. -/
def Nested (l₁ l₂ d : ℤ) : Prop := (0 ≤ d ∧ d + l₂ ≤ l₁) ∨ (d ≤ 0 ∧ l₁ ≤ d + l₂)

instance (l₁ l₂ d : ℤ) : Decidable (Nested l₁ l₂ d) := by unfold Nested; infer_instance

/-- Number of sites strictly between `[0, ℓ₁-1]` and `[d, d+ℓ₂-1]`. -/
def gapO (l₁ l₂ d : ℤ) : ℤ := max 0 (max (d - l₁) (-d - l₂))

/-- The retained configurations of 2716–2731. -/
def Retained (l₁ l₂ g₀ c₀ d : ℤ) : Prop :=
  (¬ Nested l₁ l₂ d ∧ gapO l₁ l₂ d ≤ g₀) ∨ (Nested l₁ l₂ d ∧ max l₁ l₂ ≤ c₀)

instance (l₁ l₂ g₀ c₀ d : ℤ) : Decidable (Retained l₁ l₂ g₀ c₀ d) := by
  unfold Retained; infer_instance

/-- All retained offsets lie in the window `[-(ℓ₂+g₀+c₀), ℓ₁+g₀+c₀]`. -/
theorem retained_window {l₁ l₂ g₀ c₀ d : ℤ} (h1 : 1 ≤ l₁) (h2 : 1 ≤ l₂) (hg : 0 ≤ g₀)
    (hc : 0 ≤ c₀) (h : Retained l₁ l₂ g₀ c₀ d) :
    d ∈ Icc (-(l₂ + g₀ + c₀)) (l₁ + g₀ + c₀) := by
  unfold Retained Nested gapO at h
  rw [mem_Icc]; omega

/-- Retained placements number at most `2 min(ℓ₁,ℓ₂) + 2 g₀ + c₀` (2715–2731). -/
theorem retained_card_le {l₁ l₂ g₀ c₀ : ℤ} (h1 : 1 ≤ l₁) (h2 : 1 ≤ l₂) (hg : 0 ≤ g₀)
    (hc : 0 ≤ c₀) :
    (((Icc (-(l₂ + g₀ + c₀)) (l₁ + g₀ + c₀)).filter (Retained l₁ l₂ g₀ c₀)).card : ℤ) ≤
      2 * min l₁ l₂ + 2 * g₀ + c₀ := by
  set S := (Icc (-(l₂ + g₀ + c₀)) (l₁ + g₀ + c₀)).filter (Retained l₁ l₂ g₀ c₀)
  have hsub : S ⊆ Icc (-(l₂ + g₀)) (min 0 (l₁ - l₂) - 1) ∪
      Icc (max 0 (l₁ - l₂) + 1) (l₁ + g₀) ∪
      (if max l₁ l₂ ≤ c₀ then Icc (min 0 (l₁ - l₂)) (max 0 (l₁ - l₂)) else ∅) := by
    intro d hd
    obtain ⟨-, hr⟩ := mem_filter.1 hd
    unfold Retained Nested gapO at hr
    split_ifs with hm
    · simp only [mem_union, mem_Icc]; omega
    · simp only [mem_union, mem_Icc, union_empty]; omega
  have hcard := card_le_card hsub
  have u1 := card_union_le (Icc (-(l₂ + g₀)) (min 0 (l₁ - l₂) - 1) ∪
      Icc (max 0 (l₁ - l₂) + 1) (l₁ + g₀))
    (if max l₁ l₂ ≤ c₀ then Icc (min 0 (l₁ - l₂)) (max 0 (l₁ - l₂)) else ∅)
  have u2 := card_union_le (Icc (-(l₂ + g₀)) (min 0 (l₁ - l₂) - 1))
    (Icc (max 0 (l₁ - l₂) + 1) (l₁ + g₀))
  have c1 := Int.card_Icc (-(l₂ + g₀)) (min 0 (l₁ - l₂) - 1)
  have c2 := Int.card_Icc (max 0 (l₁ - l₂) + 1) (l₁ + g₀)
  have c3 : ((if max l₁ l₂ ≤ c₀ then Icc (min 0 (l₁ - l₂)) (max 0 (l₁ - l₂)) else ∅).card : ℤ)
      ≤ c₀ := by
    split_ifs with hm
    · rw [Int.card_Icc]; omega
    · simp; omega
  have : (S.card : ℤ) ≤ ((Icc (-(l₂ + g₀)) (min 0 (l₁ - l₂) - 1)).card : ℤ) +
      (Icc (max 0 (l₁ - l₂) + 1) (l₁ + g₀)).card +
      ((if max l₁ l₂ ≤ c₀ then Icc (min 0 (l₁ - l₂)) (max 0 (l₁ - l₂)) else ∅).card : ℤ) := by
    exact_mod_cast hcard.trans (u1.trans (by omega))
  rw [c1, c2] at this
  omega

/-! ## C8, globally: the unpruned rule gives no exponential count -/

/-- Caterpillars: a base leaf of weight `u`, then `k` unit leaves, each joined at an offset in
`[0, u)`. -/
def cater (u : ℕ) : ℕ → Finset Code
  | 0 => {leaf u 0}
  | k + 1 => ((cater u k) ×ˢ (range u)).image fun x => node x.1 (leaf 1 0) (x.2 : ℤ)

theorem cater_card (u : ℕ) : ∀ k, (cater u k).card = u ^ k
  | 0 => by simp [cater]
  | k + 1 => by
      rw [cater, card_image_of_injective, card_product, cater_card u k, card_range, pow_succ]
      rintro ⟨c, d⟩ ⟨c', d'⟩ h
      simp only [Code.node.injEq, Nat.cast_inj] at h
      obtain ⟨rfl, -, rfl⟩ := h
      rfl

theorem cater_mem {β : Bounds} {u : ℕ} (hu : 1 ≤ u) (hL0 : ∀ w, 1 ≤ β.Lb w)
    (hP : ∀ v, u ≤ v → u ≤ β.Pb v 1) : ∀ k, ∀ c ∈ cater u k, c ∈ codes β (u + k) 0
  | 0, c, hc => by
      rw [cater, mem_singleton] at hc
      subst hc
      rw [mem_codes]
      exact ⟨⟨hu, hL0 u⟩, rfl, le_rfl⟩
  | k + 1, c, hc => by
      rw [cater, mem_image] at hc
      obtain ⟨⟨c', d⟩, hcd, rfl⟩ := hc
      obtain ⟨hc', hd⟩ := mem_product.1 hcd
      have ih := (mem_codes β _ _ _).1 (cater_mem hu hL0 hP k c' hc')
      rw [mem_codes]
      refine ⟨⟨ih.1, ⟨le_rfl, hL0 1⟩, ?_⟩, by simp [weight, ih.2.1]; omega, by
        simp [stBound, ih.2.2]⟩
      rw [mem_range] at hd
      simp only [weight, Int.natAbs_natCast]
      exact (le_of_lt hd).trans (hP _ (by omega))

/-- C8: under the unpruned rule `Pb v 1 ≥ v` there is no `E` with `#codes(W) ≤ exp (E W)`. -/
theorem unpruned_codes_superexp {β : Bounds} (hL0 : ∀ w, 1 ≤ β.Lb w)
    (hP : ∀ v, β.Pb v 1 ≥ v) (E : ℝ) :
    ∃ W s : ℕ, exp (E * W) < ((codes β W s).card : ℝ) := by
  obtain ⟨u, hu⟩ := exists_nat_gt (exp (2 * E))
  have hu1 : 1 ≤ u := by
    have := exp_pos (2 * E)
    exact_mod_cast (show (0 : ℝ) < u by linarith)
  refine ⟨u + u, 0, ?_⟩
  have hsub : cater u u ⊆ codes β (u + u) 0 :=
    cater_mem hu1 hL0 (fun v hv => hv.trans (hP v)) u
  have hcard : ((u : ℝ) ^ u) ≤ (codes β (u + u) 0).card := by
    have h1 : ((cater u u).card : ℝ) = (u : ℝ) ^ u := by rw [cater_card]; push_cast; rfl
    rw [← h1]; exact_mod_cast card_le_card hsub
  refine lt_of_lt_of_le ?_ hcard
  have : exp (E * ((u + u : ℕ) : ℝ)) = exp (2 * E) ^ u := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  rw [this]
  exact pow_lt_pow_left₀ hu (exp_pos _).le (by omega)

/-! ## 2. The count -/

/-- Valid codes have `stBound ≤ Ks(weight) + 1`. -/
theorem stBound_le {β : Bounds} (hK : Monotone β.Ks) :
    ∀ {c : Code}, Valid β c → stBound c ≤ β.Ks (weight c) + 1
  | leaf _ _, _ => by simp [stBound]
  | node l r _, ⟨hl, hr, _⟩ => by
      have h1 := stBound_le hK hl
      have h2 := stBound_le hK hr
      have m1 := hK (show weight l ≤ weight l + weight r by omega)
      have m2 := hK (show weight r ≤ weight l + weight r by omega)
      simp only [stBound, weight]
      omega
  | birth _ _ _, ⟨_, _, hk, _⟩ => by simp only [stBound, weight]; omega

/-- The properties of pruned witnesses used by `fixgeom:certificate-count`. -/
structure CountRun (Cert : Type*) where
  /-- decoration ranges of the pruned code (placements: `retained_card_le`) -/
  β : Bounds
  Ks_mono : Monotone β.Ks
  /-- the code of a certificate, relative to its root -/
  code : Cert → Code
  /-- every certificate code is valid: retained placements, births with increasing stage
  (2715–2753) -/
  valid : ∀ T, Valid β (code T)
  /-- number of leaves and their anchors, read from the code -/
  nl : Code → ℕ
  nl_le : ∀ c, nl c ≤ weight c
  anc : (c : Code) → Fin (nl c) → ℤ
  /-- at most three leaves per anchor site (2772–2783) -/
  mult : ∀ c z, (univ.filter fun i => anc c i = z).card ≤ 3
  /-- owner label `(a, lo, hi)` of each leaf -/
  own : Cert → ℕ → Label
  H : ℕ
  Cd : ℕ
  /-- box and halo of the owners (replay item 2, 2499) -/
  assign : ∀ T, IsAssignment (nl (code T)) (anc (code T)) H Cd (fun i => own T i)
  /-- unique-event weight -/
  N : Cert → ℕ
  N_eq : ∀ T, N T = uniqueWeight (fun i : Fin (nl (code T)) => own T i)
  /-- `W ≤ B_pack N` (replay item 3, `ReplayRun.copy_weight_le`) -/
  Bp : ℕ
  budget : ∀ T, weight (code T) ≤ Bp * N T
  /-- root length and translation: the root contains site `0` (2759–2760) -/
  len : Code → ℕ
  Ct : ℝ
  Ct_nonneg : 0 ≤ Ct
  root_len : ∀ c, (len c : ℝ) ≤ exp (Ct * weight c)
  shift : Cert → ℤ
  site : ∀ T, -(len (code T) : ℤ) ≤ shift T ∧ shift T ≤ 0
  /-- a certificate is the record of its code, its leaf owners and its translation (2706–2709) -/
  determined : ∀ T T', code T = code T' → (∀ i < nl (code T), own T i = own T' i) →
    shift T = shift T' → T = T'

namespace CountRun

variable {Cert : Type*} [DecidableEq Cert] (R : CountRun Cert)

omit [DecidableEq Cert] in
/-- Certificates with a given code and translation and weight `N₀`: at most `2^W Λ^N₀`. -/
theorem fibre_le (c : Code) (t : ℤ) (𝒯 : Finset Cert) (N₀ : ℕ) :
    ((𝒯.filter fun T => R.code T = c ∧ R.shift T = t ∧ R.N T = N₀).card : ℝ) ≤
      2 ^ weight c * ownerBase R.H R.Cd ^ N₀ := by
  classical
  set F := 𝒯.filter fun T => R.code T = c ∧ R.shift T = t ∧ R.N T = N₀
  let g : Cert → (Fin (R.nl c) → Label) := fun T i => R.own T i
  have hinj : Set.InjOn g F := by
    intro T hT T' hT' h
    obtain ⟨-, h1, h2, -⟩ := mem_filter.1 hT
    obtain ⟨-, h1', h2', -⟩ := mem_filter.1 hT'
    refine R.determined T T' (h1.trans h1'.symm) (fun i hi => ?_) (h2.trans h2'.symm)
    have := congrFun h ⟨i, h1 ▸ hi⟩
    exact this
  have hS := card_assignments_le (R.nl c) (R.anc c) R.H R.Cd (R.mult c) (F.image g)
    (by
      intro own hown
      obtain ⟨T, hT, rfl⟩ := mem_image.1 hown
      obtain ⟨-, h1, -, -⟩ := mem_filter.1 hT
      subst h1
      exact R.assign T)
    N₀
    (by
      intro own hown
      obtain ⟨T, hT, rfl⟩ := mem_image.1 hown
      obtain ⟨-, h1, -, h3⟩ := mem_filter.1 hT
      subst h1
      rw [← h3, R.N_eq T])
  rw [card_image_of_injOn hinj] at hS
  refine hS.trans (mul_le_mul_of_nonneg_right ?_ (by unfold ownerBase; positivity))
  exact pow_le_pow_right₀ (by norm_num) (R.nl_le c)

/-- The count, with the code count `exp (E W)` as input (supplied by `codes_exp_bound`). -/
theorem count_le {E : ℝ} (hE : 0 ≤ E)
    (hcodes : ∀ W s, ((codes R.β W s).card : ℝ) ≤ exp (E * W)) (𝒯 : Finset Cert) (N₀ : ℕ) :
    ((𝒯.filter fun T => R.N T = N₀).card : ℝ) ≤
      ((R.Bp * N₀ + 1 : ℕ) : ℝ) * (2 * exp ((E + R.Ct + log 2) * (R.Bp * N₀ : ℕ))) *
        ownerBase R.H R.Cd ^ N₀ := by
  classical
  set M := R.Bp * N₀
  set G := 𝒯.filter fun T => R.N T = N₀
  -- every certificate lies over a (code, translation) in this set
  let CW : Finset (Code × ℤ) := (range (M + 1)).biUnion fun W =>
    (codes R.β W (R.β.Ks W + 1)).biUnion fun c => (Icc (-(R.len c : ℤ)) 0).image fun t => (c, t)
  have hcover : G ⊆ CW.biUnion fun ct =>
      𝒯.filter fun T => R.code T = ct.1 ∧ R.shift T = ct.2 ∧ R.N T = N₀ := by
    intro T hT
    obtain ⟨hT𝒯, hN⟩ := mem_filter.1 hT
    rw [mem_biUnion]
    refine ⟨(R.code T, R.shift T), ?_, mem_filter.2 ⟨hT𝒯, rfl, rfl, hN⟩⟩
    simp only [CW, mem_biUnion, mem_range, mem_image, mem_Icc]
    refine ⟨weight (R.code T), ?_, R.code T, ?_, R.shift T, R.site T, rfl⟩
    · have := R.budget T; rw [hN] at this; omega
    · rw [mem_codes]
      exact ⟨R.valid T, rfl, stBound_le R.Ks_mono (R.valid T)⟩
  have hO : 0 ≤ ownerBase R.H R.Cd ^ N₀ := by unfold ownerBase; positivity
  have step1 : (G.card : ℝ) ≤ ∑ ct ∈ CW, (2 : ℝ) ^ weight ct.1 * ownerBase R.H R.Cd ^ N₀ := by
    refine (Nat.cast_le.2 ((card_le_card hcover).trans card_biUnion_le)).trans ?_
    push_cast
    exact sum_le_sum fun ct _ => R.fibre_le ct.1 ct.2 𝒯 N₀
  refine step1.trans ?_
  -- bound the sum over (code, translation)
  have hW : ∀ W ∈ range (M + 1), ∑ c ∈ codes R.β W (R.β.Ks W + 1),
      ∑ ct ∈ (Icc (-(R.len c : ℤ)) 0).image (fun t => (c, t)),
        (2 : ℝ) ^ weight ct.1 * ownerBase R.H R.Cd ^ N₀ ≤
      2 * exp ((E + R.Ct + log 2) * M) * ownerBase R.H R.Cd ^ N₀ := by
    intro W hWm
    have hWM : (W : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hWm)
    have per : ∀ c ∈ codes R.β W (R.β.Ks W + 1),
        ∑ ct ∈ (Icc (-(R.len c : ℤ)) 0).image (fun t => (c, t)),
          (2 : ℝ) ^ weight ct.1 * ownerBase R.H R.Cd ^ N₀ ≤
        2 * exp (R.Ct * W) * 2 ^ W * ownerBase R.H R.Cd ^ N₀ := by
      intro c hc
      have hwc := ((mem_codes _ _ _ _).1 hc).2.1
      refine (sum_image_le_of_nonneg (fun _ _ => by positivity)).trans ?_
      simp only [hwc, sum_const, Int.card_Icc, nsmul_eq_mul]
      have hl : ((((0 : ℤ) + 1 - -(R.len c : ℤ)).toNat : ℕ) : ℝ) ≤ 2 * exp (R.Ct * W) := by
        have : ((0 : ℤ) + 1 - -(R.len c : ℤ)).toNat = R.len c + 1 := by omega
        rw [this]; push_cast
        have := R.root_len c; rw [hwc] at this
        have : 1 ≤ exp (R.Ct * W) := one_le_exp (mul_nonneg R.Ct_nonneg (Nat.cast_nonneg _))
        linarith
      have : (0 : ℝ) ≤ 2 ^ W * ownerBase R.H R.Cd ^ N₀ := by unfold ownerBase; positivity
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hl this
    refine (sum_le_sum per).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hc := hcodes W (R.β.Ks W + 1)
    have e1 : exp (E * W) * (2 * exp (R.Ct * W) * 2 ^ W) = 2 * exp ((E + R.Ct + log 2) * W) := by
      rw [show (2 : ℝ) ^ W = exp (log 2 * W) by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]]
      rw [show (E + R.Ct + log 2) * (W : ℝ) = E * W + R.Ct * W + log 2 * W by ring,
        Real.exp_add, Real.exp_add]
      ring
    have hmono : exp ((E + R.Ct + log 2) * W) ≤ exp ((E + R.Ct + log 2) * M) := by
      apply exp_le_exp.2
      have : 0 ≤ E + R.Ct + log 2 := by
        have := R.Ct_nonneg; have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); linarith
      exact mul_le_mul_of_nonneg_left hWM this
    have hpos : (0 : ℝ) ≤ 2 * exp (R.Ct * W) * 2 ^ W * ownerBase R.H R.Cd ^ N₀ := by positivity
    calc ((codes R.β W (R.β.Ks W + 1)).card : ℝ) *
          (2 * exp (R.Ct * W) * 2 ^ W * ownerBase R.H R.Cd ^ N₀)
        ≤ exp (E * W) * (2 * exp (R.Ct * W) * 2 ^ W * ownerBase R.H R.Cd ^ N₀) :=
          mul_le_mul_of_nonneg_right hc hpos
      _ = 2 * exp ((E + R.Ct + log 2) * W) * ownerBase R.H R.Cd ^ N₀ := by
          rw [← e1]; ring
      _ ≤ 2 * exp ((E + R.Ct + log 2) * M) * ownerBase R.H R.Cd ^ N₀ := by gcongr
  calc ∑ ct ∈ CW, (2 : ℝ) ^ weight ct.1 * ownerBase R.H R.Cd ^ N₀
      ≤ ∑ W ∈ range (M + 1), ∑ c ∈ codes R.β W (R.β.Ks W + 1),
          ∑ ct ∈ (Icc (-(R.len c : ℤ)) 0).image (fun t => (c, t)),
            (2 : ℝ) ^ weight ct.1 * ownerBase R.H R.Cd ^ N₀ := by
        refine (sum_biUnion_le_aux _ _ _ (fun _ => by positivity)).trans ?_
        exact sum_le_sum fun W _ => sum_biUnion_le_aux _ _ _ (fun _ => by positivity)
    _ ≤ ∑ _W ∈ range (M + 1), 2 * exp ((E + R.Ct + log 2) * M) * ownerBase R.H R.Cd ^ N₀ :=
        sum_le_sum hW
    _ = ((M + 1 : ℕ) : ℝ) * (2 * exp ((E + R.Ct + log 2) * (M : ℕ))) *
          ownerBase R.H R.Cd ^ N₀ := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- The explicit exponent `E_cert`. -/
def Ecert (E Ct : ℝ) (Bp H Cd : ℕ) : ℝ :=
  (E + Ct + log 2 + 1) * Bp + log (ownerBase H Cd) + log 2

/-- `fixgeom:certificate-count` for pruned witnesses: `#{T : N T = N₀} ≤ exp (E_cert N₀)`
for `N₀ ≥ 1`. -/
theorem count_exp {E : ℝ} (hE : 0 ≤ E)
    (hcodes : ∀ W s, ((codes R.β W s).card : ℝ) ≤ exp (E * W)) (𝒯 : Finset Cert) {N₀ : ℕ}
    (hN₀ : 1 ≤ N₀) :
    ((𝒯.filter fun T => R.N T = N₀).card : ℝ) ≤ exp (Ecert E R.Ct R.Bp R.H R.Cd * N₀) := by
  refine (R.count_le hE hcodes 𝒯 N₀).trans ?_
  have hN : (1 : ℝ) ≤ N₀ := by exact_mod_cast hN₀
  set M : ℝ := ((R.Bp * N₀ : ℕ) : ℝ)
  have hM : M = R.Bp * N₀ := by simp [M]
  have hO : 0 < ownerBase R.H R.Cd := by unfold ownerBase; positivity
  have e1 : ((R.Bp * N₀ + 1 : ℕ) : ℝ) ≤ exp M := by
    have := Real.add_one_le_exp M; push_cast at this ⊢; rw [hM] at this ⊢; linarith
  have e2 : (2 : ℝ) ≤ exp (log 2 * N₀) :=
    calc (2 : ℝ) = exp (log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ exp (log 2 * N₀) := exp_le_exp.2 (le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) hN)
  have e3 : ownerBase R.H R.Cd ^ N₀ = exp (log (ownerBase R.H R.Cd) * N₀) := by
    rw [← Real.exp_log (pow_pos hO N₀), Real.log_pow]; ring_nf
  rw [e3]
  have hpos1 : 0 ≤ exp ((E + R.Ct + log 2) * M) := (exp_pos _).le
  calc ((R.Bp * N₀ + 1 : ℕ) : ℝ) * (2 * exp ((E + R.Ct + log 2) * M)) *
        exp (log (ownerBase R.H R.Cd) * N₀)
      ≤ exp M * (exp (log 2 * N₀) * exp ((E + R.Ct + log 2) * M)) *
        exp (log (ownerBase R.H R.Cd) * N₀) := by gcongr
    _ = exp (Ecert E R.Ct R.Bp R.H R.Cd * N₀) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hM]
        unfold Ecert; ring_nf

end CountRun

end PR
