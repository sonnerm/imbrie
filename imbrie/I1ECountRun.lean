import imbrie.I1ECount
import imbrie.I1BRun

/-!
# I1ECountRun: the clauses `resid_Ra`, `resid_Rb` of `I1BRun.Run` from Proposition R, and the
# conditions `hcRdef`, `hres` of `I1BRun.Consts` from the definitions of `c_R`, `C_res`

Round of 2026-12-07, worker B2 (stage B2-2). Source at the tip: `imbrie/i1z_shells_nr.md` (NR) §2.1
(Proposition R, (h1)–(h8)), §2.3 ((res), `c_D = 3 + c_+ + C_ref`), §2.6 (Proposition dR,
`c_R := max(1, (3 + Y_6 + 4Y_5)/C_res)`); its judge (`judge_i1z_shells_nr.md` §§2.1, 3: confirmed);
`imbrie/I1BRun.lean` (`resid_meta`, `gen_meta`, `gen_conn`, `resid_Ra`, `resid_Rb`, `hcRdef`, `hres`).

**The residual's formula in the interface.** A residual `m` (`con m = .resid w ts k`) has the off-part
`w` of its principal (`α_w = 2α_g`, so `M_w = 2M_g`) and the accepted generators `t ∈ ts`
(`con t = .gen w c₁ c₂ k`, `α_t = K_sh(α_w/2)α_{c₁}α_{c₂}`, `p_t = p_w + p_{c₁} + p_{c₂}`). The connector
list of `t` is `c₁ ++ c₂` (`connsOf`).

* `M_gen_data`: `M_t = K_sh(M_w/2)Π_{C}(α_CΓ^{p_C})`, `p_t = p_w + Σ_C p_C` (from `gen_meta`).
* **`resid_counts`**: for a run `R`, a residual `m` of `w`, and the paper's (h4) (anchors of the
  connectors within `C_ph p_t − 1` of the anchor of `w`), (h5) (at most `K_e(p_t + 1)²` generators per
  connector list), (h6) (the connectors weigh `≤ D^i` per anchor and grade `i`), `DΓ ≤ θ_0 < 1`,
  `C_ph ≥ 2`:
  `Σ_{t∈ts} M_t p_t ≤ Ra(1+p_w)^5 M_w` and `Σ_{t∈ts} M_t p_t² ≤ Rb·p_w(1+p_w)^5 M_w` with
  `Ra = K_shK_eC_ph²Ξ_5(θ_0)/2`, `Rb = K_shK_eC_ph²Ξ_6(θ_0)/2` — the clauses `resid_Ra`, `resid_Rb`
  with these constants (the `/2` is `M_w = 2M_g`).
* **`consts_of_paper`**: with `C_d = c_DC_ph` (W3′: `‖D_t^{rel}‖ ≤ c_D|I(Σ_t)| ≤ c_DC_php_t`), (res)
  `C_res ≥ 2 + Yc_D` (`Y = 2K_shK_eC_ph³Ξ_5`) and `c_R := max(1, (3 + Y_6 + 4Y_5)/C_res)`: the
  conditions `hcR : 1 ≤ c_R`, `hcRdef : 1 + 2C_dR_b + 4R_a ≤ c_RC_res`, `hres : 1 + 2C_dR_a ≤ C_res`
  of `I1BRun.Consts`.
-/

set_option autoImplicit false

noncomputable section

namespace I1ECountRun

open Finset I1BRun I1ECount

variable {n : Type} [Fintype n] [DecidableEq n] {C : Consts} {N Bi Cl : Type} [DecidableEq N]

/-- The connector list of a generator (`[]` for any other name). -/
def connsOf (D : Data n C N Bi Cl) (t : N) : List N :=
  match D.con t with
  | .gen _ c₁ c₂ _ => c₁.toList ++ c₂.toList
  | _ => []

omit [Fintype n] [DecidableEq n] [DecidableEq N] in
theorem connsOf_gen (D : Data n C N Bi Cl) {t w : N} {c₁ c₂ : Option N} {k : ℕ}
    (h : D.con t = .gen w c₁ c₂ k) : connsOf D t = c₁.toList ++ c₂.toList := by
  unfold connsOf
  rw [h]

omit [Fintype n] [DecidableEq n] [DecidableEq N] in
/-- The weight and grade of a generator through its connector list (data form: the two equations of
`gen_meta` as hypotheses). -/
theorem M_gen_data (D : Data n C N Bi Cl) {t w : N} {c₁ c₂ : Option N} {k : ℕ}
    (h : D.con t = .gen w c₁ c₂ k)
    (hα : D.α t = C.Ksh * (D.α w / 2 * D.cα c₁ * D.cα c₂))
    (hp : D.p t = D.p w + D.cp c₁ + D.cp c₂) :
    D.M t = C.Ksh * (D.M w / 2) * ((connsOf D t).map fun c => D.α c * C.Γ ^ D.p c).prod ∧
      D.p t = D.p w + ((connsOf D t).map D.p).sum := by
  rw [connsOf_gen D h]
  refine ⟨?_, ?_⟩
  · unfold Data.M
    rw [hα, hp]
    rcases c₁ with _ | c₁ <;> rcases c₂ with _ | c₂ <;>
      simp [Data.cα, Data.cp, pow_add] <;> ring
  · rw [hp]
    rcases c₁ with _ | c₁ <;> rcases c₂ with _ | c₂ <;> simp [Data.cp, add_assoc]

omit [Fintype n] [DecidableEq n] in
/-- **(R-a), (R-b) for a residual, data form**: the clauses of the run that the count reads
(`gen_meta`'s weight and grade, `resid_meta`'s list of generators, `gen_conn` with `pt_nb`, `p_pos`:
connectors have grade `≥ 1`, `α_nonneg`) are hypotheses, so the statement can be used while a run is
being built. -/
theorem resid_counts_data (D : Data n C N Bi Cl) {w : N} {ts : Finset N} {k : ℕ}
    (hgen : ∀ t ∈ ts, ∃ c₁ c₂, D.con t = .gen w c₁ c₂ k)
    (hgm : ∀ t ∈ ts, ∀ c₁ c₂, D.con t = .gen w c₁ c₂ k →
      D.α t = C.Ksh * (D.α w / 2 * D.cα c₁ * D.cα c₂) ∧ D.p t = D.p w + D.cp c₁ + D.cp c₂)
    (hp1 : ∀ t ∈ ts, ∀ c ∈ connsOf D t, 1 ≤ D.p c) (hn : 1 ≤ D.p w)
    (hα0 : ∀ c, 0 ≤ D.α c) (hΓ : 0 ≤ C.Γ)
    {Ke Cph Dw θ : ℝ} (hC : 2 ≤ Cph) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hDΓ : Dw * C.Γ ≤ θ)
    (h4 : ∀ t ∈ ts, ∀ c ∈ connsOf D t, (|D.anc c - D.anc w| : ℝ) ≤ Cph * D.p t - 1)
    (h5 : ∀ cs, ((ts.filter fun t => connsOf D t = cs).card : ℝ) ≤
      Ke * ((D.p w : ℝ) + ((cs.map D.p).sum : ℕ) + 1) ^ 2)
    (h6 : ∀ (s : Finset N) (z : ℤ) (i : ℕ),
      (∀ c ∈ s, (∃ t ∈ ts, c ∈ connsOf D t) ∧ D.anc c = z ∧ D.p c = i) →
      ∑ c ∈ s, D.α c ≤ Dw ^ i) :
    ∑ t ∈ ts, D.M t * D.p t ≤
        (C.Ksh * Ke * Cph ^ 2 * Xi 5 θ / 2) * (1 + D.p w) ^ 5 * D.M w ∧
      ∑ t ∈ ts, D.M t * (D.p t : ℝ) ^ 2 ≤
        (C.Ksh * Ke * Cph ^ 2 * Xi 6 θ / 2) * D.p w * (1 + D.p w) ^ 5 * D.M w := by
  have hMw : 0 ≤ D.M w / 2 := by
    have : 0 ≤ D.M w := by unfold Data.M; have := hα0 w; positivity
    positivity
  -- the connector set, and the weights restricted to it
  set Cs : Finset N := ts.biUnion fun t => (connsOf D t).toFinset with hCs
  set α' : N → ℝ := fun c => if c ∈ Cs then D.α c else 0 with hα'
  have hα'0 : ∀ c, 0 ≤ α' c := fun c => by
    simp only [hα']
    split_ifs
    · exact hα0 c
    · exact le_rfl
  have hα'eq : ∀ t ∈ ts, ∀ c ∈ connsOf D t, α' c = D.α c := by
    intro t ht c hc
    have hmem : c ∈ Cs := mem_biUnion.2 ⟨t, ht, List.mem_toFinset.2 hc⟩
    simp only [hα', hmem, ↓reduceIte]
  have h6' : ∀ (s : Finset N) (z : ℤ) (i : ℕ), (∀ c ∈ s, D.anc c = z ∧ D.p c = i) →
      ∑ c ∈ s, α' c ≤ Dw ^ i := by
    intro s z i hs
    have e : ∑ c ∈ s, α' c = ∑ c ∈ s.filter (· ∈ Cs), D.α c := by
      rw [sum_filter]
    rw [e]
    refine h6 _ z i fun c hc => ?_
    rw [mem_filter] at hc
    obtain ⟨t, ht, hct⟩ := mem_biUnion.1 hc.2
    exact ⟨⟨t, ht, List.mem_toFinset.1 hct⟩, (hs c hc.1).1, (hs c hc.1).2⟩
  have hlen : ∀ t ∈ ts, (connsOf D t).length ≤ 2 := by
    intro t ht
    obtain ⟨c₁, c₂, h⟩ := hgen t ht
    rw [connsOf_gen D h]
    rcases c₁ with _ | c₁ <;> rcases c₂ with _ | c₂ <;> simp
  have hMt : ∀ t ∈ ts, D.M t = C.Ksh * (D.M w / 2) *
      ((connsOf D t).map fun c => α' c * C.Γ ^ D.p c).prod := by
    intro t ht
    obtain ⟨c₁, c₂, h⟩ := hgen t ht
    obtain ⟨hα, hp⟩ := hgm t ht c₁ c₂ h
    rw [(M_gen_data D h hα hp).1]
    congr 1
    refine congrArg List.prod (List.map_congr_left fun c hc => ?_)
    rw [hα'eq t ht c hc]
  have hpt : ∀ t ∈ ts, (D.p t : ℝ) = (D.p w : ℝ) + (((connsOf D t).map D.p).sum : ℕ) := by
    intro t ht
    obtain ⟨c₁, c₂, h⟩ := hgen t ht
    obtain ⟨hα, hp⟩ := hgm t ht c₁ c₂ h
    rw [(M_gen_data D h hα hp).2]
    push_cast
    ring
  have h4' : ∀ t ∈ ts, ∀ c ∈ connsOf D t, (|D.anc c - D.anc w| : ℝ) ≤
      Cph * ((D.p w : ℝ) + (((connsOf D t).map D.p).sum : ℕ)) - 1 := by
    intro t ht c hc
    rw [← hpt t ht]
    exact h4 t ht c hc
  have key := fun (a : ℕ) (ha : a = 1 ∨ a = 2) => propR a ha ts (connsOf D) α' D.p D.anc
    (D.p w) (D.anc w) hn hMw hΓ C.hKsh.le hC hθ0 hθ1 hDΓ hα'0 hlen hp1 h4' h5 h6'
  have e : ∀ a : ℕ, ∑ t ∈ ts, D.M t * (D.p t : ℝ) ^ a = ∑ t ∈ ts, C.Ksh * (D.M w / 2) *
      ((connsOf D t).map fun c => α' c * C.Γ ^ D.p c).prod *
        ((D.p w : ℝ) + (((connsOf D t).map D.p).sum : ℕ)) ^ a := by
    intro a
    refine sum_congr rfl fun t ht => ?_
    rw [hMt t ht, hpt t ht]
  constructor
  · have h1 := key 1 (Or.inl rfl)
    rw [← e 1] at h1
    simp only [pow_one, show (1 : ℕ) - 1 = 0 by norm_num, pow_zero, mul_one,
      show (4 : ℕ) + 1 = 5 by norm_num] at h1
    refine h1.trans (le_of_eq ?_)
    ring
  · have h2 := key 2 (Or.inr rfl)
    rw [← e 2] at h2
    simp only [show (2 : ℕ) - 1 = 1 by norm_num, pow_one, show (4 : ℕ) + 2 = 6 by norm_num] at h2
    refine h2.trans (le_of_eq ?_)
    ring

/-- **(R-a), (R-b) for a residual of a run** (Proposition R of NR in the interface). -/
theorem resid_counts (R : Run n C N Bi Cl) {m w : N} {ts : Finset N} {k : ℕ}
    (hm : R.con m = .resid w ts k) {Ke Cph D θ : ℝ} (hC : 2 ≤ Cph) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hDΓ : D * C.Γ ≤ θ)
    (h4 : ∀ t ∈ ts, ∀ c ∈ connsOf R.toData t, (|R.anc c - R.anc w| : ℝ) ≤ Cph * R.p t - 1)
    (h5 : ∀ cs, ((ts.filter fun t => connsOf R.toData t = cs).card : ℝ) ≤
      Ke * ((R.p w : ℝ) + ((cs.map R.p).sum : ℕ) + 1) ^ 2)
    (h6 : ∀ (s : Finset N) (z : ℤ) (i : ℕ),
      (∀ c ∈ s, (∃ t ∈ ts, c ∈ connsOf R.toData t) ∧ R.anc c = z ∧ R.p c = i) →
      ∑ c ∈ s, R.α c ≤ D ^ i) :
    ∑ t ∈ ts, R.M t * R.p t ≤
        (C.Ksh * Ke * Cph ^ 2 * Xi 5 θ / 2) * (1 + R.p w) ^ 5 * R.M w ∧
      ∑ t ∈ ts, R.M t * (R.p t : ℝ) ^ 2 ≤
        (C.Ksh * Ke * Cph ^ 2 * Xi 6 θ / 2) * R.p w * (1 + R.p w) ^ 5 * R.M w := by
  obtain ⟨-, -, -, ⟨a, hwa⟩, -, hts, -⟩ := R.resid_meta m w ts k hm
  have hgen : ∀ t ∈ ts, ∃ c₁ c₂, R.con t = .gen w c₁ c₂ k := fun t ht => (hts t ht).1
  have hnw : R.con w ≠ .bare := by rw [hwa]; simp
  have hp1 : ∀ t ∈ ts, ∀ c ∈ connsOf R.toData t, 1 ≤ R.p c := by
    intro t ht c hc
    obtain ⟨c₁, c₂, h⟩ := hgen t ht
    rw [connsOf_gen R.toData h] at hc
    have hc' : c₁ = some c ∨ c₂ = some c := by
      rcases c₁ with _ | c₁ <;> rcases c₂ with _ | c₂ <;>
        simp only [Option.toList_none, Option.toList_some, List.nil_append, List.append_nil,
          List.singleton_append, List.mem_cons, List.not_mem_nil,
          or_false] at hc
      · exact Or.inr (by rw [hc])
      · exact Or.inl (by rw [hc])
      · rcases hc with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
    obtain ⟨hpt, -, -⟩ := R.gen_conn t w c₁ c₂ k h c hc'
    exact R.p_pos c (R.pt_nb c hpt)
  exact resid_counts_data R.toData hgen
    (fun t _ c₁ c₂ h => ⟨(R.gen_meta t w c₁ c₂ k h).1, (R.gen_meta t w c₁ c₂ k h).2.1⟩) hp1
    (R.p_pos w hnw) R.α_nonneg (C.hΓ ▸ div_nonneg C.P.γ_nonneg C.P.ε_pos.le) hC hθ0 hθ1 hDΓ h4 h5 h6

/-! ## The conditions on the constants -/

/-- **`hcR`, `hcRdef`, `hres` of `I1BRun.Consts` from the paper's definitions** (NR 2.3, 2.6): with
`R_a = K_shK_eC_ph²Ξ_5/2`, `R_b = K_shK_eC_ph²Ξ_6/2`, `C_d = c_DC_ph`, (res) `C_res ≥ 2 + Yc_D`,
`Y = 2K_shK_eC_ph³Ξ_5`, and `c_R = max(1, (3 + Y_6 + 4Y_5)/C_res)`, `Y_5 = K_shK_eC_ph²Ξ_5`,
`Y_6 = 2c_DK_shK_eC_ph³Ξ_6`. -/
theorem consts_of_paper {Ksh Ke Cph cD Cres X5 X6 : ℝ} (hKsh : 0 ≤ Ksh) (hKe : 0 ≤ Ke)
    (hC : 0 ≤ Cph) (hcD : 0 ≤ cD) (hX5 : 0 ≤ X5) (hX6 : 0 ≤ X6)
    (hres : 2 + 2 * Ksh * Ke * Cph ^ 3 * X5 * cD ≤ Cres) :
    let Ra := Ksh * Ke * Cph ^ 2 * X5 / 2
    let Rb := Ksh * Ke * Cph ^ 2 * X6 / 2
    let Cd := cD * Cph
    let cR := max 1 ((3 + 2 * cD * Ksh * Ke * Cph ^ 3 * X6 + 4 * (Ksh * Ke * Cph ^ 2 * X5)) / Cres)
    1 ≤ cR ∧ 1 + 2 * Cd * Rb + 4 * Ra ≤ cR * Cres ∧ 1 + 2 * Cd * Ra ≤ Cres := by
  intro Ra Rb Cd cR
  have hCres : 0 < Cres := by
    have : 0 ≤ 2 * Ksh * Ke * Cph ^ 3 * X5 * cD := by positivity
    linarith
  have hY5 : 0 ≤ Ksh * Ke * Cph ^ 2 * X5 := by positivity
  have hY6 : 0 ≤ 2 * cD * Ksh * Ke * Cph ^ 3 * X6 := by positivity
  refine ⟨le_max_left _ _, ?_, ?_⟩
  · have h1 : (3 + 2 * cD * Ksh * Ke * Cph ^ 3 * X6 + 4 * (Ksh * Ke * Cph ^ 2 * X5)) / Cres * Cres =
        3 + 2 * cD * Ksh * Ke * Cph ^ 3 * X6 + 4 * (Ksh * Ke * Cph ^ 2 * X5) :=
      div_mul_cancel₀ _ hCres.ne'
    have h2 : (3 + 2 * cD * Ksh * Ke * Cph ^ 3 * X6 + 4 * (Ksh * Ke * Cph ^ 2 * X5)) / Cres * Cres ≤
        cR * Cres := mul_le_mul_of_nonneg_right (le_max_right _ _) hCres.le
    have h3 : 1 + 2 * Cd * Rb + 4 * Ra =
        1 + cD * Ksh * Ke * Cph ^ 3 * X6 + 2 * (Ksh * Ke * Cph ^ 2 * X5) := by
      simp only [Cd, Rb, Ra]
      ring
    rw [h3]
    linarith
  · have h3 : 1 + 2 * Cd * Ra = 1 + Ksh * Ke * Cph ^ 3 * X5 * cD := by
      simp only [Cd, Ra]
      ring
    rw [h3]
    have : 0 ≤ Ksh * Ke * Cph ^ 3 * X5 * cD := by positivity
    linarith

end I1ECountRun
