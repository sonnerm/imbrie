import imbrie.I1RLDefs
import imbrie.QULocNF
import imbrie.QUNearDef
import imbrie.QUNearStep
import imbrie.QUNvRun

/-! # QUNvBud · a relative per-item budget and its pass step (B3/B4)

Round of 2026-12-08 00:25, worker `QUNv` (`UP_BRIEF2.md`). Log: `QU_NVAL_log.md`.

**The budget** `Bud G A ρo ρp e` of a correspondence `e` of two states: the atoms move by amounts of total
at most `A`; every ordinary record moves by at most `ρo ×` its majorant in the base `G`,
`weight · G^grade`; every pending record by at most `ρp ×` its majorant. With `G = 2Γ` (twice the base of
the run's norm invariant) the relative moves of the words of a pass close WITHOUT a loss in the number of
shells: a word of `m` shells has relative move `(ρ_seed + m σ)/2^m ≤ ρ_seed + σ` in the base `2Γ`.

* `word_arith`: the arithmetic of one word;
* `PassMod`: the NAMED moduli of one pass in this form: the split (`ηd g ≤ ρd ×` majorant, total `Ds` over
  the short principals, size at most the majorant), the capped shells (relative move `≤ σ`, majorant at
  most the stored majorant `tWeight · Γ^tGrade`, grades `≥ 1`), the residuals (`resB g ≤ ρR ×` majorant), the
  sizes of the partners ((J6) of the second state), nonnegative weights;
* **`bud_pass`**: `Bud G A ρo ρp e` and `PassMod` give
  `Bud G (A + Ds) (ρo + ρd + σ) (ρp + ρR + σ) (passIsoN …)`: the atoms gain the total split move; the
  ordinary budget gains the split and shell moduli; the pending budget the residual and shell moduli.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset

namespace QUNv

open MBL PX PX.PW I1RLDefs QULocNF QUNear

variable {L : ℕ}

/-! ## 1. The arithmetic of one word -/

/-- **One word in the base `2Γ`**: seed within `ρs ×` its majorant `sw (2Γ)^{p₀}`, partner of size at most
`sw Γ^{p₀}`, shells of relative move `≤ σ` and majorant `≤ tw Γ^{tg}`, `tg ≥ 1`, coefficient `≤ 1/m!`:
the word is within `(ρs + σ) ×` its stored majorant `(2^m/m!) sw ∏tw · (2Γ)^{p₀ + Σ tg}`. -/
theorem word_arith {m : ℕ} (Ms rs tw : Fin m → ℝ) (tg : Fin m → ℕ) {Γ σ ρs sw δ N c : ℝ} {p0 : ℕ}
    (hΓ : 0 ≤ Γ) (hσ : 0 ≤ σ) (hρ : 0 ≤ ρs) (hsw : 0 ≤ sw) (hMs0 : ∀ i, 0 ≤ Ms i)
    (hMs : ∀ i, Ms i ≤ tw i * Γ ^ tg i) (htw : ∀ i, 0 ≤ tw i) (htg : ∀ i, 1 ≤ tg i)
    (hrs : ∀ i, rs i ≤ σ) (hδ : δ ≤ ρs * (sw * (2 * Γ) ^ p0)) (hN : N ≤ sw * Γ ^ p0) (hN0 : 0 ≤ N)
    (hc : |c| ≤ 1 / (m.factorial : ℝ)) :
    |c| * (2 ^ m * (∏ i, Ms i) * (δ + (∑ i, rs i) * N)) ≤
      (ρs + σ) * (((2 : ℝ) ^ m / m.factorial * sw * ∏ i, tw i) * (2 * Γ) ^ (p0 + ∑ i, tg i)) := by
  set T := ∑ i, tg i with hT
  have hmT : m ≤ T := by
    have h := Finset.card_nsmul_le_sum (univ : Finset (Fin m)) tg 1 (fun i _ => htg i)
    simpa using h
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hPtw : 0 ≤ ∏ i, tw i := Finset.prod_nonneg fun i _ => htw i
  have hP0 : 0 ≤ ∏ i, Ms i := Finset.prod_nonneg fun i _ => hMs0 i
  have hP : ∏ i, Ms i ≤ (∏ i, tw i) * Γ ^ T := by
    refine (Finset.prod_le_prod₀ (fun i _ => hMs0 i) (fun i _ => hMs i)).trans (le_of_eq ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hS : ∑ i, rs i ≤ m * σ := by
    have h := Finset.sum_le_card_nsmul (univ : Finset (Fin m)) rs σ (fun i _ => hrs i)
    simpa using h
  have hΓp : 0 ≤ Γ ^ p0 := pow_nonneg hΓ _
  have hX : δ + (∑ i, rs i) * N ≤ sw * Γ ^ p0 * (ρs * 2 ^ p0 + m * σ) := by
    have h1 : (∑ i, rs i) * N ≤ (m * σ) * (sw * Γ ^ p0) :=
      (mul_le_mul_of_nonneg_right hS hN0).trans
        (mul_le_mul_of_nonneg_left hN (mul_nonneg (Nat.cast_nonneg m) hσ))
    have h2 : ρs * (sw * (2 * Γ) ^ p0) = sw * Γ ^ p0 * (ρs * 2 ^ p0) := by
      rw [mul_pow]
      ring
    linarith
  have hD0 : 0 ≤ sw * Γ ^ p0 * (ρs * 2 ^ p0 + m * σ) :=
    mul_nonneg (mul_nonneg hsw hΓp)
      (add_nonneg (mul_nonneg hρ (pow_nonneg zero_le_two _)) (mul_nonneg (Nat.cast_nonneg m) hσ))
  have hQ : 2 ^ m * (∏ i, Ms i) * (δ + (∑ i, rs i) * N) ≤
      2 ^ m * ((∏ i, tw i) * Γ ^ T) * (sw * Γ ^ p0 * (ρs * 2 ^ p0 + m * σ)) := by
    have h2m : (0 : ℝ) ≤ 2 ^ m := pow_nonneg zero_le_two _
    calc 2 ^ m * (∏ i, Ms i) * (δ + (∑ i, rs i) * N)
        ≤ 2 ^ m * (∏ i, Ms i) * (sw * Γ ^ p0 * (ρs * 2 ^ p0 + m * σ)) :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg h2m hP0)
      _ ≤ 2 ^ m * ((∏ i, tw i) * Γ ^ T) * (sw * Γ ^ p0 * (ρs * 2 ^ p0 + m * σ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP h2m) hD0
  have hQ0 : 0 ≤ 2 ^ m * ((∏ i, tw i) * Γ ^ T) * (sw * Γ ^ p0 * (ρs * 2 ^ p0 + m * σ)) :=
    mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (mul_nonneg hPtw (pow_nonneg hΓ _))) hD0
  have h1 : |c| * (2 ^ m * (∏ i, Ms i) * (δ + (∑ i, rs i) * N)) ≤
      1 / (m.factorial : ℝ) *
        (2 ^ m * ((∏ i, tw i) * Γ ^ T) * (sw * Γ ^ p0 * (ρs * 2 ^ p0 + m * σ))) :=
    (mul_le_mul_of_nonneg_left hQ (abs_nonneg c)).trans (mul_le_mul_of_nonneg_right hc hQ0)
  have hm2 : (m : ℝ) ≤ 2 ^ (p0 + T) := by
    have h1 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    exact h1.trans (pow_le_pow_right₀ one_le_two (by omega))
  have hp2 : (2 : ℝ) ^ p0 ≤ 2 ^ (p0 + T) := pow_le_pow_right₀ one_le_two (by omega)
  have hfin : ρs * 2 ^ p0 + m * σ ≤ (ρs + σ) * 2 ^ (p0 + T) := by
    have e1 : ρs * 2 ^ p0 ≤ ρs * 2 ^ (p0 + T) := mul_le_mul_of_nonneg_left hp2 hρ
    have e2 : (m : ℝ) * σ ≤ 2 ^ (p0 + T) * σ := mul_le_mul_of_nonneg_right hm2 hσ
    linarith
  have hK : 0 ≤ (2 : ℝ) ^ m / m.factorial * sw * (∏ i, tw i) * Γ ^ (p0 + T) :=
    mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg zero_le_two _) hfac.le) hsw) hPtw)
      (pow_nonneg hΓ _)
  refine h1.trans ?_
  have e3 : 1 / (m.factorial : ℝ) *
        (2 ^ m * ((∏ i, tw i) * Γ ^ T) * (sw * Γ ^ p0 * (ρs * 2 ^ p0 + m * σ))) =
      ((2 : ℝ) ^ m / m.factorial * sw * (∏ i, tw i) * Γ ^ (p0 + T)) * (ρs * 2 ^ p0 + m * σ) := by
    rw [pow_add]
    ring
  have e4 : (ρs + σ) * (((2 : ℝ) ^ m / m.factorial * sw * ∏ i, tw i) * (2 * Γ) ^ (p0 + T)) =
      ((2 : ℝ) ^ m / m.factorial * sw * (∏ i, tw i) * Γ ^ (p0 + T)) * ((ρs + σ) * 2 ^ (p0 + T)) := by
    rw [mul_pow]
    ring
  rw [e3, e4]
  exact mul_le_mul_of_nonneg_left hfin hK

/-! ## 2. The budget -/

/-- **The relative per-item budget of a correspondence**: atoms within a total `A`; ordinary records
within `ρo ×` and pending records within `ρp ×` their majorant `weight · G^grade`. -/
structure Bud (G A ρo ρp : ℝ) {Y Y' : GState L} (e : LocIso (UL L) Y Y') : Prop where
  atom : ∃ ηa : Y.st.aIdx → ℝ,
    (∀ j, ‖(Y'.st.atom (eaU e j)).op - (Y.st.atom j).op‖ ≤ ηa j) ∧ ∑ j, ηa j ≤ A
  ord : ∀ i, ‖(Y'.st.ord.entry (eoU e i)).op - (Y.st.ord.entry i).op‖ ≤
    ρo * ((Y.st.ord.entry i).weight * G ^ (Y.st.ord.entry i).grade)
  pend : ∀ q : PSub (UL L) Y, ‖(Y'.st.pend.entry (e.ep q).1).op - (Y.st.pend.entry q.1).op‖ ≤
    ρp * ((Y.st.pend.entry q.1).weight * G ^ (Y.st.pend.entry q.1).grade)

/-- The budget of the identity. -/
theorem Bud.refl (G : ℝ) (Y : GState L) : Bud G 0 0 0 (LocIso.refl (UL L) Y) where
  atom := ⟨fun _ => 0, fun j => by
    show ‖(Y.st.atom j).op - (Y.st.atom j).op‖ ≤ 0
    rw [sub_self, norm_zero], by simp⟩
  ord := fun i => by
    show ‖(Y.st.ord.entry i).op - (Y.st.ord.entry i).op‖ ≤ _
    rw [sub_self, norm_zero, zero_mul]
  pend := fun q => by
    show ‖(Y.st.pend.entry q.1).op - (Y.st.pend.entry q.1).op‖ ≤ _
    rw [sub_self, norm_zero, zero_mul]

/-- **The reference of two states within a budget moves by at most `A`**, and its read at two labels by
at most `2A`; the read of the positive atoms of grade `≥ m` by at most `2A`. -/
theorem Bud.read {G A ρo ρp : ℝ} {Y Y' : GState L} {e : LocIso (UL L) Y Y'} (h : Bud G A ρo ρp e)
    (m : ℕ) (u v : Config L) :
    |QUCore.dd Y'.st.D u v - QUCore.dd Y.st.D u v| ≤ 2 * A ∧
      |QUCore.highPos Y'.st m u v - QUCore.highPos Y.st m u v| ≤ 2 * A := by
  obtain ⟨ηa, hηa, hsum⟩ := h.atom
  have h0 : ∀ j, 0 ≤ ηa j := fun j => (norm_nonneg _).trans (hηa j)
  refine ⟨(dd_ref_sub_le e hηa u v).trans (mul_le_mul_of_nonneg_left hsum zero_le_two), ?_⟩
  refine (highPos_sub_le e hηa m u v).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun j _ _ => h0 j)).trans hsum


/-! ## 3. The pass step of the budget -/

section PassBud
variable {Y Y' : GState L} {P P' : Params} (c : PCtx P P' Y Y') (π : I1WPass.Prim Y.st)
  (π' : I1WPass.Prim Y'.st)

/-- The per-item bounds of a pass in budget form. -/
def mkB (G Γ ρo ρp : ℝ) (ηa : Y.st.aIdx → ℝ) (ηd Nd : Y.st.ord.idx → ℝ)
    (rs Ms : AccN P Y.st (lF P Y) → ℝ) : Bds P Y where
  sa := fun _ => 0
  ηa := ηa
  ηo := fun i => ρo * ((Y.st.ord.entry i).weight * G ^ (Y.st.ord.entry i).grade)
  No := fun i => (Y.st.ord.entry i).weight * Γ ^ (Y.st.ord.entry i).grade
  ηp := fun q => ρp * ((Y.st.pend.entry q).weight * G ^ (Y.st.pend.entry q).grade)
  Np := fun q => (Y.st.pend.entry q).weight * Γ ^ (Y.st.pend.entry q).grade
  ηd := ηd
  Nd := Nd
  rs := rs
  Ms := Ms
  ηR := fun _ => 0
  NR := fun _ => 0

/-- **The named moduli of one pass, in budget form** (`G = 2Γ`). -/
structure PassMod (G Γ ρo ρp ρd σ ρR Ds ND ηD : ℝ) (ηd Nd : Y.st.ord.idx → ℝ)
    (rs Ms : AccN P Y.st (lF P Y) → ℝ) : Prop where
  hG : G = 2 * Γ
  hΓ : 0 ≤ Γ
  hρo : 0 ≤ ρo
  hρp : 0 ≤ ρp
  hρd : 0 ≤ ρd
  hσ : 0 ≤ σ
  hρR : 0 ≤ ρR
  /-- nonnegative stored weights -/
  wo : ∀ i, 0 ≤ (Y.st.ord.entry i).weight
  wp : ∀ q, 0 ≤ (Y.st.pend.entry q).weight
  /-- (J6) of the second state, through the correspondence -/
  ordN : ∀ i, ‖(Y'.st.ord.entry (eoU c.e i)).op‖ ≤
    (Y.st.ord.entry i).weight * Γ ^ (Y.st.ord.entry i).grade
  pendN : ∀ q, ‖(Y'.st.pend.entry (epU c.e c.hne c.hne' q)).op‖ ≤
    (Y.st.pend.entry q).weight * Γ ^ (Y.st.pend.entry q).grade
  /-- the split -/
  split : ∀ i, i ∈ shortN P Y.st (lF P Y) → ‖π'.gd (eoU c.e i) - π.gd i‖ ≤ ηd i
  splitRel : ∀ i, i ∈ shortN P Y.st (lF P Y) →
    ηd i ≤ ρd * ((Y.st.ord.entry i).weight * G ^ (Y.st.ord.entry i).grade)
  splitN : ∀ i, i ∈ shortN P Y.st (lF P Y) → ‖π'.gd (eoU c.e i)‖ ≤ Nd i
  splitNle : ∀ i, i ∈ shortN P Y.st (lF P Y) →
    Nd i ≤ (Y.st.ord.entry i).weight * Γ ^ (Y.st.ord.entry i).grade
  splitSum : ∑ i : {i // i ∈ shortN P Y.st (lF P Y)}, ηd i.1 ≤ Ds
  /-- the capped shells -/
  shell : ∀ x, ‖ah π' (eAccU c x) - ah π x‖ ≤ rs x * Ms x
  maj : ∀ x, ‖ah π x‖ ≤ Ms x
  maj' : ∀ x, ‖ah π' (eAccU c x)‖ ≤ Ms x
  shellRel : ∀ x, rs x ≤ σ
  shellMaj : ∀ x, Ms x ≤ twN P Y.st (lF P Y) x * Γ ^ tgN P Y.st (lF P Y) x
  tw0 : ∀ x, 0 ≤ twN P Y.st (lF P Y) x
  tg1 : ∀ x, 1 ≤ tgN P Y.st (lF P Y) x
  /-- the reference -/
  refN : ‖Y'.st.D‖ ≤ ND
  refD : ‖Y'.st.D - Y.st.D‖ ≤ ηD
  /-- the residuals -/
  resRel : ∀ i, i ∈ Weak.sel P Y.st →
    (mkB G Γ ρo ρp (fun _ => 0) ηd Nd rs Ms).resB ND ηD i ≤
      ρR * (RwN P Y.st (lF P Y) i * G ^ (Y.st.ord.entry i).grade)
  resNle : ∀ i, i ∈ Weak.sel P Y.st →
    (mkB G Γ ρo ρp (fun _ => 0) ηd Nd rs Ms).resNB ND i ≤
      RwN P Y.st (lF P Y) i * Γ ^ (Y.st.ord.entry i).grade
  Rw0 : ∀ i, i ∈ Weak.sel P Y.st → 0 ≤ RwN P Y.st (lF P Y) i

omit c π π' in
theorem ocoef_abs_le (s : OSeedN P Y.st (lF P Y)) (m : ℕ) :
    |ocoefN P Y.st (lF P Y) s m| ≤ 1 / (m.factorial : ℝ) := by
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rcases s with ⟨⟨i, κ⟩, hv⟩
  cases κ
  · show |(1 : ℝ) / m.factorial| ≤ _
    rw [abs_of_nonneg (by positivity)]
  · show |(1 : ℝ) / m.factorial| ≤ _
    rw [abs_of_nonneg (by positivity)]
  · show |(m : ℝ) / (m + 1).factorial| ≤ 1 / (m.factorial : ℝ)
    rw [abs_of_nonneg (by positivity), Nat.factorial_succ]
    push_cast
    rw [div_le_div_iff₀ (by positivity) hfac]
    nlinarith [hfac.le, Nat.cast_nonneg (α := ℝ) m]
  · exact hv.elim
  · exact hv.elim

variable {c π π'} in
/-- **The pass step of the budget.** -/
theorem bud_pass {G Γ A ρo ρp ρd σ ρR Ds ND ηD : ℝ} {ηd Nd : Y.st.ord.idx → ℝ}
    {rs Ms : AccN P Y.st (lF P Y) → ℝ}
    (M : PassMod c π π' G Γ ρo ρp ρd σ ρR Ds ND ηD ηd Nd rs Ms) (hb : Bud G A ρo ρp c.e) :
    Bud G (A + Ds) (ρo + ρd + σ) (ρp + ρR + σ) (passIsoN c π π') := by
  obtain ⟨ηa, hηa, hsum⟩ := hb.atom
  have hG := M.hG
  subst hG
  have hG0 : (0 : ℝ) ≤ 2 * Γ := mul_nonneg zero_le_two M.hΓ
  set B : Bds P Y := mkB (2 * Γ) Γ ρo ρp ηa ηd Nd rs Ms with hB
  have hyp : Hyp c π π' { B with ηR := B.resB ND ηD, NR := B.resNB ND } :=
    hyp_of c π π' (B := B) (fun j => by rw [show B.sa j = 0 from rfl, sub_zero]; exact hηa j)
      hb.ord M.ordN (fun q => hb.pend ⟨q, Finset.subset_univ _, c.hne q⟩) M.pendN M.split M.splitN
      M.shell M.maj M.maj' M.refN M.refD
  set B' : Bds P Y := { B with ηR := B.resB ND ηD, NR := B.resNB ND } with hB'
  have key := pass_item c π π' hyp
  have hMs0 : ∀ x, 0 ≤ Ms x := fun x => (norm_nonneg _).trans (M.maj x)
  have hmo : ∀ i, 0 ≤ (Y.st.ord.entry i).weight * (2 * Γ) ^ (Y.st.ord.entry i).grade :=
    fun i => mul_nonneg (M.wo i) (pow_nonneg hG0 _)
  have hmp : ∀ q, 0 ≤ (Y.st.pend.entry q).weight * (2 * Γ) ^ (Y.st.pend.entry q).grade :=
    fun q => mul_nonneg (M.wp q) (pow_nonneg hG0 _)
  -- the arithmetic of a word of the pass
  have word : ∀ {m : ℕ} (ws : Fin m → AccN P Y.st (lF P Y)) {ρs sw δ N cf : ℝ} {p0 : ℕ},
      0 ≤ ρs → 0 ≤ sw → δ ≤ ρs * (sw * (2 * Γ) ^ p0) → N ≤ sw * Γ ^ p0 → 0 ≤ N →
      |cf| ≤ 1 / (m.factorial : ℝ) →
      |cf| * B'.wf ws δ N ≤ (ρs + σ) * (((2 : ℝ) ^ m / m.factorial * sw *
        ∏ i, twN P Y.st (lF P Y) (ws i)) * (2 * Γ) ^ (p0 + ∑ i, tgN P Y.st (lF P Y) (ws i))) :=
    fun ws _ _ _ _ _ _ hρ hsw hδ hN hN0 hc =>
      word_arith (fun i => Ms (ws i)) (fun i => rs (ws i)) (fun i => twN P Y.st (lF P Y) (ws i))
        (fun i => tgN P Y.st (lF P Y) (ws i)) M.hΓ M.hσ hρ hsw (fun i => hMs0 _)
        (fun i => M.shellMaj _) (fun i => M.tw0 _) (fun i => M.tg1 _) (fun i => M.shellRel _) hδ hN
        hN0 hc
  have wpos : ∀ {m : ℕ} (ws : Fin m → AccN P Y.st (lF P Y)) {sw : ℝ} (p : ℕ), 0 ≤ sw →
      0 ≤ ((2 : ℝ) ^ m / m.factorial * sw * ∏ i, twN P Y.st (lF P Y) (ws i)) * (2 * Γ) ^ p :=
    fun ws _ p hsw => mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hsw)
      (Finset.prod_nonneg fun i _ => M.tw0 _)) (pow_nonneg hG0 _)
  refine ⟨⟨fun x => B'.bA (atomE P Y (lF P Y) π x), fun x => ?_, ?_⟩, fun x => ?_, fun x => ?_⟩
  · -- atoms: bound
    have h := key.atom ⟨x, Finset.subset_univ _⟩
    have hs0 : B'.sA (atomE P Y (lF P Y) π x) = 0 := by
      rcases atomE P Y (lF P Y) π x with j | i <;> rfl
    rw [hs0, sub_zero] at h
    exact h
  · -- atoms: total
    have e1 : ∑ x, B'.bA (atomE P Y (lF P Y) π x) = ∑ n : AIdxN P Y.st (lF P Y), B'.bA n :=
      Fintype.sum_equiv (atomE P Y (lF P Y) π) _ _ fun _ => rfl
    rw [e1, Fintype.sum_sum_type]
    exact add_le_add hsum M.splitSum
  · -- ordinary records
    have h := key.ord ⟨x, Finset.subset_univ _⟩
    refine h.trans ?_
    rw [grade_ordE, weight_ordE]
    rcases ordE P Y (lF P Y) π x with i | v
    · exact mul_le_mul_of_nonneg_right (by linarith [M.hρd, M.hσ]) (hmo i.1)
    · obtain ⟨m, ⟨⟨s, ws⟩, hm1, hret⟩⟩ := v
      have hsd : B'.seedB s ≤ (ρo + ρd) * (oswN P Y.st (lF P Y) s *
            (2 * Γ) ^ (Y.st.ord.entry s.1.1).grade) ∧
          B'.seedN s ≤ oswN P Y.st (lF P Y) s * Γ ^ (Y.st.ord.entry s.1.1).grade ∧
          0 ≤ B'.seedN s ∧ 0 ≤ oswN P Y.st (lF P Y) s := by
        rcases s with ⟨⟨i, κ⟩, hv⟩
        have hw := M.wo i
        have hΓp : 0 ≤ Γ ^ (Y.st.ord.entry i).grade := pow_nonneg M.hΓ _
        cases κ
        · exact ⟨mul_le_mul_of_nonneg_right (by linarith [M.hρd]) (hmo i), le_rfl,
            mul_nonneg hw hΓp, hw⟩
        · exact ⟨(M.splitRel i hv).trans
              (mul_le_mul_of_nonneg_right (by linarith [M.hρo]) (hmo i)),
            M.splitNle i hv, (norm_nonneg _).trans (M.splitN i hv), hw⟩
        · refine ⟨?_, ?_, ?_, ?_⟩
          · show ρo * ((Y.st.ord.entry i).weight * (2 * Γ) ^ (Y.st.ord.entry i).grade) + ηd i ≤
              (ρo + ρd) * (2 * (Y.st.ord.entry i).weight * (2 * Γ) ^ (Y.st.ord.entry i).grade)
            have h1 := M.splitRel i hv
            have h2 := hmo i
            nlinarith [mul_nonneg M.hρo h2, mul_nonneg M.hρd h2]
          · show (Y.st.ord.entry i).weight * Γ ^ (Y.st.ord.entry i).grade + Nd i ≤
              2 * (Y.st.ord.entry i).weight * Γ ^ (Y.st.ord.entry i).grade
            have h1 := M.splitNle i hv
            linarith
          · exact add_nonneg (mul_nonneg hw hΓp) ((norm_nonneg _).trans (M.splitN i hv))
          · exact mul_nonneg zero_le_two hw
        · exact hv.elim
        · exact hv.elim
      refine (word ws (add_nonneg M.hρo M.hρd) hsd.2.2.2 hsd.1 hsd.2.1 hsd.2.2.1
        (ocoef_abs_le s m)).trans ?_
      exact mul_le_mul_of_nonneg_right (le_refl _) (wpos ws _ hsd.2.2.2)
  · -- pending records
    have h := key.pend x
    refine h.trans ?_
    rw [grade_pendE, weight_pendE]
    rcases pendE P Y (lF P Y) π x.1 with (q | i | w) | v
    · exact mul_le_mul_of_nonneg_right (by linarith [M.hρR, M.hσ]) (hmp q)
    · have h1 : B.resB ND ηD i.1 ≤ ρR * (RwN P Y.st (lF P Y) i.1 *
          (2 * Γ) ^ (Y.st.ord.entry i.1).grade) := M.resRel i.1 i.2
      refine h1.trans (mul_le_mul_of_nonneg_right (by linarith [M.hρp, M.hσ]) ?_)
      exact mul_nonneg (M.Rw0 i.1 i.2) (pow_nonneg hG0 _)
    · obtain ⟨m, ⟨⟨q, ws⟩, hm1, hret⟩⟩ := w
      have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
      have hc : |(1 : ℝ) / m.factorial| ≤ 1 / (m.factorial : ℝ) := by
        rw [abs_of_nonneg (by positivity)]
      refine (word ws M.hρp (M.wp q) le_rfl le_rfl
        (mul_nonneg (M.wp q) (pow_nonneg M.hΓ _)) hc).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith [M.hρR]) (wpos ws _ (M.wp q))
    · obtain ⟨m, ⟨⟨i, ws⟩, hm1, hret⟩⟩ := v
      have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
      have hc : |(if lF P Y i.1 then (1 : ℝ) / m.factorial else 1 / (m + 1).factorial)| ≤
          1 / (m.factorial : ℝ) := by
        by_cases hl : lF P Y i.1
        · rw [QUNear.ite_pos' hl, abs_of_nonneg (by positivity)]
        · rw [QUNear.ite_neg' hl, abs_of_nonneg (by positivity), Nat.factorial_succ]
          push_cast
          rw [div_le_div_iff₀ (by positivity) hfac]
          nlinarith [hfac.le, Nat.cast_nonneg (α := ℝ) m]
      have h1 : B.resB ND ηD i.1 ≤ ρR * (RwN P Y.st (lF P Y) i.1 *
          (2 * Γ) ^ (Y.st.ord.entry i.1).grade) := M.resRel i.1 i.2
      have h2 : B.resNB ND i.1 ≤ RwN P Y.st (lF P Y) i.1 * Γ ^ (Y.st.ord.entry i.1).grade :=
        M.resNle i.1 i.2
      have h3 : 0 ≤ B.resNB ND i.1 := (norm_nonneg _).trans (hyp.resN i.1 i.2)
      refine (word ws M.hρR (M.Rw0 i.1 i.2) h1 h2 h3 hc).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith [M.hρp]) (wpos ws _ (M.Rw0 i.1 i.2))

end PassBud

end QUNv
