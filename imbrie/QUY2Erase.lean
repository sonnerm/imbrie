import imbrie.QUCovWeight
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # QUY2Erase · CP2-B (9.1): the erased grade `Σ n_h ≤ C_E n`, from the deletion sets of §§4–9

Round QA against upstream (2026-12-07), worker **QUY2** (Theorem Y, second part). Log:
`imbrie/QU_Y2_log.md`.

**Target.** The per-term input "(9.1) bound on the erased grade" of `QUCovGoal4.TermIface`
(`(((E.erased …).sum : ℕ) : ℝ) ≤ CEt * grade …`, with `E.erased = erasedN cs`).

**Paper.** CP2-B §9: "The total erased grade is the sum of the separately bounded deletion sets;
rows counted twice are erased once. Deleting rows through `P_*` costs at most `4P_0 n` … Together
with the three outer inverse copies, (4.1), (5.2), (6.1), (7.1) and (8.5), this gives (9.1)":
`C_E = 3 + V n_0 + 16P_0C_ch q_0 + 8P_0C_AC_G + 32P_0C_θ + 4P_0 + C_shortC_packC_range/A`.

**Proved here.**
* `dyadic_sum_le` (the cost-bin sum used by (5.2), (6.1), (7.1) and the `P_*` deletion): costs in
  `[1, X]` with at most `P` of them in each dyadic bin `[2^k, 2^{k+1})` sum to at most `4PX`;
  `anchor_sum_le`: the same with every copy charged to an anchor (a strip endpoint, a side of a
  zero-span child or of a root gap), caps per anchor, ply `P` per anchor and bin: total
  `≤ 4P Σ_anchors cap`.
* `YCert`: the data of the Y selection of one term, one field per deletion set of CP2-B, each with
  the paper's own bound as its hypothesis (anchors, caps, ply `P_0`, budgets
  `Σ caps ≤ 4C_ch q_0 n`, `2C_AC_G n`, `8C_θ n`, `n`; the short endpoints `≤ C_shortC_packC_range n/A`).
* **`erased_sum_le`**: (9.1) from a `YCert` and (4.1) (`#copies ≤ V n`), with CP2-B's `C_E`
  (`CE k V`), in the exact form of `TermIface`'s field. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open QUCovWeight

namespace QUY2Erase

/-! ## The dyadic cost-bin sum -/

theorem sum_range_two_pow (K : ℕ) : ∑ k ∈ Finset.range K, 2 ^ (k + 1) + 2 = 2 ^ (K + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, pow_succ 2 (K + 1)]
    omega

/-- **The cost-bin sum**: costs in `[1, X]`, at most `P` of them in each dyadic bin
`[2^k, 2^{k+1})`, sum to at most `4 P X` (CP2-B §§5–9, "summation of the dyadic cost bins"). -/
theorem dyadic_sum_le {ι : Type*} (S : Finset ι) (c : ι → ℕ) (X P : ℕ)
    (hc : ∀ i ∈ S, 1 ≤ c i ∧ c i ≤ X)
    (hply : ∀ k : ℕ, (S.filter fun i => Nat.log 2 (c i) = k).card ≤ P) :
    ∑ i ∈ S, c i ≤ 4 * P * X := by
  rcases Nat.eq_zero_or_pos X with hX | hX
  · have hS : S = ∅ := by
      ext i
      simp only [Finset.notMem_empty, iff_false]
      intro hi
      have := hc i hi
      omega
    simp [hS]
  · have hmaps : ∀ i ∈ S, Nat.log 2 (c i) ∈ Finset.range (Nat.log 2 X + 1) := by
      intro i hi
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.log_mono_right (hc i hi).2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hbin : ∀ k ∈ Finset.range (Nat.log 2 X + 1),
        ∑ i ∈ S with Nat.log 2 (c i) = k, c i ≤ P * 2 ^ (k + 1) := by
      intro k _
      calc ∑ i ∈ S with Nat.log 2 (c i) = k, c i
          ≤ ∑ i ∈ S with Nat.log 2 (c i) = k, 2 ^ (k + 1) := by
            apply Finset.sum_le_sum
            intro i hi
            rw [Finset.mem_filter] at hi
            have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (c i)
            rw [hi.2] at this
            omega
        _ = (S.filter fun i => Nat.log 2 (c i) = k).card * 2 ^ (k + 1) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ P * 2 ^ (k + 1) := Nat.mul_le_mul_right _ (hply k)
    have hgeo : ∑ k ∈ Finset.range (Nat.log 2 X + 1), 2 ^ (k + 1) + 2 = 2 ^ (Nat.log 2 X + 2) :=
      sum_range_two_pow (Nat.log 2 X + 1)
    have hpow := Nat.pow_log_le_self 2 (show X ≠ 0 by omega)
    calc ∑ k ∈ Finset.range (Nat.log 2 X + 1), ∑ i ∈ S with Nat.log 2 (c i) = k, c i
        ≤ ∑ k ∈ Finset.range (Nat.log 2 X + 1), P * 2 ^ (k + 1) := Finset.sum_le_sum hbin
      _ = P * ∑ k ∈ Finset.range (Nat.log 2 X + 1), 2 ^ (k + 1) := by rw [Finset.mul_sum]
      _ ≤ P * 2 ^ (Nat.log 2 X + 2) := by
          apply Nat.mul_le_mul_left
          omega
      _ = 4 * P * 2 ^ Nat.log 2 X := by ring
      _ ≤ 4 * P * X := Nat.mul_le_mul_left _ hpow

/-- **The anchored cost-bin sum**: every copy of `S` is charged to an anchor of `A` with a real cap
`X ≥ 0`; per anchor and dyadic bin at most `P` copies: the total is at most `4 P Σ_A X`. -/
theorem anchor_sum_le {ι α : Type*} (S : Finset ι) (A : Finset α) (anc : ι → α) (c : ι → ℕ)
    (X : α → ℝ) (P : ℕ) (hmem : ∀ i ∈ S, anc i ∈ A) (hc1 : ∀ i ∈ S, 1 ≤ c i)
    (hcap : ∀ i ∈ S, (c i : ℝ) ≤ X (anc i)) (hX : ∀ a ∈ A, 0 ≤ X a)
    (hply : ∀ a ∈ A, ∀ k : ℕ, (S.filter fun i => anc i = a ∧ Nat.log 2 (c i) = k).card ≤ P) :
    ∑ i ∈ S, (c i : ℝ) ≤ 4 * P * ∑ a ∈ A, X a := by
  rw [← Finset.sum_fiberwise_of_maps_to hmem, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  have hd := dyadic_sum_le (S.filter fun i => anc i = a) c ⌊X a⌋₊ P
    (fun i hi => by
      rw [Finset.mem_filter] at hi
      refine ⟨hc1 i hi.1, ?_⟩
      have := hcap i hi.1
      rw [hi.2] at this
      exact Nat.le_floor this)
    (fun k => by
      rw [Finset.filter_filter]
      exact hply a ha k)
  have h1 : ((∑ i ∈ S with anc i = a, c i : ℕ) : ℝ) ≤ ((4 * P * ⌊X a⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast hd
  have h2 : ((⌊X a⌋₊ : ℕ) : ℝ) ≤ X a := Nat.floor_le (hX a ha)
  push_cast at h1
  have hP : (0 : ℝ) ≤ 4 * P := by positivity
  calc ∑ i ∈ S with anc i = a, (c i : ℝ) ≤ 4 * P * (⌊X a⌋₊ : ℝ) := h1
    _ ≤ 4 * P * X a := mul_le_mul_of_nonneg_left h2 hP

/-! ## The Y selection of one term -/

/-- **The constants of the deletion sets** (CP2-B (1.2), (2.3), (4.2), (5.1), (8.4)–(8.5)). -/
structure YConsts where
  /-- small-row threshold `n_0` (4.2) -/
  n0 : ℕ
  /-- ply per cost bin `P_0 = 2H_bin` (4.2), copies counted with multiplicity -/
  P0 : ℕ
  /-- `C_ch = C_A/β′` (4.2), (5.1) -/
  Cch : ℝ
  /-- `q_0` (1.2) -/
  q0 : ℝ
  /-- `C_A = q₊ + 2` (§4) -/
  CA : ℝ
  /-- `C_G` (2.3) -/
  CG : ℝ
  /-- `C_θ = 1/(1 − θ)` (§1.2) -/
  Cθ : ℝ
  /-- `C_short C_pack C_range / A` (8.4)–(8.5) -/
  Bsh : ℝ

/-- **CP2-B (9.1)'s constant**:
`C_E = 3 + V n_0 + 16P_0C_ch q_0 + 8P_0C_AC_G + 32P_0C_θ + 4P_0 + C_shortC_packC_range/A`. -/
def CE (k : YConsts) (V : ℝ) : ℝ :=
  3 + V * k.n0 + 16 * k.P0 * k.Cch * k.q0 + 8 * k.P0 * k.CA * k.CG + 32 * k.P0 * k.Cθ +
    4 * k.P0 + k.Bsh

/-- **A deletion set charged by cost bins** ((5.2), (6.1), (7.1), the `P_*` deletion): every copy
of `S` is charged to an anchor (`anc`) with a cap (`X`), at most `P_0` copies per anchor and dyadic
bin, and the caps sum to at most `B n`. -/
structure PlyCert {ι : Type} (S : Finset ι) (c : ι → ℕ) (P0 : ℕ) (B n : ℝ) : Type 1 where
  α : Type
  A : Finset α
  anc : ι → α
  X : α → ℝ
  mem : ∀ i ∈ S, anc i ∈ A
  cap : ∀ i ∈ S, (c i : ℝ) ≤ X (anc i)
  X_nonneg : ∀ a ∈ A, 0 ≤ X a
  ply : ∀ a ∈ A, ∀ k : ℕ, (S.filter fun i => anc i = a ∧ Nat.log 2 (c i) = k).card ≤ P0
  budget : ∑ a ∈ A, X a ≤ B * n

theorem PlyCert.cost_le {ι : Type} {S : Finset ι} {c : ι → ℕ} {P0 : ℕ} {B n : ℝ}
    (Y : PlyCert S c P0 B n) (hc1 : ∀ i ∈ S, 1 ≤ c i) :
    ∑ i ∈ S, (c i : ℝ) ≤ 4 * P0 * (B * n) := by
  have h := anchor_sum_le S Y.A Y.anc c Y.X P0 Y.mem hc1 Y.cap Y.X_nonneg Y.ply
  have hP : (0 : ℝ) ≤ 4 * P0 := by positivity
  exact h.trans (mul_le_mul_of_nonneg_left Y.budget hP)

/-- The deletion set that pays an erased copy (CP2-B §§4–9): the outer copies, small rows, (55)
zero-span (5.2), (57) prebirth (6.1), (56) thin rows (7.1), the rows through `P_*`, short endpoints
(8.4)–(8.5). -/
inductive Del
  | outer | small | zspan | preb | thin | pstar | short
  deriving DecidableEq

/-- The erased copies of a term, as indices. -/
def erIdx (cs : List Copy) : Finset (Fin cs.length) :=
  Finset.univ.filter fun k => (cs.get k).kept = false

/-- The copies of `cs` of deletion set `d`. -/
def delSet (cs : List Copy) (del : Fin cs.length → Del) (d : Del) : Finset (Fin cs.length) :=
  (erIdx cs).filter fun i => del i = d

/-- **The Y selection of one term** (CP2-B §§4–9; the data package Y must supply, not frozen): every
erased copy is paid by one deletion set, each with the paper's bound as its hypothesis. -/
structure YCert (cs : List Copy) (n : ℕ) (k : YConsts) : Type 1 where
  del : Fin cs.length → Del
  /-- erased copies have positive grade -/
  nh_pos : ∀ i ∈ erIdx cs, 1 ≤ (cs.get i).nh
  /-- the three outer inverse copies (§1, §9): at most three, each of grade `≤ n` -/
  outer_card : (delSet cs del .outer).card ≤ 3
  outer_cost : ∀ i ∈ delSet cs del .outer, (cs.get i).nh ≤ n
  /-- small rows (§4): grade `≤ n_0` -/
  small_cost : ∀ i ∈ delSet cs del .small, (cs.get i).nh ≤ k.n0
  /-- (55), (5.2): anchors = the two layer ends of the maximal zero-span children `Z`, caps
  `C_ch m_Z`, `Σ_Z m_Z ≤ D′ ≤ 2q_0 n` -/
  zspan : PlyCert (delSet cs del .zspan) (fun i => (cs.get i).nh) k.P0 (4 * k.Cch * k.q0) n
  /-- (57), (6.1): anchors = the two ends of the strips `W_P`, caps `C_A M_P`, `Σ_P M_P ≤ C_G n` -/
  preb : PlyCert (delSet cs del .preb) (fun i => (cs.get i).nh) k.P0 (2 * k.CA * k.CG) n
  /-- (56), (7.1): anchors = the two sides of the root's active-free gaps `G`, caps `4C_θ|G|`,
  `Σ_G |G| ≤ n` -/
  thin : PlyCert (delSet cs del .thin) (fun i => (cs.get i).nh) k.P0 (8 * k.Cθ) n
  /-- the rows through `P_*` (§9): one anchor, cap `n` -/
  pstar : PlyCert (delSet cs del .pstar) (fun i => (cs.get i).nh) k.P0 1 n
  /-- short endpoints, (8.4)–(8.5): `Σ_U C_short M_U^{p′} ≤ C_shortC_packC_range n/A` -/
  short : ∑ i ∈ delSet cs del .short, ((cs.get i).nh : ℝ) ≤ k.Bsh * n

theorem erasedN_sum_map (cs : List Copy) :
    (((erasedN cs).sum : ℕ) : ℝ) =
      (cs.map fun c => if c.kept = false then (c.nh : ℝ) else 0).sum := by
  induction cs with
  | nil => simp [erasedN]
  | cons a l ih =>
    unfold erasedN at ih ⊢
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    cases h : a.kept
    · simp only [Bool.not_false, ↓reduceIte, List.map_cons, List.sum_cons, Nat.cast_add]
      rw [ih]
    · simp only [Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_add]
      exact ih

/-- The erased grade as a sum over the erased indices. -/
theorem erasedN_sum (cs : List Copy) :
    (((erasedN cs).sum : ℕ) : ℝ) = ∑ i ∈ erIdx cs, ((cs.get i).nh : ℝ) := by
  rw [erasedN_sum_map, ← Fin.sum_univ_fun_getElem, erIdx, Finset.sum_filter]
  simp only [List.get_eq_getElem]

/-- **CP2-B (9.1) from the Y selection**: a term with a `YCert` and at most `V n` copies ((4.1)) has
erased grade `≤ C_E n`, `C_E = CE k V`. -/
theorem erased_sum_le {cs : List Copy} {n : ℕ} {k : YConsts} {V : ℝ} (Y : YCert cs n k)
    (hV : (cs.length : ℝ) ≤ V * n) : (((erasedN cs).sum : ℕ) : ℝ) ≤ CE k V * n := by
  rw [erasedN_sum]
  have hmaps : ∀ i ∈ erIdx cs, Y.del i ∈
      ({Del.outer, Del.small, Del.zspan, Del.preb, Del.thin, Del.pstar, Del.short} : Finset Del) := by
    intro i _
    cases Y.del i <;> simp
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]
  -- the seven sets, as `delSet`
  have hS : ∀ d : Del, (erIdx cs).filter (fun i => Y.del i = d) = delSet cs Y.del d := fun _ => rfl
  simp only [hS]
  have hpos : ∀ d : Del, ∀ i ∈ delSet cs Y.del d, 1 ≤ (cs.get i).nh :=
    fun d i hi => Y.nh_pos i (Finset.mem_filter.1 hi).1
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  -- outer: at most three copies of grade `≤ n`
  have h1 : ∑ i ∈ delSet cs Y.del .outer, ((cs.get i).nh : ℝ) ≤ 3 * n := by
    calc ∑ i ∈ delSet cs Y.del .outer, ((cs.get i).nh : ℝ)
        ≤ ∑ _i ∈ delSet cs Y.del .outer, (n : ℝ) :=
          Finset.sum_le_sum fun i hi => by exact_mod_cast Y.outer_cost i hi
      _ = (delSet cs Y.del .outer).card * n := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * n := mul_le_mul_of_nonneg_right (by exact_mod_cast Y.outer_card) hn
  -- small rows: grade `≤ n_0`, at most `#copies ≤ V n` of them
  have h2 : ∑ i ∈ delSet cs Y.del .small, ((cs.get i).nh : ℝ) ≤ V * k.n0 * n := by
    have hcard : ((delSet cs Y.del .small).card : ℝ) ≤ cs.length := by
      have : (delSet cs Y.del .small).card ≤ cs.length := by
        calc (delSet cs Y.del .small).card ≤ (Finset.univ : Finset (Fin cs.length)).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = cs.length := by simp
      exact_mod_cast this
    have hn0 : (0 : ℝ) ≤ k.n0 := Nat.cast_nonneg _
    calc ∑ i ∈ delSet cs Y.del .small, ((cs.get i).nh : ℝ)
        ≤ ∑ _i ∈ delSet cs Y.del .small, (k.n0 : ℝ) :=
          Finset.sum_le_sum fun i hi => by exact_mod_cast Y.small_cost i hi
      _ = (delSet cs Y.del .small).card * k.n0 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (V * n) * k.n0 := mul_le_mul_of_nonneg_right (hcard.trans hV) hn0
      _ = V * k.n0 * n := by ring
  have h3 := Y.zspan.cost_le (hpos .zspan)
  have h4 := Y.preb.cost_le (hpos .preb)
  have h5 := Y.thin.cost_le (hpos .thin)
  have h6 := Y.pstar.cost_le (hpos .pstar)
  have h7 := Y.short
  have hsum : (∑ i ∈ delSet cs Y.del .outer, ((cs.get i).nh : ℝ)) +
      (∑ i ∈ delSet cs Y.del .small, ((cs.get i).nh : ℝ)) +
      (∑ i ∈ delSet cs Y.del .zspan, ((cs.get i).nh : ℝ)) +
      (∑ i ∈ delSet cs Y.del .preb, ((cs.get i).nh : ℝ)) +
      (∑ i ∈ delSet cs Y.del .thin, ((cs.get i).nh : ℝ)) +
      (∑ i ∈ delSet cs Y.del .pstar, ((cs.get i).nh : ℝ)) +
      (∑ i ∈ delSet cs Y.del .short, ((cs.get i).nh : ℝ)) ≤
      3 * n + V * k.n0 * n + 4 * k.P0 * (4 * k.Cch * k.q0 * n) +
      4 * k.P0 * (2 * k.CA * k.CG * n) + 4 * k.P0 * (8 * k.Cθ * n) +
      4 * k.P0 * (1 * n) + k.Bsh * n := by linarith
  have heq : 3 * n + V * k.n0 * n + 4 * k.P0 * (4 * k.Cch * k.q0 * n) +
      4 * k.P0 * (2 * k.CA * k.CG * n) + 4 * k.P0 * (8 * k.Cθ * n) +
      4 * k.P0 * (1 * n) + k.Bsh * n = CE k V * n := by
    unfold CE; ring
  linarith

end QUY2Erase
