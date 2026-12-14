import imbrie.QUY1Sharp
import imbrie.QUBxTree
import imbrie.QUY1Tree

/-! # QPBXTCWeightCoreDefs · package W5 (CORE), the bookkeeping of the run-level weight majorant

Round QA (2026-12-08), package **W5/W6** of `BX_workorder6_weight.md`; log `QP_WEIGHTCORE_log.md`.

The right side of `QPBXTCWeight.CoreStmt` is `B^g α Γ^p ε^{p − W − κ p}` (`RB`), `W` the mass of a
weak-stop family. This file proves the calculus of that bound along a tree:

* `OKr R v g α p`: `v ≤ RB g α p (wMass t Fs)` for some `Stops23` family `Fs` inside the region `R`;
  `OK q` the region "below `q`" (the existential of `CoreStmt`);
* `OKr.mono`, `OKr.smul` (scalar factors and weight comparison), `OKr.mul` (two factors on separated
  regions: the families add, the masses add, the exponents add), `OK.child` (a child's region lies
  below the parent);
* `ok_stop` (a cut note or residual leaf at a stop position: `Fs = {q}`, mass = grade),
  `ok_strong` (a strong leaf: `Fs = ∅`).

Nothing here is specific to the run. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open QUBxTree QUY1Tree

namespace QPBXTCWeightCore

/-- The fixed data of CORE: the tree, the stop classes, and the constants of the bound. -/
structure Ctx where
  t : AT
  ρ : ℕ → ℕ
  s : ℕ
  θ : ℝ
  ε : ℝ
  Γ : ℝ
  κ : ℝ
  B : ℝ

/-- The elementary conditions on the constants. -/
structure Ctx.Good (c : Ctx) : Prop where
  ε0 : 0 < c.ε
  ε1 : c.ε ≤ 1
  κ0 : 0 ≤ c.κ
  Γ0 : 0 < c.Γ
  B1 : 1 ≤ c.B

variable (c : Ctx)

/-- **The bound** `B^g α Γ^p ε^{p − W − κ p}`. -/
def RB (g : ℕ) (α : ℝ) (p W : ℕ) : ℝ :=
  c.B ^ g * α * c.Γ ^ p * c.ε ^ ((p : ℝ) - W - c.κ * p)

/-- **The bound holds with a stop family inside the region `R`.** -/
def OKr (R : List ℕ → Prop) (v : ℝ) (g : ℕ) (α : ℝ) (p : ℕ) : Prop :=
  ∃ Fs : Finset (List ℕ), (∀ x ∈ Fs, R x) ∧ QUY1Sharp.Stops23 c.t c.ρ c.s c.θ Fs ∧
    v ≤ RB c g α p (wMass c.t Fs)

/-- The region below a position. -/
def Below (q : List ℕ) : List ℕ → Prop := fun x => q <+: x

/-- **The bound below `q`** (the existential of `CoreStmt`). -/
def OK (q : List ℕ) (v : ℝ) (g : ℕ) (α : ℝ) (p : ℕ) : Prop := OKr c (Below q) v g α p

variable {c}

theorem RB_eq (g : ℕ) (α : ℝ) (p W : ℕ) :
    RB c g α p W = α * (c.B ^ g * c.Γ ^ p * c.ε ^ ((p : ℝ) - W - c.κ * p)) := by
  unfold RB; ring

theorem RB_fac_pos (hc : c.Good) (g p W : ℕ) :
    0 < c.B ^ g * c.Γ ^ p * c.ε ^ ((p : ℝ) - W - c.κ * p) := by
  have hB : 0 < c.B := lt_of_lt_of_le one_pos hc.B1
  have := Real.rpow_pos_of_pos hc.ε0 ((p : ℝ) - W - c.κ * p)
  have := pow_pos hc.Γ0 p
  have := pow_pos hB g
  positivity

/-- A bound that dominates a nonnegative value has a nonnegative weight. -/
theorem alpha_nonneg (hc : c.Good) {v α : ℝ} {g p W : ℕ} (hv : 0 ≤ v) (h : v ≤ RB c g α p W) :
    0 ≤ α := by
  rw [RB_eq] at h
  have hf := RB_fac_pos hc g p W
  by_contra hn
  push Not at hn
  have : α * (c.B ^ g * c.Γ ^ p * c.ε ^ ((p : ℝ) - W - c.κ * p)) < 0 := mul_neg_of_neg_of_pos hn hf
  linarith

theorem RB_succ (g : ℕ) (α : ℝ) (p W : ℕ) : RB c (g + 1) α p W = RB c g (c.B * α) p W := by
  unfold RB; rw [pow_succ]; ring

theorem RB_mul (g1 g2 : ℕ) (α1 α2 : ℝ) (p1 p2 W1 W2 : ℕ) (hc : c.Good) :
    RB c g1 α1 p1 W1 * RB c g2 α2 p2 W2 = RB c (g1 + g2) (α1 * α2) (p1 + p2) (W1 + W2) := by
  unfold RB
  have e : ((↑(p1 + p2) : ℝ) - ↑(W1 + W2) - c.κ * ↑(p1 + p2)) =
      ((p1 : ℝ) - W1 - c.κ * p1) + ((p2 : ℝ) - W2 - c.κ * p2) := by push_cast; ring
  rw [e, Real.rpow_add hc.ε0, pow_add, pow_add]
  ring

/-! ## The calculus -/

theorem OKr.mono {R : List ℕ → Prop} {v v' : ℝ} {g : ℕ} {α : ℝ} {p : ℕ} (h : OKr c R v g α p)
    (hv : v' ≤ v) : OKr c R v' g α p := by
  obtain ⟨Fs, h1, h2, h3⟩ := h
  exact ⟨Fs, h1, h2, hv.trans h3⟩

theorem OKr.region {R R' : List ℕ → Prop} {v : ℝ} {g : ℕ} {α : ℝ} {p : ℕ} (h : OKr c R v g α p)
    (hR : ∀ x, R x → R' x) : OKr c R' v g α p := by
  obtain ⟨Fs, h1, h2, h3⟩ := h
  exact ⟨Fs, fun x hx => hR x (h1 x hx), h2, h3⟩

/-- Scalar factors: `c₀ v` against a weight `α' ≥ c₀ α`. -/
theorem OKr.smul (hc : c.Good) {R : List ℕ → Prop} {v : ℝ} {g : ℕ} {α : ℝ} {p : ℕ}
    (h : OKr c R v g α p) {c0 α' : ℝ} (hc0 : 0 ≤ c0) (hα : c0 * α ≤ α') :
    OKr c R (c0 * v) g α' p := by
  obtain ⟨Fs, h1, h2, h3⟩ := h
  refine ⟨Fs, h1, h2, ?_⟩
  have hf := (RB_fac_pos hc g p (wMass c.t Fs)).le
  calc c0 * v ≤ c0 * RB c g α p (wMass c.t Fs) := mul_le_mul_of_nonneg_left h3 hc0
    _ = (c0 * α) * (c.B ^ g * c.Γ ^ p * c.ε ^ ((p : ℝ) - (wMass c.t Fs : ℕ) - c.κ * p)) := by
        rw [RB_eq]; ring
    _ ≤ α' * (c.B ^ g * c.Γ ^ p * c.ε ^ ((p : ℝ) - (wMass c.t Fs : ℕ) - c.κ * p)) :=
        mul_le_mul_of_nonneg_right hα hf
    _ = RB c g α' p (wMass c.t Fs) := by rw [RB_eq]

/-- Weight comparison. -/
theorem OKr.weight (hc : c.Good) {R : List ℕ → Prop} {v : ℝ} {g : ℕ} {α : ℝ} {p : ℕ}
    (h : OKr c R v g α p) {α' : ℝ} (hα : α ≤ α') : OKr c R v g α' p := by
  have := h.smul hc (c0 := 1) (α' := α') zero_le_one (by rw [one_mul]; exact hα)
  rwa [one_mul] at this

/-- One more colleague: the factor `B`. -/
theorem OKr.succ {R : List ℕ → Prop} {v : ℝ} {g : ℕ} {α : ℝ} {p : ℕ}
    (h : OKr c R v g (c.B * α) p) : OKr c R v (g + 1) α p := by
  obtain ⟨Fs, h1, h2, h3⟩ := h
  exact ⟨Fs, h1, h2, by rw [RB_succ]; exact h3⟩

theorem OKr.cast {R : List ℕ → Prop} {v : ℝ} {g g' : ℕ} {α α' : ℝ} {p p' : ℕ}
    (h : OKr c R v g α p) (hg : g = g') (hα : α = α') (hp : p = p') : OKr c R v g' α' p' := by
  subst hg hα hp; exact h

/-- Two regions are separated: no position of one is a prefix of a position of the other. -/
def Sep (R1 R2 : List ℕ → Prop) : Prop := ∀ x y, R1 x → R2 y → ¬ x <+: y

/-- **Products on separated regions**: the families add, so do the masses and the exponents. -/
theorem OKr.mul (hc : c.Good) {R1 R2 : List ℕ → Prop} (h12 : Sep R1 R2) (h21 : Sep R2 R1)
    {v1 v2 : ℝ} {g1 g2 : ℕ} {α1 α2 : ℝ} {p1 p2 : ℕ} (h1 : OKr c R1 v1 g1 α1 p1)
    (h2 : OKr c R2 v2 g2 α2 p2) (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2) :
    OKr c (fun x => R1 x ∨ R2 x) (v1 * v2) (g1 + g2) (α1 * α2) (p1 + p2) := by
  obtain ⟨F1, hr1, hs1, hb1⟩ := h1
  obtain ⟨F2, hr2, hs2, hb2⟩ := h2
  have hd : Disjoint F1 F2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact h12 x x (hr1 x hx1) (hr2 x hx2) (List.prefix_refl x)
  refine ⟨F1 ∪ F2, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact Or.inl (hr1 x h)
    · exact Or.inr (hr2 x h)
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hs1.valid x h
      · exact hs2.valid x h
    · intro x hx y hy hxy
      rcases Finset.mem_union.1 hx with h | h <;> rcases Finset.mem_union.1 hy with h' | h'
      · exact hs1.anti x h y h' hxy
      · exact h12 x y (hr1 x h) (hr2 y h')
      · exact h21 x y (hr2 x h) (hr1 y h')
      · exact hs2.anti x h y h' hxy
    · intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact hs1.cls x h
      · exact hs2.cls x h
  · have hW : wMass c.t (F1 ∪ F2) = wMass c.t F1 + wMass c.t F2 := by
      unfold wMass; exact Finset.sum_union hd
    rw [hW, ← RB_mul _ _ _ _ _ _ _ _ hc]
    exact mul_le_mul hb1 hb2 hv2 (hv1.trans hb1)

/-! ## Positions -/

/-- Children with different indices are separated. -/
theorem sep_child (p : List ℕ) {a b : ℕ} (hab : a ≠ b) :
    Sep (Below (p ++ [a])) (Below (p ++ [b])) := by
  intro x y hx hy hxy
  have h1 : p ++ [a] <+: y := List.IsPrefix.trans hx hxy
  have h2 : p ++ [a] <+: p ++ [b] := List.prefix_of_prefix_length_le h1 hy (by simp)
  have h3 : p ++ [a] = p ++ [b] := h2.eq_of_length (by simp)
  have : [a] = [b] := List.append_cancel_left h3
  exact hab (List.singleton_inj.1 this)

theorem below_child (p : List ℕ) (a : ℕ) (x : List ℕ) (h : Below (p ++ [a]) x) : Below p x :=
  List.IsPrefix.trans (List.prefix_append p [a]) h

/-- Two children of `q`, combined below `q`. -/
theorem OK.mul2 (hc : c.Good) {q : List ℕ} {a b : ℕ} (hab : a ≠ b) {v1 v2 : ℝ} {g1 g2 : ℕ}
    {α1 α2 : ℝ} {p1 p2 : ℕ} (h1 : OK c (q ++ [a]) v1 g1 α1 p1) (h2 : OK c (q ++ [b]) v2 g2 α2 p2)
    (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2) : OK c q (v1 * v2) (g1 + g2) (α1 * α2) (p1 + p2) :=
  (OKr.mul hc (sep_child q hab) (sep_child q (Ne.symm hab)) h1 h2 hv1 hv2).region
    fun x hx => hx.elim (below_child q a x) (below_child q b x)

/-- Three children of `q` (indices `0, 1, 2`), combined below `q`. -/
theorem OK.mul3 (hc : c.Good) {q : List ℕ} {v1 v2 v3 : ℝ} {g1 g2 g3 : ℕ}
    {α1 α2 α3 : ℝ} {p1 p2 p3 : ℕ} (h1 : OK c (q ++ [0]) v1 g1 α1 p1)
    (h2 : OK c (q ++ [1]) v2 g2 α2 p2) (h3 : OK c (q ++ [2]) v3 g3 α3 p3)
    (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2) (hv3 : 0 ≤ v3) :
    OK c q (v1 * v2 * v3) (g1 + g2 + g3) (α1 * α2 * α3) (p1 + p2 + p3) := by
  have h12 := OKr.mul hc (sep_child q (a := 0) (b := 1) (by norm_num))
    (sep_child q (a := 1) (b := 0) (by norm_num)) h1 h2 hv1 hv2
  have hs1 : Sep (fun x => Below (q ++ [0]) x ∨ Below (q ++ [1]) x) (Below (q ++ [2])) := by
    intro x y hx hy
    rcases hx with hx | hx
    · exact sep_child q (by norm_num) x y hx hy
    · exact sep_child q (by norm_num) x y hx hy
  have hs2 : Sep (Below (q ++ [2])) (fun x => Below (q ++ [0]) x ∨ Below (q ++ [1]) x) := by
    intro x y hx hy
    rcases hy with hy | hy
    · exact sep_child q (by norm_num) x y hx hy
    · exact sep_child q (by norm_num) x y hx hy
  refine (OKr.mul hc hs1 hs2 h12 h3 (mul_nonneg hv1 hv2) hv3).region ?_
  rintro x ((hx | hx) | hx)
  · exact below_child q 0 x hx
  · exact below_child q 1 x hx
  · exact below_child q 2 x hx

/-- A child's bound is a bound below the parent. -/
theorem OK.up {q : List ℕ} {a : ℕ} {v : ℝ} {g : ℕ} {α : ℝ} {p : ℕ} (h : OK c (q ++ [a]) v g α p) :
    OK c q v g α p :=
  OKr.region h (below_child q a)

/-! ## Leaves of the bound -/

theorem one_le_eps_neg (hc : c.Good) (p : ℕ) : 1 ≤ c.ε ^ (-(c.κ * p)) := by
  apply Real.one_le_rpow_of_pos_of_le_one_of_nonpos hc.ε0 hc.ε1
  have : 0 ≤ c.κ * p := mul_nonneg hc.κ0 (Nat.cast_nonneg _)
  linarith

/-- **A stop**: a value at most `α Γ^p` at a stop position `q` of mass `p`. -/
theorem ok_stop (hc : c.Good) {q : List ℕ} {y : AT} (hq : sub c.t q = some y)
    (hcls : QUY1Sharp.StopClass23 c.t c.ρ c.s c.θ q) {v : ℝ} (g : ℕ) {α : ℝ} {p : ℕ}
    (hm : y.mass = p) (hv0 : 0 ≤ v) (hv : v ≤ α * c.Γ ^ p) : OK c q v g α p := by
  refine ⟨{q}, fun x hx => by rw [Finset.mem_singleton.1 hx]; exact List.prefix_refl q, ?_, ?_⟩
  · refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun x hx => ?_⟩
    · rw [Finset.mem_singleton.1 hx]; exact ⟨y, hq⟩
    · exact absurd ((Finset.mem_singleton.1 hx).trans (Finset.mem_singleton.1 hy).symm) hxy
    · rw [Finset.mem_singleton.1 hx]; exact hcls
  · have hW : wMass c.t {q} = p := by
      unfold wMass msub; rw [Finset.sum_singleton, hq]; exact hm
    rw [hW]
    have e : ((p : ℝ) - (p : ℕ) - c.κ * p) = -(c.κ * p) := by ring
    unfold RB
    rw [e]
    have h1 := one_le_eps_neg hc p
    have hB : 1 ≤ c.B ^ g := one_le_pow₀ hc.B1
    have hαΓ : 0 ≤ α * c.Γ ^ p := hv0.trans hv
    calc v ≤ α * c.Γ ^ p := hv
      _ = 1 * (α * c.Γ ^ p) * 1 := by ring
      _ ≤ c.B ^ g * (α * c.Γ ^ p) * c.ε ^ (-(c.κ * p)) := by gcongr
      _ = c.B ^ g * α * c.Γ ^ p * c.ε ^ (-(c.κ * p)) := by ring

/-- **A strong leaf**: a value at most `α Γ^p ε^{p − κ p}` needs no stop. -/
theorem ok_strong (hc : c.Good) (q : List ℕ) {v : ℝ} (g : ℕ) {α : ℝ} {p : ℕ}
    (hv0 : 0 ≤ v) (hv : v ≤ α * c.Γ ^ p * c.ε ^ ((p : ℝ) - c.κ * p)) : OK c q v g α p := by
  refine ⟨∅, fun x hx => absurd hx (Finset.notMem_empty x), ⟨fun x hx => absurd hx
    (Finset.notMem_empty x), fun x hx => absurd hx (Finset.notMem_empty x),
    fun x hx => absurd hx (Finset.notMem_empty x)⟩, ?_⟩
  have hW : wMass c.t ∅ = 0 := by unfold wMass; simp
  rw [hW]
  unfold RB
  have e : ((p : ℝ) - ((0 : ℕ) : ℝ) - c.κ * p) = (p : ℝ) - c.κ * p := by push_cast; ring
  rw [e]
  have hB : 1 ≤ c.B ^ g := one_le_pow₀ hc.B1
  have h0 : 0 ≤ α * c.Γ ^ p * c.ε ^ ((p : ℝ) - c.κ * p) := hv0.trans hv
  calc v ≤ α * c.Γ ^ p * c.ε ^ ((p : ℝ) - c.κ * p) := hv
    _ = 1 * (α * c.Γ ^ p * c.ε ^ ((p : ℝ) - c.κ * p)) := by ring
    _ ≤ c.B ^ g * (α * c.Γ ^ p * c.ε ^ ((p : ℝ) - c.κ * p)) := by gcongr
    _ = c.B ^ g * α * c.Γ ^ p * c.ε ^ ((p : ℝ) - c.κ * p) := by ring

/-- `ε^p ≤ ε^{p − κ p}` (`ε ≤ 1`, `κ ≥ 0`). -/
theorem eps_pow_le (hc : c.Good) (p : ℕ) : c.ε ^ p ≤ c.ε ^ ((p : ℝ) - c.κ * p) := by
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_ge hc.ε0 hc.ε1
  have : 0 ≤ c.κ * p := mul_nonneg hc.κ0 (Nat.cast_nonneg _)
  linarith

end QPBXTCWeightCore
