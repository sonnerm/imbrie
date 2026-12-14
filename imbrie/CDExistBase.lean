import imbrie.CDMachine

/-! Tree, hull and arithmetic lemmas for the forest induction (`CDExist`). -/

noncomputable section
namespace ImbrieModel.CD
open Finset

namespace Tree
variable {κ : Type*} [DecidableEq κ]

/-- The frontier inputs of a tree: exposed tips and outermost births. -/
def frontier (t : Tree κ) : Finset (Tree κ) := t.frontierPlan.atoms

theorem ids_nonempty (t : Tree κ) : t.ids.Nonempty := by
  induction t with
  | tip t => simp [ids]
  | join a b ha _ => exact ha.mono (by simp [ids])
  | birth o t ht => exact ht

theorem frontier_shape (t : Tree κ) :
    ∀ f ∈ t.frontier, (∃ tp, f = .tip tp) ∨ (∃ o u, f = .birth o u) := by
  induction t with
  | tip tp => simp [frontier, Tree.frontierPlan, Plan.atoms]
  | join a b ha hb =>
    intro f hf
    simp only [frontier, Tree.frontierPlan, Plan.atoms, mem_union] at hf
    rcases hf with h | h
    · exact ha f h
    · exact hb f h
  | birth o u _ => simp [frontier, Tree.frontierPlan, Plan.atoms]


theorem frontier_obj (t : Tree κ) : ∀ f ∈ t.frontier, t.obj.Represents f.obj := by
  intro f hf
  have h := t.frontierPlan.eval_represents Tree.obj f hf
  rwa [frontier_eval] at h

theorem frontier_ids (t : Tree κ) : ∀ f ∈ t.frontier, f.ids ⊆ t.ids := by
  induction t with
  | tip tp =>
    intro f hf
    simp only [frontier, Tree.frontierPlan, Plan.atoms, mem_singleton] at hf
    subst hf; exact subset_rfl
  | join a b ha hb =>
    intro f hf
    simp only [frontier, Tree.frontierPlan, Plan.atoms, mem_union] at hf
    rcases hf with h | h
    · exact (ha f h).trans (by simp [ids])
    · exact (hb f h).trans (by simp [ids])
  | birth o u _ =>
    intro f hf
    simp only [frontier, Tree.frontierPlan, Plan.atoms, mem_singleton] at hf
    subst hf; exact subset_rfl

theorem Valid.frontier_valid {g : Geometry} {t : Tree κ} (h : t.Valid g) :
    ∀ f ∈ t.frontier, f.Valid g := by
  induction t with
  | tip tp =>
    intro f hf
    simp only [frontier, Tree.frontierPlan, Plan.atoms, mem_singleton] at hf
    subst hf; exact h
  | join a b ha hb =>
    cases h with
    | join l r _ _ =>
      intro f hf
      simp only [frontier, Tree.frontierPlan, Plan.atoms, mem_union] at hf
      rcases hf with h | h
      · exact ha l f h
      · exact hb r f h
  | birth o u _ =>
    intro f hf
    simp only [frontier, Tree.frontierPlan, Plan.atoms, mem_singleton] at hf
    subst hf; exact h

theorem Valid.frontier_disjoint {g : Geometry} {t : Tree κ} (h : t.Valid g) :
    ∀ f ∈ t.frontier, ∀ f' ∈ t.frontier, f ≠ f' → Disjoint f.ids f'.ids := by
  induction t with
  | tip tp =>
    intro f hf f' hf' ne
    simp only [frontier, Tree.frontierPlan, Plan.atoms, mem_singleton] at hf hf'
    exact absurd (hf.trans hf'.symm) ne
  | join a b ha hb =>
    cases h with
    | join l r dj _ =>
      intro f hf f' hf' ne
      have hfa : ∀ f ∈ a.frontier, f.ids ⊆ a.ids := frontier_ids a
      have hfb : ∀ f ∈ b.frontier, f.ids ⊆ b.ids := frontier_ids b
      simp only [frontier, Tree.frontierPlan, Plan.atoms, mem_union] at hf hf'
      rcases hf with h | h <;> rcases hf' with h' | h'
      · exact ha l f h f' h' ne
      · exact dj.mono (hfa f h) (hfb f' h')
      · exact (dj.mono (hfa f' h') (hfb f h)).symm
      · exact hb r f h f' h' ne
  | birth o u _ =>
    intro f hf f' hf' ne
    simp only [frontier, Tree.frontierPlan, Plan.atoms, mem_singleton] at hf hf'
    exact absurd (hf.trans hf'.symm) ne

theorem frontier_allTips {q : Tip κ → Prop} {t : Tree κ} (h : AllTips q t) :
    ∀ f ∈ t.frontier, AllTips q f := by
  induction t with
  | tip tp =>
    intro f hf
    simp only [frontier, Tree.frontierPlan, Plan.atoms, mem_singleton] at hf
    subst hf; exact h
  | join a b ha hb =>
    intro f hf
    simp only [frontier, Tree.frontierPlan, Plan.atoms, mem_union] at hf
    rcases hf with h' | h'
    · exact ha h.1 f h'
    · exact hb h.2 f h'
  | birth o u _ =>
    intro f hf
    simp only [frontier, Tree.frontierPlan, Plan.atoms, mem_singleton] at hf
    subst hf; exact h

/-- A waiting frontier input of a valid tree is a tip. -/
theorem Valid.frontier_wait_tip {g : Geometry} {t : Tree κ} (h : t.Valid g) :
    ∀ f ∈ t.frontier, f.obj.wait = true → ∃ tp, f = .tip tp := by
  induction t with
  | tip tp =>
    intro f hf _
    simp only [frontier, Tree.frontierPlan, Plan.atoms, mem_singleton] at hf
    exact ⟨tp, hf⟩
  | join a b ha hb =>
    cases h with
    | join l r _ _ =>
      intro f hf w
      simp only [frontier, Tree.frontierPlan, Plan.atoms, mem_union] at hf
      rcases hf with h | h
      · exact ha l f h w
      · exact hb r f h w
  | birth o u _ =>
    cases h with
    | birth _ _ proc =>
      intro f hf w
      simp only [frontier, Tree.frontierPlan, Plan.atoms, mem_singleton] at hf
      subst hf
      simp [obj, proc] at w

theorem frontier_tip (tp : Tip κ) : (Tree.tip tp).frontier = {.tip tp} := rfl

theorem frontier_birth (o : Object) (u : Tree κ) : (Tree.birth o u).frontier = {.birth o u} := rfl

theorem allTips_mono {q q' : Tip κ → Prop} (hq : ∀ tp, q tp → q' tp) {t : Tree κ}
    (h : AllTips q t) : AllTips q' t := by
  have _ := (inferInstance : DecidableEq κ)
  induction t with
  | tip tp => exact hq tp h
  | join a b ha hb => exact ⟨ha h.1, hb h.2⟩
  | birth o u ih => exact ih h

theorem Built.ids {B : Set (Tree κ)} {t : Tree κ} (h : Built B t) :
    ∀ x ∈ t.ids, ∃ b ∈ B, x ∈ b.ids := by
  induction h with
  | base hb => exact fun x hx => ⟨_, hb, hx⟩
  | join _ _ ha hb =>
    intro x hx
    simp only [Tree.ids, mem_union] at hx
    rcases hx with h | h
    · exact ha x h
    · exact hb x h

theorem Built.allTips {B : Set (Tree κ)} {q : Tip κ → Prop} {t : Tree κ} (h : Built B t)
    (hB : ∀ b ∈ B, AllTips q b) : AllTips q t := by
  have _ := (inferInstance : DecidableEq κ)
  induction h with
  | base hb' => exact hB _ hb'
  | join _ _ ha hb => exact ⟨ha, hb⟩

theorem Built.frontier {B : Set (Tree κ)} {t : Tree κ} (h : Built B t) :
    ∀ f ∈ t.frontier, ∃ b ∈ B, f ∈ b.frontier := by
  induction h with
  | base hb => exact fun f hf => ⟨_, hb, hf⟩
  | join _ _ ha hb =>
    intro f hf
    simp only [Tree.frontier, Tree.frontierPlan, Plan.atoms, mem_union] at hf
    rcases hf with h | h
    · exact ha f h
    · exact hb f h

end Tree

/-! ## Hulls of finite families of objects -/

/-- The waiting hull of a family with requirement `b`. -/
def hullOf (s : Finset Object) (b : ℕ) : Object :=
  if h : s.Nonempty then
    ⟨s.inf' h Object.lo, s.sup' h Object.hi, by
      obtain ⟨x, hx⟩ := h
      exact (inf'_le Object.lo hx).trans (x.ordered.trans (le_sup' Object.hi hx)), b, true⟩
  else ⟨0, 0, le_rfl, b, true⟩

@[simp] theorem hullOf_wait (s : Finset Object) (b : ℕ) : (hullOf s b).wait = true := by
  unfold hullOf; split <;> rfl

@[simp] theorem hullOf_req (s : Finset Object) (b : ℕ) : (hullOf s b).req = b := by
  unfold hullOf; split <;> rfl

theorem hullOf_covers {s : Finset Object} {x : Object} (hx : x ∈ s) {b : ℕ} (hb : x.req ≤ b) :
    (hullOf s b).Represents x := by
  have hs : s.Nonempty := ⟨x, hx⟩
  have h1 := inf'_le Object.lo hx
  have h2 := le_sup' Object.hi hx
  unfold hullOf
  simp only [hs, ↓reduceDIte]
  refine ⟨h1, h2, ?_, fun h => absurd h (by simp)⟩
  simp only [Object.mass, Object.len]
  omega

theorem covers_hullOf {s : Finset Object} (hs : s.Nonempty) {b : ℕ} {d : Object}
    (wd : d.wait = true) (hb : b ≤ d.mass) (inside : ∀ x ∈ s, d.Represents x) :
    d.Represents (hullOf s b) := by
  have hlo : d.lo ≤ s.inf' hs Object.lo := le_inf' hs _ (fun y hy => (inside y hy).lo)
  have hhi : s.sup' hs Object.hi ≤ d.hi := sup'_le hs _ (fun y hy => (inside y hy).hi)
  unfold hullOf
  simp only [hs, ↓reduceDIte]
  refine ⟨hlo, hhi, ?_, fun h => absurd h (by simp [wd])⟩
  simp only [Object.mass, Object.len] at hb ⊢
  omega

theorem hullOf_halo {s : Finset Object} (hs : s.Nonempty) {b : ℕ} {e : Key} {r : ℝ}
    (h : ∀ x ∈ s, InHalo x e r) : InHalo (hullOf s b) e r := by
  unfold hullOf
  simp only [hs, ↓reduceDIte]
  obtain ⟨y, hy, hye⟩ := Finset.exists_mem_eq_inf' hs Object.lo
  obtain ⟨z, hz, hze⟩ := Finset.exists_mem_eq_sup' hs Object.hi
  simp only [InHalo]
  rw [hye, hze]
  exact ⟨(h y hy).1, (h z hz).2⟩

/-! ## Arithmetic of the constants -/

namespace Params
variable (M : Params)

theorem one_le_qp : 1 ≤ M.qp := by
  have h1 : (M.a 0 : ℝ) < M.a 1 := by exact_mod_cast M.mono (Nat.zero_lt_one)
  have h2 := M.hi_ratio 0
  have h0 : (1 : ℝ) ≤ M.a 0 := by exact_mod_cast M.a0
  by_contra hq
  have hlt := mul_lt_mul_of_pos_right (not_le.mp hq) (by linarith : (0 : ℝ) < M.a 0)
  linarith

theorem H_nonneg : 0 ≤ M.H := by
  linarith [M.hd, M.hHd]

/-- The coalescence test at scale `a n` reaches every pair within `(d + 2H) a n` whose
masses are at least `a n / q_+`. -/
theorem reach (n : ℕ) {m : ℝ} (hm : 1 ≤ m) (ha : (M.a n : ℝ) ≤ M.qp * m) :
    (M.d + 2 * M.H) * M.a n < M.A * m ^ M.p := by
  have hqp := M.one_le_qp
  have han : (1 : ℝ) ≤ M.a n := by exact_mod_cast M.a0.trans (M.mono.monotone (Nat.zero_le n))
  have hqpos : 0 < M.qp := by linarith
  have hmp : (M.a n : ℝ) / M.qp ≤ m := div_le_of_le_mul₀ hqpos.le (zero_le_one.trans hm) (by linarith)
  have hpos : 0 < (M.a n : ℝ) / M.qp := div_pos (by linarith) hqpos
  have h1 : ((M.a n : ℝ) / M.qp) ^ M.p ≤ m ^ M.p :=
    Real.rpow_le_rpow hpos.le hmp (by linarith [M.hp])
  have h2 : ((M.a n : ℝ) / M.qp) ^ M.p = (M.a n : ℝ) ^ M.p / M.qp ^ M.p :=
    Real.div_rpow (by linarith) hqpos.le _
  have h3 : (M.a n : ℝ) ≤ (M.a n : ℝ) ^ M.p := by
    calc (M.a n : ℝ) = (M.a n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (M.a n : ℝ) ^ M.p := Real.rpow_le_rpow_of_exponent_le han M.hp.le
  have hqpp : 0 < M.qp ^ M.p := Real.rpow_pos_of_pos hqpos _
  have hq0 : 0 < M.A / M.qp ^ M.p := by linarith [M.hG, M.hd, M.hHd, M.hAq]
  have hApos : 0 < M.A := (div_pos_iff_of_pos_right hqpp).mp hq0
  calc (M.d + 2 * M.H) * M.a n ≤ (2 * M.H + 3 * M.d + 2 * M.G + 20) * M.a n :=
        mul_le_mul_of_nonneg_right (by linarith [M.hG, M.hd, M.hHd]) (by linarith)
    _ < (M.A / M.qp ^ M.p) * M.a n := mul_lt_mul_of_pos_right M.hAq (by linarith)
    _ = M.A * ((M.a n : ℝ) / M.qp ^ M.p) := by ring
    _ ≤ M.A * ((M.a n : ℝ) ^ M.p / M.qp ^ M.p) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 hqpp.le) hApos.le
    _ ≤ M.A * m ^ M.p := mul_le_mul_of_nonneg_left (h2 ▸ h1) hApos.le

theorem halo_step {j n : ℕ} (hj : j < n) : (M.H + M.d) * M.a j ≤ M.H * M.a n := by
  have h1 : M.qm * M.a j ≤ M.a n := by
    have := M.lo_ratio j
    have h : (M.a (j + 1) : ℝ) ≤ M.a n := by exact_mod_cast M.mono.monotone (Nat.succ_le_of_lt hj)
    linarith
  have haj : (0 : ℝ) ≤ M.a j := Nat.cast_nonneg _
  have hH := M.H_nonneg
  have h2 : M.H * (M.qm * M.a j) ≤ M.H * M.a n := mul_le_mul_of_nonneg_left h1 hH
  have h3 : M.d * M.a j ≤ M.H * (M.qm - 1) * M.a j :=
    mul_le_mul_of_nonneg_right (by linarith [M.hHq, M.hG]) haj
  have h4 : (M.H + M.d) * M.a j = M.H * M.a j + M.d * M.a j := add_mul _ _ _
  have h5 : M.H * (M.qm - 1) * M.a j = M.H * (M.qm * M.a j) - M.H * M.a j := by
    rw [mul_sub, mul_one, sub_mul, mul_assoc]
  linarith

/-- An old piece in the halo of a box meeting a new box lies in the new halo. -/
theorem halo_transport {j n : ℕ} (hj : j < n) {o : Object} {e e' : Key}
    (ho : InHalo o e (M.H * M.a j)) (ke : KeyOK M j e)
    (meet : ¬ Disjoint (box e) (box e')) : InHalo o e' (M.H * M.a n) := by
  obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp meet
  simp only [box, Finset.mem_Icc] at hz1 hz2
  have a1 : (lo e : ℝ) ≤ z := by exact_mod_cast hz1.1
  have a2 : (z : ℝ) ≤ hi e := by exact_mod_cast hz1.2
  have a3 : (lo e' : ℝ) ≤ z := by exact_mod_cast hz2.1
  have a4 : (z : ℝ) ≤ hi e' := by exact_mod_cast hz2.2
  have sm := ke.small
  push_cast at sm
  have hs : M.H * M.a j + M.d * M.a j ≤ M.H * M.a n := by
    have := M.halo_step hj
    linarith [add_mul M.H M.d (M.a j : ℝ)]
  obtain ⟨h1, h2⟩ := ho
  constructor <;> linarith

theorem seed_halo {n : ℕ} {retained : Finset Key} {s : Key × Object}
    (hs : SeedOK M n retained s) : InHalo s.2 s.1 (M.H * M.a n) := by
  obtain ⟨hl, hr⟩ := hs.meets
  have hlen : (s.2.hi : ℝ) - s.2.lo + 1 ≤ s.2.len := by
    have : s.2.hi - s.2.lo + 1 ≤ (s.2.len : ℤ) := by unfold Object.len; omega
    exact_mod_cast this
  have hsm := hs.small
  have hr' : (lo s.1 : ℝ) ≤ s.2.hi := by exact_mod_cast hr
  have hl' : (s.2.lo : ℝ) ≤ hi s.1 := by exact_mod_cast hl
  have han : (0 : ℝ) ≤ M.a n := Nat.cast_nonneg _
  have hdH : M.d * M.a n ≤ M.H * M.a n := mul_le_mul_of_nonneg_right M.hHd han
  constructor <;> linarith

/-- Two objects in one halo have gap at most the box length plus twice the radius. -/
theorem gap_of_halo {x y : Object} {e : Key} {r : ℝ} (hx : InHalo x e r) (hy : InHalo y e r) :
    (x.gap y : ℝ) ≤ ((hi e - lo e + 1 : ℤ) : ℝ) + 2 * r := by
  have xo : (x.lo : ℝ) ≤ x.hi := by exact_mod_cast x.ordered
  have yo : (y.lo : ℝ) ≤ y.hi := by exact_mod_cast y.ordered
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  unfold Object.gap PR.gapI
  push_cast
  simp only [max_le_iff]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- A fresh hull in the halo of its owner has mass at most `κ a`. -/
theorem fresh_size {n : ℕ} {e : Key} (ke : KeyOK M n e) {o : Object}
    (ho : InHalo o e (M.H * M.a n)) (hreq : o.req = M.a (n + 1)) :
    (o.mass : ℝ) ≤ M.κ * M.a n := by
  obtain ⟨h1, h2⟩ := ho
  have sm := ke.small
  push_cast at sm
  have hl : ((o.len : ℕ) : ℤ) = o.hi - o.lo + 1 := by unfold Object.len; have := o.ordered; omega
  have hl' : ((o.len : ℕ) : ℝ) = (o.hi : ℝ) - o.lo + 1 := by exact_mod_cast hl
  have han : (0 : ℝ) ≤ M.a n := Nat.cast_nonneg _
  have hr : (o.req : ℝ) = M.a (n + 1) := by exact_mod_cast hreq
  have hr2 := M.hi_ratio n
  have hH := M.H_nonneg
  have hk1 : M.qp * M.a n ≤ M.κ * M.a n := mul_le_mul_of_nonneg_right M.hκq han
  have hk2 : M.d * M.a n + 2 * (M.H * M.a n) + 2 * M.a n ≤ M.κ * M.a n := by
    have h := mul_le_mul_of_nonneg_right M.hκH han
    rw [add_mul, add_mul, mul_assoc] at h
    exact h
  have hm : (o.mass : ℝ) = max (o.len : ℝ) (o.req : ℝ) := by simp [Object.mass]
  rw [hm]
  exact max_le (by linarith) (by linarith)

/-- Birth growth from the mass floor. -/
theorem birth_growth {k : ℕ} {x out : Object} (hx : M.a k < x.mass)
    (hlen : (out.len : ℝ) ≤ M.G * M.a (k + 1)) (htag : out.req = M.a (k + 1)) :
    (out.mass : ℝ) ≤ M.K * x.mass := by
  have han : (0 : ℝ) ≤ M.a (k + 1) := Nat.cast_nonneg _
  have hak : (0 : ℝ) ≤ M.a k := Nat.cast_nonneg _
  have hr : (out.req : ℝ) = M.a (k + 1) := by exact_mod_cast htag
  have hr2 := M.hi_ratio k
  have hx' : (M.a k : ℝ) < x.mass := by exact_mod_cast hx
  have hm : (out.mass : ℝ) = max (out.len : ℝ) (out.req : ℝ) := by simp [Object.mass]
  have hG := M.hG
  have hK := M.hK
  have e1 : M.G * M.a (k + 1) ≤ M.G * (M.qp * M.a k) :=
    mul_le_mul_of_nonneg_left hr2 (by linarith)
  have e2 : M.G * M.qp * M.a k ≤ M.K * M.a k := mul_le_mul_of_nonneg_right M.hKq hak
  have e3 : M.K * M.a k ≤ M.K * x.mass := mul_le_mul_of_nonneg_left hx'.le (by linarith)
  have e4 : (M.a (k + 1) : ℝ) ≤ M.G * M.a (k + 1) := le_mul_of_one_le_left han hG
  have e123 : M.G * M.a (k + 1) ≤ M.K * x.mass := by
    linarith [mul_assoc M.G M.qp (M.a k : ℝ)]
  rw [hm, hr]
  exact max_le (hlen.trans e123) (e4.trans e123)

theorem born_mass {n : ℕ} {out : Object} (hlen : (out.len : ℝ) ≤ M.G * M.a n)
    (htag : out.req = M.a n) : (out.mass : ℝ) ≤ M.G * M.a n := by
  have han : (0 : ℝ) ≤ M.a n := Nat.cast_nonneg _
  have hr : (out.req : ℝ) = M.a n := by exact_mod_cast htag
  have hm : (out.mass : ℝ) = max (out.len : ℝ) (out.req : ℝ) := by simp [Object.mass]
  rw [hm, hr]
  exact max_le hlen (le_mul_of_one_le_left han M.hG)

end Params
end ImbrieModel.CD
