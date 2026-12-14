import imbrie.PXShellB
import imbrie.PXBridge
import imbrie.PXInvWeakA

/-! # PX · table lemma 6.41: the accepted shells of a short principal, `Σ M_t p_t`

Item `sum_acc_M_le` of the work order (section "Table lemmas").

**The frozen statement is not provable from its hypotheses.** (J10) bounds the registers
`N⁺(y,p)`, not the positive atoms: `WellFormed` constrains the weight `α` of a positive atom only
by `0 < α` (J0) and `‖d‖ ≤ α Γ^p` (J6), both monotone in `α`. Raising the weight of one connector
of an accepted shell keeps the state well formed and raises the left side without bound, while the
right side is unchanged. The missing link is the history clause "for every anchor and grade the
total weight of positive atoms is at most `N⁺`", taken here as the explicit hypothesis `hHist`.
The step `D_{k-1} Γ ≤ q_* ≤ θ_0` also needs `0 ≤ C_invt` (`hC`; it holds under `Params.Compat`,
where `C_invt ≥ Count.Cinvt K ≥ 15`): for `C_invt < 0`, `D_{k-1} ≥ exp(C_invt Λ)`, and
`D_{k-1} Γ` is not controlled by `q_*`.

With these two hypotheses the bound holds with the frozen constants
`K_sh K_e C_ph² Ξ(θ_0) (1+n)^5 M_g` (`sum_acc_M_le'`). Route (spec 6.41): the accepted shells are
grouped by their connector list (`T2e`: at most `K_e (q+1)²` per list); acceptance places the
anchor of each connector within `⌊C_ph q⌋` of the anchor of `g` (both lie in the interval
`I(Σ_t)` of at most `C_ph q` sites); per anchor and grade the connector weights are at most
`N⁺ ≤ D_{k-1}^p` (`hHist`, (J10)); the double series is `Ξ`. -/

set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open Finset

namespace PX

open ImbrieModel

namespace TableAcc

/-! ### Sites -/

theorem interval_span {L : ℕ} {S : Finset (Fin L)} (hS : PKOutputs.IsInterval S) {a b : Fin L}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) : b.val - a.val + 1 ≤ S.card := by
  have hsub : Finset.Icc a b ⊆ S := fun z hz => by
    rw [Finset.mem_Icc] at hz; exact hS a b z ha hb hz.1 hz.2
  have := Finset.card_le_card hsub
  rw [Fin.card_Icc] at this
  have := Fin.le_def.1 hab
  omega

/-- The sites within `m` of `y`. -/
def win {L : ℕ} (y : Fin L) (m : ℕ) : Finset (Fin L) :=
  univ.filter fun z : Fin L => z.val ≤ y.val + m ∧ y.val ≤ z.val + m

theorem card_win_le {L : ℕ} (y : Fin L) (m : ℕ) : (win y m).card ≤ 2 * m + 1 := by
  have : (win y m).card ≤ (range (2 * m + 1)).card := by
    apply card_le_card_of_injOn (fun z : Fin L => z.val + m - y.val)
    · intro z hz
      simp only [win, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz
      simp only [coe_range, Set.mem_Iio]; omega
    · intro a ha b hb hab
      simp only [win, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      simp only at hab
      exact Fin.ext (by omega)
  simpa using this

theorem mem_win_of {L : ℕ} {S : Finset (Fin L)} (hS : PKOutputs.IsInterval S) {y x : Fin L}
    (hy : y ∈ S) (hx : x ∈ S) {R : ℝ} (hR : (S.card : ℝ) ≤ R) : x ∈ win y ⌊R⌋₊ := by
  have key : ∀ a b : Fin L, a ∈ S → b ∈ S → a ≤ b → b.val ≤ a.val + ⌊R⌋₊ := by
    intro a b ha hb hab
    have h1 := interval_span hS ha hb hab
    have h2 : ((b.val - a.val : ℕ) : ℝ) ≤ R := by
      have : ((b.val - a.val + 1 : ℕ) : ℝ) ≤ S.card := by exact_mod_cast h1
      push_cast at this; linarith
    have h3 : b.val - a.val ≤ ⌊R⌋₊ := Nat.le_floor h2
    omega
  simp only [win, mem_filter, mem_univ, true_and]
  rcases le_total y x with h | h
  · exact ⟨key y x hy hx h, by omega⟩
  · exact ⟨by omega, key x y hx hy h⟩

theorem card_win_real {L : ℕ} (y : Fin L) {R : ℝ} (hR : 0 ≤ R) :
    ((win y ⌊R⌋₊).card : ℝ) ≤ 2 * R + 1 := by
  have h1 : ((win y ⌊R⌋₊).card : ℝ) ≤ 2 * (⌊R⌋₊ : ℝ) + 1 := by exact_mod_cast card_win_le y _
  have h2 : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR
  linarith


/-! ### Numerics -/

theorem num0 {C : ℝ} (hC : 3 ≤ C) {x : ℝ} (hx : 0 ≤ x) : (x + 1) ^ 2 * x ≤ C ^ 2 * (1 + x) ^ 5 := by
  have h1 : (1 : ℝ) ≤ 1 + x := by linarith
  have h2 : (x + 1) ^ 2 * x ≤ (1 + x) ^ 3 := by
    have : (x + 1) ^ 2 * x ≤ (x + 1) ^ 2 * (x + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc _ ≤ (x + 1) ^ 2 * (x + 1) := this
      _ = (1 + x) ^ 3 := by ring
  have h3 : (1 + x) ^ 3 ≤ (1 + x) ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
  have h4 : (1 : ℝ) ≤ C ^ 2 := by nlinarith
  have h5 : (0 : ℝ) ≤ (1 + x) ^ 5 := by positivity
  nlinarith

theorem num1 {C : ℝ} (hC : 3 ≤ C) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y + 1) ^ 2 * (x + y) * (2 * C * (x + y) + 1) ≤ C ^ 2 * (1 + x) ^ 5 * (1 + y) ^ 5 := by
  set a : ℝ := x + y with ha
  have ha0 : 0 ≤ a := by linarith
  have hX : a + 1 ≤ (1 + x) * (1 + y) := by nlinarith
  have hX1 : 1 ≤ (1 + x) * (1 + y) := by nlinarith
  have e1 : 2 * C * a + 1 ≤ 2 * C * (a + 1) := by nlinarith
  have s1 : (a + 1) ^ 2 * a * (2 * C * a + 1) ≤ (a + 1) ^ 2 * (a + 1) * (2 * C * (a + 1)) := by
    apply mul_le_mul _ e1 (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have s2 : 2 * C * (a + 1) ^ 4 ≤ C ^ 2 * (a + 1) ^ 4 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith
  have s3 : (a + 1) ^ 4 ≤ ((1 + x) * (1 + y)) ^ 4 := pow_le_pow_left₀ (by linarith) hX 4
  have s4 : ((1 + x) * (1 + y)) ^ 4 ≤ ((1 + x) * (1 + y)) ^ 5 := pow_le_pow_right₀ hX1 (by norm_num)
  have hC2 : 0 ≤ C ^ 2 := by positivity
  calc (a + 1) ^ 2 * a * (2 * C * a + 1) ≤ (a + 1) ^ 2 * (a + 1) * (2 * C * (a + 1)) := s1
    _ = 2 * C * (a + 1) ^ 4 := by ring
    _ ≤ C ^ 2 * (a + 1) ^ 4 := s2
    _ ≤ C ^ 2 * ((1 + x) * (1 + y)) ^ 5 :=
        mul_le_mul_of_nonneg_left (s3.trans s4) hC2
    _ = C ^ 2 * (1 + x) ^ 5 * (1 + y) ^ 5 := by ring

theorem num2 {C : ℝ} (hC : 3 ≤ C) {x y : ℝ} (hx : 1 ≤ x) (hy : 2 ≤ y) :
    (x + y + 1) ^ 2 * (x + y) * (2 * C * (x + y) + 1) ^ 2 ≤ C ^ 2 * (1 + x) ^ 5 * (1 + y) ^ 5 := by
  set a : ℝ := x + y with ha
  have ha0 : 0 ≤ a := by linarith
  have hX : 3 * (a + 1) ≤ 2 * ((1 + x) * (1 + y)) := by rw [ha]; nlinarith
  have e1 : 2 * C * a + 1 ≤ 2 * C * (a + 1) := by nlinarith
  have e1' : (2 * C * a + 1) ^ 2 ≤ (2 * C * (a + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) e1 2
  have s1 : (a + 1) ^ 2 * a * (2 * C * a + 1) ^ 2 ≤ (a + 1) ^ 2 * (a + 1) * (2 * C * (a + 1)) ^ 2 := by
    apply mul_le_mul _ e1' (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e5 : (3 * (a + 1)) ^ 5 ≤ (2 * ((1 + x) * (1 + y))) ^ 5 :=
    pow_le_pow_left₀ (by positivity) hX 5
  have e6 : 4 * (a + 1) ^ 5 ≤ ((1 + x) * (1 + y)) ^ 5 := by
    have h0 : 0 ≤ (a + 1) ^ 5 := by positivity
    have : (3 * (a + 1)) ^ 5 = 243 * (a + 1) ^ 5 := by ring
    have : (2 * ((1 + x) * (1 + y))) ^ 5 = 32 * ((1 + x) * (1 + y)) ^ 5 := by ring
    linarith
  have hC2 : 0 ≤ C ^ 2 := by positivity
  calc (a + 1) ^ 2 * a * (2 * C * a + 1) ^ 2 ≤ (a + 1) ^ 2 * (a + 1) * (2 * C * (a + 1)) ^ 2 := s1
    _ = C ^ 2 * (4 * (a + 1) ^ 5) := by ring
    _ ≤ C ^ 2 * ((1 + x) * (1 + y)) ^ 5 := mul_le_mul_of_nonneg_left e6 hC2
    _ = C ^ 2 * (1 + x) ^ 5 * (1 + y) ^ 5 := by ring

/-- The summand of `Ξ`. -/
def u (θ : ℝ) (x : ℕ × ℕ) : ℝ := (1 + (x.1 : ℝ) + x.2) ^ 5 * θ ^ (x.1 + x.2)

theorem u_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (x : ℕ × ℕ) : 0 ≤ u θ x := by unfold u; positivity

theorem summable_u {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 64) : Summable (u θ) := by
  have hr : 32 * θ < 1 := by linarith
  have hg : Summable fun n : ℕ => (32 * θ) ^ n := summable_geometric_of_lt_one (by positivity) hr
  have hg2 : Summable fun j : ℕ × ℕ => (32 * θ) ^ j.1 * (32 * θ) ^ j.2 :=
    Summable.mul_of_nonneg hg hg (fun n => by positivity) (fun n => by positivity)
  exact Summable.of_nonneg_of_le (fun n => u_nonneg h0 n) (Count.Xi_term_le h0) hg2

/-- The three parts of the shell sum (no connector, one, two) are disjoint parts of `Ξ`. -/
theorem parts_le_Xi {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 64) {a : ℕ} (ha : 1 ≤ a) :
    u θ (0, 0) + ∑ p ∈ range a, (if p = 0 then 0 else u θ (p, 0)) +
      ∑ x ∈ range a ×ˢ range a, (if x.1 = 0 ∨ x.2 = 0 then 0 else u θ x) ≤ Params.Ξ θ := by
  have h0a : (0 : ℕ) ∈ range a := mem_range.2 ha
  have e0 : u θ (0, 0) = ∑ x ∈ range a ×ˢ range a, (if x = (0, 0) then u θ x else 0) := by
    rw [sum_ite_eq']; simp [h0a]
  have e1 : ∑ p ∈ range a, (if p = 0 then 0 else u θ (p, 0)) =
      ∑ x ∈ range a ×ˢ range a, (if x.2 = 0 ∧ x.1 ≠ 0 then u θ x else 0) := by
    rw [sum_product]
    apply sum_congr rfl
    intro p _
    have : ∀ x ∈ range a, (if (p, x).2 = 0 ∧ (p, x).1 ≠ 0 then u θ (p, x) else 0) =
        if x = 0 then (if p = 0 then 0 else u θ (p, 0)) else 0 := by
      intro x _
      by_cases hx : x = 0 <;> by_cases hp : p = 0 <;> simp [hx, hp]
    rw [sum_congr rfl this, sum_ite_eq']; simp [h0a]
  rw [e0, e1, ← sum_add_distrib, ← sum_add_distrib, Params.Ξ]
  calc _ ≤ ∑ x ∈ range a ×ˢ range a, u θ x := by
        apply sum_le_sum
        intro x _
        have hu := u_nonneg h0 x
        by_cases hx1 : x.1 = 0 <;> by_cases hx2 : x.2 = 0
        · have : x = (0, 0) := Prod.ext hx1 hx2
          simp [this]
        · have : x ≠ (0, 0) := fun e => hx2 (by rw [e])
          simp [this, hx1, hx2, hu]
        · have : x ≠ (0, 0) := fun e => hx1 (by rw [e])
          simp [this, hx1, hx2]
        · have : x ≠ (0, 0) := fun e => hx1 (by rw [e])
          simp [this, hx1, hx2]
    _ ≤ ∑' x, u θ x := (summable_u h0 h1).sum_le_tsum _ (fun x _ => u_nonneg h0 x)
    _ = _ := by unfold u; rfl

/-! ### Connector lists -/

/-- The anchor of a positive atom (`dflt` for the other kinds). -/
def anc {L n : ℕ} (d : Atom L n) (dflt : Fin L) : Fin L :=
  match d.kind with
  | .pos _ x _ _ => x
  | _ => dflt

/-- Grade `p_g + Σ p_C` of a connector list. -/
def lg {L : ℕ} (X : State L) (i : X.ord.idx) (cs : List X.aIdx) : ℕ :=
  (X.ord.entry i).grade + (cs.map fun j => (X.atom j).grade).sum

/-- `∏ α_C` of a connector list. -/
def lw {L : ℕ} (X : State L) (cs : List X.aIdx) : ℝ := (cs.map fun j => (X.atom j).weight).prod

/-- `M_t p_t` as a function of the connector list. -/
def fM {L : ℕ} (P : Params) (X : State L) (i : X.ord.idx) (cs : List X.aIdx) : ℝ :=
  P.Ksh * (X.ord.entry i).weight * lw X cs * P.Γ ^ lg X i cs * (lg X i cs : ℝ)

theorem tM_mul_tGrade {L : ℕ} (P : Params) (X : State L) (i : X.ord.idx) (t : ShellIx X.aIdx)
    (hc : ¬ Weak.Crowded P X i) :
    Weak.tM P X i t * Weak.tGrade P X i t = fM P X i t.conns := by
  unfold Weak.tM Weak.tWeight Weak.tGrade fM lg lw Params.M
  rw [Weak.reset_of_not_crowded P X hc, Nat.sub_self, pow_zero, mul_one]

theorem book_sub_foldr {L : ℕ} (X : State L) {cs : List X.aIdx} {j : X.aIdx} (hj : j ∈ cs) :
    (X.atom j).book ⊆ (cs.map fun j => (X.atom j).book).foldr (· ∪ ·) ∅ := by
  induction cs with
  | nil => simp at hj
  | cons k cs ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 hj with rfl | h
    · exact subset_union_left
    · exact (ih h).trans subset_union_right

end TableAcc

open TableAcc

variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

section Table
variable {X : State L} (θ0 : ℝ) (hP : P.Valid) (hS : P.Small θ0) (hω : AJGood.UnitBox ω)
  (hX : WellFormed P ω o X)
include hP hS hω hX

theorem TableAcc.conn_pos {i : X.ord.idx} {j : X.aIdx} (hj : j ∈ Weak.conn X i) :
    ∃ p x α I0, (X.atom j).kind = .pos p x α I0 := by
  simp only [Weak.conn, PV.Frame.conn, mem_filter, mem_univ, true_and] at hj
  exact hj.1

/-- Acceptance places every connector anchor in the window of `g`. -/
theorem TableAcc.anc_mem_win {i : X.ord.idx} (hi : i ∈ Weak.short P X) {t : ShellIx X.aIdx}
    (ht : t ∈ Weak.acc P X i) {j : X.aIdx} (hj : j ∈ t.conns) :
    anc (X.atom j) (X.ord.entry i).anchor ∈
      win (X.ord.entry i).anchor ⌊P.Cph * (lg X i t.conns : ℝ)⌋₊ := by
  obtain ⟨hsh, hac⟩ := mem_filter.1 ht
  have hB := (T2c P ω o hP hX hi hsh).1
  have hI := X.part.phys_interval hB
  have hy : (X.ord.entry i).anchor ∈ X.part.phys (Weak.tBook X i t) :=
    X.part.phys_mono subset_union_left (hX.j2.ord i).2.1
  obtain ⟨p, x, α, I0, hk⟩ := conn_pos P ω o θ0 hP hS hω hX (conns_mem hsh hj)
  have hx : x ∈ X.part.phys (Weak.tBook X i t) :=
    X.part.phys_mono ((book_sub_foldr X hj).trans subset_union_right) (hX.j2.pos j p x α I0 hk).2.1
  have ha : anc (X.atom j) (X.ord.entry i).anchor = x := by simp [anc, hk]
  rw [ha]
  have hle : Weak.tGrade P X i t ≤ lg X i t.conns := by
    have := Weak.reset_le_grade P X hP
      (WeakA.mem_selSet_of_mem_sel P (WeakA.mem_short_sel P hi)).1
    unfold Weak.tGrade lg; omega
  have hac' : ((X.part.phys (Weak.tBook X i t)).card : ℝ) ≤ P.Cph * (lg X i t.conns : ℝ) :=
    le_trans hac (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by linarith [hP.Cph]))
  exact mem_win_of hI hy hx hac'

/-- Per anchor and grade, the connectors in a window weigh at most `|W| D^p`. -/
theorem TableAcc.win_weight (hHist : ∀ (y : Fin L) (p : ℕ),
      ∑ j ∈ univ.filter (fun j => ∃ α I0, (X.atom j).kind = .pos p y α I0), (X.atom j).weight ≤
        X.Npos y p)
    (i : X.ord.idx) (p : ℕ) (W : Finset (Fin L)) (A : Finset X.aIdx)
    (hA : ∀ j ∈ A, j ∈ Weak.conn X i ∧ (X.atom j).grade = p ∧
      anc (X.atom j) (X.ord.entry i).anchor ∈ W) :
    ∑ j ∈ A, (X.atom j).weight ≤ W.card * P.Dprev X.k ^ p := by
  have hw : ∀ j, 0 ≤ (X.atom j).weight := fun j => (WeakA.atom_weight_pos ω o hX.j0 j).le
  rw [← sum_fiberwise_of_maps_to (g := fun j => anc (X.atom j) (X.ord.entry i).anchor)
    (t := W) (fun j hj => (hA j hj).2.2)]
  calc _ ≤ ∑ z ∈ W, P.Dprev X.k ^ p := by
        apply sum_le_sum
        intro z _
        refine le_trans ?_ ((hHist z p).trans (hX.j10.Npos z p))
        apply sum_le_sum_of_subset_of_nonneg
        · intro j hj
          obtain ⟨hjA, hjz⟩ := mem_filter.1 hj
          obtain ⟨hc, hg, _⟩ := hA j hjA
          obtain ⟨p', x, α, I0, hk⟩ := conn_pos P ω o θ0 hP hS hω hX hc
          have hp : p' = p := by rw [← hg]; simp [Atom.grade, hk]
          have hx : x = z := by rw [← hjz]; simp [anc, hk]
          subst hp hx
          exact mem_filter.2 ⟨mem_univ _, α, I0, hk⟩
        · intro j _ _; exact hw j
    _ = W.card * P.Dprev X.k ^ p := by rw [sum_const, nsmul_eq_mul]

/-- `D_{k-1} Γ ≤ q_* ≤ θ_0` (needs `0 ≤ C_invt`). -/
theorem TableAcc.DΓ_le (hC : 0 ≤ P.Cinvt) :
    0 ≤ P.Dprev X.k * P.Γ ∧ P.Dprev X.k * P.Γ ≤ θ0 := by
  have hΓ : 0 < P.Γ := Real.rpow_pos_of_pos hP.ε_pos _
  have hD : 0 < P.Dprev X.k := by rw [Params.Dprev_eq_exp]; exact Real.exp_pos _
  refine ⟨by positivity, ?_⟩
  refine le_trans ?_ hS.q
  unfold Params.qstar
  exact mul_le_mul_of_nonneg_right (Params.Dprev_le_exp P hP hS.Λ_summable hC X.k) hΓ.le

/-- The part with one connector. -/
theorem TableAcc.piece1 (hC : 0 ≤ P.Cinvt) (hHist : ∀ (y : Fin L) (p : ℕ),
      ∑ j ∈ univ.filter (fun j => ∃ α I0, (X.atom j).kind = .pos p y α I0), (X.atom j).weight ≤
        X.Npos y p)
    (i : X.ord.idx) :
    ∑ j ∈ (Weak.conn X i).filter (fun j => anc (X.atom j) (X.ord.entry i).anchor ∈
        win (X.ord.entry i).anchor ⌊P.Cph * (lg X i [j] : ℝ)⌋₊),
      P.Ke * ((lg X i [j] : ℝ) + 1) ^ 2 * fM P X i [j] ≤
    P.Ksh * P.Ke * (X.ord.entry i).weight * P.Γ ^ (X.ord.entry i).grade *
      (P.Cph ^ 2 * (1 + ((X.ord.entry i).grade : ℝ)) ^ 5) *
      ∑ p ∈ range (P.a X.k), (if p = 0 then 0 else u θ0 (p, 0)) := by
  set n := (X.ord.entry i).grade with hn
  set y := (X.ord.entry i).anchor with hy
  set αg := (X.ord.entry i).weight with hαg
  set C1 := (Weak.conn X i).filter (fun j => anc (X.atom j) y ∈ win y ⌊P.Cph * (lg X i [j] : ℝ)⌋₊)
  have hΓ : 0 ≤ P.Γ := (Real.rpow_pos_of_pos hP.ε_pos _).le
  have hαg0 : 0 < αg := (hX.j0.ord i).2.2
  have hKsh : 0 ≤ P.Ksh := by linarith [hP.Ksh]
  have hKe : 0 ≤ P.Ke := by unfold Params.Ke; positivity
  have hCph : 3 ≤ P.Cph := hP.Cph
  have hθ0 : 0 ≤ θ0 := hS.θ_pos.le
  obtain ⟨hDΓ0, hDΓ⟩ := DΓ_le P ω o θ0 hP hS hω hX hC
  have hD0 : 0 ≤ P.Dprev X.k := by rw [Params.Dprev_eq_exp]; exact (Real.exp_pos _).le
  set KK := P.Ksh * P.Ke * αg * P.Γ ^ n with hKK
  have hKK0 : 0 ≤ KK := by positivity
  rw [mul_sum]
  rw [← sum_fiberwise_of_maps_to (g := fun j => (X.atom j).grade) (t := range (P.a X.k))
    (fun j hj => by
      obtain ⟨p, x, α, I0, hk⟩ := conn_pos P ω o θ0 hP hS hω hX (mem_filter.1 hj).1
      have := hX.j4.pos j p x α I0 hk
      simpa [Atom.grade, hk] using this)]
  apply sum_le_sum
  intro p _
  by_cases hp0 : p = 0
  · simp only [hp0, ↓reduceIte, mul_zero]
    apply le_of_eq
    apply sum_eq_zero
    intro j hj
    obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
    obtain ⟨p', x, α, I0, hk⟩ := conn_pos P ω o θ0 hP hS hω hX (mem_filter.1 hj1).1
    have h1 := (hX.j0.pos j p' x α I0 hk).1
    have : (X.atom j).grade = p' := by simp [Atom.grade, hk]
    omega
  simp only [hp0, ↓reduceIte]
  set W := win y ⌊P.Cph * ((n + p : ℕ) : ℝ)⌋₊ with hW
  set c : ℝ := P.Ke * (((n + p : ℕ) : ℝ) + 1) ^ 2 * (P.Ksh * αg * P.Γ ^ (n + p) * ((n + p : ℕ) : ℝ))
    with hc
  have hlg : ∀ j, (X.atom j).grade = p → lg X i [j] = n + p := by
    intro j hj; simp [lg, hj, hn]
  have e1 : ∑ j ∈ C1.filter (fun j => (X.atom j).grade = p),
      P.Ke * ((lg X i [j] : ℝ) + 1) ^ 2 * fM P X i [j] =
      c * ∑ j ∈ C1.filter (fun j => (X.atom j).grade = p), (X.atom j).weight := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hg := (mem_filter.1 hj).2
    unfold fM
    rw [hlg j hg]
    simp only [lw, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hc]
    ring
  have e2 : ∑ j ∈ C1.filter (fun j => (X.atom j).grade = p), (X.atom j).weight ≤
      W.card * P.Dprev X.k ^ p := by
    apply win_weight P ω o θ0 hP hS hω hX hHist i p W
    intro j hj
    obtain ⟨hj1, hg⟩ := mem_filter.1 hj
    obtain ⟨hjc, hjw⟩ := mem_filter.1 hj1
    refine ⟨hjc, hg, ?_⟩
    rw [hW, ← hlg j hg]; exact hjw
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hWc : (W.card : ℝ) ≤ 2 * P.Cph * ((n : ℝ) + p) + 1 := by
    have := card_win_real y (R := P.Cph * ((n + p : ℕ) : ℝ)) (by positivity)
    rw [hW]; push_cast at this ⊢; linarith
  have hpow : (P.Dprev X.k * P.Γ) ^ p ≤ θ0 ^ p := pow_le_pow_left₀ hDΓ0 hDΓ p
  have hnum := num1 hCph (Nat.cast_nonneg n) (Nat.cast_nonneg p)
  rw [e1]
  have eL : c * (W.card * P.Dprev X.k ^ p) = KK * ((((n : ℝ) + p + 1) ^ 2 * ((n : ℝ) + p)) *
      W.card * (P.Dprev X.k * P.Γ) ^ p) := by
    rw [hc, hKK, mul_pow, pow_add]; push_cast; ring
  have eR : KK * (P.Cph ^ 2 * (1 + (n : ℝ)) ^ 5) * u θ0 (p, 0) =
      KK * (P.Cph ^ 2 * (1 + (n : ℝ)) ^ 5 * (1 + (p : ℝ)) ^ 5 * θ0 ^ p) := by
    unfold u; simp only [Nat.cast_zero, add_zero]; ring
  calc c * ∑ j ∈ C1.filter (fun j => (X.atom j).grade = p), (X.atom j).weight
      ≤ c * (W.card * P.Dprev X.k ^ p) := mul_le_mul_of_nonneg_left e2 hc0
    _ = _ := eL
    _ ≤ KK * (P.Cph ^ 2 * (1 + (n : ℝ)) ^ 5 * (1 + (p : ℝ)) ^ 5 * θ0 ^ p) := by
        apply mul_le_mul_of_nonneg_left _ hKK0
        have hE : 0 ≤ ((n : ℝ) + p + 1) ^ 2 * ((n : ℝ) + p) := by positivity
        calc ((n : ℝ) + p + 1) ^ 2 * ((n : ℝ) + p) * W.card * (P.Dprev X.k * P.Γ) ^ p
            ≤ ((n : ℝ) + p + 1) ^ 2 * ((n : ℝ) + p) * (2 * P.Cph * ((n : ℝ) + p) + 1) * θ0 ^ p :=
              mul_le_mul (mul_le_mul_of_nonneg_left hWc hE) hpow (by positivity) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = _ := eR.symm

/-- The part with two connectors (ordered, possibly equal). -/
theorem TableAcc.piece2 (hC : 0 ≤ P.Cinvt) (hHist : ∀ (y : Fin L) (p : ℕ),
      ∑ j ∈ univ.filter (fun j => ∃ α I0, (X.atom j).kind = .pos p y α I0), (X.atom j).weight ≤
        X.Npos y p)
    (i : X.ord.idx) :
    ∑ jk ∈ (Weak.conn X i ×ˢ Weak.conn X i).filter (fun jk =>
        anc (X.atom jk.1) (X.ord.entry i).anchor ∈
          win (X.ord.entry i).anchor ⌊P.Cph * (lg X i [jk.1, jk.2] : ℝ)⌋₊ ∧
        anc (X.atom jk.2) (X.ord.entry i).anchor ∈
          win (X.ord.entry i).anchor ⌊P.Cph * (lg X i [jk.1, jk.2] : ℝ)⌋₊),
      P.Ke * ((lg X i [jk.1, jk.2] : ℝ) + 1) ^ 2 * fM P X i [jk.1, jk.2] ≤
    P.Ksh * P.Ke * (X.ord.entry i).weight * P.Γ ^ (X.ord.entry i).grade *
      (P.Cph ^ 2 * (1 + ((X.ord.entry i).grade : ℝ)) ^ 5) *
      ∑ x ∈ range (P.a X.k) ×ˢ range (P.a X.k), (if x.1 = 0 ∨ x.2 = 0 then 0 else u θ0 x) := by
  set n := (X.ord.entry i).grade with hn
  set y := (X.ord.entry i).anchor with hy
  set αg := (X.ord.entry i).weight with hαg
  set C2 := (Weak.conn X i ×ˢ Weak.conn X i).filter (fun jk =>
        anc (X.atom jk.1) y ∈ win y ⌊P.Cph * (lg X i [jk.1, jk.2] : ℝ)⌋₊ ∧
        anc (X.atom jk.2) y ∈ win y ⌊P.Cph * (lg X i [jk.1, jk.2] : ℝ)⌋₊) with hC2
  have hΓ : 0 ≤ P.Γ := (Real.rpow_pos_of_pos hP.ε_pos _).le
  have hαg0 : 0 < αg := (hX.j0.ord i).2.2
  have hKsh : 0 ≤ P.Ksh := by linarith [hP.Ksh]
  have hKe : 0 ≤ P.Ke := by unfold Params.Ke; positivity
  have hCph : 3 ≤ P.Cph := hP.Cph
  have hθ0 : 0 ≤ θ0 := hS.θ_pos.le
  have hn1 : 1 ≤ n := (hX.j0.ord i).2.1
  obtain ⟨hDΓ0, hDΓ⟩ := DΓ_le P ω o θ0 hP hS hω hX hC
  have hw : ∀ j, 0 ≤ (X.atom j).weight := fun j => (WeakA.atom_weight_pos ω o hX.j0 j).le
  set KK := P.Ksh * P.Ke * αg * P.Γ ^ n with hKK
  have hKK0 : 0 ≤ KK := by positivity
  have hgr : ∀ j ∈ Weak.conn X i, 1 ≤ (X.atom j).grade ∧ (X.atom j).grade < P.a X.k := by
    intro j hj
    obtain ⟨p, x, α, I0, hk⟩ := conn_pos P ω o θ0 hP hS hω hX hj
    have h1 := (hX.j0.pos j p x α I0 hk).1
    have h2 := hX.j4.pos j p x α I0 hk
    simp only [Atom.grade, hk]; exact ⟨h1, h2⟩
  rw [mul_sum]
  rw [← sum_fiberwise_of_maps_to (g := fun jk => ((X.atom jk.1).grade, (X.atom jk.2).grade))
    (t := range (P.a X.k) ×ˢ range (P.a X.k))
    (fun jk hjk => by
      obtain ⟨h1, h2⟩ := mem_product.1 (mem_filter.1 hjk).1
      exact mem_product.2 ⟨mem_range.2 (hgr _ h1).2, mem_range.2 (hgr _ h2).2⟩)]
  apply sum_le_sum
  rintro ⟨p₁, p₂⟩ _
  by_cases hp0 : p₁ = 0 ∨ p₂ = 0
  · simp only [hp0, ↓reduceIte, mul_zero]
    apply le_of_eq
    apply sum_eq_zero
    intro jk hjk
    obtain ⟨hj1, hj2⟩ := mem_filter.1 hjk
    obtain ⟨h1, h2⟩ := mem_product.1 (mem_filter.1 hj1).1
    simp only [Prod.mk.injEq] at hj2
    have := (hgr _ h1).1
    have := (hgr _ h2).1
    omega
  simp only [hp0, ↓reduceIte]
  set W := win y ⌊P.Cph * ((n + (p₁ + p₂) : ℕ) : ℝ)⌋₊ with hW
  set q : ℕ := n + (p₁ + p₂) with hq
  set c : ℝ := P.Ke * ((q : ℝ) + 1) ^ 2 * (P.Ksh * αg * P.Γ ^ q * (q : ℝ)) with hc
  set F := C2.filter (fun jk => ((X.atom jk.1).grade, (X.atom jk.2).grade) = (p₁, p₂)) with hF
  have hlg : ∀ jk ∈ F, lg X i [jk.1, jk.2] = q := by
    intro jk hjk
    have := (mem_filter.1 hjk).2
    simp only [Prod.mk.injEq] at this
    simp [lg, this.1, this.2, hq, hn]
  have e1 : ∑ jk ∈ F, P.Ke * ((lg X i [jk.1, jk.2] : ℝ) + 1) ^ 2 * fM P X i [jk.1, jk.2] =
      c * ∑ jk ∈ F, (X.atom jk.1).weight * (X.atom jk.2).weight := by
    rw [mul_sum]
    apply sum_congr rfl
    intro jk hjk
    unfold fM
    rw [hlg jk hjk]
    simp only [lw, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hc]
    ring
  set A₁ := (Weak.conn X i).filter (fun j => (X.atom j).grade = p₁ ∧ anc (X.atom j) y ∈ W)
  set A₂ := (Weak.conn X i).filter (fun j => (X.atom j).grade = p₂ ∧ anc (X.atom j) y ∈ W)
  have e2 : ∑ jk ∈ F, (X.atom jk.1).weight * (X.atom jk.2).weight ≤
      (∑ j ∈ A₁, (X.atom j).weight) * ∑ k ∈ A₂, (X.atom k).weight := by
    rw [sum_mul_sum, ← sum_product']
    apply sum_le_sum_of_subset_of_nonneg
    · intro jk hjk
      have hl := hlg jk hjk
      obtain ⟨hj1, hj2⟩ := mem_filter.1 hjk
      obtain ⟨hm, hw1, hw2⟩ := mem_filter.1 hj1
      obtain ⟨h1, h2⟩ := mem_product.1 hm
      simp only [Prod.mk.injEq] at hj2
      rw [hl] at hw1 hw2
      exact mem_product.2 ⟨mem_filter.2 ⟨h1, hj2.1, hw1⟩, mem_filter.2 ⟨h2, hj2.2, hw2⟩⟩
    · intro jk _ _; exact mul_nonneg (hw _) (hw _)
  have e3 : ∀ (pm : ℕ) (A : Finset X.aIdx), A = (Weak.conn X i).filter
      (fun j => (X.atom j).grade = pm ∧ anc (X.atom j) y ∈ W) →
      ∑ j ∈ A, (X.atom j).weight ≤ W.card * P.Dprev X.k ^ pm := by
    intro pm A hA
    apply win_weight P ω o θ0 hP hS hω hX hHist i pm W
    intro j hj
    rw [hA] at hj
    obtain ⟨hjc, hg, hjw⟩ := mem_filter.1 hj
    exact ⟨hjc, hg, hjw⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hWc : (W.card : ℝ) ≤ 2 * P.Cph * (q : ℝ) + 1 := by
    have := card_win_real y (R := P.Cph * ((n + (p₁ + p₂) : ℕ) : ℝ)) (by positivity)
    rw [hW, hq]; linarith
  have hW0 : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
  have hpow : (P.Dprev X.k * P.Γ) ^ (p₁ + p₂) ≤ θ0 ^ (p₁ + p₂) := pow_le_pow_left₀ hDΓ0 hDΓ _
  have hp1 : 1 ≤ p₁ := by omega
  have hp2 : 1 ≤ p₂ := by omega
  have hnum := num2 hCph (x := (n : ℝ)) (y := (p₁ : ℝ) + p₂) (by exact_mod_cast hn1)
    (by have : (1:ℝ) ≤ p₁ := by exact_mod_cast hp1
        have : (1:ℝ) ≤ p₂ := by exact_mod_cast hp2
        linarith)
  have hqr : (q : ℝ) = (n : ℝ) + ((p₁ : ℝ) + p₂) := by rw [hq]; push_cast; ring
  rw [e1]
  have hS1 := e3 p₁ A₁ rfl
  have hS2 := e3 p₂ A₂ rfl
  have hsum0 : 0 ≤ ∑ j ∈ A₁, (X.atom j).weight := sum_nonneg fun j _ => hw j
  have eL : c * ((W.card * P.Dprev X.k ^ p₁) * (W.card * P.Dprev X.k ^ p₂)) =
      KK * (((q : ℝ) + 1) ^ 2 * (q : ℝ) * (W.card : ℝ) ^ 2 * (P.Dprev X.k * P.Γ) ^ (p₁ + p₂)) := by
    rw [hc, hKK, mul_pow, hq, pow_add, pow_add, pow_add]; ring
  have eR : KK * (P.Cph ^ 2 * (1 + (n : ℝ)) ^ 5) * u θ0 (p₁, p₂) =
      KK * (P.Cph ^ 2 * (1 + (n : ℝ)) ^ 5 * (1 + ((p₁ : ℝ) + p₂)) ^ 5 * θ0 ^ (p₁ + p₂)) := by
    unfold u; ring
  calc c * ∑ jk ∈ F, (X.atom jk.1).weight * (X.atom jk.2).weight
      ≤ c * ((W.card * P.Dprev X.k ^ p₁) * (W.card * P.Dprev X.k ^ p₂)) := by
        apply mul_le_mul_of_nonneg_left _ hc0
        exact e2.trans (mul_le_mul hS1 hS2 (sum_nonneg fun j _ => hw j)
          (mul_nonneg hW0 (pow_nonneg (by rw [Params.Dprev_eq_exp]; exact (Real.exp_pos _).le) _)))
    _ = _ := eL
    _ ≤ KK * (P.Cph ^ 2 * (1 + (n : ℝ)) ^ 5 * (1 + ((p₁ : ℝ) + p₂)) ^ 5 * θ0 ^ (p₁ + p₂)) := by
        apply mul_le_mul_of_nonneg_left _ hKK0
        have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
        have hE : 0 ≤ ((q : ℝ) + 1) ^ 2 * (q : ℝ) := by positivity
        have hW2 : (W.card : ℝ) ^ 2 ≤ (2 * P.Cph * (q : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hW0 hWc 2
        calc ((q : ℝ) + 1) ^ 2 * (q : ℝ) * (W.card : ℝ) ^ 2 * (P.Dprev X.k * P.Γ) ^ (p₁ + p₂)
            ≤ ((q : ℝ) + 1) ^ 2 * (q : ℝ) * (2 * P.Cph * (q : ℝ) + 1) ^ 2 * θ0 ^ (p₁ + p₂) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hW2 hE) hpow (by positivity) (by positivity)
          _ ≤ _ := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              rw [hqr]; exact hnum
    _ = _ := eR.symm

/-- **6.41, the shell sum, with the history clause.** For a short selected `g` of grade `n`:
`Σ_{t ∈ Acc(g)} M_t p_t ≤ K_sh K_e C_ph² Ξ(θ_0) (1+n)^5 M_g`, given (`hHist`) that per anchor and
grade the positive atoms weigh at most `N⁺`, and `0 ≤ C_invt` (`hC`). -/
theorem sum_acc_M_le' (hC : 0 ≤ P.Cinvt) (hHist : ∀ (y : Fin L) (p : ℕ),
      ∑ j ∈ univ.filter (fun j => ∃ α I0, (X.atom j).kind = .pos p y α I0), (X.atom j).weight ≤
        X.Npos y p)
    {i : X.ord.idx} (hi : i ∈ Weak.short P X) (hc : ¬ Weak.Crowded P X i) :
    ∑ t ∈ Weak.acc P X i, Weak.tM P X i t * Weak.tGrade P X i t ≤
      P.Ksh * P.Ke * P.Cph ^ 2 * Params.Ξ θ0 * (1 + (X.ord.entry i).grade) ^ 5 *
        P.M (X.ord.entry i).weight (X.ord.entry i).grade := by
  set n := (X.ord.entry i).grade with hn
  set y := (X.ord.entry i).anchor with hy
  set αg := (X.ord.entry i).weight with hαg
  set C1 := (Weak.conn X i).filter (fun j => anc (X.atom j) y ∈
        win y ⌊P.Cph * (lg X i [j] : ℝ)⌋₊) with hC1
  set C2 := (Weak.conn X i ×ˢ Weak.conn X i).filter (fun jk =>
        anc (X.atom jk.1) y ∈ win y ⌊P.Cph * (lg X i [jk.1, jk.2] : ℝ)⌋₊ ∧
        anc (X.atom jk.2) y ∈ win y ⌊P.Cph * (lg X i [jk.1, jk.2] : ℝ)⌋₊) with hC2
  set S : Finset (List X.aIdx) :=
    insert [] (C1.image (fun j => [j]) ∪ C2.image (fun jk => [jk.1, jk.2])) with hSdef
  have hΓ : 0 ≤ P.Γ := (Real.rpow_pos_of_pos hP.ε_pos _).le
  have hαg0 : 0 < αg := (hX.j0.ord i).2.2
  have hKsh : 0 ≤ P.Ksh := by linarith [hP.Ksh]
  have hKe : 0 ≤ P.Ke := by unfold Params.Ke; positivity
  have hCph : 3 ≤ P.Cph := hP.Cph
  have hθ0 : 0 ≤ θ0 := hS.θ_pos.le
  have hw : ∀ j, 0 ≤ (X.atom j).weight := fun j => (WeakA.atom_weight_pos ω o hX.j0 j).le
  -- every accepted shell has its connector list in `S`
  have hmaps : ∀ t ∈ Weak.acc P X i, t.conns ∈ S := by
    intro t ht
    have hsh := (mem_filter.1 ht).1
    have hwin := fun j (hj : j ∈ t.conns) => anc_mem_win P ω o θ0 hP hS hω hX hi ht hj
    have hc := fun j (hj : j ∈ t.conns) => conns_mem hsh hj
    have one : ∀ j, t.conns = [j] → t.conns ∈ S := by
      intro j he
      rw [he]
      apply mem_insert_of_mem; apply mem_union_left
      refine mem_image.2 ⟨j, mem_filter.2 ⟨hc j (by simp [he]), ?_⟩, rfl⟩
      have := hwin j (by simp [he]); rw [he] at this; exact this
    have two : ∀ j k, t.conns = [j, k] → t.conns ∈ S := by
      intro j k he
      rw [he]
      apply mem_insert_of_mem; apply mem_union_right
      refine mem_image.2 ⟨(j, k), mem_filter.2 ⟨mem_product.2 ⟨hc j (by simp [he]),
        hc k (by simp [he])⟩, ?_, ?_⟩, rfl⟩
      · have := hwin j (by simp [he]); rw [he] at this; exact this
      · have := hwin k (by simp [he]); rw [he] at this; exact this
    cases t with
    | base => exact mem_insert_self _ _
    | oneL l j => exact one j rfl
    | oneR r j => exact one j rfl
    | mixD l r j => exact one j rfl
    | mixBC l r j k => exact two j k rfl
    | mixBE l r j k => exact two j k rfl
  have hfnn : ∀ cs, 0 ≤ fM P X i cs := by
    intro cs
    unfold fM lw
    have : 0 ≤ (cs.map fun j => (X.atom j).weight).prod := by
      apply List.prod_nonneg
      intro a ha
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
      exact hw j
    positivity
  set KK := P.Ksh * P.Ke * αg * P.Γ ^ n with hKK
  have hKK0 : 0 ≤ KK := by positivity
  set Q := P.Cph ^ 2 * (1 + (n : ℝ)) ^ 5 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have h1 := piece1 P ω o θ0 hP hS hω hX hC hHist i
  have h2 := piece2 P ω o θ0 hP hS hω hX hC hHist i
  have h0 : P.Ke * ((lg X i [] : ℝ) + 1) ^ 2 * fM P X i [] ≤ KK * Q * u θ0 (0, 0) := by
    have e : P.Ke * ((lg X i [] : ℝ) + 1) ^ 2 * fM P X i [] = KK * (((n : ℝ) + 1) ^ 2 * n) := by
      simp only [fM, lg, lw, List.map_nil, List.sum_nil, List.prod_nil, add_zero, hKK, hn]; ring
    rw [e, show u θ0 (0, 0) = 1 by simp [u], mul_one]
    exact mul_le_mul_of_nonneg_left (num0 hCph (Nat.cast_nonneg n)) hKK0
  have ha : 1 ≤ P.a X.k := by
    exact hP.one_le_a0.trans (hP.a_mono.monotone (Nat.zero_le X.k))
  have hXi := parts_le_Xi hθ0 (by linarith [hS.θ_le]) ha
  calc ∑ t ∈ Weak.acc P X i, Weak.tM P X i t * Weak.tGrade P X i t
      = ∑ t ∈ Weak.acc P X i, fM P X i t.conns :=
        sum_congr rfl fun t _ => tM_mul_tGrade P X i t hc
    _ = ∑ cs ∈ S, ∑ t ∈ (Weak.acc P X i).filter (fun t => t.conns = cs), fM P X i t.conns :=
        (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ cs ∈ S, P.Ke * ((lg X i cs : ℝ) + 1) ^ 2 * fM P X i cs := by
        apply sum_le_sum
        intro cs _
        rw [sum_congr rfl (fun t ht => by rw [(mem_filter.1 ht).2]), sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (hfnn cs)
        have hc1 : ((Weak.acc P X i).filter (fun t => t.conns = cs)).card ≤
            ((Weak.shells X i).filter (fun t => t.conns = cs)).card :=
          card_le_card (filter_subset_filter _ (filter_subset _ _))
        have hc2 := T2e P ω o hP hX hi cs
        calc (((Weak.acc P X i).filter (fun t => t.conns = cs)).card : ℝ)
            ≤ ((Weak.shells X i).filter (fun t => t.conns = cs)).card := by exact_mod_cast hc1
          _ ≤ _ := hc2
          _ = P.Ke * ((lg X i cs : ℝ) + 1) ^ 2 := by simp [lg]
    _ = P.Ke * ((lg X i [] : ℝ) + 1) ^ 2 * fM P X i [] +
          (∑ j ∈ C1, P.Ke * ((lg X i [j] : ℝ) + 1) ^ 2 * fM P X i [j] +
           ∑ jk ∈ C2, P.Ke * ((lg X i [jk.1, jk.2] : ℝ) + 1) ^ 2 * fM P X i [jk.1, jk.2]) := by
        rw [hSdef, sum_insert, sum_union, sum_image, sum_image]
        · intro a _ b _ hab; simpa [Prod.ext_iff] using hab
        · intro a _ b _ hab; simpa using hab
        · rw [disjoint_left]
          intro l h1 h2
          obtain ⟨j, _, rfl⟩ := mem_image.1 h1
          obtain ⟨jk, _, he⟩ := mem_image.1 h2
          simp at he
        · simp
    _ ≤ KK * Q * u θ0 (0, 0) +
          (KK * Q * ∑ p ∈ range (P.a X.k), (if p = 0 then 0 else u θ0 (p, 0)) +
           KK * Q * ∑ x ∈ range (P.a X.k) ×ˢ range (P.a X.k),
              (if x.1 = 0 ∨ x.2 = 0 then 0 else u θ0 x)) := by
        gcongr
    _ = KK * Q * (u θ0 (0, 0) + ∑ p ∈ range (P.a X.k), (if p = 0 then 0 else u θ0 (p, 0)) +
          ∑ x ∈ range (P.a X.k) ×ˢ range (P.a X.k),
              (if x.1 = 0 ∨ x.2 = 0 then 0 else u θ0 x)) := by ring
    _ ≤ KK * Q * Params.Ξ θ0 := mul_le_mul_of_nonneg_left hXi (mul_nonneg hKK0 hQ0)
    _ = _ := by rw [hKK, hQ]; unfold Params.M; ring

end Table

end PX
