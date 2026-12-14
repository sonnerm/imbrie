import imbrie.FHDefs
import imbrie.PPDefs

/-! # QPT1PriceCount · the local-history count of the Type I rows (package T1B, part (b))

Round QA, wave 2, package T1B of `QP_workorder.md`; log `QP_T1B_log.md`. Paper source:
`CP2_Event_Prices.md` (CP2-P) §3, (3.1)–(3.4).

The rows of the Type I event (CP2-P (2.3)) are keyed by the **set** of births of the witnessing
history whose guards meet the residual box `Q`, truncated before the principal's clock
(`locKey`). This file proves, from the admissibility clauses (A1)–(A5) of `FH.Adm` alone and the
schedule of `PP.RegParams`, that these sets range over an explicit finite family
`histKeys par Q t M` whose cardinality is `≤ 4^M · exp((|Q|+1)(G+1)^6 · 720/log(2)^6)`, with
`M ≤ |Q|/(A(1 − q^{1−p})) + (2G/A + 1) · q/(q − 1) · a_t`, `q = q₋`.

The counting device is not CP2-P's bit encoder but a Rankin (generating-function) bound over an
explicit universe of records (`rankin`), which counts SETS directly; the packing input is the
same-clock separation (A4) (`packing`), the anchors come from `S ∩ Q ≠ ∅` and `|S| ≤ ⌊G a⌋` (A5's
`glen`), the decay from the geometric schedule. No forest structure is needed: the per-clock
packing bound, summed with the weights `a_k^{1−p}`, already gives a total tag `O(|Q| + a)`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QPT1PriceCount

/-! ## Abstract counting -/

/-- **Rankin's bound.** The number of subsets of `U` of total weight `≤ M` is at most
`4^M ∏_{x∈U} (1 + 4^{−w x}) ≤ 4^M exp(Σ_{x∈U} 4^{−w x})`. -/
theorem rankin {α : Type*} (U : Finset α) (w : α → ℕ) (M : ℝ) :
    ((U.powerset.filter fun s => ((∑ x ∈ s, w x : ℕ) : ℝ) ≤ M).card : ℝ) ≤
      (4 : ℝ) ^ M * Real.exp (∑ x ∈ U, (1 / 4 : ℝ) ^ w x) := by
  have key : ∀ s ∈ U.powerset.filter (fun s => ((∑ x ∈ s, w x : ℕ) : ℝ) ≤ M),
      (1 : ℝ) ≤ (4 : ℝ) ^ M * ∏ x ∈ s, (1 / 4 : ℝ) ^ w x := by
    intro s hs
    have hM := (Finset.mem_filter.mp hs).2
    rw [Finset.prod_pow_eq_pow_sum]
    have : (1 / 4 : ℝ) ^ (∑ x ∈ s, w x) = (4 : ℝ) ^ (-((∑ x ∈ s, w x : ℕ) : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    rw [this, ← Real.rpow_add (by norm_num)]
    exact Real.one_le_rpow (by norm_num) (by linarith)
  calc ((U.powerset.filter fun s => ((∑ x ∈ s, w x : ℕ) : ℝ) ≤ M).card : ℝ)
      = ∑ s ∈ U.powerset.filter (fun s => ((∑ x ∈ s, w x : ℕ) : ℝ) ≤ M), (1 : ℝ) := by simp
    _ ≤ ∑ s ∈ U.powerset.filter (fun s => ((∑ x ∈ s, w x : ℕ) : ℝ) ≤ M),
          (4 : ℝ) ^ M * ∏ x ∈ s, (1 / 4 : ℝ) ^ w x := Finset.sum_le_sum key
    _ ≤ ∑ s ∈ U.powerset, (4 : ℝ) ^ M * ∏ x ∈ s, (1 / 4 : ℝ) ^ w x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
    _ = (4 : ℝ) ^ M * ∏ x ∈ U, (1 + (1 / 4 : ℝ) ^ w x) := by
        rw [← Finset.mul_sum, Finset.prod_one_add]
    _ ≤ (4 : ℝ) ^ M * Real.exp (∑ x ∈ U, (1 / 4 : ℝ) ^ w x) := by
        gcongr
        exact Real.prod_one_add_le_exp_sum U (fun _ => by positivity)

/-- **Packing on `ℤ`.** A finite set of integers in `[lo, hi]` with pairwise distances `≥ d` has
`|X| d ≤ max 0 (hi − lo + d)`. -/
theorem packing (d lo : ℤ) :
    ∀ (X : Finset ℤ) (hi : ℤ), (∀ x ∈ X, lo ≤ x ∧ x ≤ hi) →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → d ≤ |x - y|) → (X.card : ℤ) * d ≤ max 0 (hi - lo + d) := by
  intro X
  induction X using Finset.induction_on_max with
  | empty => intro hi _ _; simp
  | insert a X hlt ih =>
    intro hi hin hsep
    have haX : a ∉ X := fun h => lt_irrefl a (hlt a h)
    have ha := hin a (Finset.mem_insert_self a X)
    have hX : ∀ x ∈ X, lo ≤ x ∧ x ≤ a - d := by
      intro x hx
      refine ⟨(hin x (Finset.mem_insert_of_mem hx)).1, ?_⟩
      have h1 := hsep a (Finset.mem_insert_self a X) x (Finset.mem_insert_of_mem hx)
        (fun h => haX (h ▸ hx))
      have h2 := hlt x hx
      rw [abs_of_pos (by linarith)] at h1
      linarith
    have ih' := ih (a - d) hX (fun x hx y hy hxy =>
      hsep x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
    rw [Finset.card_insert_of_notMem haX]
    have : max 0 (a - d - lo + d) = a - lo := by
      rw [show a - d - lo + d = a - lo by ring]; exact max_eq_right (by linarith)
    rw [this] at ih'
    push_cast
    calc ((X.card : ℤ) + 1) * d = X.card * d + d := by ring
      _ ≤ a - lo + d := by linarith
      _ ≤ hi - lo + d := by linarith
      _ ≤ max 0 (hi - lo + d) := le_max_right _ _

/-- Distinct positive exponents: `Σ_{m∈s} 2^{−m} ≤ 1` when `0 ∉ s`. -/
theorem sum_half_pow_le_one (s : Finset ℕ) (h0 : 0 ∉ s) : ∑ m ∈ s, (1 / 2 : ℝ) ^ m ≤ 1 := by
  set N := s.sup id + 1
  have hsub : s ⊆ (Finset.range N).erase 0 := by
    intro m hm
    refine Finset.mem_erase.mpr ⟨fun h => h0 (h ▸ hm), Finset.mem_range.mpr ?_⟩
    have : m ≤ s.sup id := Finset.le_sup (f := id) hm
    omega
  calc ∑ m ∈ s, (1 / 2 : ℝ) ^ m ≤ ∑ m ∈ (Finset.range N).erase 0, (1 / 2 : ℝ) ^ m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m - 1 := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_range.mpr (by omega))]; simp
    _ ≤ 1 := by linarith [sum_geometric_two_le N]

/-- `m^6 4^{−m} ≤ (720/log(2)^6) 2^{−m}`. -/
theorem pow_six_quarter_le (m : ℕ) :
    (m : ℝ) ^ 6 * (1 / 4 : ℝ) ^ m ≤ 720 / Real.log 2 ^ 6 * (1 / 2 : ℝ) ^ m := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := Real.pow_div_factorial_le_exp (x := m * Real.log 2) (by positivity) 6
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)] at h1
  have h6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [h6, mul_pow, div_le_iff₀ (by norm_num)] at h1
  have h4 : (1 / 4 : ℝ) ^ m = (1 / 2) ^ m * (1 / 2) ^ m := by
    rw [← mul_pow]; norm_num
  have h2 : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by rw [← mul_pow]; norm_num
  rw [h4, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc (m : ℝ) ^ 6 * ((1 / 2) ^ m * (1 / 2) ^ m) * Real.log 2 ^ 6
      = ((m : ℝ) ^ 6 * Real.log 2 ^ 6) * (1 / 2) ^ m * (1 / 2) ^ m := by ring
    _ ≤ (2 ^ m * 720) * (1 / 2) ^ m * (1 / 2) ^ m := by gcongr
    _ = 720 * (1 / 2) ^ m := by rw [show (2 : ℝ) ^ m * 720 * (1 / 2) ^ m * (1 / 2) ^ m
          = 720 * (2 ^ m * (1 / 2) ^ m) * (1 / 2) ^ m by ring, h2]; ring

/-! ## Local histories and their keys -/

open PP PX.FH

/-- The code of a birth record: clock, anchor `S.lo`, and the five other endpoints relative to the
anchor. Injective (`code_injective`). -/
abbrev Code := ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

def code (r : BirthRec) : Code :=
  (r.k, r.S.lo, r.S.hi - r.S.lo, r.C.lo - r.S.lo, r.C.hi - r.S.lo, r.B.lo - r.S.lo, r.B.hi - r.S.lo)

theorem code_injective : Function.Injective code := by
  rintro ⟨k, ⟨c1, c2, hc⟩, ⟨b1, b2, hb⟩, ⟨s1, s2, hs⟩⟩ ⟨k', ⟨c1', c2', hc'⟩, ⟨b1', b2', hb'⟩,
    ⟨s1', s2', hs'⟩⟩ h
  simp only [code, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, h1, h2, h3, h4, h5⟩ := h
  have : s2 = s2' := by omega
  subst this
  have : c1 = c1' := by omega
  have : c2 = c2' := by omega
  have : b1 = b1' := by omega
  have : b2 = b2' := by omega
  subst_vars
  rfl

/-- **The history part of a row key** (CP2-P §2.1, `h`): the SET of births of `H` whose guard
meets `Q`, of clock `< t` (coded). -/
def locKey (Q : Iv) (t : ℕ) (H : Hist) : Finset Code :=
  ((H.restrict Q).before t).toFinset.image code

/-- `g_k = ⌊G a_k⌋` (`a_k = par.a (k+1)`), the guard length bound (A5) at clock `k`. -/
def gk (par : RegParams) (k : ℕ) : ℤ := (⌊par.G * (par.a (k + 1) : ℝ)⌋₊ : ℤ)

/-- The records of clock `k` with anchor in `[Q.lo − g_k, Q.hi]` and offsets in `[0, g_k]`. -/
def slice (par : RegParams) (Q : Iv) (k : ℕ) : Finset Code :=
  {k} ×ˢ (Icc (Q.lo - gk par k) Q.hi ×ˢ (Icc 0 (gk par k) ×ˢ (Icc 0 (gk par k) ×ˢ
    (Icc 0 (gk par k) ×ˢ (Icc 0 (gk par k) ×ˢ Icc 0 (gk par k))))))

/-- The universe of coded records of clock `< t`. -/
def univC (par : RegParams) (Q : Iv) (t : ℕ) : Finset Code := (range t).biUnion (slice par Q)

/-- The weight (tag) of a coded record: `a_k = par.a (k+1)`. -/
def wt (par : RegParams) (c : Code) : ℕ := par.a (c.1 + 1)

/-- The tag budget `Σ_{k<t} a_k ((|Q| + 2G a_k)/(A a_k^p) + 1)`, `|Q| := Q.hi − Q.lo`. -/
def budget (par : RegParams) (Q : Iv) (t : ℕ) : ℝ :=
  ∑ k ∈ range t, (par.a (k + 1) : ℝ) *
    ((((Q.hi - Q.lo : ℤ) : ℝ) + 2 * par.G * par.a (k + 1)) / (par.A * (par.a (k + 1) : ℝ) ^ par.p)
      + 1)

/-- **The finite family of history keys**: subsets of the universe within the tag budget. -/
def histKeys (par : RegParams) (Q : Iv) (t : ℕ) : Finset (Finset Code) :=
  (univC par Q t).powerset.filter fun s => ((∑ c ∈ s, wt par c : ℕ) : ℝ) ≤ budget par Q t

/-! ## Elementary facts on the parameters -/

theorem qp_pos (par : RegParams) : 0 < par.qp := by
  have h := par.hi_ratio 0
  have h0 : (0 : ℝ) < par.a 0 := by exact_mod_cast par.a_pos 0
  have h1 : (0 : ℝ) < par.a 1 := by exact_mod_cast par.a_pos 1
  exact pos_of_mul_pos_left (h1.trans_le h) h0.le

theorem G_pos (par : RegParams) : 0 < par.G := by
  have hq := qp_pos par
  have hK := par.K0_ge
  have hD := par.D0_gt
  have hC := par.C0_eq
  have hm : 0 < 1 - 1 / par.qm := by
    have := par.qm_gt
    rw [sub_pos, div_lt_one (by linarith)]; exact this
  have hs : (sCells : ℝ) = 3 := by norm_num [sCells]
  rw [hs] at hK hC
  have hC0 : 0 < par.C0 := by rw [hC]; linarith
  exact lt_of_lt_of_le (div_pos (by linarith) hm) par.G_ge

theorem A_pos (par : RegParams) : 0 < par.A := by
  have := par.A_gt; have := G_pos par; linarith

theorem a_ge_one (par : RegParams) (n : ℕ) : (1 : ℝ) ≤ par.a n := by
  exact_mod_cast par.a_pos n

/-! ## Membership: the key of an admissible history -/

theorem gap_comm' (I J : Iv) : I.gap J = J.gap I := by
  simp only [Iv.gap, max_comm I.lo J.lo, min_comm I.hi J.hi]

/-- Same-clock separation gives distinct anchors of `B` at distance `≥ sep + 2`. -/
theorem lo_dist_of_gap {B B' : Iv} {s : ℕ} (h : s < B.gap B') : (s : ℤ) + 1 ≤ |B.lo - B'.lo| := by
  have h' : (s : ℤ) < max 0 (max B.lo B'.lo - min B.hi B'.hi - 1) := Int.lt_toNat.mp h
  have hlt : (s : ℤ) < max B.lo B'.lo - min B.hi B'.hi - 1 :=
    (lt_max_iff.mp h').resolve_left (not_lt.mpr (Nat.cast_nonneg s))
  rcases le_total B.lo B'.lo with hl | hl
  · rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    rw [max_eq_right hl] at hlt
    have hmin : B.lo ≤ min B.hi B'.hi := le_min B.le (hl.trans B'.le)
    omega
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    rw [max_eq_left hl] at hlt
    have hmin : B'.lo ≤ min B.hi B'.hi := le_min (hl.trans B.le) B'.le
    omega

variable {par : RegParams} {guard : ℕ → Iv → Iv} {hard : ℕ → Iv → Bool} {H : Hist} {Q : Iv}
  {t : ℕ}

theorem mem_loc {r : BirthRec} (hr : r ∈ ((H.restrict Q).before t).toFinset) :
    r ∈ H ∧ r.S.Meets Q ∧ r.k < t := by
  simp only [List.mem_toFinset, Hist.before, Hist.restrict, List.mem_filter,
    decide_eq_true_eq] at hr
  exact ⟨hr.1.1, hr.1.2, hr.2⟩

/-- The geometry of one record of an admissible history: anchors and offsets. -/
theorem code_mem_slice (hA : Adm (FPar.ofReg par) guard hard CC.empty H) {r : BirthRec}
    (hr : r ∈ H) (hm : r.S.Meets Q) : code r ∈ slice par Q r.k := by
  have hok := hA.recs r hr
  have hCB := hok.CB
  have hBS := hok.BS
  have hgl := hok.glen
  have hS : r.S.hi - r.S.lo + 1 ≤ gk par r.k := by
    have : r.S.len ≤ ⌊par.G * (par.a (r.k + 1) : ℝ)⌋₊ := hgl
    unfold Iv.len at this
    unfold gk
    omega
  simp only [Iv.Sub, Iv.Meets] at hCB hBS hm
  have hCle := r.C.le; have hBle := r.B.le
  simp only [slice, code, mem_product, mem_singleton, mem_Icc, true_and]
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem locKey_subset (hA : Adm (FPar.ofReg par) guard hard CC.empty H) :
    locKey Q t H ⊆ univC par Q t := by
  intro c hc
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨hH, hm, hk⟩ := mem_loc hr
  exact Finset.mem_biUnion.mpr ⟨r.k, Finset.mem_range.mpr hk, code_mem_slice hA hH hm⟩

/-- Distinct records of one clock in an admissible history have quantum intervals at
`gap > sep` (A4), in either order. -/
theorem sep_of_mem (hA : Adm (FPar.ofReg par) guard hard CC.empty H) {r r' : BirthRec}
    (hr : r ∈ H) (hr' : r' ∈ H) (hne : r ≠ r') (hk : r.k = r'.k) :
    (FPar.ofReg par).sep ((FPar.ofReg par).a r.k) < r.B.gap r'.B := by
  have : Std.Symm fun (x y : BirthRec) => x.k = y.k →
      (FPar.ofReg par).sep ((FPar.ofReg par).a x.k) < x.B.gap y.B := by
    refine ⟨fun x y hxy hk' => ?_⟩
    rw [gap_comm', hk']
    exact hxy hk'.symm
  exact List.Pairwise.forall hA.sep hr hr' hne hk

/-- **Per-clock packing**: `card_k · (sep_k + 1) ≤ |Q| + 2g_k + sep_k + 1`. -/
theorem card_clock_le (hA : Adm (FPar.ofReg par) guard hard CC.empty H) (k : ℕ) :
    ((((H.restrict Q).before t).toFinset.filter fun r => r.k = k).card : ℤ) *
        ((⌊par.A * ((par.a (k + 1) : ℕ) : ℝ) ^ par.p⌋₊ : ℤ) + 1) ≤
      Q.hi - Q.lo + 2 * gk par k + ((⌊par.A * ((par.a (k + 1) : ℕ) : ℝ) ^ par.p⌋₊ : ℤ) + 1) := by
  set s := ((H.restrict Q).before t).toFinset.filter fun r => r.k = k
  set d : ℤ := (⌊par.A * ((par.a (k + 1) : ℕ) : ℝ) ^ par.p⌋₊ : ℤ) + 1
  have hinj : Set.InjOn (fun r : BirthRec => r.B.lo) s := by
    intro r hr r' hr' heq
    by_contra hne
    have hr1 := Finset.mem_filter.mp hr
    have hr1' := Finset.mem_filter.mp hr'
    have h := sep_of_mem hA (mem_loc hr1.1).1 (mem_loc hr1'.1).1 hne (hr1.2.trans hr1'.2.symm)
    have := lo_dist_of_gap h
    simp only at heq
    rw [heq, sub_self, abs_zero] at this
    omega
  have hcard := Finset.card_image_of_injOn hinj
  have hp := packing d (Q.lo - gk par k) (s.image fun r => r.B.lo) (Q.hi + gk par k) ?_ ?_
  · rw [hcard] at hp
    have hQ := Q.le
    have hg : 0 ≤ gk par k := by unfold gk; positivity
    have hd : 0 ≤ d := by positivity
    rw [max_eq_right (by linarith)] at hp
    linarith
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    have hr1 := Finset.mem_filter.mp hr
    obtain ⟨hH, hm, -⟩ := mem_loc hr1.1
    have := code_mem_slice hA hH hm
    simp only [slice, code, mem_product, mem_singleton, mem_Icc, true_and] at this
    rw [hr1.2] at this
    omega
  · intro x hx y hy hxy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hy
    have hr1 := Finset.mem_filter.mp hr
    have hr1' := Finset.mem_filter.mp hr'
    have hne : r ≠ r' := fun h => hxy (by rw [h])
    have h := sep_of_mem hA (mem_loc hr1.1).1 (mem_loc hr1'.1).1 hne (hr1.2.trans hr1'.2.symm)
    have := lo_dist_of_gap h
    simp only [FPar.ofReg] at this
    rw [hr1.2] at this
    exact this

/-- The per-clock tag bound in `ℝ`: `card_k · a_k ≤ a_k ((|Q| + 2G a_k)/(A a_k^p) + 1)`. -/
theorem card_clock_real (hA : Adm (FPar.ofReg par) guard hard CC.empty H) (k : ℕ) :
    ((((H.restrict Q).before t).toFinset.filter fun r => r.k = k).card : ℝ) * par.a (k + 1) ≤
      (par.a (k + 1) : ℝ) *
        ((((Q.hi - Q.lo : ℤ) : ℝ) + 2 * par.G * par.a (k + 1)) /
          (par.A * (par.a (k + 1) : ℝ) ^ par.p) + 1) := by
  have h := card_clock_le (Q := Q) (t := t) hA k
  set c := (((H.restrict Q).before t).toFinset.filter fun r => r.k = k).card
  set x : ℝ := par.A * ((par.a (k + 1) : ℕ) : ℝ) ^ par.p
  set n := ⌊x⌋₊
  have hb : (1 : ℝ) ≤ par.a (k + 1) := a_ge_one par _
  have hx : 0 < x := mul_pos (A_pos par) (Real.rpow_pos_of_pos (by linarith) _)
  have hd : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hG := (G_pos par).le
  have hg : ((gk par k : ℤ) : ℝ) ≤ par.G * par.a (k + 1) := by
    unfold gk; push_cast
    exact Nat.floor_le (mul_nonneg hG (by linarith))
  have hQ : (0 : ℝ) ≤ ((Q.hi - Q.lo : ℤ) : ℝ) := by have := Q.le; exact_mod_cast (by omega)
  have hR : (c : ℝ) * ((n : ℝ) + 1) ≤ ((Q.hi - Q.lo : ℤ) : ℝ) + 2 * (gk par k : ℝ) + ((n : ℝ) + 1) := by
    have := (Int.cast_le (R := ℝ)).mpr h
    push_cast at this ⊢
    linarith
  have hc : (c : ℝ) ≤ (((Q.hi - Q.lo : ℤ) : ℝ) + 2 * (gk par k : ℝ)) / ((n : ℝ) + 1) + 1 := by
    rw [div_add_one (by positivity), le_div_iff₀ (by positivity)]
    linarith
  have hc2 : (((Q.hi - Q.lo : ℤ) : ℝ) + 2 * (gk par k : ℝ)) / ((n : ℝ) + 1) ≤
      (((Q.hi - Q.lo : ℤ) : ℝ) + 2 * par.G * par.a (k + 1)) / x := by
    apply div_le_div₀ (add_nonneg hQ (by positivity)) (by linarith) hx hd.le
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- **The history key of an admissible history lies in the finite family** `histKeys`. -/
theorem locKey_mem (hA : Adm (FPar.ofReg par) guard hard CC.empty H) :
    locKey Q t H ∈ histKeys par Q t := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (locKey_subset hA), ?_⟩
  set s := ((H.restrict Q).before t).toFinset
  have h1 : (∑ c ∈ locKey Q t H, wt par c) = ∑ r ∈ s, par.a (r.k + 1) := by
    unfold locKey
    rw [Finset.sum_image (fun x _ y _ h => code_injective h)]
    rfl
  have h2 : (∑ r ∈ s, par.a (r.k + 1)) =
      ∑ k ∈ range t, ∑ r ∈ s.filter (fun r => r.k = k), par.a (r.k + 1) :=
    (Finset.sum_fiberwise_of_maps_to (fun r hr => Finset.mem_range.mpr (mem_loc hr).2.2) _).symm
  rw [h1, h2]
  push_cast
  unfold budget
  apply Finset.sum_le_sum
  intro k _
  have h3 : (∑ r ∈ s.filter (fun r => r.k = k), ((par.a (r.k + 1) : ℕ) : ℝ)) =
      ((s.filter fun r => r.k = k).card : ℝ) * par.a (k + 1) := by
    rw [Finset.sum_congr rfl (g := fun _ => ((par.a (k + 1) : ℕ) : ℝ)) (fun r hr => by
      rw [(Finset.mem_filter.mp hr).2]), Finset.sum_const, nsmul_eq_mul]
  rw [h3]
  exact card_clock_real hA k

/-! ## The cardinality of the family -/

theorem strictMono_a (par : RegParams) : StrictMono par.a := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have h := par.lo_ratio n
  have h0 : (0 : ℝ) < par.a n := by exact_mod_cast par.a_pos n
  have : (par.a n : ℝ) < par.a (n + 1) :=
    lt_of_lt_of_le (lt_mul_of_one_lt_left h0 par.qm_gt) h
  exact_mod_cast this

theorem a_ge_pow (par : RegParams) (k : ℕ) : par.qm ^ k ≤ (par.a (k + 1) : ℝ) := by
  induction k with
  | zero => simpa using a_ge_one par 1
  | succ k ih =>
    have h := par.lo_ratio (k + 1)
    have hq := par.qm_gt
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans h

/-- `C6 = 720 / log(2)^6`. -/
def C6 : ℝ := 720 / Real.log 2 ^ 6

theorem C6_pos : 0 < C6 := by
  have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); unfold C6; positivity

/-- `Σ_{U} 4^{−w} ≤ (|Q| + 1)(G + 1)^6 C6`. -/
theorem sum_univC_le (par : RegParams) (Q : Iv) (t : ℕ) :
    ∑ c ∈ univC par Q t, (1 / 4 : ℝ) ^ wt par c ≤
      ((((Q.hi - Q.lo : ℤ) : ℝ)) + 1) * (par.G + 1) ^ 6 * C6 := by
  have hdisj : ((range t : Finset ℕ) : Set ℕ).PairwiseDisjoint (slice par Q) := by
    intro k _ k' _ hkk'
    refine Finset.disjoint_left.mpr fun c hc hc' => hkk' ?_
    simp only [slice, mem_product, mem_singleton] at hc hc'
    exact hc.1.symm.trans hc'.1
  have hQ : (0 : ℝ) ≤ ((Q.hi - Q.lo : ℤ) : ℝ) := by have := Q.le; exact_mod_cast (by omega)
  have hG := G_pos par
  unfold univC
  rw [Finset.sum_biUnion hdisj]
  have hk : ∀ k ∈ range t, ∑ c ∈ slice par Q k, (1 / 4 : ℝ) ^ wt par c ≤
      ((((Q.hi - Q.lo : ℤ) : ℝ)) + 1) * (par.G + 1) ^ 6 * C6 * (1 / 2 : ℝ) ^ par.a (k + 1) := by
    intro k _
    have hw : ∀ c ∈ slice par Q k, (1 / 4 : ℝ) ^ wt par c = (1 / 4 : ℝ) ^ par.a (k + 1) := by
      intro c hc
      simp only [slice, mem_product, mem_singleton] at hc
      simp [wt, hc.1]
    rw [Finset.sum_congr rfl hw, Finset.sum_const, nsmul_eq_mul]
    set g := gk par k
    have hg0 : 0 ≤ g := by unfold g gk; positivity
    have hb : (1 : ℝ) ≤ par.a (k + 1) := a_ge_one par _
    have hgr : (g : ℝ) ≤ par.G * par.a (k + 1) := by
      unfold g gk; push_cast
      exact Nat.floor_le (mul_nonneg hG.le (by linarith))
    have hcard : ((slice par Q k).card : ℝ) ≤ ((((Q.hi - Q.lo : ℤ) : ℝ)) + 1) * ((g : ℝ) + 1) ^ 6 := by
      simp only [slice, card_product, card_singleton, Int.card_Icc, one_mul]
      have e1 : ((Q.hi + 1 - (Q.lo - g)).toNat : ℝ) = ((Q.hi - Q.lo : ℤ) : ℝ) + g + 1 := by
        have := Q.le
        rw [show ((Q.hi + 1 - (Q.lo - g)).toNat : ℝ) = (((Q.hi + 1 - (Q.lo - g)).toNat : ℤ) : ℝ)
          by norm_cast, Int.toNat_of_nonneg (by omega)]
        push_cast; ring
      have e2 : ((g + 1 - 0).toNat : ℝ) = (g : ℝ) + 1 := by
        rw [show ((g + 1 - 0).toNat : ℝ) = (((g + 1 - 0).toNat : ℤ) : ℝ) by norm_cast,
          Int.toNat_of_nonneg (by omega)]
        push_cast; ring
      push_cast
      rw [e1, e2]
      have hg' : (0 : ℝ) ≤ g := by exact_mod_cast hg0
      have hprod : 0 ≤ ((Q.hi - Q.lo : ℤ) : ℝ) * (g : ℝ) := mul_nonneg hQ hg'
      have hle1 : ((Q.hi - Q.lo : ℤ) : ℝ) + g + 1 ≤ (((Q.hi - Q.lo : ℤ) : ℝ) + 1) * ((g : ℝ) + 1) := by
        have hexp : (((Q.hi - Q.lo : ℤ) : ℝ) + 1) * ((g : ℝ) + 1) =
            ((Q.hi - Q.lo : ℤ) : ℝ) * g + ((Q.hi - Q.lo : ℤ) : ℝ) + g + 1 := by ring
        linarith
      calc (((Q.hi - Q.lo : ℤ) : ℝ) + g + 1) * (((g : ℝ) + 1) * (((g : ℝ) + 1) *
            (((g : ℝ) + 1) * (((g : ℝ) + 1) * ((g : ℝ) + 1)))))
          ≤ ((((Q.hi - Q.lo : ℤ) : ℝ) + 1) * ((g : ℝ) + 1)) * (((g : ℝ) + 1) * (((g : ℝ) + 1) *
            (((g : ℝ) + 1) * (((g : ℝ) + 1) * ((g : ℝ) + 1))))) := by gcongr
        _ = _ := by push_cast; ring
    have hg1 : (g : ℝ) + 1 ≤ (par.G + 1) * par.a (k + 1) := by
      rw [add_mul, one_mul]; linarith
    have hp6 : ((par.a (k + 1) : ℕ) : ℝ) ^ 6 * (1 / 4 : ℝ) ^ par.a (k + 1) ≤
        C6 * (1 / 2 : ℝ) ^ par.a (k + 1) := pow_six_quarter_le (par.a (k + 1))
    calc ((slice par Q k).card : ℝ) * (1 / 4 : ℝ) ^ par.a (k + 1)
        ≤ ((((Q.hi - Q.lo : ℤ) : ℝ)) + 1) * ((g : ℝ) + 1) ^ 6 * (1 / 4 : ℝ) ^ par.a (k + 1) := by
          gcongr
      _ ≤ ((((Q.hi - Q.lo : ℤ) : ℝ)) + 1) * ((par.G + 1) * par.a (k + 1)) ^ 6 *
            (1 / 4 : ℝ) ^ par.a (k + 1) := by
          gcongr
      _ = ((((Q.hi - Q.lo : ℤ) : ℝ)) + 1) * (par.G + 1) ^ 6 *
            ((par.a (k + 1) : ℝ) ^ 6 * (1 / 4 : ℝ) ^ par.a (k + 1)) := by ring
      _ ≤ ((((Q.hi - Q.lo : ℤ) : ℝ)) + 1) * (par.G + 1) ^ 6 * (C6 * (1 / 2 : ℝ) ^ par.a (k + 1)) :=
          mul_le_mul_of_nonneg_left hp6 (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum hk).trans ?_
  rw [← Finset.mul_sum]
  have hs : ∑ k ∈ range t, (1 / 2 : ℝ) ^ par.a (k + 1) ≤ 1 := by
    have hinj : Set.InjOn (fun k => par.a (k + 1)) (range t) :=
      fun x _ y _ h => by simpa using (strictMono_a par).injective h
    rw [← Finset.sum_image (f := fun m => (1 / 2 : ℝ) ^ m) hinj]
    apply sum_half_pow_le_one
    intro h0
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h0
    exact absurd hk (par.a_pos _).ne'
  have : 0 ≤ ((((Q.hi - Q.lo : ℤ) : ℝ)) + 1) * (par.G + 1) ^ 6 * C6 := by
    have := C6_pos; positivity
  exact mul_le_of_le_one_right this hs

/-- **(b), the count** (CP2-P (3.3)): `|histKeys| ≤ 4^M exp((|Q|+1)(G+1)^6 C6)`. -/
theorem card_histKeys_le (par : RegParams) (Q : Iv) (t : ℕ) :
    ((histKeys par Q t).card : ℝ) ≤
      (4 : ℝ) ^ budget par Q t * Real.exp (((((Q.hi - Q.lo : ℤ) : ℝ)) + 1) * (par.G + 1) ^ 6 * C6) :=
  (rankin (univC par Q t) (wt par) (budget par Q t)).trans
    (by gcongr; exact sum_univC_le par Q t)

/-- `Σ_{k<t} a_k ≤ q/(q−1) · a_t` (`a_k = par.a (k+1)`, geometric schedule). -/
theorem sum_a_le (par : RegParams) (t : ℕ) :
    ∑ k ∈ range t, (par.a (k + 1) : ℝ) ≤ par.qm / (par.qm - 1) * par.a t := by
  have hq := par.qm_gt
  have hc : 0 < par.qm / (par.qm - 1) := div_pos (by linarith) (by linarith)
  induction t with
  | zero => simp only [range_zero, sum_empty]; have := a_ge_one par 0; positivity
  | succ t ih =>
    rw [Finset.sum_range_succ]
    have h := par.lo_ratio t
    have e : par.qm / (par.qm - 1) * par.a t * par.qm = par.qm / (par.qm - 1) * (par.qm * par.a t) :=
      by ring
    have h2 : par.qm / (par.qm - 1) * par.a t ≤ par.qm / (par.qm - 1) * par.a (t + 1) / par.qm := by
      rw [le_div_iff₀ (by linarith), e]; gcongr
    have h3 : par.qm / (par.qm - 1) * par.a (t + 1) / par.qm + par.a (t + 1) =
        par.qm / (par.qm - 1) * par.a (t + 1) := by
      field_simp; ring
    linarith

/-- **The tag budget in closed form**: `M ≤ |Q|/(A(1 − q^{1−p})) + (2G/A + 1) q/(q−1) a_t`. -/
theorem budget_le (par : RegParams) (Q : Iv) (t : ℕ) :
    budget par Q t ≤ ((Q.hi - Q.lo : ℤ) : ℝ) / (par.A * (1 - par.qm ^ (1 - par.p))) +
      (2 * par.G / par.A + 1) * (par.qm / (par.qm - 1) * par.a t) := by
  have hA := A_pos par
  have hG := G_pos par
  have hq := par.qm_gt
  have hp := par.p_gt
  have hQ : (0 : ℝ) ≤ ((Q.hi - Q.lo : ℤ) : ℝ) := by have := Q.le; exact_mod_cast (by omega)
  set r := par.qm ^ (1 - par.p)
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by linarith) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have hk : ∀ k ∈ range t, (par.a (k + 1) : ℝ) *
      ((((Q.hi - Q.lo : ℤ) : ℝ) + 2 * par.G * par.a (k + 1)) / (par.A * (par.a (k + 1) : ℝ) ^ par.p)
        + 1) ≤ ((Q.hi - Q.lo : ℤ) : ℝ) / par.A * r ^ k + (2 * par.G / par.A + 1) * par.a (k + 1) := by
    intro k _
    set b : ℝ := ((par.a (k + 1) : ℕ) : ℝ)
    have hb : 1 ≤ b := a_ge_one par _
    have hb0 : 0 < b := by linarith
    have hbp : 0 < b ^ par.p := Real.rpow_pos_of_pos hb0 _
    have e1 : b ^ (1 - par.p) = b / b ^ par.p := by
      rw [Real.rpow_sub hb0, Real.rpow_one]
    have h1 : b ^ (1 - par.p) ≤ r ^ k := by
      calc b ^ (1 - par.p) ≤ (par.qm ^ k) ^ (1 - par.p) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (a_ge_pow par k) (by linarith)
        _ = r ^ k := (Real.rpow_pow_comm (by linarith) _ _).symm
    have h2 : b ^ (1 - par.p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb (by linarith)
    have e2 : b * ((((Q.hi - Q.lo : ℤ) : ℝ) + 2 * par.G * b) / (par.A * b ^ par.p) + 1) =
        ((Q.hi - Q.lo : ℤ) : ℝ) / par.A * b ^ (1 - par.p) +
          2 * par.G / par.A * (b * b ^ (1 - par.p)) + b := by
      rw [e1]; field_simp
    rw [e2]
    have h3 : ((Q.hi - Q.lo : ℤ) : ℝ) / par.A * b ^ (1 - par.p) ≤
        ((Q.hi - Q.lo : ℤ) : ℝ) / par.A * r ^ k := by gcongr
    have h4 : 2 * par.G / par.A * (b * b ^ (1 - par.p)) ≤ 2 * par.G / par.A * b := by
      have : b * b ^ (1 - par.p) ≤ b := mul_le_of_le_one_right hb0.le h2
      gcongr
    rw [add_mul, one_mul]
    linarith
  unfold budget
  refine (Finset.sum_le_sum hk).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hg : ∑ k ∈ range t, r ^ k ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr1.ne, ← neg_sub, ← neg_sub 1 r, neg_div_neg_eq]
    have := pow_pos hr0 t
    gcongr
    linarith
  have hs := sum_a_le par t
  have e : ((Q.hi - Q.lo : ℤ) : ℝ) / (par.A * (1 - r)) =
      ((Q.hi - Q.lo : ℤ) : ℝ) / par.A * (1 / (1 - r)) := by
    field_simp
  rw [e]
  have h5 : (0 : ℝ) ≤ ((Q.hi - Q.lo : ℤ) : ℝ) / par.A := by positivity
  have h6 : (0 : ℝ) ≤ 2 * par.G / par.A + 1 := by positivity
  gcongr

end QPT1PriceCount
