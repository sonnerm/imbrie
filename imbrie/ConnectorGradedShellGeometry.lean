import imbrie.ConnectorGradedLabel

/-! # Geometry of one connector shell

Deterministic statements about the shells of `ConnectorGradedLabel.lean`,
independent of the run.

* `shell_reads`: a shell reads only its window, if the numerator reads the
  principal interval.
* `lch_geo`, `rch_geo`, `bridge_geo`: a connector whose change is nonzero
  reads the newly restored site (both new sites for a bridge), reads a site of
  the mask, is not identically zero, and therefore (by hypothesis on it) has
  span at most three times its degree. A connector whose gap reads only the
  principal interval (the bare energy, by the buffer) never contributes.
* `shell_span`: **linear reach of a shell.** A nonzero shell has window
  length at most `3·(n + connector degrees)`, where `3n` bounds the span of
  the principal. This is the scalar form of the manuscript's
  `|I_g|/3 ≤ p_g` for shells (lines 1077–1116).

All connector hypotheses are collected in `ConOK`: either the connector's
gap reads only the principal interval, or the connector reads its own
interval `[cl c, cr c]` and, if not identically zero, has span at most
`3·deg c`.
-/

noncomputable section
open MBL Finset
open BoundedMBL.Multiscale (Region)
namespace ImbrieModel.GraphRotation.ConnectorGraded
open IntervalGraded (Reads)
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {L : ℕ} {C : Type} [Fintype C]

theorem mem_seg {l r : ℕ} {j : Fin L} : j ∈ (seg l r : Region L) ↔ l ≤ j.val ∧ j.val ≤ r := by
  simp [seg]

theorem seg_card_le (l r : ℕ) : (seg l r : Region L).card ≤ r + 1 - l := by
  have h := card_le_card_of_injOn (fun j : Fin L => j.val) (t := Icc l r)
    (s := (seg l r : Region L)) (fun j hj => by
      simp only [coe_Icc, Set.mem_Icc]
      exact mem_seg.mp hj) (fun x _ y _ eq => Fin.ext eq)
  rwa [Nat.card_Icc] at h

theorem seg_card_ge {l r : ℕ} (hr : r < L) : r + 1 - l ≤ (seg l r : Region L).card := by
  have pos : 0 < L := by omega
  have h := card_le_card_of_injOn (fun x : ℕ => (⟨x % L, Nat.mod_lt _ pos⟩ : Fin L))
    (s := Icc l r) (t := (seg l r : Region L)) (fun x hx => by
      simp only [coe_Icc, Set.mem_Icc] at hx
      have : x % L = x := Nat.mod_eq_of_lt (by omega)
      exact mem_seg.mpr (by simp only [this]; omega)) (fun x hx y hy eq => by
      simp only [coe_Icc, Set.mem_Icc] at hx hy
      have h1 : x % L = x := Nat.mod_eq_of_lt (by omega)
      have h2 : y % L = y := Nat.mod_eq_of_lt (by omega)
      have := congrArg Fin.val eq
      simp only [h1, h2] at this
      exact this)
  rwa [Nat.card_Icc] at h

theorem reset_left_off (x r : ℕ) (t : Config L) (j : Fin L) (hj : j.val ≠ x) :
    reset x r t j = reset (x+1) r t j := by
  unfold reset
  by_cases h : x ≤ j.val ∧ j.val ≤ r
  · have h' : x+1 ≤ j.val ∧ j.val ≤ r := by omega
    simp only [h, h', and_self, ↓reduceIte]
  · have h' : ¬(x+1 ≤ j.val ∧ j.val ≤ r) := by omega
    simp only [h, h', ↓reduceIte]

theorem reset_right_off (l r : ℕ) (t : Config L) (j : Fin L) (hj : j.val ≠ r+1) :
    reset l (r+1) t j = reset l r t j := by
  unfold reset
  by_cases h : l ≤ j.val ∧ j.val ≤ r
  · have h' : l ≤ j.val ∧ j.val ≤ r+1 := by omega
    simp only [h, h', and_self, ↓reduceIte]
  · have h' : ¬(l ≤ j.val ∧ j.val ≤ r+1) := by omega
    simp only [h, h', ↓reduceIte]

theorem gap_congr {W : Region L} {f : Config L → ℝ} (hf : Reads W f) (a : Config L)
    {u u' : Config L} (agree : ∀ j ∈ W, u j = u' j) : gap f a u = gap f a u' := by
  unfold gap
  rw [hf u u' agree, hf (u+a) (u'+a) (fun j hj => by simp [agree j hj])]

theorem gap_zero {W : Region L} {f : Config L → ℝ} (hf : Reads W f) {a : Config L}
    (dis : Disjoint W (maskSites a)) (u : Config L) : gap f a u = 0 := by
  simp [gap, hf.shift dis u]

/-- What the run must supply about a connector `c` of a principal with mask
`a` and interval `[l₀, r₀]`. -/
def ConOK (e : C → Config L → ℝ) (a : Config L) (l₀ r₀ : ℕ) (deg cl cr : C → ℕ) (c : C) :
    Prop :=
  Reads (seg l₀ r₀) (gap (e c) a) ∨
    (Reads (seg (cl c) (cr c)) (e c) ∧ ((∃ s, e c s ≠ 0) → cr c + 1 ≤ cl c + 3 * deg c))

variable {e : C → Config L → ℝ} {a : Config L} {l₀ r₀ : ℕ} {deg cl cr : C → ℕ}

/-- The geometric conclusion for a connector with a nonzero change. -/
def Geo (a : Config L) (deg cl cr : C → ℕ) (c : C) : Prop :=
  (∃ m ∈ maskSites a, cl c ≤ m.val ∧ m.val ≤ cr c) ∧ cr c + 1 ≤ cl c + 3 * deg c

private theorem geo_of_ne {c : C} (rd : Reads (seg (cl c) (cr c)) (e c))
    (sp : (∃ s, e c s ≠ 0) → cr c + 1 ≤ cl c + 3 * deg c) {u₁ u₂ u₃ u₄ : Config L}
    (ne : gap (e c) a u₁ - gap (e c) a u₂ - (gap (e c) a u₃ - gap (e c) a u₄) ≠ 0) :
    Geo a deg cl cr c := by
  refine ⟨?_, ?_⟩
  · by_contra miss
    apply ne
    have dis : Disjoint (seg (cl c) (cr c) : Region L) (maskSites a) := by
      rw [disjoint_left]
      intro j hj hm
      exact miss ⟨j, hm, mem_seg.mp hj⟩
    simp only [gap_zero rd dis, sub_self]
  · apply sp
    by_contra zero
    simp only [ne_eq, not_exists, not_not] at zero
    apply ne
    simp only [gap, zero, sub_self]

private theorem geo_of_ne' {c : C} (rd : Reads (seg (cl c) (cr c)) (e c))
    (sp : (∃ s, e c s ≠ 0) → cr c + 1 ≤ cl c + 3 * deg c) {u₁ u₂ : Config L}
    (ne : gap (e c) a u₁ - gap (e c) a u₂ ≠ 0) : Geo a deg cl cr c :=
  geo_of_ne rd sp (u₃ := u₁) (u₄ := u₁) (by simpa using ne)

theorem lch_geo {c : C} (hok : ConOK e a l₀ r₀ deg cl cr c) {t : Config L} {x r : ℕ}
    (hx : x < l₀) (_hr : r₀ ≤ r) (ne : lch e a t c x r ≠ 0) :
    cl c ≤ x ∧ x ≤ cr c ∧ Geo a deg cl cr c := by
  rcases hok with inner | ⟨rd, sp⟩
  · exfalso
    apply ne
    rw [lch, dc, dc, inner _ _ (fun j hj => reset_left_off x r t j
      (by have := (mem_seg.mp hj).1; omega)), sub_self]
  · refine ⟨?_, ?_, geo_of_ne' rd sp ne⟩ <;>
    · by_contra out
      apply ne
      rw [lch, dc, dc, gap_congr rd a (fun j hj => reset_left_off x r t j
        (by have := mem_seg.mp hj; omega)), sub_self]

theorem rch_geo {c : C} (hok : ConOK e a l₀ r₀ deg cl cr c) {t : Config L} {l r : ℕ}
    (_hl : l ≤ l₀) (hr : r₀ ≤ r) (ne : rch e a t c l r ≠ 0) :
    cl c ≤ r+1 ∧ r+1 ≤ cr c ∧ Geo a deg cl cr c := by
  rcases hok with inner | ⟨rd, sp⟩
  · exfalso
    apply ne
    rw [rch, dc, dc, inner _ _ (fun j hj => reset_right_off l r t j
      (by have := (mem_seg.mp hj).2; omega)), sub_self]
  · refine ⟨?_, ?_, geo_of_ne' rd sp ne⟩ <;>
    · by_contra out
      apply ne
      rw [rch, dc, dc, gap_congr rd a (fun j hj => reset_right_off l r t j
        (by have := mem_seg.mp hj; omega)), sub_self]

theorem bridge_geo {c : C} (hok : ConOK e a l₀ r₀ deg cl cr c) {t : Config L} {x R : ℕ}
    (hx : x < l₀) (hR : r₀ ≤ R) (ne : rch e a t c x R - rch e a t c (x+1) R ≠ 0) :
    cl c ≤ x ∧ R+1 ≤ cr c ∧ Geo a deg cl cr c := by
  have one : rch e a t c x R ≠ 0 ∨ rch e a t c (x+1) R ≠ 0 := by
    by_contra both
    simp only [ne_eq, not_or, not_not] at both
    exact ne (by rw [both.1, both.2, sub_self])
  have right : R+1 ≤ cr c ∧ Geo a deg cl cr c := by
    rcases one with h | h
    · exact (rch_geo hok (by omega) hR h).2
    · exact (rch_geo hok (by omega) hR h).2
  refine ⟨?_, right⟩
  rcases hok with inner | ⟨rd, sp⟩
  · exfalso
    rcases one with h | h
    · exact h (by rw [rch, dc, dc, inner _ _ (fun j hj => reset_right_off x R t j
        (by have := (mem_seg.mp hj).2; omega)), sub_self])
    · exact h (by rw [rch, dc, dc, inner _ _ (fun j hj => reset_right_off (x+1) R t j
        (by have := (mem_seg.mp hj).2; omega)), sub_self])
  · by_contra out
    apply ne
    have same (r : ℕ) : dc e a t c x r = dc e a t c (x+1) r := by
      rw [dc, dc, gap_congr rd a (fun j hj => reset_left_off x r t j
        (by have := mem_seg.mp hj; omega))]
    rw [rch, rch, same, same, sub_self]

/-- **A shell reads only its window.** -/
theorem shell_reads (e : C → Config L → ℝ) (a : Config L) (num : Config L → ℝ)
    (l₀ r₀ : ℕ) {m n : ℕ} (hnum : Reads (seg l₀ r₀) num) (σ : ShellIdx C m n)
    (hm : m ≤ l₀) :
    Reads (seg (σ.window l₀ r₀).1 (σ.window l₀ r₀).2)
      (fun t => shell e a num l₀ r₀ t σ) := by
  intro t t' agree
  set wl := (σ.window l₀ r₀).1
  set wr := (σ.window l₀ r₀).2
  have hdw : ∀ l r, wl ≤ l → r ≤ wr → dw e a t l r = dw e a t' l r := fun l r hl hr => by
    unfold dw
    rw [reset_agree hl hr agree]
  have hdc : ∀ c l r, wl ≤ l → r ≤ wr → dc e a t c l r = dc e a t' c l r :=
    fun c l r hl hr => by
      unfold dc
      rw [reset_agree hl hr agree]
  have inner : wl ≤ l₀ ∧ r₀ ≤ wr := by
    rcases σ with _ | ⟨x, _⟩ | ⟨k, _⟩ | ⟨x, k, _⟩ | ⟨x, k, _, _⟩ | ⟨x, k, _, _⟩ <;>
      simp only [wl, wr, ShellIdx.window] <;> (try have := x.isLt) <;> omega
  have hn : num t = num t' :=
    hnum t t' fun j hj => agree j (mem_seg.mpr (by have := mem_seg.mp hj; omega))
  have hc : coef e a l₀ r₀ t σ = coef e a l₀ r₀ t' σ := by
    rcases σ with _ | ⟨x, _⟩ | ⟨k, _⟩ | ⟨x, k, _⟩ | ⟨x, k, _, _⟩ | ⟨x, k, _, _⟩ <;>
      simp only [ShellIdx.window, wl, wr] at hdw hdc <;>
      simp (disch := omega) only [coef, lch, rch, hdw, hdc]
  change shell e a num l₀ r₀ t σ = shell e a num l₀ r₀ t' σ
  rw [shell, shell, hn, hc]

/-- **Linear reach of a shell.** If the principal has span at most `3n`
where its numerator is nonzero, its mask lies in its interval and every
connector satisfies `ConOK`, then a nonzero shell has window length at most
three times its grade `n + connector degrees`. -/
theorem shell_span (e : C → Config L → ℝ) (a : Config L) (num : Config L → ℝ)
    (l₀ r₀ : ℕ) (deg cl cr : C → ℕ) (hok : ∀ c, ConOK e a l₀ r₀ deg cl cr c)
    (mask : maskSites a ⊆ seg l₀ r₀) (n : ℕ) (t : Config L)
    (hnum : num t ≠ 0 → r₀ + 1 ≤ l₀ + 3 * n) {m k : ℕ} (σ : ShellIdx C m k)
    (hm : m ≤ l₀) (ne : shell e a num l₀ r₀ t σ ≠ 0) :
    (σ.window l₀ r₀).2 + 1 ≤ (σ.window l₀ r₀).1 + 3 * (n + σ.conDeg deg) := by
  have hn : num t ≠ 0 := fun h => ne (by simp [shell, h])
  have hc : coef e a l₀ r₀ t σ ≠ 0 := fun h => ne (by simp [shell, h])
  have span := hnum hn
  have inMask : ∀ {c}, Geo a deg cl cr c → ∃ v, l₀ ≤ v ∧ v ≤ r₀ ∧ cl c ≤ v ∧ v ≤ cr c ∧
      cr c + 1 ≤ cl c + 3 * deg c := by
    intro c ⟨⟨v, hv, h1, h2⟩, sp⟩
    have := mem_seg.mp (mask hv)
    exact ⟨v.val, this.1, this.2, h1, h2, sp⟩
  rcases σ with _ | ⟨x, Y⟩ | ⟨k, Y⟩ | ⟨x, k, Y⟩ | ⟨x, k, Y, Y'⟩ | ⟨x, k, Y, Y'⟩
  · simp only [ShellIdx.window, ShellIdx.conDeg]
    omega
  · have hx : x.val < l₀ := by have := x.isLt; omega
    have ne' : lch e a t Y x.val r₀ ≠ 0 := fun h => hc (by simp [coef, h])
    obtain ⟨h1, h2, g⟩ := lch_geo (hok Y) hx le_rfl ne'
    obtain ⟨v, _, _, _, _, _⟩ := inMask g
    simp only [ShellIdx.window, ShellIdx.conDeg]
    omega
  · have ne' : rch e a t Y l₀ (r₀+k.val) ≠ 0 := fun h => hc (by simp [coef, h])
    obtain ⟨h1, h2, g⟩ := rch_geo (hok Y) le_rfl (by omega) ne'
    obtain ⟨v, _, _, _, _, _⟩ := inMask g
    simp only [ShellIdx.window, ShellIdx.conDeg]
    omega
  · have hx : x.val < l₀ := by have := x.isLt; omega
    have ne' : rch e a t Y x.val (r₀+k.val) - rch e a t Y (x.val+1) (r₀+k.val) ≠ 0 :=
      fun h => hc (by simp [coef, h])
    obtain ⟨h1, h2, g⟩ := bridge_geo (hok Y) hx (by omega) ne'
    obtain ⟨v, _, _, _, _, _⟩ := inMask g
    simp only [ShellIdx.window, ShellIdx.conDeg]
    omega
  · have hx : x.val < l₀ := by have := x.isLt; omega
    have ne₁ : lch e a t Y x.val (r₀+k.val+1) ≠ 0 := fun h => hc (by simp [coef, h])
    have ne₂ : rch e a t Y' (x.val+1) (r₀+k.val) ≠ 0 := fun h => hc (by simp [coef, h])
    obtain ⟨h1, h2, g⟩ := lch_geo (hok Y) hx (by omega) ne₁
    obtain ⟨h3, h4, g'⟩ := rch_geo (hok Y') (by omega) (by omega) ne₂
    obtain ⟨v, _, _, _, _, _⟩ := inMask g
    obtain ⟨v', _, _, _, _, _⟩ := inMask g'
    simp only [ShellIdx.window, ShellIdx.conDeg]
    omega
  · have hx : x.val < l₀ := by have := x.isLt; omega
    have ne₁ : lch e a t Y x.val (r₀+k.val) ≠ 0 := fun h => hc (by simp [coef, h])
    have ne₂ : rch e a t Y' (x.val+1) (r₀+k.val) ≠ 0 := fun h => hc (by simp [coef, h])
    obtain ⟨h1, h2, g⟩ := lch_geo (hok Y) hx (by omega) ne₁
    obtain ⟨h3, h4, g'⟩ := rch_geo (hok Y') (by omega) (by omega) ne₂
    obtain ⟨v, _, _, _, _, _⟩ := inMask g
    obtain ⟨v', _, _, _, _, _⟩ := inMask g'
    simp only [ShellIdx.window, ShellIdx.conDeg]
    omega

end ImbrieModel.GraphRotation.ConnectorGraded
