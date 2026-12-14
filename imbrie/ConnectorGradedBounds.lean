import imbrie.ConnectorGradedReach

/-! # Deterministic bounds on the pass event of the connector-graded run

Everything here is deterministic: a fixed sample `ω`, and the pass event
`cpassing` of `ConnectorGradedRun.lean`.

* **Value bound** (`rows_bound`, `rows_bound_two`). Every label row of the
  snapshot is bounded by `θ^degree`, for any `θ ≥ 2 ε^α` with `θ ≥ |γ|`
  (and `|transverse| ≤ 1`). In particular `|row| ≤ (2 ε^α)^degree` if
  `|γ| ≤ 2 ε^α`. The same holds for the atoms (`atoms_bound`).

  **Combinatorial constant.** A new key of arity `p` is
  `∑_{orderings} weight · row(seed; shells)`. There are at most `p!`
  orderings (`orderings_card`) and `|weight| ≤ 1/p!` (`weight_le`), so the
  orderings cost nothing. Each nested commutator level doubles the number of
  terms (`row` has two terms per colleague), a factor `2^p`; since every shell
  has grade `≥ 1`, `2^p ≤ 2^(sum of shell grades)`. So the constant is
  `A = 2`, uniform in `L`, `N`, `k`, `o`, `ω`. No `ε ≤ 1` and no sign of `α`
  is used; only `0 ≤ ε`.

* **Connector changes** (`dc_bound`, `lch_bound`, `rch_bound`,
  `bridge_bound`, and the snapshot form `atom_changes`): an atom connector of
  degree `d` changes a divisor by at most `2 θ^d` (`dc`), `4 θ^d` (`lch`,
  `rch`: a difference of two gaps, four values of the atom row) and `8 θ^d`
  (the bridge mixed difference).

* **Far windows** (`dw_window_diff`, `dw_window_far`). For nested windows
  `[l', r'] ⊇ [l, r] ⊇ [left i, right i]` the divisors differ by at most
  `∑ 4 θ^{deg Y}` over atoms `Y` that are not identically zero, whose
  interval meets a newly restored site and contains a mask site. The bare
  energy contributes nothing (buffer + `bare_gap_reads`). Under a counting
  hypothesis `#{Y of degree d, nonzero, containing site x} ≤ Kc^d` and
  `Kc θ ≤ 1/2`, with margin `δ` (`l + δ ≤ left i`, `right i + δ ≤ r`), the
  difference is at most `8 · |mask| · (Kc θ)^((δ+2)/3)` (`snapshot_window_far`
  on the pass event with `θ = 2 ε^α`). The counting hypothesis is not proved
  here; `count_witness` only shows it holds with `Kc = #atoms + 1`, which
  depends on `L`, `N`, `k`.
-/

noncomputable section
open MBL Finset
open BoundedMBL (pad)
open BoundedMBL.Multiscale (Region)
namespace ImbrieModel.GraphRotation.ConnectorGraded.Bounds
open IntervalGraded (Reads)
open GraphPhysicalClasses
open GraphRecursion (row out)
attribute [local instance] Classical.propDecidable
variable {L N : ℕ}

/-! ## Products of rows -/

/-- A nested commutator row with colleagues bounded by `θ^d` (`d ≥ 1`) is
bounded by `M (2θ)^(∑ d)`: one factor `2` per colleague. -/
theorem row_bound {ι : Type} (fl : ι → Config L) (g : ι → Config L → ℝ) (d : ι → ℕ)
    {θ M : ℝ} (hθ : 0 ≤ θ) (hd : ∀ i, 1 ≤ d i) (hg : ∀ i s, |g i s| ≤ θ ^ d i)
    (b : Config L) (B : Config L → ℝ) (hB : ∀ s, |B s| ≤ M) (l : List ι) (s : Config L) :
    |row b B (l.map fun i => (fl i, g i)) s| ≤ M * (2*θ) ^ (l.map d).sum := by
  induction l generalizing s with
  | nil => simpa [row] using hB s
  | cons i l ih =>
    simp only [List.map_cons, row, List.sum_cons]
    have h1 := ih (s + fl i)
    have h2 := ih s
    have g1 := hg i s
    have g2 := hg i (s + out b (l.map fun i => (fl i, g i)))
    have M0 : 0 ≤ M := (abs_nonneg _).trans (hB s)
    have X0 : 0 ≤ M * (2*θ) ^ (l.map d).sum := by positivity
    have two : 2 * θ ^ d i ≤ (2*θ) ^ d i := by
      rw [mul_pow]
      have : (2:ℝ) ≤ 2 ^ d i := by
        calc (2:ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ d i := pow_le_pow_right₀ (by norm_num) (hd i)
      have : 0 ≤ θ ^ d i := by positivity
      nlinarith
    calc _ ≤ |g i s * row b B (l.map fun i => (fl i, g i)) (s + fl i)| +
          |row b B (l.map fun i => (fl i, g i)) s *
            g i (s + out b (l.map fun i => (fl i, g i)))| := abs_sub _ _
      _ = |g i s| * |row b B (l.map fun i => (fl i, g i)) (s + fl i)| +
          |row b B (l.map fun i => (fl i, g i)) s| *
            |g i (s + out b (l.map fun i => (fl i, g i)))| := by rw [abs_mul, abs_mul]
      _ ≤ θ ^ d i * (M * (2*θ) ^ (l.map d).sum) +
          (M * (2*θ) ^ (l.map d).sum) * θ ^ d i := by gcongr
      _ = (M * (2*θ) ^ (l.map d).sum) * (2 * θ ^ d i) := by ring
      _ ≤ (M * (2*θ) ^ (l.map d).sum) * (2*θ) ^ d i := by gcongr
      _ = M * (2*θ) ^ (d i + (l.map d).sum) := by rw [pow_add]; ring

/-- The BCH weights pay for the orderings: `p! · |weight| ≤ 1`. -/
theorem weight_le (take : Prop) (p : ℕ) : (p.factorial : ℝ) * |weight take p| ≤ 1 := by
  have f : (0:ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  unfold weight
  by_cases h : take
  · simp only [h, ↓reduceIte]
    rw [Nat.factorial_succ, Nat.cast_mul, abs_of_nonneg (by positivity)]
    have e : (p.factorial : ℝ) * ((p:ℝ) / (((p+1 : ℕ) : ℝ) * p.factorial)) = p / (p+1) := by
      push_cast
      field_simp
    rw [e, div_le_one (by positivity)]
    linarith
  · simp only [h, ↓reduceIte]
    rw [abs_of_nonneg (by positivity), mul_inv_cancel₀ f.ne']

/-- **One key row.** With seed rows bounded by `M`, colleague rows bounded by
`θ^degree` (colleague degrees `≥ 1`) and seed weights `|α| ≤ 1/p!`, a key row
is bounded by `M(seed) · (2θ)^(sum of colleague degrees)`. -/
theorem layer_bound (G F : Family L) (g : Rows G) (b : Rows F) (α : F.Label → ℝ)
    (M : F.Label → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (hd : ∀ q, 1 ≤ G.degree q)
    (hg : ∀ q s, |g q s| ≤ θ ^ G.degree q) (hb : ∀ j s, |b j s| ≤ M j) (p : ℕ)
    (hα : ∀ j, (p.factorial : ℝ) * |α j| ≤ 1) (c : (layer G F p).Label) (s : Config L) :
    |layerRows G F g (fun j t => α j * b j t) p c s| ≤
      M c.val.1 * (2*θ) ^ (c.val.2.map G.degree).sum := by
  rw [layerRows_eq_ordered]
  set K := M c.val.1 * (2*θ) ^ (c.val.2.map G.degree).sum
  have M0 : 0 ≤ M c.val.1 := (abs_nonneg _).trans (hb c.val.1 s)
  have K0 : 0 ≤ K := by positivity
  have term : ∀ w ∈ orderings p c.val, |α c.val.1 * row (F.flip c.val.1) (b c.val.1)
      ((unpack p w).2.map fun i => (G.flip i, g i)) s| ≤ |α c.val.1| * K := by
    intro w hw
    have labels : ((unpack p w).2 : Multiset G.Label) = c.val.2 :=
      congrArg Prod.snd (mem_filter.mp hw).2
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have := row_bound G.flip g G.degree hθ hd hg (F.flip c.val.1) (b c.val.1)
      (hb c.val.1) (unpack p w).2 s
    simp only [K, ← labels, Multiset.map_coe, Multiset.sum_coe]
    exact this
  have card : ((orderings p c.val).card : ℝ) ≤ p.factorial := by
    exact_mod_cast orderings_card p c.val
  calc _ ≤ ∑ w ∈ orderings p c.val, |α c.val.1 * row (F.flip c.val.1) (b c.val.1)
        ((unpack p w).2.map fun i => (G.flip i, g i)) s| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w ∈ orderings p c.val, |α c.val.1| * K := sum_le_sum term
    _ = (orderings p c.val).card * (|α c.val.1| * K) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ p.factorial * (|α c.val.1| * K) := by gcongr
    _ = (p.factorial * |α c.val.1|) * K := by ring
    _ ≤ 1 * K := by gcongr; exact hα _
    _ = K := one_mul K

/-! ## The value bound on the pass event -/

theorem rpow_nat {ε : ℝ} (he : 0 ≤ ε) (α : ℝ) (n : ℕ) :
    ε ^ (α * (n : ℝ)) = (ε ^ α) ^ n := by
  rw [Real.rpow_mul he, Real.rpow_natCast]

/-- Shells are bounded by `(ε^α)^grade`: by the amplitude test where the
numerator is nonzero, and because the shell vanishes where it is zero. -/
theorem shell_bound {F : CFamily L} {hi : ℕ} {X : CState F N} {ε κ α : ℝ} (he : 0 ≤ ε)
    (pass : CPass ε κ α F hi X) (q : (shells F hi).Label) (t : Config L) :
    |shellRows F hi X q t| ≤ (ε ^ α) ^ (shells F hi).degree q := by
  by_cases hn : X.rows q.1.val t = 0
  · have : shellRows F hi X q t = 0 := by simp [shellRows, shell, hn]
    rw [this, abs_zero]
    exact pow_nonneg (Real.rpow_nonneg he _) _
  · have := (pass q.1 t hn).2 q.2
    rwa [rpow_nat he] at this

section Run
variable (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)

/-- **Value bound (T1).** On the pass event every label row is bounded by
`θ^degree`, for any `θ` with `2 ε^α ≤ θ` and `|γ| ≤ θ`. The constant `2` is
the commutator doubling; the orderings are paid by the BCH weights. Uniform
in `L`, `N`, `k`, `o`. -/
theorem rows_bound {ε κ α θ : ℝ} (he : 0 ≤ ε) (hθ : 2 * ε ^ α ≤ θ) (hγ : |γ| ≤ θ)
    (hω : ∀ z, |transverse ω z| ≤ 1) (k : ℕ) (hp : cpassing γ ω o L N ε κ α k)
    (i : (cfamily L N k).Label) (t : Config L) :
    |(csnapshot γ ω o L N k).rows i t| ≤ θ ^ (cfamily L N k).degree i := by
  have e0 : 0 ≤ ε ^ α := Real.rpow_nonneg he _
  have θ0 : 0 ≤ θ := by linarith
  induction k generalizing t with
  | zero =>
    change |γ * transverse ω (o + i.val)| ≤ θ ^ 1
    rw [abs_mul, pow_one]
    calc |γ| * |transverse ω (o + i.val)| ≤ θ * 1 := by
          gcongr
          exact hω _
      _ = θ := mul_one θ
  | succ k ih =>
    obtain ⟨hp0, pass⟩ := hp
    set F := cfamily L N k
    set X := csnapshot γ ω o L N k
    rcases i with i | ⟨j, c⟩
    · exact ih hp0 i.val t
    · change |layerRows (shells F (cut (k+1))) F.toFamily (shellRows F (cut (k+1)) X)
          (fun i s => weight (accepted F.toFamily (cut (k+1)) i) (j.val+1) * X.rows i s)
          (j.val+1) c t| ≤ θ ^ (F.degree c.val.1 + (c.val.2.map (shells F (cut (k+1))).degree).sum)
      have hd : ∀ q, 1 ≤ (shells F (cut (k+1))).degree q := fun q =>
        (cut_pos k).trans (shells_lower F _ _ (clower L N k) q)
      have := layer_bound (shells F (cut (k+1))) F.toFamily (shellRows F (cut (k+1)) X) X.rows
        (fun i => weight (accepted F.toFamily (cut (k+1)) i) (j.val+1))
        (fun i => θ ^ F.degree i) e0 hd (shell_bound he pass) (fun i s => ih hp0 i s) (j.val+1)
        (fun i => weight_le _ _) c t
      refine this.trans ?_
      rw [pow_add]
      gcongr

/-- **Value bound with the constant `A = 2`.** -/
theorem rows_bound_two {ε κ α : ℝ} (he : 0 ≤ ε) (hγ : |γ| ≤ 2 * ε ^ α)
    (hω : ∀ z, |transverse ω z| ≤ 1) (k : ℕ) (hp : cpassing γ ω o L N ε κ α k)
    (i : (cfamily L N k).Label) (t : Config L) :
    |(csnapshot γ ω o L N k).rows i t| ≤ (2 * ε ^ α) ^ (cfamily L N k).degree i :=
  rows_bound γ ω o L N he le_rfl hγ hω k hp i t

/-- **Atoms.** The atoms are installed labels, so the same bound holds. -/
theorem atoms_bound {ε κ α θ : ℝ} (he : 0 ≤ ε) (hθ : 2 * ε ^ α ≤ θ) (hγ : |γ| ≤ θ)
    (hω : ∀ z, |transverse ω z| ≤ 1) (k : ℕ) (hp : cpassing γ ω o L N ε κ α k)
    (Y : (cfamily L N k).atoms.Label) (t : Config L) :
    |(csnapshot γ ω o L N k).atomRows Y t| ≤ θ ^ (cfamily L N k).atoms.degree Y := by
  induction k generalizing t with
  | zero => exact Empty.elim Y
  | succ k ih =>
    rcases Y with Y | i
    · exact ih hp.1 Y t
    · exact rows_bound γ ω o L N he hθ hγ hω k hp.1 i.val t

theorem atoms_bound_two {ε κ α : ℝ} (he : 0 ≤ ε) (hγ : |γ| ≤ 2 * ε ^ α)
    (hω : ∀ z, |transverse ω z| ≤ 1) (k : ℕ) (hp : cpassing γ ω o L N ε κ α k)
    (Y : (cfamily L N k).atoms.Label) (t : Config L) :
    |(csnapshot γ ω o L N k).atomRows Y t| ≤ (2 * ε ^ α) ^ (cfamily L N k).atoms.degree Y :=
  atoms_bound γ ω o L N he le_rfl hγ hω k hp Y t

end Run

/-! ## Connector changes (T2) -/

section Changes
variable {C : Type} (e : C → Config L → ℝ) (a t : Config L) (c : C) {M : ℝ}

theorem gap_bound (hM : ∀ s, |e c s| ≤ M) (u : Config L) : |gap (e c) a u| ≤ 2 * M := by
  unfold gap
  calc |e c u - e c (u+a)| ≤ |e c u| + |e c (u+a)| := abs_sub _ _
    _ ≤ M + M := add_le_add (hM _) (hM _)
    _ = 2 * M := by ring

theorem dc_bound (hM : ∀ s, |e c s| ≤ M) (l r : ℕ) : |dc e a t c l r| ≤ 2 * M :=
  gap_bound e a c hM _

theorem lch_bound (hM : ∀ s, |e c s| ≤ M) (x r : ℕ) : |lch e a t c x r| ≤ 4 * M := by
  unfold lch
  calc _ ≤ |dc e a t c x r| + |dc e a t c (x+1) r| := abs_sub _ _
    _ ≤ 2 * M + 2 * M := add_le_add (dc_bound e a t c hM _ _) (dc_bound e a t c hM _ _)
    _ = 4 * M := by ring

theorem rch_bound (hM : ∀ s, |e c s| ≤ M) (l r : ℕ) : |rch e a t c l r| ≤ 4 * M := by
  unfold rch
  calc _ ≤ |dc e a t c l (r+1)| + |dc e a t c l r| := abs_sub _ _
    _ ≤ 2 * M + 2 * M := add_le_add (dc_bound e a t c hM _ _) (dc_bound e a t c hM _ _)
    _ = 4 * M := by ring

/-- The bridge connector change (mixed difference in both new sites). -/
theorem bridge_bound (hM : ∀ s, |e c s| ≤ M) (x R : ℕ) :
    |rch e a t c x R - rch e a t c (x+1) R| ≤ 8 * M := by
  calc _ ≤ |rch e a t c x R| + |rch e a t c (x+1) R| := abs_sub _ _
    _ ≤ 4 * M + 4 * M := add_le_add (rch_bound e a t c hM _ _) (rch_bound e a t c hM _ _)
    _ = 8 * M := by ring

end Changes

section RunChanges
variable (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)

/-- **Atom connector changes (T2)** on the pass event, with `θ ≥ 2 ε^α`,
`θ ≥ |γ|`: `2 θ^d` for `dc`, `4 θ^d` for `lch`, `rch`, `8 θ^d` for the
bridge, `d` the atom's degree. -/
theorem atom_changes {ε κ α θ : ℝ} (he : 0 ≤ ε) (hθ : 2 * ε ^ α ≤ θ) (hγ : |γ| ≤ θ)
    (hω : ∀ z, |transverse ω z| ≤ 1) (k : ℕ) (hp : cpassing γ ω o L N ε κ α k)
    (Y : (cfamily L N k).atoms.Label) (a t : Config L) (l r : ℕ) :
    let X := csnapshot γ ω o L N k
    let d := (cfamily L N k).atoms.degree Y
    |dc X.con a t (some Y) l r| ≤ 2 * θ ^ d ∧
    |lch X.con a t (some Y) l r| ≤ 4 * θ ^ d ∧
    |rch X.con a t (some Y) l r| ≤ 4 * θ ^ d ∧
    |rch X.con a t (some Y) l r - rch X.con a t (some Y) (l+1) r| ≤ 8 * θ ^ d := by
  intro X d
  have hM : ∀ s, |X.con (some Y) s| ≤ θ ^ d :=
    fun s => atoms_bound γ ω o L N he hθ hγ hω k hp Y s
  exact ⟨dc_bound _ a t _ hM l r, lch_bound _ a t _ hM l r, rch_bound _ a t _ hM l r,
    bridge_bound _ a t _ hM l r⟩

end RunChanges

/-! ## Comparison of context windows (T3) -/

theorem reset_nested {l r l' r' : ℕ} (hl : l' ≤ l) (hr : r ≤ r') (t : Config L) (j : Fin L)
    (hj : j ∈ (seg l r : Region L) ∨ j ∉ (seg l' r' : Region L)) :
    reset l' r' t j = reset l r t j := by
  rw [mem_seg, mem_seg] at hj
  unfold reset
  by_cases h : l ≤ j.val ∧ j.val ≤ r
  · have h' : l' ≤ j.val ∧ j.val ≤ r' := by omega
    simp only [h, h', and_self, ↓reduceIte]
  · have h' : ¬(l' ≤ j.val ∧ j.val ≤ r') := by tauto
    simp only [h, h', ↓reduceIte]

/-- An atom that can change a divisor between the windows `[l, r]` and
`[l', r']`: not identically zero, its interval meets a newly restored site,
and contains a mask site. -/
def Reaching (F : CFamily L) (X : CState F N) (a : Config L) (l r l' r' : ℕ)
    (Y : F.atoms.Label) : Prop :=
  (∃ s, X.atomRows Y s ≠ 0) ∧
  (∃ x : Fin L, x ∈ (seg l' r' : Region L) ∧ x ∉ (seg l r : Region L) ∧
    F.atomLeft Y ≤ x.val ∧ x.val ≤ F.atomRight Y) ∧
  (∃ m ∈ maskSites a, F.atomLeft Y ≤ m.val ∧ m.val ≤ F.atomRight Y)

/-- **Window comparison (T3, deterministic part).** For any good state and
nested windows `[l', r'] ⊇ [l, r] ⊇ [left i, right i]`, the divisors differ by
at most `4 M(Y)` summed over the reaching atoms. The bare energy contributes
nothing. -/
theorem dw_window_diff {ω : Disorder} {o : ℤ} {F : CFamily L} {X : CState F N}
    (hG : Good ω o F X) (i : F.Label) (t : Config L) {l r l' r' : ℕ}
    (hl' : l' ≤ l) (hl : l ≤ F.left i) (hr : F.right i ≤ r) (hr' : r ≤ r')
    (M : F.atoms.Label → ℝ) (hM : ∀ Y s, |X.atomRows Y s| ≤ M Y) :
    |dw X.con (F.flip i) t l' r' - dw X.con (F.flip i) t l r| ≤
      ∑ Y ∈ univ.filter (Reaching F X (F.flip i) l r l' r'), 4 * M Y := by
  set a := F.flip i
  rw [dw_eq, dw_eq, ← sum_sub_distrib, Fintype.sum_option]
  have bare : dc X.con a t none l' r' - dc X.con a t none l r = 0 := by
    rw [sub_eq_zero]
    change gap X.bare a (reset l' r' t) = gap X.bare a (reset l r t)
    rw [hG.bare]
    refine ((bare_gap_reads ω o a).mono (hG.buffer i)) _ _ fun j hj => ?_
    have := mem_seg.mp hj
    exact reset_nested hl' hr' t j (Or.inl (mem_seg.mpr ⟨by omega, by omega⟩))
  have off : ∀ Y, ¬Reaching F X a l r l' r' Y →
      dc X.con a t (some Y) l' r' - dc X.con a t (some Y) l r = 0 := by
    intro Y hY
    rw [sub_eq_zero]
    change gap (X.atomRows Y) a (reset l' r' t) = gap (X.atomRows Y) a (reset l r t)
    have rd := hG.atomReads Y
    by_cases hz : ∃ s, X.atomRows Y s ≠ 0
    · by_cases hm : ∃ m ∈ maskSites a, F.atomLeft Y ≤ m.val ∧ m.val ≤ F.atomRight Y
      · apply gap_congr rd a
        intro j hj
        apply reset_nested hl' hr' t j
        by_contra both
        rw [not_or, not_not] at both
        exact hY ⟨hz, ⟨j, both.2, both.1, mem_seg.mp hj⟩, hm⟩
      · have dis : Disjoint (seg (F.atomLeft Y) (F.atomRight Y) : Region L) (maskSites a) := by
          rw [disjoint_left]
          intro j hj hjm
          exact hm ⟨j, hjm, mem_seg.mp hj⟩
        rw [gap_zero rd dis, gap_zero rd dis]
    · simp only [ne_eq, not_exists, not_not] at hz
      simp only [gap, hz]
  rw [bare, zero_add]
  rw [← sum_filter_of_ne (p := Reaching F X a l r l' r') (fun Y _ h => by
    by_contra hY
    exact h (off Y hY))]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Y _ => ?_)
  calc _ ≤ |dc X.con a t (some Y) l' r'| + |dc X.con a t (some Y) l r| := abs_sub _ _
    _ ≤ 2 * M Y + 2 * M Y :=
        add_le_add (dc_bound X.con a t (some Y) (hM Y) _ _) (dc_bound X.con a t (some Y) (hM Y) _ _)
    _ = 4 * M Y := by ring

/-- A geometric tail: `∑_{Y ∈ T} θ^deg Y ≤ 2 (Kc θ)^d₀` if every `Y ∈ T` has
degree `≥ d₀` and there are at most `Kc^d` of degree `d` in `T`. -/
theorem degree_tail {ι : Type} [Fintype ι] (deg : ι → ℕ) (T : Finset ι) (d₀ : ℕ)
    {θ Kc : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ Kc) (small : Kc * θ ≤ 1/2)
    (hdeg : ∀ Y ∈ T, d₀ ≤ deg Y) (hcount : ∀ d, ((T.filter fun Y => deg Y = d).card : ℝ) ≤ Kc ^ d) :
    ∑ Y ∈ T, θ ^ deg Y ≤ 2 * (Kc * θ) ^ d₀ := by
  set D := univ.sup deg + 1
  have maps : ∀ Y ∈ T, deg Y ∈ Ico d₀ D := fun Y hY =>
    mem_Ico.mpr ⟨hdeg Y hY, Nat.lt_succ_of_le (le_sup (mem_univ Y))⟩
  rw [← sum_fiberwise_of_maps_to' maps (fun d => θ ^ d)]
  have q0 : 0 ≤ Kc * θ := mul_nonneg hK hθ
  calc _ = ∑ d ∈ Ico d₀ D, ((T.filter fun Y => deg Y = d).card : ℝ) * θ ^ d := by
        refine sum_congr rfl fun d _ => ?_
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ Ico d₀ D, Kc ^ d * θ ^ d := by
        gcongr with d _
        exact hcount d
    _ = ∑ d ∈ Ico d₀ D, (Kc * θ) ^ d := by
        refine sum_congr rfl fun d _ => ?_
        rw [mul_pow]
    _ ≤ (Kc * θ) ^ d₀ / (1 - Kc * θ) := geom_sum_Ico_le_of_lt_one q0 (by linarith)
    _ ≤ 2 * (Kc * θ) ^ d₀ := by
        rw [div_le_iff₀ (by linarith)]
        have : 0 ≤ (Kc * θ) ^ d₀ := pow_nonneg q0 _
        nlinarith

/-- **Far windows (T3).** With margin `δ` between the principal interval and
the inner window, atoms of degree `d` at most `Kc^d` per site (not identically
zero), rows of atoms bounded by `θ^degree` and `Kc θ ≤ 1/2`: the divisors of
nested windows differ by at most `8 |mask| (Kc θ)^((δ+2)/3)`. The exponent
comes from linear reach: an atom reaching from a mask site to a site outside
`[l, r]` spans at least `δ + 2` sites, so has degree at least `(δ+2)/3`. -/
theorem dw_window_far {ω : Disorder} {o : ℤ} {F : CFamily L} {X : CState F N}
    (hG : Good ω o F X) (i : F.Label) (t : Config L) {l r l' r' δ : ℕ}
    (hl' : l' ≤ l) (hl : l + δ ≤ F.left i) (hr : F.right i + δ ≤ r) (hr' : r ≤ r')
    {θ Kc : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ Kc) (small : Kc * θ ≤ 1/2)
    (hM : ∀ Y s, |X.atomRows Y s| ≤ θ ^ F.atoms.degree Y)
    (hcount : ∀ (d : ℕ) (x : Fin L), ((univ.filter fun Y => F.atoms.degree Y = d ∧
      (∃ s, X.atomRows Y s ≠ 0) ∧ F.atomLeft Y ≤ x.val ∧ x.val ≤ F.atomRight Y).card : ℝ) ≤
        Kc ^ d) :
    |dw X.con (F.flip i) t l' r' - dw X.con (F.flip i) t l r| ≤
      8 * (maskSites (F.flip i)).card * (Kc * θ) ^ ((δ + 2) / 3) := by
  set a := F.flip i
  set d₀ := (δ + 2) / 3
  have base := dw_window_diff hG i t hl' (by omega) (by omega) hr' _ hM
  set S := univ.filter (Reaching F X a l r l' r')
  let pred : Fin L → F.atoms.Label → Prop := fun m Y => d₀ ≤ F.atoms.degree Y ∧
    (∃ s, X.atomRows Y s ≠ 0) ∧ F.atomLeft Y ≤ m.val ∧ m.val ≤ F.atomRight Y
  have f0 : ∀ Y, 0 ≤ θ ^ F.atoms.degree Y := fun Y => pow_nonneg hθ _
  -- every reaching atom is counted at one of the mask sites
  have cover : ∀ Y ∈ S, θ ^ F.atoms.degree Y ≤
      ∑ m ∈ maskSites a, if pred m Y then θ ^ F.atoms.degree Y else 0 := by
    intro Y hY
    obtain ⟨hz, ⟨x, hx', hx, xl, xr⟩, ⟨m, hm, ml, mr⟩⟩ := (mem_filter.mp hY).2
    have span := hG.atomSpan Y hz
    have inP := mem_seg.mp (hG.buffer i ((sub_pad _ 1) hm))
    have xin := mem_seg.mp hx'
    rw [mem_seg] at hx
    have deg : d₀ ≤ F.atoms.degree Y := by
      simp only [d₀]
      rcases Nat.lt_or_ge x.val l with h | h
      · omega
      · have : r < x.val := by omega
        omega
    have : pred m Y := ⟨deg, hz, ml, mr⟩
    calc θ ^ F.atoms.degree Y = if pred m Y then θ ^ F.atoms.degree Y else 0 := by
          simp only [this, ↓reduceIte]
      _ ≤ _ := single_le_sum (f := fun m => if pred m Y then θ ^ F.atoms.degree Y else 0)
          (fun m _ => by positivity) hm
  have tail : ∀ m : Fin L,
      ∑ Y ∈ univ.filter (pred m), θ ^ F.atoms.degree Y ≤ 2 * (Kc * θ) ^ d₀ := by
    intro m
    refine degree_tail F.atoms.degree _ d₀ hθ hK small (fun Y hY => (mem_filter.mp hY).2.1)
      fun d => ?_
    refine le_trans ?_ (hcount d m)
    exact_mod_cast card_le_card fun Y hY => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hY
      obtain ⟨_, h3, h4, h5⟩ := (mem_filter.mp h1).2
      exact mem_filter.mpr ⟨mem_univ _, h2, h3, h4, h5⟩
  have sumS : ∑ Y ∈ S, θ ^ F.atoms.degree Y ≤
      (maskSites a).card * (2 * (Kc * θ) ^ d₀) := by
    calc _ ≤ ∑ Y ∈ S, ∑ m ∈ maskSites a, if pred m Y then θ ^ F.atoms.degree Y else 0 :=
          sum_le_sum cover
      _ ≤ ∑ Y, ∑ m ∈ maskSites a, if pred m Y then θ ^ F.atoms.degree Y else 0 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun Y _ _ =>
            sum_nonneg fun m _ => by positivity
      _ = ∑ m ∈ maskSites a, ∑ Y, if pred m Y then θ ^ F.atoms.degree Y else 0 := sum_comm
      _ = ∑ m ∈ maskSites a, ∑ Y ∈ univ.filter (pred m), θ ^ F.atoms.degree Y := by
          refine sum_congr rfl fun m _ => ?_
          rw [sum_filter]
      _ ≤ ∑ _m ∈ maskSites a, 2 * (Kc * θ) ^ d₀ := sum_le_sum fun m _ => tail m
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  calc _ ≤ ∑ Y ∈ S, 4 * θ ^ F.atoms.degree Y := base
    _ = 4 * ∑ Y ∈ S, θ ^ F.atoms.degree Y := by rw [mul_sum]
    _ ≤ 4 * ((maskSites a).card * (2 * (Kc * θ) ^ d₀)) := by gcongr
    _ = 8 * (maskSites a).card * (Kc * θ) ^ d₀ := by ring

section RunWindows
variable (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)

/-- **Far windows on the pass event (T3)**, with the constant `A = 2`: if
`|γ| ≤ 2 ε^α`, the atom count is `≤ Kc^d` per site and degree, and
`2 Kc ε^α ≤ 1/2`, then for nested windows with margin `δ` around the
principal interval the divisors differ by at most
`8 |mask| (2 Kc ε^α)^((δ+2)/3)`. -/
theorem snapshot_window_far {ε κ α Kc : ℝ} (he : 0 ≤ ε) (hγ : |γ| ≤ 2 * ε ^ α)
    (hω : ∀ z, |transverse ω z| ≤ 1) (k : ℕ) (hp : cpassing γ ω o L N ε κ α k)
    (hK : 0 ≤ Kc) (small : Kc * (2 * ε ^ α) ≤ 1/2)
    (hcount : ∀ (d : ℕ) (x : Fin L), ((univ.filter fun Y =>
      (cfamily L N k).atoms.degree Y = d ∧ (∃ s, (csnapshot γ ω o L N k).atomRows Y s ≠ 0) ∧
      (cfamily L N k).atomLeft Y ≤ x.val ∧ x.val ≤ (cfamily L N k).atomRight Y).card : ℝ) ≤
        Kc ^ d)
    (i : (cfamily L N k).Label) (t : Config L) {l r l' r' δ : ℕ}
    (hl' : l' ≤ l) (hl : l + δ ≤ (cfamily L N k).left i) (hr : (cfamily L N k).right i + δ ≤ r)
    (hr' : r ≤ r') :
    |dw (csnapshot γ ω o L N k).con ((cfamily L N k).flip i) t l' r' -
        dw (csnapshot γ ω o L N k).con ((cfamily L N k).flip i) t l r| ≤
      8 * (maskSites ((cfamily L N k).flip i)).card * (Kc * (2 * ε ^ α)) ^ ((δ + 2) / 3) :=
  dw_window_far (good γ ω o L N k) i t hl' hl hr hr'
    (by have := Real.rpow_nonneg he α; positivity) hK small
    (atoms_bound_two γ ω o L N he hγ hω k hp) hcount

/-- Atoms have degree at least one. -/
theorem atoms_pos (k : ℕ) (Y : (cfamily L N k).atoms.Label) :
    1 ≤ (cfamily L N k).atoms.degree Y := by
  induction k with
  | zero => exact Empty.elim Y
  | succ k ih =>
    rcases Y with Y | i
    · exact ih Y
    · exact (cut_pos k).trans (clower L N k i.val)

/-- **Witness for the counting hypothesis** (weak: `Kc` depends on the
number of atoms, hence on `L`, `N`, `k`). The uniform count is not proved
here. -/
theorem count_witness (k : ℕ) (d : ℕ) (x : Fin L) :
    ((univ.filter fun Y =>
      (cfamily L N k).atoms.degree Y = d ∧ (∃ s, (csnapshot γ ω o L N k).atomRows Y s ≠ 0) ∧
      (cfamily L N k).atomLeft Y ≤ x.val ∧ x.val ≤ (cfamily L N k).atomRight Y).card : ℝ) ≤
        ((Fintype.card (cfamily L N k).atoms.Label : ℝ) + 1) ^ d := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h
    have empty : (univ.filter fun Y =>
        (cfamily L N k).atoms.degree Y = 0 ∧ (∃ s, (csnapshot γ ω o L N k).atomRows Y s ≠ 0) ∧
        (cfamily L N k).atomLeft Y ≤ x.val ∧ x.val ≤ (cfamily L N k).atomRight Y) = ∅ := by
      rw [filter_eq_empty_iff]
      intro Y _ hY
      have := atoms_pos L N k Y
      omega
    rw [empty, card_empty, pow_zero]
    norm_num
  · have c1 : ((univ.filter fun Y =>
        (cfamily L N k).atoms.degree Y = d ∧ (∃ s, (csnapshot γ ω o L N k).atomRows Y s ≠ 0) ∧
        (cfamily L N k).atomLeft Y ≤ x.val ∧ x.val ≤ (cfamily L N k).atomRight Y).card : ℝ) ≤
        Fintype.card (cfamily L N k).atoms.Label := by
      exact_mod_cast card_filter_le _ _
    have one : (1 : ℝ) ≤ (Fintype.card (cfamily L N k).atoms.Label : ℝ) + 1 := by
      have : (0:ℝ) ≤ Fintype.card (cfamily L N k).atoms.Label := Nat.cast_nonneg _
      linarith
    calc _ ≤ (Fintype.card (cfamily L N k).atoms.Label : ℝ) + 1 := by linarith
      _ = ((Fintype.card (cfamily L N k).atoms.Label : ℝ) + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ one h

end RunWindows

end ImbrieModel.GraphRotation.ConnectorGraded.Bounds
