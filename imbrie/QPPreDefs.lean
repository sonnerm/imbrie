import imbrie.QPEvents
import imbrie.QPCyl

/-! # QPPreDefs · the prefix events `B′_x` and their union `pre L e` at a prefix key; locality

Round QA (2026-12-07), package PRE of `QP_workorder.md`; log `QP_PRE_log.md`.

`pre F γ L e` is the event of `SeedPrices.pre`: the union of the widened prefix events `B′_x`
(`cover_lemma.md` D8, widened by one site as in `QP_DP_log.md` D7) over the prefix points `x ∈ Λ`
whose prefix key `keyAt x` (the key that `QPEvents.preKey` gives a seed interval with
`max (min I) 0 = x`) is `e`. At a key of another scale, or with no such point, it is `∅`.

`B′_x` is the union of

* the soft events `{|Γ_y| < τ_0}`, `τ_0 = (F.n γ).τ0` (the prefix's mask level), for the sites
  `y ∈ Λ` with `|y − x| ≤ 1` (CC S1);
* the bare-energy events `{|F^0_{S,σ}| < t_pre}` (`gapEv`) for every interval `I = [lo, lo + sp]`
  with `dist(x, I) ≤ 1` and `1 ≤ |I| < a_0` (`sp < a_0 − 1`), every nonzero flip `f` supported in
  `I` (the flip set `S = supp f`), and every context `σ` on the buffer `I^{(1)} = [lo − 1, hi + 1]`,
  realised as a configuration of `Λ` that is `0` off the buffer (`ctxOn`). Here
  `F^0_{S,σ}(ω) = E_0(σ) − E_0(σ + f)` with `E_0 = bareEnergy ω 0` (`gapF`), which is the
  prefix's `Prefix.gap ω 0 x` for a sector `x` with flip `f` (CC S2).

`t_pre = 2√(3a_0+1) ε^{κ_pre}` with the prefix's numerics `F.n γ` (CC D8).

Proved here: `pre_local` (the `SeedPrices.pre_local` field): every `pre L e` depends only on the
blocks of `box e`. Everything a block of `B′_x` reads (`Γ_y`; the fields of `I ∩ Λ`, the bonds
`[lo − 1, hi] ∩ [−1, L − 1]`) lies in `Q_x^pre = [x − a_0 − 2, x + a_0 + 2] ∩ [−1, L − 1]`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPCyl
open Birth.Geometry (Ival)

namespace QPPre

variable (F : QPRun.RuleFam) (γ : ℝ)

/-- The prefix key at the point `x`: scale `a_pre`, box `[x − a_0 − 2, x + a_0 + 2] ∩ [−1, L − 1]`. -/
def keyAt (L : ℕ) (x : ℤ) : CD.Key :=
  ((F.P γ).a 0, max (x - ((F.P γ).a 1 : ℤ) - 2) (-1), min (x + ((F.P γ).a 1 : ℤ) + 2) ((L : ℤ) - 1))

theorem preKey_eq (L : ℕ) (I : PP.Iv) : QPEvents.preKey (F.P γ) L I = keyAt F γ L (max I.lo 0) := rfl

/-- `t_pre = 2√(3a_0+1) ε^{κ_pre}` (CC D8), with the prefix's numerics. -/
def tpre : ℝ := 2 * Real.sqrt (3 * ((F.P γ).a 1 : ℝ) + 1) * (F.n γ).ε ^ (F.n γ).κpre

/-- The bare energy difference `F^0 = E_0(s) − E_0(s + f)` of the box at the origin `0`. -/
def gapF {L : ℕ} (ω : Disorder) (f s : Config L) : ℝ := bareEnergy ω 0 s - bareEnergy ω 0 (s + f)

/-- Nonzero flips supported in `I`. -/
def flipsOn (L : ℕ) (I : Ival) : Finset (Config L) :=
  Finset.univ.filter fun f => f ≠ 0 ∧ ∀ i : Fin L, ¬ I.Mem i.val → f i = 0

/-- Contexts on the buffer `I^{(1)} = [lo − 1, hi + 1]`: configurations that vanish off it. -/
def ctxOn (L : ℕ) (I : Ival) : Finset (Config L) :=
  Finset.univ.filter fun s => ∀ i : Fin L, ¬ Prefix.InBuffer I i → s i = 0

/-- The sites `y ∈ Λ` with `|y − x| ≤ 1`. -/
def softSites (L : ℕ) (x : ℤ) : Finset ℤ :=
  (Finset.Icc (x - 1) (x + 1)).filter fun y => 0 ≤ y ∧ y < (L : ℤ)

/-- The soft event `{|Γ_y| < τ}`. -/
def softEv (τ : ℝ) (y : ℤ) : Set Disorder := {ω | |transverse ω y| < τ}

/-- The bare-energy event `{|F^0_{S,σ}| < t}`. -/
def gapEv {L : ℕ} (t : ℝ) (f s : Config L) : Set Disorder := {ω | |gapF ω f s| < t}

/-- The soft part of `B′_x`. -/
def softPart (L : ℕ) (x : ℤ) : Set Disorder := ⋃ y ∈ softSites L x, softEv (F.n γ).τ0 y

/-- The bare-energy part of `B′_x`: intervals `[lo, lo + sp]` with `dist(x, I) ≤ 1`, `sp + 1 < a_0`. -/
def gapPart (L : ℕ) (x : ℤ) : Set Disorder :=
  ⋃ sp ∈ Finset.range ((F.P γ).a 1 - 1), ⋃ lo ∈ Finset.Icc (x - sp - 1) (x + 1),
    ⋃ f ∈ flipsOn L ⟨lo, sp⟩, ⋃ s ∈ ctxOn L ⟨lo, sp⟩, gapEv (tpre F γ) f s

/-- **`B′_x`** (CC D8 widened by one site, log D7). -/
def Bx (L : ℕ) (x : ℤ) : Set Disorder := softPart F γ L x ∪ gapPart F γ L x

/-- The prefix points `x ∈ Λ` with prefix key `e`. -/
def points (L : ℕ) (e : CD.Key) : Finset ℤ :=
  (Finset.Icc 0 ((L : ℤ) - 1)).filter fun x => keyAt F γ L x = e

/-- **The prefix event of the key `e`** (`SeedPrices.pre`): `⋃_{x : key x = e} B′_x`. -/
def pre (L : ℕ) (e : CD.Key) : Set Disorder := ⋃ x ∈ points F γ L e, Bx F γ L x

theorem pre_eq_empty_of_scale {L : ℕ} {e : CD.Key} (h : CD.scale e ≠ (F.P γ).a 0) :
    pre F γ L e = ∅ := by
  have : points F γ L e = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro x _ hx
    exact h (by rw [← hx]; rfl)
  simp [pre, this]

/-! ## Locality -/

/-- `F^0` reads only the fields of the sites of `I` and the bonds `[lo − 1, hi]`, when the flip is
supported in `I` (as `Prefix.Inventory.gap_agrees`, with the hypotheses restricted to `Λ`). -/
theorem gapF_congr {L : ℕ} {I : Ival} {f : Config L} (hf : ∀ i : Fin L, ¬ I.Mem i.val → f i = 0)
    {ω ω' : Disorder} (hfield : ∀ i : Fin L, I.Mem i.val → field ω i = field ω' i)
    (hbond : ∀ k : Fin (L + 1), I.lo - 1 ≤ (k.val : ℤ) - 1 → (k.val : ℤ) - 1 ≤ I.hi →
      bond ω ((k.val : ℤ) - 1) = bond ω' ((k.val : ℤ) - 1))
    (s : Config L) : gapF ω f s = gapF ω' f s := by
  unfold gapF bareEnergy
  rw [add_sub_add_comm, add_sub_add_comm (∑ i : Fin L, field ω' _ * _) _ _ _,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hi : I.Mem i.val
    · rw [zero_add, hfield i hi]
    · simp [hf i hi]
  · apply Finset.sum_congr rfl
    intro k _
    by_cases hk : I.lo - 1 ≤ (k.val : ℤ) - 1 ∧ (k.val : ℤ) - 1 ≤ I.hi
    · rw [zero_add, hbond k hk.1 hk.2]
    · have left : leftSpin s k = leftSpin (s + f) k := by
        induction k using Fin.cases with
        | zero => rfl
        | succ i =>
          have hi : ¬ I.Mem i.val := by
            simp only [Ival.Mem, Ival.hi, Fin.val_succ, Nat.cast_add, Nat.cast_one] at *
            omega
          simp [leftSpin, hf i hi]
      have right : rightSpin s k = rightSpin (s + f) k := by
        induction k using Fin.lastCases with
        | last => simp [rightSpin]
        | cast i =>
          have hi : ¬ I.Mem i.val := by
            simp only [Ival.Mem, Ival.hi, Fin.val_castSucc] at *
            omega
          simp [rightSpin, hf i hi]
      rw [left, right]
      simp

theorem mem_box_keyAt {L : ℕ} {x y : ℤ} :
    y ∈ CD.box (keyAt F γ L x) ↔
      (max (x - ((F.P γ).a 1 : ℤ) - 2) (-1) ≤ y ∧ y ≤ min (x + ((F.P γ).a 1 : ℤ) + 2) ((L : ℤ) - 1)) := by
  simp only [CD.box, CD.lo, CD.hi, keyAt, Finset.mem_Icc]

theorem softPart_depOn (L : ℕ) (x : ℤ) : DepOn (softPart F γ L x) (CD.box (keyAt F γ L x)) := by
  apply DepOn.iUnion; intro y; apply DepOn.iUnion; intro hy ω ω' h hm
  have hy' := Finset.mem_filter.mp hy
  have hyI := Finset.mem_Icc.mp hy'.1
  have hb : y ∈ CD.box (keyAt F γ L x) := by
    rw [mem_box_keyAt]; omega
  change |transverse ω' y| < _
  rw [← (h y hb).2.1]
  exact hm

theorem gapPart_depOn (L : ℕ) (x : ℤ) : DepOn (gapPart F γ L x) (CD.box (keyAt F γ L x)) := by
  apply DepOn.iUnion; intro sp; apply DepOn.iUnion; intro hsp
  apply DepOn.iUnion; intro lo; apply DepOn.iUnion; intro hlo
  apply DepOn.iUnion; intro f; apply DepOn.iUnion; intro hf
  apply DepOn.iUnion; intro s; apply DepOn.iUnion; intro _ ω ω' h hm
  have hsp' := Finset.mem_range.mp hsp
  have hlo' := Finset.mem_Icc.mp hlo
  have hf' := (Finset.mem_filter.mp hf).2.2
  have hsp'' : (sp : ℤ) + 1 < ((F.P γ).a 1 : ℤ) := by omega
  change |gapF ω' f s| < _
  rw [← gapF_congr (I := ⟨lo, sp⟩) hf' (ω := ω) (ω' := ω') ?_ ?_ s]
  · exact hm
  · intro i hi
    have hb : (i.val : ℤ) ∈ CD.box (keyAt F γ L x) := by
      rw [mem_box_keyAt]
      simp only [Ival.Mem, Ival.hi] at hi
      have := i.isLt
      omega
    exact (h _ hb).1
  · intro k h1 h2
    have hb : (k.val : ℤ) - 1 ∈ CD.box (keyAt F γ L x) := by
      rw [mem_box_keyAt]
      simp only [Ival.hi] at h1 h2
      have := k.isLt
      omega
    exact (h _ hb).2.2

theorem Bx_depOn (L : ℕ) (x : ℤ) : DepOn (Bx F γ L x) (CD.box (keyAt F γ L x)) :=
  (softPart_depOn F γ L x).union (gapPart_depOn F γ L x)

/-- **Locality** (`SeedPrices.pre_local`). -/
theorem pre_local : ∀ L e, DepOn (pre F γ L e) (CD.box e) := by
  intro L e
  apply DepOn.iUnion; intro x; apply DepOn.iUnion; intro hx
  have he : keyAt F γ L x = e := (Finset.mem_filter.mp hx).2
  rw [← he]
  exact Bx_depOn F γ L x

end QPPre
