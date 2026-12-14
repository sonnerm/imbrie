import imbrie.PXNormBCH
import imbrie.PXNormJ6

/-! # PX · (J9) after the weak pass (spec W10, T4(a) per pass)

`weak_j9'` is the work order's `weak_j9` **verbatim** (no hypothesis added; `θ0`, `Small`,
`GradedFinite` and the unit sample are not used). Route:

* frame: `S e^{S* Â S} U = e^{Â} S U`, so the new working Hamiltonian is `e^Â (D + Σ' F) e^{-Â}`
  ((J9) of `X`, `NoPending`);
* the big family `Φ` on `(record × seed kind) × (Σ m, Fin m → Acc)`: coefficient `· nest`, zero for
  `m = 0` and for invalid seeds. It is absolutely summable with no smallness:
  `‖Φ‖ ≤ h(record) · 2^m/m! ∏ ‖Â_{t_i}‖`, `h = 2‖F‖ + [selected] ‖R‖` summable by (J9) of `X`,
  and `Σ_m (2 Σ_{t ∈ Acc} ‖Â_t‖)^m/m! < ∞` because `Acc` is a finite set. This answers the work
  order's doubt: single-clock summability does not need `Small`.
* per seed, the fibre sums to `Σ_{m≥1} c_m ad_Â^m F_0` (`adpow_eq`), i.e. `cj F_0 - F_0`,
  `cj g^off - E1 g^off`, `E1 R - R`; words are the image of an injection into the index of `Φ`, and
  `Φ` vanishes off it (non-retained brackets vanish, `nest_eq_zero`);
* the sum over seeds is matched with `e^Â(D + Σ F)e^{-Â}` by `cj D = D + E1 [Â, D]`,
  `[Â, D] = Σ_{g short} (R_g - g^off)` (definition of `R`, no `T2a` needed). -/

set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset NormedSpace

namespace PX

open MBL ImbrieModel BoundedMBL.Interaction

namespace NormJ9

variable {L : ℕ}

instance : Fintype Weak.SeedKind :=
  ⟨{.unsel, .diag, .off, .res, .long}, by intro x; cases x <;> simp⟩

/-- Shell tuples of every length. -/
abbrev KK (P : Params) (X : State L) := Σ m : ℕ, (Fin m → Weak.AccIx P X)

/-- The big family: `coef · nest` on valid seeds and `m ≥ 1`, else `0`. -/
def Φ (P : Params) (X : State L) (p : (X.ord.idx × Weak.SeedKind) × KK P X) : Op L :=
  if h : Weak.ValidSeed P X p.1 then
    (if 1 ≤ p.2.1 then ((Weak.coef P X ⟨p.1, h⟩ p.2.1 : ℝ) : ℂ) •
      Weak.nest P X (Weak.sOp P X ⟨p.1, h⟩) p.2.2 else 0)
  else 0

/-- The per-seed value `Σ_{m ≥ 1} c_m ad_Â^m F_0`. -/
def V (P : Params) (X : State L) (q : X.ord.idx × Weak.SeedKind) : Op L :=
  match q.2 with
  | .unsel => cj (Weak.Ahat_tot P X) (X.ord.entry q.1).op - (X.ord.entry q.1).op
  | .diag => cj (Weak.Ahat_tot P X) (Weak.gd X q.1) - Weak.gd X q.1
  | .off => cj (Weak.Ahat_tot P X) (Weak.goff X q.1) - E1 (Weak.Ahat_tot P X) (Weak.goff X q.1)
  | .res => E1 (Weak.Ahat_tot P X) (Weak.R P X q.1) - Weak.R P X q.1
  | .long => cj (Weak.Ahat_tot P X) (X.ord.entry q.1).op - (X.ord.entry q.1).op

def g (P : Params) (X : State L) (q : X.ord.idx × Weak.SeedKind) : Op L :=
  if Weak.ValidSeed P X q then V P X q else 0

/-- The norm majorant of a seed operator. -/
def hfun (P : Params) (X : State L) (i : X.ord.idx) : ℝ :=
  2 * ‖(X.ord.entry i).op‖ + (if i ∈ Weak.sel P X then ‖Weak.R P X i‖ else 0)

def bfun (P : Params) (X : State L) (k : KK P X) : ℝ :=
  2 ^ k.1 / k.1.factorial * ∏ i, ‖Weak.Ahat P X (k.2 i).1.1 (k.2 i).1.2‖

variable {P : Params} {X : State L}

theorem hfun_nonneg (i : X.ord.idx) : 0 ≤ hfun P X i := by
  unfold hfun; split_ifs <;> positivity

theorem bfun_nonneg (k : KK P X) : 0 ≤ bfun P X k := by
  unfold bfun; have := prod_nonneg fun i (_ : i ∈ univ) => norm_nonneg
    (Weak.Ahat P X (k.2 i).1.1 (k.2 i).1.2); positivity

theorem sOp_le_hfun (s : Weak.Seed P X) : ‖Weak.sOp P X s‖ ≤ hfun P X s.1.1 := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  have hF := norm_nonneg (X.ord.entry i).op
  have hI : 0 ≤ (if i ∈ Weak.sel P X then ‖Weak.R P X i‖ else 0) := by split_ifs <;> positivity
  unfold hfun
  cases κ <;> simp only [Weak.sOp]
  · linarith
  · have hg : ‖Weak.gd X i‖ ≤ ‖(X.ord.entry i).op‖ := NormR.norm_pinch_le _
    linarith
  · linarith [NormR.norm_goff_le (X := X) i]
  · have hsel : i ∈ Weak.sel P X := (mem_filter.1 hv.2).1
    simp only [hsel, ↓reduceIte]; linarith
  · linarith

theorem norm_Φ_le (p : (X.ord.idx × Weak.SeedKind) × KK P X) :
    ‖Φ P X p‖ ≤ (hfun P X p.1.1 * 1) * bfun P X p.2 := by
  have h0 : 0 ≤ (hfun P X p.1.1 * 1) * bfun P X p.2 :=
    mul_nonneg (mul_nonneg (hfun_nonneg _) zero_le_one) (bfun_nonneg _)
  unfold Φ
  split_ifs with h hm
  · obtain ⟨hc0, hc1⟩ := NormJ6.coef_le P ⟨p.1, h⟩ p.2.1
    have hn := NormJ6.norm_nest_le P p.2.1 p.2.2 (Weak.sOp P X ⟨p.1, h⟩)
    have hs := sOp_le_hfun ⟨p.1, h⟩
    have hp : 0 ≤ ∏ i, ‖Weak.Ahat P X (p.2.2 i).1.1 (p.2.2 i).1.2‖ :=
      prod_nonneg fun _ _ => norm_nonneg _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
    unfold bfun
    calc Weak.coef P X ⟨p.1, h⟩ p.2.1 * ‖Weak.nest P X (Weak.sOp P X ⟨p.1, h⟩) p.2.2‖
        ≤ (1 / p.2.1.factorial) * (2 ^ p.2.1 * (∏ i, ‖Weak.Ahat P X (p.2.2 i).1.1 (p.2.2 i).1.2‖) *
            hfun P X p.1.1) := by
          refine mul_le_mul hc1 (hn.trans ?_) (norm_nonneg _) (by positivity)
          gcongr
      _ = _ := by ring
  · simpa using h0
  · simpa using h0

theorem summable_hfun (hX : WellFormed P ω o X) : Summable (hfun P X) := by
  refine (hX.j9.sum_ord.mul_left 2).add ?_
  exact summable_of_ne_finset_zero (s := Weak.sel P X) fun i hi => by simp [hi]

theorem summable_bfun : Summable (bfun P X) := by
  refine (summable_sigma_of_nonneg bfun_nonneg).2 ⟨fun m => Summable.of_finite, ?_⟩
  set a := ∑ x : Weak.AccIx P X, ‖Weak.Ahat P X x.1.1 x.1.2‖
  have e : ∀ m : ℕ, ∑' ws : Fin m → Weak.AccIx P X, bfun P X ⟨m, ws⟩ = (2 * a) ^ m / m.factorial := by
    intro m
    rw [tsum_fintype]
    unfold bfun
    simp only
    rw [← Finset.mul_sum]
    have : ∑ ws : Fin m → Weak.AccIx P X, ∏ i, ‖Weak.Ahat P X (ws i).1.1 (ws i).1.2‖ = a ^ m := by
      rw [← Fintype.prod_sum (fun (_ : Fin m) (x : Weak.AccIx P X) => ‖Weak.Ahat P X x.1.1 x.1.2‖)]
      simp [a]
    rw [this, mul_pow]; ring
  simp only [e]
  exact Real.summable_pow_div_factorial _

theorem summable_normΦ (hX : WellFormed P ω o X) : Summable fun p => ‖Φ P X p‖ := by
  have S1 : Summable fun q : X.ord.idx × Weak.SeedKind => hfun P X q.1 * (1 : ℝ) :=
    Summable.mul_of_nonneg (f := hfun P X) (g := fun _ : Weak.SeedKind => (1 : ℝ))
      (summable_hfun hX) Summable.of_finite hfun_nonneg (fun _ => zero_le_one)
  have S2 : Summable fun p : (X.ord.idx × Weak.SeedKind) × KK P X =>
      (hfun P X p.1.1 * 1) * bfun P X p.2 :=
    Summable.mul_of_nonneg (f := fun q : X.ord.idx × Weak.SeedKind => hfun P X q.1 * 1)
      (g := bfun P X) S1 (summable_bfun (P := P) (X := X))
      (fun q => mul_nonneg (hfun_nonneg q.1) zero_le_one) bfun_nonneg
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) norm_Φ_le S2

/-- One fibre: `Σ_{m, w} c'_m nest Y w = Σ_m c'_m ad^m Y`. -/
theorem hasSum_fibre (Y : Op L) (c : ℕ → ℝ) {v : Op L}
    (hfib : Summable fun k : KK P X => ((c k.1 : ℝ) : ℂ) • Weak.nest P X Y k.2)
    (hser : HasSum (fun m : ℕ => ((c m : ℝ) : ℂ) • (ad (Weak.Ahat_tot P X) ^ m) Y) v) :
    HasSum (fun k : KK P X => ((c k.1 : ℝ) : ℂ) • Weak.nest P X Y k.2) v := by
  have h1 := hfib.hasSum.sigma (fun m => hasSum_fintype
    (fun ws : Fin m → Weak.AccIx P X => ((c m : ℝ) : ℂ) • Weak.nest P X Y ws))
  have e : (fun m : ℕ => ∑ ws : Fin m → Weak.AccIx P X, ((c m : ℝ) : ℂ) • Weak.nest P X Y ws) =
      fun m => ((c m : ℝ) : ℂ) • (ad (Weak.Ahat_tot P X) ^ m) Y := by
    funext m; rw [← Finset.smul_sum, adpow_eq]
  rw [e] at h1
  rw [hser.unique h1]
  exact hfib.hasSum

theorem hasSum_Φ_fibre (hX : WellFormed P ω o X) (q : X.ord.idx × Weak.SeedKind) :
    HasSum (fun k => Φ P X (q, k)) (g P X q) := by
  have hsum : Summable fun k => Φ P X (q, k) :=
    (Summable.of_norm (summable_normΦ hX)).prod_factor q
  unfold g
  by_cases h : Weak.ValidSeed P X q
  · simp only [h, ↓reduceIte]
    set c : ℕ → ℝ := fun m => if 1 ≤ m then Weak.coef P X ⟨q, h⟩ m else 0 with hc
    have e : (fun k => Φ P X (q, k)) =
        fun k : KK P X => ((c k.1 : ℝ) : ℂ) • Weak.nest P X (Weak.sOp P X ⟨q, h⟩) k.2 := by
      funext k
      unfold Φ
      simp only [h, ↓reduceDIte, hc]
      split_ifs <;> simp
    rw [e] at hsum ⊢
    refine hasSum_fibre _ c hsum ?_
    obtain ⟨i, κ⟩ := q
    cases κ
    · exact hasSum_K1 _ _
    · exact hasSum_K1 _ _
    · exact hasSum_Koff _ _
    · exact hasSum_Kres _ _
    · exact hasSum_K1 _ _
  · simp only [h, ↓reduceIte]
    have : (fun k => Φ P X (q, k)) = fun _ => 0 := by
      funext k; unfold Φ; simp only [h, ↓reduceDIte]
    rw [this]
    exact hasSum_zero

/-! ### The sum over seeds -/

/-- The unselected part `Σ'_{g ∉ Sel} F_g`. -/
def Tun (P : Params) (X : State L) : Op L :=
  ∑' i : {i // i ∉ Weak.sel P X}, (X.ord.entry i.1).op

variable (P X) in
/-- The value of the word ledger. -/
def Gval : Op L :=
  (cj (Weak.Ahat_tot P X) (Tun P X) - Tun P X) +
  ∑ i ∈ Weak.short P X, (cj (Weak.Ahat_tot P X) (Weak.gd X i) - Weak.gd X i) +
  ∑ i ∈ Weak.short P X, (cj (Weak.Ahat_tot P X) (Weak.goff X i) -
    E1 (Weak.Ahat_tot P X) (Weak.goff X i)) +
  ∑ i ∈ (Weak.short P X).filter (· ∈ Weak.seeds P X),
    (E1 (Weak.Ahat_tot P X) (Weak.R P X i) - Weak.R P X i) +
  ∑ i ∈ (Weak.long P X).filter (· ∈ Weak.seeds P X),
    (cj (Weak.Ahat_tot P X) (X.ord.entry i).op - (X.ord.entry i).op)

theorem hasSum_T (hX : WellFormed P ω o X) :
    HasSum (fun i : {i // i ∉ Weak.sel P X} => (X.ord.entry i.1).op) (Tun P X) :=
  (Summable.of_norm (hX.j9.sum_ord.comp_injective Subtype.val_injective)).hasSum

theorem hasSum_cj_map {ι : Type*} {f : ι → Op L} {a : Op L} (h : HasSum f a) (A : Op L) :
    HasSum (fun i => cj A (f i)) (cj A a) := by
  have := h.mapL ((ContinuousLinearMap.mul ℂ (Op L) (exp A)).comp
    ((ContinuousLinearMap.mul ℂ (Op L)).flip (exp (-A))))
  unfold cj
  simp only [mul_assoc]
  exact this

theorem hasSum_fin {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    (hp : ∀ i, p i ↔ i ∈ s) (f : ι → Op L) :
    HasSum (fun i => if p i then f i else 0) (∑ i ∈ s, f i) := by
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ι) (s := s)
    (f := fun i => if p i then f i else 0) fun i hi => by simp [hp, hi]
  convert h using 1
  exact Finset.sum_congr rfl fun i hi => by simp [(hp i).2 hi]

theorem hasSum_unsel (f : X.ord.idx → Op L) {a : Op L}
    (h : HasSum (fun i : {i // i ∉ Weak.sel P X} => f i.1) a) :
    HasSum (fun i => if i ∉ Weak.sel P X then f i else 0) a := by
  refine (Function.Injective.hasSum_iff (g := fun i : {i // i ∉ Weak.sel P X} => i.1)
    Subtype.val_injective fun i hi => ?_).mp ?_
  · have : i ∈ Weak.sel P X := by
      by_contra hc; exact hi ⟨⟨i, hc⟩, rfl⟩
    simp [this]
  · convert h using 1
    funext i
    simp [i.2]

theorem hasSum_slice (κ : Weak.SeedKind) {a : Op L}
    (h : HasSum (fun i => g P X (i, κ)) a) :
    HasSum (fun q : X.ord.idx × Weak.SeedKind => if q.2 = κ then g P X (q.1, κ) else 0) a := by
  refine (Function.Injective.hasSum_iff (g := fun i : X.ord.idx => (i, κ))
    (fun i j e => (Prod.mk.inj e).1) fun q hq => ?_).mp ?_
  · have : q.2 ≠ κ := fun e => hq ⟨q.1, Prod.ext rfl e.symm⟩
    simp [this]
  · convert h using 1
    funext i
    simp

theorem hasSum_g (hX : WellFormed P ω o X) : HasSum (g P X) (Gval P X) := by
  have e : g P X = fun q =>
      (if q.2 = .unsel then g P X (q.1, .unsel) else 0) +
      (if q.2 = .diag then g P X (q.1, .diag) else 0) +
      (if q.2 = .off then g P X (q.1, .off) else 0) +
      (if q.2 = .res then g P X (q.1, .res) else 0) +
      (if q.2 = .long then g P X (q.1, .long) else 0) := by
    funext q
    obtain ⟨i, κ⟩ := q
    cases κ <;> simp
  rw [e]
  unfold Gval
  refine ((((hasSum_slice _ ?_).add (hasSum_slice _ ?_)).add (hasSum_slice _ ?_)).add
    (hasSum_slice _ ?_)).add (hasSum_slice _ ?_)
  · have hT := hasSum_T hX
    have h1 : HasSum (fun i : {i // i ∉ Weak.sel P X} =>
        cj (Weak.Ahat_tot P X) (X.ord.entry i.1).op - (X.ord.entry i.1).op)
        (cj (Weak.Ahat_tot P X) (Tun P X) - Tun P X) :=
      (hasSum_cj_map hT _).sub hT
    have h2 := hasSum_unsel (fun i =>
      cj (Weak.Ahat_tot P X) (X.ord.entry i).op - (X.ord.entry i).op) h1
    convert h2 using 1
    funext i
    unfold g V
    split_ifs <;> simp_all [Weak.ValidSeed]
  · have h2 := hasSum_fin (Weak.short P X) (fun i => i ∈ Weak.short P X) (fun i => Iff.rfl)
      (fun i => cj (Weak.Ahat_tot P X) (Weak.gd X i) - Weak.gd X i)
    convert h2 using 1
    funext i
    unfold g V
    split_ifs <;> simp_all [Weak.ValidSeed]
  · have h2 := hasSum_fin (Weak.short P X) (fun i => i ∈ Weak.short P X) (fun i => Iff.rfl)
      (fun i => cj (Weak.Ahat_tot P X) (Weak.goff X i) - E1 (Weak.Ahat_tot P X) (Weak.goff X i))
    convert h2 using 1
    funext i
    unfold g V
    split_ifs <;> simp_all [Weak.ValidSeed]
  · have h2 := hasSum_fin ((Weak.short P X).filter (· ∈ Weak.seeds P X))
      (fun i => i ∈ Weak.short P X ∧ i ∈ Weak.seeds P X) (fun i => by simp)
      (fun i => E1 (Weak.Ahat_tot P X) (Weak.R P X i) - Weak.R P X i)
    convert h2 using 1
    funext i
    unfold g V
    split_ifs <;> simp_all [Weak.ValidSeed]
  · have h2 := hasSum_fin ((Weak.long P X).filter (· ∈ Weak.seeds P X))
      (fun i => i ∈ Weak.long P X ∧ i ∈ Weak.seeds P X) (fun i => by simp)
      (fun i => cj (Weak.Ahat_tot P X) (X.ord.entry i).op - (X.ord.entry i).op)
    convert h2 using 1
    funext i
    unfold g V
    split_ifs <;> simp_all [Weak.ValidSeed]

/-! ### Words -/

/-- Words inject into the index of `Φ`. -/
def ι (w : Weak.Word P X) : (X.ord.idx × Weak.SeedKind) × KK P X :=
  (w.2.1.1.1, ⟨w.1, w.2.1.2⟩)

theorem ι_inj : Function.Injective (ι (P := P) (X := X)) := by
  rintro ⟨m, ⟨⟨s, ws⟩, hw⟩⟩ ⟨m', ⟨⟨s', ws'⟩, hw'⟩⟩ e
  simp only [ι, Prod.mk.injEq, Sigma.mk.inj_iff] at e
  obtain ⟨hs, rfl, hws⟩ := e
  have h1 : ws = ws' := eq_of_heq hws
  subst h1
  have h2 : s = s' := Subtype.ext hs
  subst h2
  rfl

theorem Φ_ι (w : Weak.Word P X) : Φ P X (ι w) = Weak.wOp P X w := by
  obtain ⟨m, ⟨⟨s, ws⟩, hm, hR⟩⟩ := w
  unfold Φ ι Weak.wOp
  simp only [s.2, ↓reduceDIte, hm, ↓reduceIte]

theorem Φ_off (hP : P.Valid) (hX : WellFormed P ω o X) (x : (X.ord.idx × Weak.SeedKind) × KK P X)
    (hx : x ∉ Set.range (ι (P := P) (X := X))) : Φ P X x = 0 := by
  obtain ⟨q, ⟨m, ws⟩⟩ := x
  unfold Φ
  split_ifs with h hm
  · have hz := nest_eq_zero P hP hX m ws (Weak.sBook P X ⟨q, h⟩) _
      (WeakB.sOp_supp hP hX ⟨q, h⟩) fun hR => hx ⟨⟨m, ⟨(⟨q, h⟩, ws), hm, hR⟩⟩, rfl⟩
    simp only at hz ⊢
    rw [hz, smul_zero]
  · rfl
  · rfl

theorem hasSum_words (hP : P.Valid) (hX : WellFormed P ω o X) :
    HasSum (Weak.wOp P X) (Gval P X) := by
  have hΦ := (Summable.of_norm (summable_normΦ hX)).hasSum
  have hg := hΦ.prod_fiberwise (hasSum_Φ_fibre hX)
  have e := hg.unique (hasSum_g hX)
  rw [e] at hΦ
  have h := (Function.Injective.hasSum_iff ι_inj (Φ_off hP hX)).mpr hΦ
  have e2 : Φ P X ∘ ι = Weak.wOp P X := funext Φ_ι
  rwa [e2] at h

theorem summable_words (hX : WellFormed P ω o X) :
    Summable fun w : Weak.Word P X => ‖Weak.wOp P X w‖ := by
  have h := (summable_normΦ hX).comp_injective (ι_inj (P := P) (X := X))
  convert h using 1
  funext w
  simp [Φ_ι]

/-! ### The frame -/

theorem work_out_aux (H : Op L) :
    ((X.S : Op L) * (exp (Weak.gen P X) * (X.U : Op L))) * H *
      star ((X.S : Op L) * (exp (Weak.gen P X) * (X.U : Op L))) =
    cj (Weak.Ahat_tot P X)
      (((X.S : Op L) * (X.U : Op L)) * H * star ((X.S : Op L) * (X.U : Op L))) := by
  rw [star_mul, star_mul]
  have h2 : star (exp (Weak.gen P X)) = exp (-Weak.gen P X) := by
    rw [star_exp, Weak.gen_skew]
  rw [h2]
  have h3 : exp (Weak.gen P X) = star (X.S : Op L) * exp (Weak.Ahat_tot P X) * (X.S : Op L) :=
    exp_unitary_conj X.S _
  have h4 : exp (-Weak.gen P X) =
      star (X.S : Op L) * exp (-Weak.Ahat_tot P X) * (X.S : Op L) := by
    rw [← exp_unitary_conj X.S]
    unfold Weak.gen
    congr 1
    noncomm_ring
  rw [h3, h4]
  unfold cj
  have hSS : (X.S : Op L) * star (X.S : Op L) = 1 := Unitary.coe_mul_star_self X.S
  generalize (X.S : Op L) = S at *
  generalize (X.U : Op L) = U at *
  generalize exp (Weak.Ahat_tot P X) = E
  generalize exp (-Weak.Ahat_tot P X) = E'
  rw [star_mul]
  simp only [mul_assoc]
  rw [hSS, mul_one, ← mul_assoc S (star S), hSS, one_mul]

theorem work_out (H : Op L) :
    (Weak.out P X).st.work H = cj (Weak.Ahat_tot P X) (X.work H) := by
  have hS : (Weak.out P X).st.S = X.S := rfl
  have hU : ((Weak.out P X).st.U : Op L) = exp (Weak.gen P X) * (X.U : Op L) := rfl
  unfold State.work Imbrie.inEigenbasis State.frame
  rw [Submonoid.coe_mul, Submonoid.coe_mul, hS, hU]
  rw [← work_out_aux H]

/-! ### Algebra -/

theorem sum_sel (f : X.ord.idx → Op L) :
    ∑ i ∈ Weak.sel P X, f i = ∑ i ∈ Weak.short P X, f i + ∑ i ∈ Weak.long P X, f i := by
  rw [add_comm]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

theorem cj_zero (A : Op L) : cj A 0 = 0 := by unfold cj; simp

theorem ad_D :
    ad (Weak.Ahat_tot P X) X.D = ∑ i ∈ Weak.short P X, (Weak.R P X i - Weak.goff X i) := by
  rw [ad_apply]
  unfold Weak.Ahat_tot
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : Weak.R P X i = Weak.goff X i + comm (Weak.Aghat P X i) X.D := by
    unfold Weak.R; simp only [WeakA.not_long_of_short P hi, ↓reduceIte]
  rw [this]; unfold comm; abel

theorem final_algebra (T : Op L) :
    cj (Weak.Ahat_tot P X) (X.D + (∑ i ∈ Weak.sel P X, (X.ord.entry i).op + T) + 0) =
      (X.D + ∑ i ∈ Weak.short P X, Weak.gd X i) +
        (T + ((cj (Weak.Ahat_tot P X) T - T) +
          ∑ i ∈ Weak.short P X, (cj (Weak.Ahat_tot P X) (Weak.gd X i) - Weak.gd X i) +
          ∑ i ∈ Weak.short P X, (cj (Weak.Ahat_tot P X) (Weak.goff X i) -
            E1 (Weak.Ahat_tot P X) (Weak.goff X i)) +
          ∑ i ∈ (Weak.short P X).filter (· ∈ Weak.seeds P X),
            (E1 (Weak.Ahat_tot P X) (Weak.R P X i) - Weak.R P X i) +
          ∑ i ∈ (Weak.long P X).filter (· ∈ Weak.seeds P X),
            (cj (Weak.Ahat_tot P X) (X.ord.entry i).op - (X.ord.entry i).op))) +
        ∑ i ∈ Weak.seeds P X, Weak.R P X i := by
  set A := Weak.Ahat_tot P X
  have hD : cj A X.D = X.D + ∑ i ∈ Weak.short P X,
      (E1 A (Weak.R P X i) - E1 A (Weak.goff X i)) := by
    have h := E1_ad A X.D
    rw [ad_D, E1_sum] at h
    simp only [E1_sub] at h
    rw [h]; abel
  have hF : ∀ i, (X.ord.entry i).op = Weak.gd X i + Weak.goff X i := fun i => by
    unfold Weak.goff; abel
  have hres : ∑ i ∈ (Weak.short P X).filter (· ∈ Weak.seeds P X),
      (E1 A (Weak.R P X i) - Weak.R P X i) =
      ∑ i ∈ Weak.short P X, (E1 A (Weak.R P X i) - Weak.R P X i) := by
    refine Finset.sum_filter_of_ne fun i hi hne => ?_
    refine Finset.mem_filter.2 ⟨WeakA.mem_short_sel P hi, fun hR => hne ?_⟩
    rw [hR, E1_zero, sub_zero]
  have hlong : ∑ i ∈ (Weak.long P X).filter (· ∈ Weak.seeds P X),
      (cj A (X.ord.entry i).op - (X.ord.entry i).op) =
      ∑ i ∈ Weak.long P X, (cj A (X.ord.entry i).op - (X.ord.entry i).op) := by
    refine Finset.sum_filter_of_ne fun i hi hne => ?_
    have hl := Finset.mem_filter.1 hi
    refine Finset.mem_filter.2 ⟨hl.1, fun hR => hne ?_⟩
    rw [WeakB.R_of_long P hl.2] at hR
    rw [hR, cj_zero, sub_zero]
  have hseeds : ∑ i ∈ Weak.seeds P X, Weak.R P X i =
      ∑ i ∈ Weak.short P X, Weak.R P X i + ∑ i ∈ Weak.long P X, (X.ord.entry i).op := by
    unfold Weak.seeds
    rw [Finset.sum_filter_ne_zero, sum_sel]
    congr 1
    exact Finset.sum_congr rfl fun i hi => WeakB.R_of_long P (Finset.mem_filter.1 hi).2
  rw [hres, hlong, hseeds, add_zero, cj_add, cj_add, cj_sum, sum_sel, hD]
  simp only [hF, cj_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

end NormJ9

open NormJ9

variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

section T1W
variable {X : State L} (hP : P.Valid) (hω : AJGood.UnitBox ω) (hX : WellFormed P ω o X)
  (hG : X.GradedFinite) (hQ : X.NoPending)
include hP hω hX hG hQ

set_option linter.unusedVariables false in
/-- **(J9) after the weak pass** (T4(a) per pass). The work order's `weak_j9`, verbatim. -/
theorem weak_j9' (θ0 : ℝ) (hS : P.Small θ0) : J9 P ω o (Weak.out P X).st := by
  have : IsEmpty X.pend.idx := hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (j | i)
    · exact hX.j9.diag j
    · exact WeakB.pinch_isDiag _
  · refine Summable.sum _ ?_ ?_
    · exact hX.j9.sum_ord.comp_injective Subtype.val_injective
    · exact summable_words hX
  · refine Summable.sum _ ?_ ?_
    · exact Summable.of_finite
    · exact Summable.of_finite
  · -- the three sums
    have hord : HasSum (fun k => ((Weak.out P X).st.ord.entry k).op)
        (Tun P X + Gval P X) :=
      HasSum.sum (hasSum_T hX) (hasSum_words hP hX)
    have hpend : HasSum (fun q => ((Weak.out P X).st.pend.entry q).op)
        (0 + ∑ i ∈ Weak.seeds P X, Weak.R P X i) := by
      refine HasSum.sum hasSum_empty ?_
      have h := hasSum_fintype (fun i : {i // i ∈ Weak.seeds P X} => Weak.R P X i.1)
      rw [Finset.sum_coe_sort (Weak.seeds P X) (Weak.R P X)] at h
      exact h
    have hD : (Weak.out P X).st.D = X.D + ∑ i ∈ Weak.short P X, Weak.gd X i := by
      unfold State.D
      show ∑ j : X.aIdx ⊕ {i // i ∈ Weak.short P X}, ((Weak.interState P X).atom j).op = _
      rw [Fintype.sum_sum_type]
      congr 1
      exact Finset.sum_coe_sort (Weak.short P X) (Weak.gd X)
    have hF : HasSum (fun i => (X.ord.entry i).op)
        (∑ i ∈ Weak.sel P X, (X.ord.entry i).op + Tun P X) := by
      have e : (fun i => (X.ord.entry i).op) = fun i =>
          (if i ∈ Weak.sel P X then (X.ord.entry i).op else 0) +
          (if i ∉ Weak.sel P X then (X.ord.entry i).op else 0) := by
        funext i; by_cases h : i ∈ Weak.sel P X <;> simp [h]
      have h := (hasSum_fin (Weak.sel P X) (fun i => i ∈ Weak.sel P X) (fun i => Iff.rfl)
        (fun i => (X.ord.entry i).op)).add
        (hasSum_unsel (fun i => (X.ord.entry i).op) (hasSum_T hX))
      rw [← e] at h
      exact h
    rw [work_out, hX.j9.replay, hF.tsum_eq, tsum_empty, hord.tsum_eq, hpend.tsum_eq, zero_add, hD]
    exact final_algebra (Tun P X)

end T1W

end PX
