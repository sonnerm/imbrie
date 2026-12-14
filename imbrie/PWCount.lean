import imbrie.PXCountWord

/-! # PW · the count of one pass with a pending class (`pending_inventory.md` §3, 6.1)

Pure combinatorics, weights in `ℝ≥0∞`, as `PXCount*`. A `GPass` is a PX `Count.Pass` plus the
pending stock *before* the pass: grade, anchor, weight, extent, and the grade `n_o` of the origin
of every pending record. Its fields are the facts the count reads: grade `≥ 1` ((J0).pend),
`n_o ≤ p_q` ((P3)), the origin floor `n_o < a_k` ((Of)), and the extent size
`|ext_q| ≤ 10 s p_q` ((P3) reach form with `RegBound`; `PWCountLink.gskel` derives it).

Derived inventories: `pendInv` (the whole pending stock at `(y,n)`), `pwordInv` (the pending
*words*, grade above the origin's: these count with the ordinary ledger in (ord⁺)), `qwordInv`
(the q-words of W10′: an old pending record as seed, `m ≥ 1` accepted shells admissible from its
extent).

Frozen (OPEN, batch C-a of `PW_workorder.md`):

* `GPass.words_le`: all words of the pass (ordinary seeds, including `R_g` and long `F_g`, and
  pending seeds) at `(y,p)` weigh at most `(p − a′)·P_0(p)·W(p)·D^p`, from (ord⁺), (res) and the
  positive-atom inventory at clock `k`. The seed bound is `P_0(n) D^n` at every `n ≥ 1`.
* `GPass.out_le`: the three clauses (ord⁺), (res), (res⁺) after the pass with `D_k = Dnext`,
  and (pos), from the same hypotheses. This is `pending_inventory.md` §3.2 "the pass". -/

noncomputable section
open scoped ENNReal BigOperators
open Finset Real

namespace PX.PW

open PX.Count

/-- **One pass with a pending class**, through weights. `Pend` is the pending stock before the
pass (it may be infinite). -/
structure GPass (Site : Type) (K : Consts) extends Pass Site K where
  Pend : Type
  qgrade : Pend → ℕ
  qanchor : Pend → Site
  qweight : Pend → ℝ≥0∞
  /-- the extent `ext_q`. -/
  qext : Pend → Finset Cell
  /-- the grade `n_o` of the origin of `q`. -/
  qn : Pend → ℕ
  qgrade_pos : ∀ q, 1 ≤ qgrade q
  /-- (P3): `n_o ≤ p_q`. -/
  qn_le : ∀ q, qn q ≤ qgrade q
  /-- (Of): the origin floor `n_o < a_k`. -/
  qn_lt : ∀ q, qn q < a
  /-- (P3) reach form with `RegBound`: `|ext_q| ≤ s(p_q − n_o) + 10 s n_o ≤ 10 s p_q`. -/
  qext_card : ∀ q, (qext q).card ≤ 10 * K.s * qgrade q

/-! ### Auxiliary lemmas (generic seeds; regrouping by grade) -/

section Aux

open Classical

/-- **The words of one seed**, with any initial cell set `X₀` of at most `10 s n` cells (when the
seed weight is nonzero): at most `w · Φ(p − n)`, and nothing unless `n + a′ ≤ p`. -/
theorem wordsGen {Site : Type} {K : Consts} (X : Pass Site K) (ha : 1 ≤ X.ashell) {κ D : ℝ}
    (hsh : ∀ z q, X.shellInv z q ≤ ENNReal.ofReal (Psh (K.crowd κ) q) * ENNReal.ofReal D ^ q)
    (X₀ : Finset X.Cell) (x y : Site) (n p : ℕ) (w : ℝ≥0∞)
    (hc : w ≠ 0 → X₀.card ≤ 10 * K.s * n) :
    ∑' m : ℕ, ∑ f : Fin m → X.Sh,
      (if 1 ≤ m ∧ X.AdmFrom X₀ f ∧ x = y ∧ n + ∑ i, X.sgrade (f i) = p
        then Pass.cm m * w * ∏ i, X.sweight (f i) else 0) ≤
      (if x = y ∧ n + X.ashell ≤ p then w else 0) * X.Phi κ p D (p - n) := by
  rw [tsum_eq_sum (s := range (p + 1))]
  · unfold Pass.Phi
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    by_cases hc' : x = y ∧ n + X.ashell ≤ p
    · by_cases hm : 1 ≤ m
      · rw [ite_eq_left hc', ite_eq_left hm]
        by_cases hw : w = 0
        · simp [hw]
        have hv2 := hc hw
        calc ∑ f : Fin m → X.Sh, (if 1 ≤ m ∧ X.AdmFrom X₀ f ∧ x = y ∧
              n + ∑ i, X.sgrade (f i) = p then Pass.cm m * w * ∏ i, X.sweight (f i) else 0)
            = ∑ f : Fin m → X.Sh, Pass.cm m * w *
                (if X.AdmFrom X₀ f ∧ ∑ i, X.sgrade (f i) = p - n
                  then ∏ i, X.sweight (f i) else 0) := by
              refine Finset.sum_congr rfl fun f _ => ?_
              by_cases h' : X.AdmFrom X₀ f ∧ ∑ i, X.sgrade (f i) = p - n
              · rw [ite_eq_left ⟨hm, h'.1, hc'.1, by omega⟩, ite_eq_left h']
              · rw [ite_eq_right (fun h => h' ⟨h.2.1, by omega⟩), ite_eq_right h', mul_zero]
          _ = Pass.cm m * w * ∑ f : Fin m → X.Sh,
                (if X.AdmFrom X₀ f ∧ ∑ i, X.sgrade (f i) = p - n
                  then ∏ i, X.sweight (f i) else 0) := by rw [Finset.mul_sum]
          _ ≤ Pass.cm m * w * comp (X.Gw κ p D) m (p - n) := by
              gcongr
              refine X.adm_sum_le hsh p m _ _ ?_
              have h3 : K.s * (p - n) + K.s * n = K.s * p := by
                rw [← mul_add, Nat.sub_add_cancel (by omega)]
              have h4 : 10 * K.s * n + K.s * (p - n) ≤ 10 * K.s * p := by
                rw [mul_assoc, mul_assoc, ← h3]; omega
              omega
          _ = w * (Pass.cm m * comp (X.Gw κ p D) m (p - n)) := by ring
      · rw [ite_eq_right hm, mul_zero]
        refine le_of_eq (Finset.sum_eq_zero fun f _ => ?_)
        rw [ite_eq_right fun h => hm h.1]
    · rw [ite_eq_right hc', zero_mul]
      refine le_of_eq (Finset.sum_eq_zero fun f _ => ?_)
      rw [ite_eq_right]
      rintro ⟨h1, h2, h3, h4⟩
      apply hc' ⟨h3, ?_⟩
      have h2' : X.sgrade (f ⟨0, h1⟩) ≤ ∑ i, X.sgrade (f i) :=
        Finset.single_le_sum (f := fun i => X.sgrade (f i)) (fun _ _ => Nat.zero_le _)
          (mem_univ _)
      have := X.sgrade_ge (f ⟨0, h1⟩)
      omega
  · intro m hm
    rw [mem_range, not_lt] at hm
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [ite_eq_right_iff]
    intro h
    exfalso
    have : m ≤ ∑ i, X.sgrade (f i) := by
      calc m = ∑ _i : Fin m, 1 := by simp
        _ ≤ ∑ i, X.sgrade (f i) := Finset.sum_le_sum fun i _ => ha.trans (X.sgrade_ge (f i))
    omega

/-- Regrouping a sum over an index type by grade. -/
theorem regroup {Site ι : Type} (anc : ι → Site) (gr : ι → ℕ) (w : ι → ℝ≥0∞) (c : ℕ → ℝ≥0∞)
    (y : Site) (Q : ℕ → Prop) [DecidablePred Q] (T : ℕ) (hQ : ∀ n, Q n → n < T) :
    ∑' i, (if anc i = y ∧ Q (gr i) then w i else 0) * c (gr i) =
      ∑ n ∈ range T, if Q n then (∑' i, if anc i = y ∧ gr i = n then w i else 0) * c n else 0 := by
  have h1 : ∀ n, (if Q n then (∑' i, if anc i = y ∧ gr i = n then w i else 0) * c n else 0) =
      ∑' i, (if Q n ∧ anc i = y ∧ gr i = n then w i * c n else 0) := by
    intro n
    by_cases hn : Q n
    · rw [ite_eq_left hn, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun i => ?_
      by_cases h : anc i = y ∧ gr i = n
      · rw [ite_eq_left h, ite_eq_left ⟨hn, h⟩]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.2), zero_mul]
    · simp [hn]
  simp_rw [h1]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine tsum_congr fun i => ?_
  by_cases h : anc i = y ∧ Q (gr i)
  · rw [ite_eq_left h, Finset.sum_eq_single_of_mem (gr i) (mem_range.2 (hQ _ h.2))]
    · rw [ite_eq_left ⟨h.2, h.1, rfl⟩]
    · intro n _ hne
      rw [ite_eq_right]
      rintro ⟨_, _, h3⟩
      exact hne h3.symm
  · rw [ite_eq_right h, zero_mul]
    refine (Finset.sum_eq_zero fun n _ => ?_).symm
    rw [ite_eq_right]
    rintro ⟨h1, h2, h3⟩
    exact h ⟨h2, h3 ▸ h1⟩

end Aux

namespace GPass

open Classical

variable {Site : Type} {K : Consts} (X : GPass Site K)

/-- The pending stock at `(y, n)`. -/
def pendInv (y : Site) (n : ℕ) : ℝ≥0∞ :=
  ∑' q, if X.qanchor q = y ∧ X.qgrade q = n then X.qweight q else 0

/-- The pending *words* at `(y, n)`: grade above the origin's. -/
def pwordInv (y : Site) (n : ℕ) : ℝ≥0∞ :=
  ∑' q, if X.qanchor q = y ∧ X.qgrade q = n ∧ X.qn q < n then X.qweight q else 0

/-- **The q-words of W10′** at `(y, p)`: seed an old pending record `q`, `m ≥ 1` accepted
shells admissible from `ext_q`, grade `p_q + Σ p_{t_i}`, weight `c_m α_q ∏ α_{t_i}`. -/
def qwordInv (y : Site) (p : ℕ) : ℝ≥0∞ :=
  ∑' q, ∑' m : ℕ, ∑ f : Fin m → X.Sh,
    if 1 ≤ m ∧ X.toPass.AdmFrom (X.qext q) f ∧ X.qanchor q = y ∧
        X.qgrade q + ∑ i, X.toPass.sgrade (f i) = p
      then Pass.cm m * X.qweight q * ∏ i, X.toPass.sweight (f i) else 0

/-- The word factor `W(p) = (p/a′) E^{p/a′}` of `Phi_le`. -/
def Wf (θ : ℝ) (p : ℕ) : ℝ :=
  ((p : ℝ) / X.ashell) * Ebase (K.crowd (c2 θ)) X.ashell ^ ((p : ℝ) / X.ashell)

/-- **The seeds at one anchor and grade** (`pending_inventory.md` §3.2, "Seeds"): the ordinary
seeds and the pending stock at `(y, n)` together weigh at most `P_0(n) D^n` for `n ≥ 1` (and
nothing at `n = 0`). -/
lemma seedTot_le (hK : K.Ok) (ha : 1 ≤ X.ashell) (hab : X.a ≤ X.b) {D : ℝ}
    (hord : ∀ y n, X.recInv y n + X.pwordInv y n ≤ ENNReal.ofReal D ^ n)
    (hres : ∀ y n, X.pendInv y n ≤ ENNReal.ofReal (K.Cres * (1 + (n : ℝ)) ^ 5) *
      ENNReal.ofReal D ^ n) (y : Site) (n : ℕ) :
    (∑' sd : X.Rec × Pass.Kind,
        if X.ranchor sd.1 = y ∧ X.rgrade sd.1 = n then X.seedWeight sd else 0) + X.pendInv y n ≤
      if 1 ≤ n then ENNReal.ofReal (P0 K n) * ENNReal.ofReal D ^ n else 0 := by
  have hC := hK.Cres_ge
  have hrec : ∀ y n, X.recInv y n ≤ ENNReal.ofReal D ^ n := fun y n => le_self_add.trans (hord y n)
  have hs := X.toPass.seedInv_le hK hab hrec y n
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (P0 K n) := by
    have hx : (1 : ℝ) ≤ (1 + (n : ℝ)) ^ 5 :=
      one_le_pow₀ (by linarith [n.cast_nonneg (α := ℝ)])
    rw [← ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal
    unfold P0; exact one_le_mul_of_one_le_of_one_le (by linarith) hx
  have hale := X.ashell_le_a
  by_cases han : X.a ≤ n
  · have hn : 1 ≤ n := by omega
    rw [ite_eq_left hn]
    rw [ite_eq_left han] at hs
    have hp : X.pendInv y n ≤ X.pwordInv y n := by
      unfold pendInv pwordInv
      refine ENNReal.tsum_le_tsum fun q => ?_
      by_cases h : X.qanchor q = y ∧ X.qgrade q = n
      · have := X.qn_lt q
        rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2, by omega⟩]
      · rw [ite_eq_right h]; exact bot_le
    have hs' : (∑' sd : X.Rec × Pass.Kind,
        if X.ranchor sd.1 = y ∧ X.rgrade sd.1 = n then X.seedWeight sd else 0) ≤
        ENNReal.ofReal (P0 K n) * X.recInv y n := by
      rw [ENNReal.tsum_prod']
      calc ∑' g, ∑' k, (if X.ranchor (g, k).1 = y ∧ X.rgrade (g, k).1 = n
            then X.seedWeight (g, k) else 0)
          ≤ ∑' g, ENNReal.ofReal (P0 K n) *
              (if X.ranchor g = y ∧ X.rgrade g = n then X.rweight g else 0) := by
            refine ENNReal.tsum_le_tsum fun g => ?_
            rw [tsum_fintype]
            by_cases hg : X.ranchor g = y ∧ X.rgrade g = n
            · simp only [hg, and_self, ite_true]
              rw [← hg.2]
              exact X.toPass.seed_record_le hK g
            · simp [hg]
        _ = ENNReal.ofReal (P0 K n) * X.recInv y n := by rw [ENNReal.tsum_mul_left]; rfl
    calc _ ≤ ENNReal.ofReal (P0 K n) * X.recInv y n + X.pwordInv y n := by gcongr
      _ ≤ ENNReal.ofReal (P0 K n) * X.recInv y n + ENNReal.ofReal (P0 K n) * X.pwordInv y n := by
          gcongr
          calc X.pwordInv y n = 1 * X.pwordInv y n := (one_mul _).symm
            _ ≤ _ := by gcongr
      _ = ENNReal.ofReal (P0 K n) * (X.recInv y n + X.pwordInv y n) := by rw [mul_add]
      _ ≤ _ := by gcongr; exact hord y n
  · rw [ite_eq_right han] at hs
    have hs0 : (∑' sd : X.Rec × Pass.Kind,
        if X.ranchor sd.1 = y ∧ X.rgrade sd.1 = n then X.seedWeight sd else 0) = 0 :=
      le_antisymm hs bot_le
    rw [hs0, zero_add]
    by_cases hn : 1 ≤ n
    · rw [ite_eq_left hn]
      refine (hres y n).trans ?_
      gcongr
      unfold P0
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have : n = 0 := by omega
      subst this
      rw [ite_eq_right hn]
      refine le_of_eq (ENNReal.tsum_eq_zero.2 fun q => ?_)
      rw [ite_eq_right]
      rintro ⟨_, h2⟩
      have := X.qgrade_pos q
      omega

/-- **C-a-1 (OPEN) the words of one pass with pending seeds** (`pending_inventory.md` §3.2,
"Seeds" and "Words"). Hypotheses at clock `k` with `D = D_{k−1} ≥ 1`: (ord⁺) `hord`, (res)
`hres` for the pending stock, the positive atoms `hpos`, and `D δ ≤ θ` (crowding). The seeds at
`(y, n)` weigh at most `P_0(n) D^n` for every `n ≥ 1`: ordinary ones at `n ≥ a` (`seed_record_le`
with (ord⁺)), pending words (`≤ D^n`), origin records only at `n < a` ((Of); `≤ C_res(1+n)^5 D^n`).
Each seed has at most `10 s n` cells (`rbase_card`, `qext_card`), so `seed_words_le`/`Phi_le`
apply; there are at most `p − a′` seed grades. -/
theorem words_le (hK : K.Ok) (ha : 1 ≤ X.ashell) (hab : X.a ≤ X.b) {D θ : ℝ} (hD : 1 ≤ D)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hDδ : ENNReal.ofReal D * X.δ ≤ ENNReal.ofReal θ)
    (hord : ∀ y n, X.recInv y n + X.pwordInv y n ≤ ENNReal.ofReal D ^ n)
    (hpos : ∀ z j, X.posInv z j ≤ ENNReal.ofReal D ^ j)
    (hres : ∀ y n, X.pendInv y n ≤ ENNReal.ofReal (K.Cres * (1 + (n : ℝ)) ^ 5) *
      ENNReal.ofReal D ^ n)
    (y : Site) (p : ℕ) :
    X.wordInv y p + X.qwordInv y p ≤
      ENNReal.ofReal (((p - X.ashell : ℕ) : ℝ) * P0 K p * X.Wf θ p) * ENNReal.ofReal D ^ p := by
  set κ := c2 θ with hκ
  have hK' : (K.crowd κ).Ok := Consts.crowd_ok hK (one_le_c2 hθ0 hθ1)
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hrec : ∀ y n, X.recInv y n ≤ ENNReal.ofReal D ^ n := fun y n => le_self_add.trans (hord y n)
  have hsh := X.toPass.shellInv_le hK hθ0 hθ1 hDδ hrec hpos
  set W : ℝ := ((p : ℝ) / X.ashell) * Ebase (K.crowd κ) X.ashell ^ ((p : ℝ) / X.ashell) with hWdef
  have hW : 0 ≤ W := by
    have : 0 ≤ Ebase (K.crowd κ) X.ashell := by
      have := hK'.Ksh_ge; have := hK'.s_pos; have := hK'.Ke_pos; have := hK'.Cph_pos
      unfold Ebase Kcnt; positivity
    have := Real.rpow_nonneg this ((p : ℝ) / X.ashell)
    positivity
  have hP0 : ∀ n, 0 ≤ P0 K n := fun n => by have := hK.Cres_ge; unfold P0; positivity
  have h1 : X.wordInv y p ≤ ∑' sd : X.Rec × Pass.Kind,
      (if X.ranchor sd.1 = y ∧ (X.rgrade sd.1 + X.ashell ≤ p) then X.seedWeight sd else 0) *
        X.toPass.Phi κ p D (p - X.rgrade sd.1) := by
    refine ENNReal.tsum_le_tsum fun sd => ?_
    exact wordsGen X.toPass ha hsh _ _ y _ p _ fun hw => (X.toPass.seed_valid hab sd hw).2
  have h2 : X.qwordInv y p ≤ ∑' q : X.Pend,
      (if X.qanchor q = y ∧ (X.qgrade q + X.ashell ≤ p) then X.qweight q else 0) *
        X.toPass.Phi κ p D (p - X.qgrade q) := by
    unfold qwordInv
    refine ENNReal.tsum_le_tsum fun q => ?_
    exact wordsGen X.toPass ha hsh (X.qext q) _ y _ p _ fun _ => X.qext_card q
  have h3 : (∑' sd : X.Rec × Pass.Kind,
      (if X.ranchor sd.1 = y ∧ (X.rgrade sd.1 + X.ashell ≤ p) then X.seedWeight sd else 0) *
        X.toPass.Phi κ p D (p - X.rgrade sd.1)) =
      ∑ n ∈ range (p + 1), if n + X.ashell ≤ p then
        (∑' sd : X.Rec × Pass.Kind, if X.ranchor sd.1 = y ∧ X.rgrade sd.1 = n then X.seedWeight sd
          else 0) * X.toPass.Phi κ p D (p - n) else 0 :=
    regroup (fun sd : X.Rec × Pass.Kind => X.ranchor sd.1) (fun sd => X.rgrade sd.1)
      (fun sd => X.seedWeight sd) (fun n => X.toPass.Phi κ p D (p - n)) y
      (fun n => n + X.ashell ≤ p) (p + 1) (fun n hn => by omega)
  have h4 : (∑' q : X.Pend,
      (if X.qanchor q = y ∧ (X.qgrade q + X.ashell ≤ p) then X.qweight q else 0) *
        X.toPass.Phi κ p D (p - X.qgrade q)) =
      ∑ n ∈ range (p + 1), if n + X.ashell ≤ p then
        X.pendInv y n * X.toPass.Phi κ p D (p - n) else 0 :=
    regroup X.qanchor X.qgrade X.qweight (fun n => X.toPass.Phi κ p D (p - n)) y
      (fun n => n + X.ashell ≤ p) (p + 1) (fun n hn => by omega)
  have hterm : ∀ n ∈ range (p + 1),
      ((if n + X.ashell ≤ p then
        (∑' sd : X.Rec × Pass.Kind, if X.ranchor sd.1 = y ∧ X.rgrade sd.1 = n then X.seedWeight sd
          else 0) * X.toPass.Phi κ p D (p - n) else 0) +
      (if n + X.ashell ≤ p then X.pendInv y n * X.toPass.Phi κ p D (p - n) else 0)) ≤
      ENNReal.ofReal (if n + X.ashell ≤ p ∧ 1 ≤ n then P0 K p * W * D ^ p else 0) := by
    intro n hn
    have hnp : n ≤ p := Nat.lt_succ_iff.1 (mem_range.1 hn)
    by_cases hQ : n + X.ashell ≤ p
    · rw [ite_eq_left hQ, ite_eq_left hQ, ← add_mul]
      have hS := X.seedTot_le hK ha hab hord hres y n
      by_cases hn1 : 1 ≤ n
      · rw [ite_eq_left hn1] at hS
        rw [ite_eq_left ⟨hQ, hn1⟩]
        calc _ ≤ (ENNReal.ofReal (P0 K n) * ENNReal.ofReal D ^ n) *
              (ENNReal.ofReal W * ENNReal.ofReal (D ^ (p - n))) := by
              gcongr
              exact X.toPass.Phi_le hK' ha hD0 (Nat.sub_le p n)
          _ = ENNReal.ofReal (P0 K n * W * D ^ p) := by
              have e : P0 K n * W * D ^ p = (P0 K n * D ^ n) * (W * D ^ (p - n)) := by
                rw [show D ^ p = D ^ n * D ^ (p - n) by rw [← pow_add, Nat.add_sub_cancel' hnp]]
                ring
              rw [e, ENNReal.ofReal_mul (mul_nonneg (hP0 n) (pow_nonneg hD0 n)),
                ENNReal.ofReal_mul (hP0 n), ENNReal.ofReal_mul hW, ENNReal.ofReal_pow hD0,
                ENNReal.ofReal_pow hD0]
          _ ≤ _ := by
              apply ENNReal.ofReal_le_ofReal
              have hPnp : P0 K n ≤ P0 K p := by
                unfold P0
                have : (n : ℝ) ≤ p := by exact_mod_cast hnp
                have := hK.Cres_ge
                gcongr
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPnp hW)
                (pow_nonneg hD0 p)
      · rw [ite_eq_right hn1] at hS
        rw [le_antisymm hS bot_le, zero_mul]
        exact bot_le
    · rw [ite_eq_right hQ, ite_eq_right hQ, ite_eq_right (fun h => hQ h.1)]
      simp
  have hsum : ∑ n ∈ range (p + 1),
      ENNReal.ofReal (if n + X.ashell ≤ p ∧ 1 ≤ n then P0 K p * W * D ^ p else 0) =
      ENNReal.ofReal (((p - X.ashell : ℕ) : ℝ) * (P0 K p * W * D ^ p)) := by
    have hnn : ∀ n, 0 ≤ (if n + X.ashell ≤ p ∧ 1 ≤ n then P0 K p * W * D ^ p else 0) := by
      intro n
      have := hP0 p
      have := pow_nonneg hD0 p
      split_ifs <;> positivity
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => hnn n]
    congr 1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : (range (p + 1)).filter (fun n => n + X.ashell ≤ p ∧ 1 ≤ n) = Ico 1 (p - X.ashell + 1) := by
      ext n; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [this, Nat.card_Ico]
    simp
  calc X.wordInv y p + X.qwordInv y p
      ≤ _ + _ := add_le_add h1 h2
    _ = _ := by rw [h3, h4, ← Finset.sum_add_distrib]
    _ ≤ ∑ n ∈ range (p + 1),
        ENNReal.ofReal (if n + X.ashell ≤ p ∧ 1 ≤ n then P0 K p * W * D ^ p else 0) :=
        Finset.sum_le_sum hterm
    _ = _ := hsum
    _ = _ := by
        have hWf : X.Wf θ p = W := rfl
        rw [hWf, ← ENNReal.ofReal_pow hD0, ← ENNReal.ofReal_mul
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hP0 p)) hW)]
        congr 1
        ring

/-- **C-a-2 (OPEN) the inventory after one pass** (`pending_inventory.md` §3.2, "The pass"), with
`D_k = Dnext (K.crowd (c2 θ)) D a′`. `N` is the residual register `N^R` and `Np` the positive
register `N⁺` at clock `k`, as functions; `hN` is `Hist.resReg` read on the pending stock. The
four conclusions: (ord⁺) for `W ∪ pending words ∪ new words`; (res) and (res⁺) (floor `b`) for
`N^R + R_g + new pending words` (bounded through all new words); (pos). -/
theorem out_le (hK : K.Ok) (ha : 1 ≤ X.ashell) (hab : X.a ≤ X.b) {D θ : ℝ} (hD : 1 ≤ D)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hDδ : ENNReal.ofReal D * X.δ ≤ ENNReal.ofReal θ)
    (N Np : Site → ℕ → ℝ≥0∞)
    (hord : ∀ y n, X.recInv y n + X.pwordInv y n ≤ ENNReal.ofReal D ^ n)
    (hpos : ∀ z j, X.posInv z j ≤ ENNReal.ofReal D ^ j)
    (hN : ∀ y n, X.pendInv y n ≤ N y n)
    (hres : ∀ y n, N y n ≤ ENNReal.ofReal (K.Cres * (1 + (n : ℝ)) ^ 5) * ENNReal.ofReal D ^ n)
    (hresHi : ∀ y n, X.a ≤ n → N y n ≤ ENNReal.ofReal D ^ n)
    (hNp : ∀ y n, Np y n ≤ ENNReal.ofReal D ^ n)
    (y : Site) (p : ℕ) :
    X.oldInv y p + X.pwordInv y p + X.wordInv y p + X.qwordInv y p ≤
        ENNReal.ofReal (Dnext (K.crowd (c2 θ)) D X.ashell ^ p) ∧
      N y p + X.resNew y p + X.wordInv y p + X.qwordInv y p ≤
        ENNReal.ofReal (K.Cres * (1 + (p : ℝ)) ^ 5) *
          ENNReal.ofReal (Dnext (K.crowd (c2 θ)) D X.ashell ^ p) ∧
      (X.b ≤ p → N y p + X.resNew y p + X.wordInv y p + X.qwordInv y p ≤
        ENNReal.ofReal (Dnext (K.crowd (c2 θ)) D X.ashell ^ p)) ∧
      Np y p + X.promoted y p ≤ ENNReal.ofReal (Dnext (K.crowd (c2 θ)) D X.ashell ^ p) := by
  set κ := c2 θ with hκ
  have hale := X.ashell_le_a
  have hK' : (K.crowd κ).Ok := Consts.crowd_ok hK (one_le_c2 hθ0 hθ1)
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hrec : ∀ y n, X.recInv y n ≤ ENNReal.ofReal D ^ n := fun y n => le_self_add.trans (hord y n)
  have hres' : ∀ y n, X.pendInv y n ≤ ENNReal.ofReal (K.Cres * (1 + (n : ℝ)) ^ 5) *
      ENNReal.ofReal D ^ n := fun y n => (hN y n).trans (hres y n)
  have hWL := X.words_le hK ha hab hD hθ0 hθ1 hDδ hord hpos hres' y p
  set W : ℝ := X.Wf θ p with hWdef
  have hP0 : ∀ n, 0 ≤ P0 K n := fun n => by have := hK.Cres_ge; unfold P0; positivity
  have hP1 : 1 ≤ P0 K p := by
    have := hK.Cres_ge
    have hx : (1 : ℝ) ≤ (1 + (p : ℝ)) ^ 5 :=
      one_le_pow₀ (by linarith [p.cast_nonneg (α := ℝ)])
    unfold P0; exact one_le_mul_of_one_le_of_one_le (by linarith) hx
  have hE1 : 1 ≤ Ebase (K.crowd κ) X.ashell := Ebase_ge_one _ hK' ha
  have hW0 : 0 ≤ W := by
    have h0 : 0 ≤ Ebase (K.crowd κ) X.ashell := by linarith
    have := Real.rpow_nonneg h0 ((p : ℝ) / X.ashell)
    show 0 ≤ ((p : ℝ) / X.ashell) * Ebase (K.crowd κ) X.ashell ^ ((p : ℝ) / X.ashell)
    positivity
  have hW1 : X.ashell ≤ p → 1 ≤ W := by
    intro hap
    have hA : (1 : ℝ) ≤ X.ashell := by exact_mod_cast ha
    have h1 : (1 : ℝ) ≤ (p : ℝ) / X.ashell := by
      rw [le_div_iff₀ (by linarith)]
      have : (X.ashell : ℝ) ≤ p := by exact_mod_cast hap
      linarith
    have h2 : (1 : ℝ) ≤ Ebase (K.crowd κ) X.ashell ^ ((p : ℝ) / X.ashell) :=
      Real.one_le_rpow hE1 (by linarith)
    show 1 ≤ ((p : ℝ) / X.ashell) * Ebase (K.crowd κ) X.ashell ^ ((p : ℝ) / X.ashell)
    exact one_le_mul_of_one_le_of_one_le h1 h2
  set c : ℝ := K.Cres * (1 + (p : ℝ)) ^ 5 with hc
  have hc1 : 1 ≤ c := by
    have := hK.Cres_ge
    have hx : (1 : ℝ) ≤ (1 + (p : ℝ)) ^ 5 :=
      one_le_pow₀ (by linarith [p.cast_nonneg (α := ℝ)])
    rw [hc]; exact one_le_mul_of_one_le_of_one_le (by linarith) hx
  have hc0 : 0 ≤ c := by linarith
  set d : ℝ := D ^ p with hd
  have hd0 : 0 ≤ d := pow_nonneg hD0 p
  have hDp : ENNReal.ofReal D ^ p = ENNReal.ofReal d := (ENNReal.ofReal_pow hD0 p).symm
  set Dk : ℝ := Dnext (K.crowd κ) D X.ashell ^ p with hDkdef
  set x : ℝ := ((p - X.ashell : ℕ) : ℝ) * P0 K p * W with hxdef
  set x' : ℝ := ((p + 1 - X.ashell : ℕ) : ℝ) * P0 K p * W with hx'def
  have hx0 : 0 ≤ x := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hP0 p)) hW0
  have hxx' : x ≤ x' := by
    have hsub : ((p - X.ashell : ℕ) : ℝ) ≤ ((p + 1 - X.ashell : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_right (Nat.le_succ p) _
    rw [hxdef, hx'def]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsub (hP0 p)) hW0
  have hx'1 : X.ashell ≤ p → x + 1 ≤ x' := by
    intro hap
    have e : ((p + 1 - X.ashell : ℕ) : ℝ) = ((p - X.ashell : ℕ) : ℝ) + 1 := by
      rw [show p + 1 - X.ashell = (p - X.ashell) + 1 by omega]; push_cast; ring
    have hPW : 1 ≤ P0 K p * W := one_le_mul_of_one_le_of_one_le hP1 (hW1 hap)
    rw [hxdef, hx'def, e, add_mul, one_mul, add_mul]; exact add_le_add le_rfl hPW
  have hDk : d * (1 + x') ≤ Dk := by
    have h3 := recurrence_le (K.crowd κ) hK' (p := p) ha
    have e : Dk = d * exp (Cinvt (K.crowd κ) * log (exp 1 * X.ashell) / X.ashell) ^ p := by
      rw [hDkdef, Dnext, mul_pow]
    rw [e]
    gcongr
    exact h3
  -- the words
  have hWd : X.wordInv y p + X.qwordInv y p ≤ ENNReal.ofReal x * ENNReal.ofReal d := by
    rw [← hDp]; exact hWL
  have hconv : ∀ u : ℝ, 0 ≤ u → u * d ≤ Dk → ENNReal.ofReal u * ENNReal.ofReal d ≤
      ENNReal.ofReal Dk := by
    intro u hu h
    rw [← ENNReal.ofReal_mul hu]; exact ENNReal.ofReal_le_ofReal h
  have hrecy : X.recInv y p ≤ ENNReal.ofReal d := hDp ▸ hrec y p
  have hold : X.oldInv y p ≤ X.recInv y p := by
    refine ENNReal.tsum_le_tsum fun g => ?_
    split_ifs with h1 h2 <;> first | exact le_rfl | exact bot_le | exact absurd ⟨h1.2.1, h1.2.2⟩ h2
  have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hc1
  -- (ord⁺)
  have h1 : X.oldInv y p + X.pwordInv y p + X.wordInv y p + X.qwordInv y p ≤
      ENNReal.ofReal Dk := by
    have h0 : X.oldInv y p + X.pwordInv y p ≤ ENNReal.ofReal d := by
      calc _ ≤ X.recInv y p + X.pwordInv y p := by gcongr
        _ ≤ _ := hDp ▸ hord y p
    calc _ = (X.oldInv y p + X.pwordInv y p) + (X.wordInv y p + X.qwordInv y p) := by ring
      _ ≤ ENNReal.ofReal d + ENNReal.ofReal x * ENNReal.ofReal d := add_le_add h0 hWd
      _ = ENNReal.ofReal 1 * ENNReal.ofReal d + ENNReal.ofReal x * ENNReal.ofReal d := by simp
      _ = (ENNReal.ofReal 1 + ENNReal.ofReal x) * ENNReal.ofReal d := by rw [add_mul]
      _ = ENNReal.ofReal (1 + x) * ENNReal.ofReal d := by
          rw [ENNReal.ofReal_add (by norm_num) hx0]
      _ ≤ _ := hconv _ (by linarith)
          ((mul_comm _ d).le.trans ((mul_le_mul_of_nonneg_left (by linarith) hd0).trans hDk))
  -- N + words, above the floor
  have hresN0 : X.b ≤ p → X.resNew y p = 0 := by
    intro hbp
    refine ENNReal.tsum_eq_zero.2 fun g => ?_
    rw [ite_eq_right_iff]; intro h; exfalso
    have := h.1.2
    omega
  have h3 : X.b ≤ p → N y p + X.resNew y p + X.wordInv y p + X.qwordInv y p ≤
      ENNReal.ofReal Dk := by
    intro hbp
    rw [hresN0 hbp, add_zero]
    have hN1 : N y p ≤ ENNReal.ofReal d := hDp ▸ hresHi y p (hab.trans hbp)
    calc _ = N y p + (X.wordInv y p + X.qwordInv y p) := by ring
      _ ≤ ENNReal.ofReal d + ENNReal.ofReal x * ENNReal.ofReal d := add_le_add hN1 hWd
      _ = ENNReal.ofReal (1 + x) * ENNReal.ofReal d := by
          rw [ENNReal.ofReal_add (by norm_num) hx0]; simp [add_mul]
      _ ≤ _ := hconv _ (by linarith)
          ((mul_comm _ d).le.trans ((mul_le_mul_of_nonneg_left (by linarith) hd0).trans hDk))
  refine ⟨h1, ?_, h3, ?_⟩
  · -- (res)
    by_cases hbp : X.b ≤ p
    · refine (h3 hbp).trans ?_
      calc ENNReal.ofReal Dk = 1 * ENNReal.ofReal Dk := (one_mul _).symm
        _ ≤ _ := by gcongr
    · by_cases hap : X.a ≤ p
      · -- a ≤ p < b
        have hrN : X.resNew y p ≤ ENNReal.ofReal c * X.recInv y p := by
          unfold Pass.resNew Pass.recInv
          rw [← ENNReal.tsum_mul_left]
          refine ENNReal.tsum_le_tsum fun g => ?_
          by_cases h : X.toPass.sel g ∧ X.ranchor g = y ∧ X.rgrade g = p
          · rw [ite_eq_left h]
            have : (if X.ranchor g = y ∧ X.rgrade g = p then X.rweight g else 0) = X.rweight g :=
              ite_eq_left ⟨h.2.1, h.2.2⟩
            rw [this]
            split_ifs
            · calc X.rweight g = 1 * X.rweight g := (one_mul _).symm
                _ ≤ _ := by gcongr
            · rw [h.2.2]
          · rw [ite_eq_right h]; exact bot_le
        have hN1 : N y p ≤ ENNReal.ofReal d := hDp ▸ hresHi y p hap
        calc N y p + X.resNew y p + X.wordInv y p + X.qwordInv y p
            ≤ ENNReal.ofReal d + ENNReal.ofReal c * ENNReal.ofReal d +
                ENNReal.ofReal x * ENNReal.ofReal d := by
              calc _ = N y p + X.resNew y p + (X.wordInv y p + X.qwordInv y p) := by ring
                _ ≤ _ := by gcongr; exact hrN.trans (by gcongr)
          _ = ENNReal.ofReal (1 + c + x) * ENNReal.ofReal d := by
              rw [ENNReal.ofReal_add (by linarith) hx0, ENNReal.ofReal_add (by norm_num) hc0]
              simp [add_mul, add_assoc]
          _ ≤ ENNReal.ofReal c * ENNReal.ofReal Dk := by
              rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_mul (by linarith)]
              apply ENNReal.ofReal_le_ofReal
              have h1 := hx'1 (hale.trans hap)
              have e1 : c * (d * (2 + x)) ≤ c * (d * (1 + x')) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hd0) hc0
              have hcx : 1 + c + x ≤ c * (2 + x) := by
                have : 0 ≤ (c - 1) * (1 + x) := mul_nonneg (sub_nonneg.2 hc1) (by linarith)
                linarith
              have e2 : (1 + c + x) * d ≤ c * (d * (2 + x)) :=
                (mul_le_mul_of_nonneg_right hcx hd0).trans (by ring_nf; exact le_rfl)
              have e3 := mul_le_mul_of_nonneg_left hDk hc0
              linarith
      · -- p < a
        have hr0 : X.resNew y p = 0 := by
          refine ENNReal.tsum_eq_zero.2 fun g => ?_
          rw [ite_eq_right_iff]; intro h; exfalso
          have := h.1.1
          have := h.2.2
          omega
        rw [hr0, add_zero]
        have hN1 : N y p ≤ ENNReal.ofReal c * ENNReal.ofReal d := hDp ▸ hres y p
        calc N y p + X.wordInv y p + X.qwordInv y p
            = N y p + (X.wordInv y p + X.qwordInv y p) := by ring
          _ ≤ ENNReal.ofReal c * ENNReal.ofReal d +
                ENNReal.ofReal c * (ENNReal.ofReal x * ENNReal.ofReal d) := by
              gcongr
              calc _ ≤ ENNReal.ofReal x * ENNReal.ofReal d := hWd
                _ = 1 * (ENNReal.ofReal x * ENNReal.ofReal d) := (one_mul _).symm
                _ ≤ _ := by gcongr
          _ = ENNReal.ofReal (c * (1 + x)) * ENNReal.ofReal d := by
              rw [ENNReal.ofReal_mul hc0, ENNReal.ofReal_add (by norm_num) hx0]
              simp [mul_add, add_mul, mul_assoc]
          _ ≤ ENNReal.ofReal c * ENNReal.ofReal Dk := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc0]
              apply ENNReal.ofReal_le_ofReal
              have h1x : (1 + x) * d ≤ Dk :=
                (mul_comm _ d).le.trans ((mul_le_mul_of_nonneg_left (by linarith) hd0).trans hDk)
              calc c * (1 + x) * d = c * ((1 + x) * d) := mul_assoc _ _ _
                _ ≤ c * Dk := mul_le_mul_of_nonneg_left h1x hc0
  · -- (pos)
    have hprom : X.promoted y p ≤ X.recInv y p := by
      refine ENNReal.tsum_le_tsum fun g => ?_
      split_ifs with h1 h2 <;> first | exact le_rfl | exact bot_le | exact absurd ⟨h1.2.2.1, h1.2.2.2⟩ h2
    have hNp1 : Np y p ≤ ENNReal.ofReal d := hDp ▸ hNp y p
    by_cases hap : X.a ≤ p
    · have h1 := hx'1 (hale.trans hap)
      calc Np y p + X.promoted y p ≤ ENNReal.ofReal d + ENNReal.ofReal d :=
            add_le_add hNp1 (hprom.trans hrecy)
        _ = ENNReal.ofReal 2 * ENNReal.ofReal d := by
            rw [show (2 : ℝ) = 1 + 1 by norm_num, ENNReal.ofReal_add (by norm_num) (by norm_num)]
            simp [add_mul]
        _ ≤ _ := hconv _ (by norm_num)
            ((mul_comm _ d).le.trans ((mul_le_mul_of_nonneg_left (by linarith) hd0).trans hDk))
    · have hp0 : X.promoted y p = 0 := by
        refine ENNReal.tsum_eq_zero.2 fun g => ?_
        rw [ite_eq_right_iff]; intro h; exfalso
        have := h.1.1
        have := h.2.2.2
        omega
      rw [hp0, add_zero]
      calc Np y p ≤ ENNReal.ofReal d := hNp1
        _ = ENNReal.ofReal 1 * ENNReal.ofReal d := by simp
        _ ≤ _ := hconv _ (by norm_num)
            ((mul_comm _ d).le.trans ((mul_le_mul_of_nonneg_left (by linarith) hd0).trans hDk))

end GPass

end PX.PW
