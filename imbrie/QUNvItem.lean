import imbrie.QUNvNF
import imbrie.QUNearAlg
import imbrie.QULocNF
import imbrie.QUNearDef

/-! # QUNvItem · near values through the completed pass, per item (B3)

Round of 2026-12-08 00:25, worker `QUNv` (`UP_BRIEF2.md`). Log: `QU_NVAL_log.md`.

Two states with the same names in the whole volume (`c : QUNv.PCtx`), two primitives `π`, `π'`
(`I1WPass.Prim`: the split `gd` and the shells `A`; for the run: `I1WTRun.compPrimT`). The operators of the
two outputs of `PX.FC.cpassC` are compared ITEM BY ITEM along `QUNv.passIsoN`.

**Input** (`Bds`, `Hyp`): per-item bounds of the old items (atoms up to a shift, ordinary and pending
records, with a bound on the size of the partner), and the moduli of the primitives as NAMED hypotheses:
* `split`: `‖π'.gd g' − π.gd g‖ ≤ ηd g` for a short principal `g` and its partner `g'`;
* `shell`, `maj`, `maj'`: for an accepted shell `x` and its partner (`QUNv.eAccU`), the capped shells
  `Â = cap · A` (`I1WPass.Ahat`) are within `rs x × Ms x`, and both are at most `Ms x`;
* `res`, `resN`: the residual of a selected principal (move, size); `res` is DERIVED from the others in
  `QUNvRes` (`QUNearAlg.norm_res_sub_le` and the sum of the capped shells of the principal).

**Output**: `pass_item`: `NearVal (passIsoN c π π')` with the explicit per-item bounds `Bds.bA`, `Bds.bO`,
`Bds.bP` on the normal form:
* an old atom, an unselected ordinary record, an old pending record: its own input bound (EXCESS `0`);
* the promoted atom of `g`: `ηd g`; the residual of `g`: `ηR g`;
* a word of `m` shells `x_1 … x_m` over a seed with move `δ` and partner size `N`:
  `|coef| · 2^m · ∏ Ms x_i · (δ + (Σ rs x_i) · N)` (`Bds.wf`; `norm_nestF_sub_le2`). In relative terms
  (`word_rel`): if `δ ≤ r₀ N`, the word moves by at most `(r₀ + Σ rs x_i) ×` its majorant
  `2^m N ∏ Ms x_i`: the relative moves ADD, with no multiplicative loss; `word_bud`: any budget that is
  superadditive along words is preserved (the pass step of a per-item budget).
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QUNv

open MBL Matrix PX PX.PW QULocNF QUNear QUNearAlg

variable {L : ℕ}

/-! ## 1. Nested commutators, per shell -/

/-- **A word moves by the move of its seed and the relative moves of its shells**: with `‖A i‖, ‖A' i‖ ≤
M i`, `‖A' i − A i‖ ≤ r i · M i`, `‖F'‖ ≤ N`:
`‖nest' − nest‖ ≤ 2^m · ∏ M i · (‖F' − F‖ + (Σ r i) · N)`. -/
theorem norm_nestF_sub_le2 {R : Type*} [NormedRing R] :
    ∀ {m : ℕ} (A A' : Fin m → R) (F F' : R) (M r : Fin m → ℝ) (N : ℝ),
    (∀ i, ‖A i‖ ≤ M i) → (∀ i, ‖A' i‖ ≤ M i) → (∀ i, ‖A' i - A i‖ ≤ r i * M i) → ‖F'‖ ≤ N →
    ‖nestF A' F' - nestF A F‖ ≤ 2 ^ m * (∏ i, M i) * (‖F' - F‖ + (∑ i, r i) * N)
  | 0, _, _, F, F', _, _, N, _, _, _, _ => by simp [nestF]
  | m + 1, A, A', F, F', M, r, N, hA, hA', hd, hN => by
    have hM : ∀ i, 0 ≤ M i := fun i => (norm_nonneg _).trans (hA i)
    have hN1 : ‖cm (A' 0) F'‖ ≤ 2 * M 0 * N := by
      refine (norm_cm_le _ _).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hA' 0) zero_le_two) hN (norm_nonneg _)
        (mul_nonneg zero_le_two (hM 0))
    have h1 : ‖cm (A' 0) F' - cm (A 0) F‖ ≤ 2 * (r 0 * M 0) * N + 2 * M 0 * ‖F' - F‖ := by
      refine (norm_cm_sub_le _ _ _ _).trans (add_le_add ?_ ?_)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left (hd 0) zero_le_two) hN (norm_nonneg _)
          (mul_nonneg zero_le_two ((norm_nonneg _).trans (hd 0)))
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hA 0) zero_le_two)
          (norm_nonneg _)
    have ih := norm_nestF_sub_le2 (fun i => A i.succ) (fun i => A' i.succ) (cm (A 0) F)
      (cm (A' 0) F') (fun i => M i.succ) (fun i => r i.succ) (2 * M 0 * N) (fun i => hA i.succ)
      (fun i => hA' i.succ) (fun i => hd i.succ) hN1
    have hPi : 0 ≤ (2 : ℝ) ^ m * ∏ i : Fin m, M i.succ :=
      mul_nonneg (pow_nonneg zero_le_two _) (Finset.prod_nonneg fun i _ => hM i.succ)
    rw [nestF_succ, nestF_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    refine ih.trans ?_
    calc 2 ^ m * (∏ i : Fin m, M i.succ) *
          (‖cm (A' 0) F' - cm (A 0) F‖ + (∑ i : Fin m, r i.succ) * (2 * M 0 * N))
        ≤ 2 ^ m * (∏ i : Fin m, M i.succ) *
          ((2 * (r 0 * M 0) * N + 2 * M 0 * ‖F' - F‖) + (∑ i : Fin m, r i.succ) * (2 * M 0 * N)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) hPi
      _ = 2 ^ (m + 1) * (M 0 * ∏ i : Fin m, M i.succ) *
          (‖F' - F‖ + (r 0 + ∑ i : Fin m, r i.succ) * N) := by ring

/-! ## 2. The bounds -/

/-- **The per-item bounds of one pass**: of the old items, of the primitives, of the residuals. -/
structure Bds (P : Params) (Y : GState L) where
  /-- the shift of an old atom (the exactly affine part of a field coordinate) -/
  sa : Y.st.aIdx → Op L
  /-- the move of an old atom beyond its shift -/
  ηa : Y.st.aIdx → ℝ
  /-- the move of an ordinary record -/
  ηo : Y.st.ord.idx → ℝ
  /-- the size of the partner of an ordinary record -/
  No : Y.st.ord.idx → ℝ
  /-- the move of a pending record -/
  ηp : Y.st.pend.idx → ℝ
  /-- the size of the partner of a pending record -/
  Np : Y.st.pend.idx → ℝ
  /-- the move of the split of a short principal -/
  ηd : Y.st.ord.idx → ℝ
  /-- the size of the partner's split -/
  Nd : Y.st.ord.idx → ℝ
  /-- the relative move of a capped shell -/
  rs : AccN P Y.st (lF P Y) → ℝ
  /-- the majorant of a capped shell -/
  Ms : AccN P Y.st (lF P Y) → ℝ
  /-- the move of the residual of a selected principal -/
  ηR : Y.st.ord.idx → ℝ
  /-- the size of the partner's residual -/
  NR : Y.st.ord.idx → ℝ

/-- The capped shell `Â_x` of an accepted shell. -/
def ah {P : Params} {Y : GState L} (π : I1WPass.Prim Y.st) (x : AccN P Y.st (lF P Y)) : Op L :=
  I1WPass.Ahat P Y.st π x.1.1 x.1.2

section Pass
variable {Y Y' : GState L} {P P' : Params} (c : PCtx P P' Y Y') (π : I1WPass.Prim Y.st)
  (π' : I1WPass.Prim Y'.st)

/-- **The hypotheses of the pass**: the old items within their bounds, the primitives within their moduli
(`split`, `shell` with the majorants `maj`, `maj'`), the residuals within theirs. -/
structure Hyp (B : Bds P Y) : Prop where
  atom : ∀ j, ‖(Y'.st.atom (eaU c.e j)).op - (Y.st.atom j).op - B.sa j‖ ≤ B.ηa j
  ord : ∀ i, ‖(Y'.st.ord.entry (eoU c.e i)).op - (Y.st.ord.entry i).op‖ ≤ B.ηo i
  ordN : ∀ i, ‖(Y'.st.ord.entry (eoU c.e i)).op‖ ≤ B.No i
  pend : ∀ q, ‖(Y'.st.pend.entry (epU c.e c.hne c.hne' q)).op - (Y.st.pend.entry q).op‖ ≤ B.ηp q
  pendN : ∀ q, ‖(Y'.st.pend.entry (epU c.e c.hne c.hne' q)).op‖ ≤ B.Np q
  split : ∀ i, i ∈ shortN P Y.st (lF P Y) → ‖π'.gd (eoU c.e i) - π.gd i‖ ≤ B.ηd i
  splitN : ∀ i, i ∈ shortN P Y.st (lF P Y) → ‖π'.gd (eoU c.e i)‖ ≤ B.Nd i
  shell : ∀ x, ‖ah π' (eAccU c x) - ah π x‖ ≤ B.rs x * B.Ms x
  maj : ∀ x, ‖ah π x‖ ≤ B.Ms x
  maj' : ∀ x, ‖ah π' (eAccU c x)‖ ≤ B.Ms x
  res : ∀ i, i ∈ Weak.sel P Y.st →
    ‖RN P' Y'.st (lF P' Y') π' (eoU c.e i) - RN P Y.st (lF P Y) π i‖ ≤ B.ηR i
  resN : ∀ i, i ∈ Weak.sel P Y.st → ‖RN P' Y'.st (lF P' Y') π' (eoU c.e i)‖ ≤ B.NR i

/-- The shift of an atom of the output: an old atom keeps its shift, a promoted atom has none. -/
def Bds.sA (B : Bds P Y) : AIdxN P Y.st (lF P Y) → Op L
  | .inl j => B.sa j
  | .inr _ => 0

/-- The bound of an atom of the output. -/
def Bds.bA (B : Bds P Y) : AIdxN P Y.st (lF P Y) → ℝ
  | .inl j => B.ηa j
  | .inr i => B.ηd i.1

/-- The move of the seed of an ordinary word. -/
def Bds.seedB (B : Bds P Y) (s : OSeedN P Y.st (lF P Y)) : ℝ :=
  match s.1.2 with
  | .unsel => B.ηo s.1.1
  | .diag => B.ηd s.1.1
  | .off => B.ηo s.1.1 + B.ηd s.1.1
  | .res => 0
  | .long => 0

/-- The size of the partner of the seed of an ordinary word. -/
def Bds.seedN (B : Bds P Y) (s : OSeedN P Y.st (lF P Y)) : ℝ :=
  match s.1.2 with
  | .unsel => B.No s.1.1
  | .diag => B.Nd s.1.1
  | .off => B.No s.1.1 + B.Nd s.1.1
  | .res => 0
  | .long => 0

/-- **The move of a word** over the shells `ws`, seed move `δ`, partner seed size `N`. -/
def Bds.wf (B : Bds P Y) {m : ℕ} (ws : Fin m → AccN P Y.st (lF P Y)) (δ N : ℝ) : ℝ :=
  2 ^ m * (∏ i, B.Ms (ws i)) * (δ + (∑ i, B.rs (ws i)) * N)

/-- The bound of an ordinary record of the output. -/
def Bds.bO (B : Bds P Y) : OIdxN P Y.st (lF P Y) → ℝ
  | .inl i => B.ηo i.1
  | .inr v => |ocoefN P Y.st (lF P Y) v.2.1.1 v.1| *
      B.wf v.2.1.2 (B.seedB v.2.1.1) (B.seedN v.2.1.1)

/-- The bound of a pending record of the output. -/
def Bds.bP (B : Bds P Y) : PIdxN P Y.st (lF P Y) → ℝ
  | .inl (.inl q) => B.ηp q
  | .inl (.inr (.inl i)) => B.ηR i.1
  | .inl (.inr (.inr w)) => |(1 : ℝ) / w.1.factorial| * B.wf w.2.1.2 (B.ηp w.2.1.1) (B.Np w.2.1.1)
  | .inr v => |(if lF P Y v.2.1.1.1 then (1 : ℝ) / v.1.factorial else 1 / (v.1 + 1).factorial)| *
      B.wf v.2.1.2 (B.ηR v.2.1.1.1) (B.NR v.2.1.1.1)

variable {B : Bds P Y}

/-! ## 3. The items -/

/-- The nested commutators of the normal form are `QUNearAlg.nestF` of the capped shells. -/
theorem nestN_eq {P : Params} {Y : GState L} (π : I1WPass.Prim Y.st) (F₀ : Op L) {m : ℕ}
    (ws : Fin m → AccN P Y.st (lF P Y)) :
    nestN P Y.st (lF P Y) π F₀ ws = nestF (fun i => ah π (ws i)) F₀ := by
  have h : (List.ofFn fun i => ah π (ws i)) = (List.ofFn ws).map (fun t => ah π t) := by
    rw [List.map_ofFn]
    rfl
  rw [nestF_eq_foldl, h, List.foldl_map]
  rfl

theorem wf_mono (h : Hyp c π π' B) {m : ℕ} (ws : Fin m → AccN P Y.st (lF P Y)) {δ δ' : ℝ}
    (hδ : δ ≤ δ') (N : ℝ) : B.wf ws δ N ≤ B.wf ws δ' N := by
  unfold Bds.wf
  refine mul_le_mul_of_nonneg_left (add_le_add hδ le_rfl) ?_
  exact mul_nonneg (pow_nonneg zero_le_two _)
    (Finset.prod_nonneg fun i _ => (norm_nonneg _).trans (h.maj (ws i)))

/-- **A word and its partner** (the partner seed `F₀'`, the partner shells). -/
theorem nestN_near (h : Hyp c π π' B) (F₀ F₀' : Op L) {m : ℕ} (ws : Fin m → AccN P Y.st (lF P Y))
    {δ N : ℝ} (hδ : ‖F₀' - F₀‖ ≤ δ) (hN : ‖F₀'‖ ≤ N) :
    ‖nestN P' Y'.st (lF P' Y') π' F₀' (fun i => eAccU c (ws i)) -
        nestN P Y.st (lF P Y) π F₀ ws‖ ≤ B.wf ws δ N := by
  rw [nestN_eq, nestN_eq]
  refine (norm_nestF_sub_le2 _ _ F₀ F₀' (fun i => B.Ms (ws i)) (fun i => B.rs (ws i)) N
    (fun i => h.maj (ws i)) (fun i => h.maj' (ws i)) (fun i => h.shell (ws i)) hN).trans ?_
  exact wf_mono c π π' h ws hδ N

omit c π π' in
theorem smul_near (a : ℝ) (A A' : Op L) {b : ℝ} (h : ‖A' - A‖ ≤ b) :
    ‖((a : ℝ) : ℂ) • A' - ((a : ℝ) : ℂ) • A‖ ≤ |a| * b := by
  rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- Atoms: an old atom moves by its shift up to its bound; the promoted atom of `g` by the split. -/
theorem aOpN_near (h : Hyp c π π' B) (n : AIdxN P Y.st (lF P Y)) :
    ‖aOpN P' Y'.st (lF P' Y') π' (cA c n) - aOpN P Y.st (lF P Y) π n - B.sA n‖ ≤ B.bA n := by
  rcases n with j | i
  · exact h.atom j
  · show ‖π'.gd (eoU c.e i.1) - π.gd i.1 - 0‖ ≤ B.ηd i.1
    rw [sub_zero]
    exact h.split i.1 i.2

theorem osOpN_near (h : Hyp c π π' B) (s : OSeedN P Y.st (lF P Y)) :
    ‖osOpN P' Y'.st (lF P' Y') π' (eOS c s) - osOpN P Y.st (lF P Y) π s‖ ≤ B.seedB s := by
  rcases s with ⟨⟨i, κ⟩, hv⟩
  cases κ
  · exact h.ord i
  · exact h.split i hv
  · show ‖I1WPass.goff Y'.st π' (eoU c.e i) - I1WPass.goff Y.st π i‖ ≤ B.ηo i + B.ηd i
    have e3 : I1WPass.goff Y'.st π' (eoU c.e i) - I1WPass.goff Y.st π i =
        ((Y'.st.ord.entry (eoU c.e i)).op - (Y.st.ord.entry i).op) -
          (π'.gd (eoU c.e i) - π.gd i) := by
      unfold I1WPass.goff
      abel
    rw [e3]
    exact (norm_sub_le _ _).trans (add_le_add (h.ord i) (h.split i hv))
  · exact hv.elim
  · exact hv.elim

theorem osOpN_norm (h : Hyp c π π' B) (s : OSeedN P Y.st (lF P Y)) :
    ‖osOpN P' Y'.st (lF P' Y') π' (eOS c s)‖ ≤ B.seedN s := by
  rcases s with ⟨⟨i, κ⟩, hv⟩
  cases κ
  · exact h.ordN i
  · exact h.splitN i hv
  · show ‖I1WPass.goff Y'.st π' (eoU c.e i)‖ ≤ B.No i + B.Nd i
    unfold I1WPass.goff
    exact (norm_sub_le _ _).trans (add_le_add (h.ordN i) (h.splitN i hv))
  · exact hv.elim
  · exact hv.elim

omit π π' in
theorem ocoefN_eOS (s : OSeedN P Y.st (lF P Y)) (m : ℕ) :
    ocoefN P' Y'.st (lF P' Y') (eOS c s) m = ocoefN P Y.st (lF P Y) s m := by
  rcases s with ⟨⟨i, κ⟩, hv⟩
  cases κ <;> rfl

/-- Ordinary records: an unselected record keeps its bound; a word moves by `Bds.wf`. -/
theorem oOpN_near (h : Hyp c π π' B) (n : OIdxN P Y.st (lF P Y)) :
    ‖oOpN P' Y'.st (lF P' Y') π' (cO c n) - oOpN P Y.st (lF P Y) π n‖ ≤ B.bO n := by
  rcases n with i | v
  · exact h.ord i.1
  · show ‖((ocoefN P' Y'.st (lF P' Y') (eOS c v.2.1.1) v.1 : ℝ) : ℂ) •
          nestN P' Y'.st (lF P' Y') π' (osOpN P' Y'.st (lF P' Y') π' (eOS c v.2.1.1))
            (fun i => eAccU c (v.2.1.2 i)) -
        ((ocoefN P Y.st (lF P Y) v.2.1.1 v.1 : ℝ) : ℂ) •
          nestN P Y.st (lF P Y) π (osOpN P Y.st (lF P Y) π v.2.1.1) v.2.1.2‖ ≤
      |ocoefN P Y.st (lF P Y) v.2.1.1 v.1| * B.wf v.2.1.2 (B.seedB v.2.1.1) (B.seedN v.2.1.1)
    rw [ocoefN_eOS]
    exact smul_near _ _ _ (nestN_near c π π' h _ _ v.2.1.2 (osOpN_near c π π' h v.2.1.1)
      (osOpN_norm c π π' h v.2.1.1))

/-- Pending records: an old pending record keeps its bound; the residual of `g` moves by `ηR g`; the
words of old pending records and of residuals move by `Bds.wf`. -/
theorem pOpN_near (h : Hyp c π π' B) (n : PIdxN P Y.st (lF P Y)) :
    ‖pOpN P' Y'.st (lF P' Y') π' (cP c n) - pOpN P Y.st (lF P Y) π n‖ ≤ B.bP n := by
  rcases n with (q | i | w) | v
  · exact h.pend q
  · exact h.res i.1 i.2
  · show ‖((((1 : ℝ) / w.1.factorial : ℝ) : ℂ)) •
          nestN P' Y'.st (lF P' Y') π' (Y'.st.pend.entry (epU c.e c.hne c.hne' w.2.1.1)).op
            (fun i => eAccU c (w.2.1.2 i)) -
        ((((1 : ℝ) / w.1.factorial : ℝ) : ℂ)) •
          nestN P Y.st (lF P Y) π (Y.st.pend.entry w.2.1.1).op w.2.1.2‖ ≤
      |(1 : ℝ) / w.1.factorial| * B.wf w.2.1.2 (B.ηp w.2.1.1) (B.Np w.2.1.1)
    exact smul_near _ _ _ (nestN_near c π π' h _ _ w.2.1.2 (h.pend w.2.1.1) (h.pendN w.2.1.1))
  · have hc : (if lF P' Y' (eoU c.e v.2.1.1.1) then (1 : ℝ) / v.1.factorial
          else 1 / (v.1 + 1).factorial) =
        (if lF P Y v.2.1.1.1 then (1 : ℝ) / v.1.factorial else 1 / (v.1 + 1).factorial) := by
      by_cases hl : lF P Y v.2.1.1.1
      · rw [QUNear.ite_pos' hl, QUNear.ite_pos' ((lng_eoU c v.2.1.1.1 v.2.1.1.2).2 hl)]
      · rw [QUNear.ite_neg' hl, QUNear.ite_neg' fun h' => hl ((lng_eoU c v.2.1.1.1 v.2.1.1.2).1 h')]
    show ‖((if lF P' Y' (eoU c.e v.2.1.1.1) then (1 : ℝ) / v.1.factorial
            else 1 / (v.1 + 1).factorial : ℝ) : ℂ) •
          nestN P' Y'.st (lF P' Y') π' (RN P' Y'.st (lF P' Y') π' (eoU c.e v.2.1.1.1))
            (fun i => eAccU c (v.2.1.2 i)) -
        ((if lF P Y v.2.1.1.1 then (1 : ℝ) / v.1.factorial
            else 1 / (v.1 + 1).factorial : ℝ) : ℂ) •
          nestN P Y.st (lF P Y) π (RN P Y.st (lF P Y) π v.2.1.1.1) v.2.1.2‖ ≤
      |(if lF P Y v.2.1.1.1 then (1 : ℝ) / v.1.factorial else 1 / (v.1 + 1).factorial)| *
        B.wf v.2.1.2 (B.ηR v.2.1.1.1) (B.NR v.2.1.1.1)
    rw [hc]
    exact smul_near _ _ _ (nestN_near c π π' h _ _ v.2.1.2 (h.res v.2.1.1.1 v.2.1.1.2)
      (h.resN v.2.1.1.1 v.2.1.1.2))

/-! ## 4. The pass -/

/-- **Near values through the completed pass, per item**: along `passIsoN`, every atom, ordinary record
and pending record of the output is within its explicit bound of its partner. -/
theorem pass_item (h : Hyp c π π' B) :
    NearVal (passIsoN c π π')
      (fun x => B.sA (atomE P Y (lF P Y) π x.1)) (fun x => B.bA (atomE P Y (lF P Y) π x.1))
      (fun x => B.bO (ordE P Y (lF P Y) π x.1)) (fun x => B.bP (pendE P Y (lF P Y) π x.1)) where
  atom := fun x => by
    show ‖((PX.FC.cpassC P' Y' π' (lF P' Y')).st.atom (eaN c π π' x).1).op -
        ((PX.FC.cpassC P Y π (lF P Y)).st.atom x.1).op - B.sA (atomE P Y (lF P Y) π x.1)‖ ≤ _
    rw [op_atomE, op_atomE, eaN_spec]
    exact aOpN_near c π π' h _
  ord := fun x => by
    show ‖((PX.FC.cpassC P' Y' π' (lF P' Y')).st.ord.entry (eoN c π π' x).1).op -
        ((PX.FC.cpassC P Y π (lF P Y)).st.ord.entry x.1).op‖ ≤ _
    rw [op_ordE, op_ordE, eoN_spec]
    exact oOpN_near c π π' h _
  pend := fun x => by
    show ‖((PX.FC.cpassC P' Y' π' (lF P' Y')).st.pend.entry (epN c π π' x).1).op -
        ((PX.FC.cpassC P Y π (lF P Y)).st.pend.entry x.1).op‖ ≤ _
    rw [op_pendE, op_pendE, epN_spec]
    exact pOpN_near c π π' h _

/-! ## 5. The relative form -/

omit c π π' in
/-- **Relative moves add along a word**: if the seed moves by at most `r₀ ×` the size bound `N` of its
partner, the word moves by at most `(r₀ + Σ rs x_i) × (2^m · N · ∏ Ms x_i)`. -/
theorem word_rel (B : Bds P Y) {m : ℕ} (ws : Fin m → AccN P Y.st (lF P Y)) (r₀ N : ℝ) :
    B.wf ws (r₀ * N) N = (r₀ + ∑ i, B.rs (ws i)) * (2 ^ m * N * ∏ i, B.Ms (ws i)) := by
  unfold Bds.wf
  ring

/-- **The pass step of a per-item budget**: a budget `β` on the seed and budgets `σ` on the shells that
are superadditive into the budget `β'` of the word give the word its budget. -/
theorem word_bud (h : Hyp c π π' B) {m : ℕ} (ws : Fin m → AccN P Y.st (lF P Y)) {δ N β β' : ℝ}
    {σ : AccN P Y.st (lF P Y) → ℝ} (hN : 0 ≤ N) (hδ : δ ≤ β * N) (hσ : ∀ x, B.rs x ≤ σ x)
    (hadd : β + ∑ i, σ (ws i) ≤ β') :
    B.wf ws δ N ≤ β' * (2 ^ m * N * ∏ i, B.Ms (ws i)) := by
  have hPi : 0 ≤ ∏ i, B.Ms (ws i) :=
    Finset.prod_nonneg fun i _ => (norm_nonneg _).trans (h.maj (ws i))
  have hM : 0 ≤ (2 : ℝ) ^ m * N * ∏ i, B.Ms (ws i) :=
    mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) hN) hPi
  refine (wf_mono c π π' h ws hδ N).trans ?_
  rw [word_rel]
  refine mul_le_mul_of_nonneg_right ?_ hM
  exact (add_le_add le_rfl (Finset.sum_le_sum fun i _ => hσ (ws i))).trans hadd

end Pass

end QUNv
