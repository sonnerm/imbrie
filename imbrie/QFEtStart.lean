import imbrie.QFEtStmt
import imbrie.I1RLDefs
import imbrie.I1YDefs
import imbrie.I1ZDefs
import imbrie.QPRLKey
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QRD8Route
import imbrie.QRS4CInv
import imbrie.QRS4CStep
import imbrie.QUNearDef
import imbrie.QUNearStep
import imbrie.QUO2aRun

/-! # QFEtStart · round four, Type I end of the engine: the START leaf `QFEtStmt.StartTy`

QA workflow, round four, lead `engtyi`, worker item `start` (kind: probe). New file; nothing existing is edited.

**Result of the probe.** The leaf `QFEtStmt.StartTy` is REDUCED here to one named two-point hypothesis on the
prefix terms (`PrefTwo`); it is NOT proved. The truth probe (worker's report, [paper]; mechanism in Lean in
`imbrie/QFEtStartCollar.lean`) finds that `PrefTwo` cannot hold with constants fixed before the pair on all radial
pairs of a `D ⊆ Dr''` when the dilated set `S` contains a coordinate of the COLLAR block `lo e`, unless the
collar block is bounded away from `0` on `D`. Proved here:

* (a) **`startIso`**: the identity correspondence of two canonical starts
  `FC.fstartY (RT.withRq bp P ω₁ 0) n μ ω o L plus`, `FC.fstartY (RT.withRq bp P ω₂ 0) n μ ω' o L plus` (all four
  bijections are `Equiv.refl`: the index types read `SB.K P`, the mask and `L` only; built by the private
  `isoRq` at two free radius fields); `eaU_startIso`,
  `eoU_startIso`, `ep_startIso` (`rfl`); `start_not_table` (no table atom at the start: the canonical ledger is
  not read; stop condition S1 does not occur); `e0`: the instance at the two starts of `QRS4C.frzTwo`.
* (b) **`bare_move`**: a bare atom moves in operator norm by at most the move of the ONE coordinate it reads
  (`bareC b`: the field of its site, or its bond), `0` if that coordinate is not a coordinate of `box e`;
  `bare_move_cols`: the column form.
* (d-ii) **`PrefTwoG`** / **`PrefTwo`** (NAMED HYPOTHESIS, not proved): the three sectors of `QFEcFrz.Inv` on the
  prefix terms only (positive atoms, ordinary records, pending records), with the syntactic weight and the degree
  of the roster, at the base parameters `F.P γ`. **`inv_startIso`**: `QFEcFrz.Inv` at `startIso` from a bare
  family and `PrefTwoG` (any ledger). **`startTy_of_pref`**: `StartTy` at `σ0 = (1 + σp.a, σp.o, σp.p)` from
  `1 ≤ W`, `0 ≤ ε`, `x = y` off `S`, the condition on `φ` (`φ c ≤ 0` at one site of the bare term of every
  column `c ∈ S`) and `PrefTwo` at `σp`. **`startTy_dil`**: the radial form `y = dil S u x`.
* (e) consumer check: `leafTy_of_pref` (through `QFEtStmt.leafTy_of_start_pass`).
* `box_mem_prod` (house rule): for a radial pair of a `D ⊆ Dr''`, the whole coordinate box between `x` and
  `dil S u x` lies in the product domain `Prod (Ar τ₀ e r)` (existing `QPDRA.Ar_ray`, `QPRLK.Dr''_sub`).

Lean note: every statement that relates the two starts is written in roster form (`suppY`, the index types at the
base parameters `P`), because the unifier's failure on `fstartY … ω … =?= fstartY … ω' …` is slow; the
declarations that still meet it set `backward.isDefEq.lazyWhnfCore false` (elaboration 29 s to under 1 s). The
kernel meets it too: each declaration that compares the index types of the two starts pays one slow failure
(about 6 s for the origins). So `startIso` is built at two free radius fields (`isoRq`), where the kernel never
compares the window radii `RT.rqW bp P ω₁ 0`, `RT.rqW bp P ω₂ 0`, with the four bijections in one declaration
(`eqs`); the file went from about 84 s to 14 s.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL Matrix ImbrieModel PX PX.RP QPRun

namespace QFEtStart
open QPT1Price QPRLT1 QUO2aRun I1ZDefs
open I1RLDefs QUNear QRD8 ImbrieModel.SLPolar QRS4C QPRLK I1YDefs
open Birth.Stage (Numerics)

/-! ## (a) The identity correspondence of two canonical starts -/

theorem origR_n {L : ℕ} (os : List (I1ZRoster.ROrig L)) (r : Fin os.length) (b b' : Bool) :
    (origR os r b').n = (origR os r b).n := rfl

theorem origR_I {L : ℕ} (os : List (I1ZRoster.ROrig L)) (r : Fin os.length) (b b' : Bool) :
    (origR os r b').I = (origR os r b).I := rfl

/-- **The support of an atom of the canonical start, in roster form** (sample-free, parameter-free: the sites
of its booking and of its kind). -/
def suppY {L : ℕ} (s : I1ZRoster.RState L) (j : (Fin L ⊕ Fin (L + 1)) ⊕ PosIdxY s) : Finset (Fin L) :=
  (Partition.single L).phys (bookY s j) ∪ kindSupp (kindY s j)

section Iso
variable (bp : BoxPar) (P : Params) (n : Numerics) (μ : ℤ → Bool) (ω₁ ω₂ ω ω' : Disorder) (o : ℤ) (L : ℕ)
  (plus : Config L)

/-- The support of an atom of the canonical start is `suppY` of the roster. -/
theorem aSupp_start (j : (Fin L ⊕ Fin (L + 1)) ⊕ PosIdxY (FC.sOutYm P μ o L)) :
    aSupp (FC.fstartY P n μ ω o L plus) j = suppY (FC.sOutYm P μ o L) j := rfl

/-- The type of the radius field `Params.rq`. -/
private abbrev RqF : Type := (L : ℕ) → (Pt : Partition L) → Finset (Fin Pt.n) → ℕ → ℝ

set_option backward.isDefEq.lazyWhnfCore false in
/-- The four bijections of `isoRq` (identities), in one declaration: the kernel pays the slow failure on the
index types of the two starts once. -/
private def eqs (r₁ r₂ : RqF) :
    (ASub (UL L) (FC.fstartY { P with rq := r₁ } n μ ω o L plus) ≃
      ASub (UL L) (FC.fstartY { P with rq := r₂ } n μ ω' o L plus)) ×
    (OSub (UL L) (FC.fstartY { P with rq := r₁ } n μ ω o L plus) ≃
      OSub (UL L) (FC.fstartY { P with rq := r₂ } n μ ω' o L plus)) ×
    (PSub (UL L) (FC.fstartY { P with rq := r₁ } n μ ω o L plus) ≃
      PSub (UL L) (FC.fstartY { P with rq := r₂ } n μ ω' o L plus)) ×
    (GSub (UL L) (FC.fstartY { P with rq := r₁ } n μ ω o L plus) ≃
      GSub (UL L) (FC.fstartY { P with rq := r₂ } n μ ω' o L plus)) :=
  (Equiv.refl _, Equiv.refl _, Equiv.refl _, Equiv.refl _)

set_option backward.isDefEq.lazyWhnfCore false in
/-- `startIso` at two free radius fields `r₁`, `r₂` (the base parameters `P` otherwise). -/
private def isoRq (r₁ r₂ : RqF) :
    LocIso (UL L) (FC.fstartY { P with rq := r₁ } n μ ω o L plus)
      (FC.fstartY { P with rq := r₂ } n μ ω' o L plus) where
  k_eq := rfl
  cells := fun _ _ _ => Iff.rfl
  plus := fun _ _ => rfl
  ea := (eqs P n μ ω ω' o L plus r₁ r₂).1
  ea_kind := fun _ => rfl
  ea_book := fun _ => rfl
  eo := (eqs P n μ ω ω' o L plus r₁ r₂).2.1
  eo_grade := fun _ => rfl
  eo_anchor := fun _ => rfl
  eo_weight := fun _ => rfl
  eo_book := fun _ => rfl
  ep := (eqs P n μ ω ω' o L plus r₁ r₂).2.2.1
  ep_grade := fun _ => rfl
  ep_anchor := fun _ => rfl
  ep_weight := fun _ => rfl
  ep_book := fun _ => rfl
  ep_base := fun _ => rfl
  eg := (eqs P n μ ω ω' o L plus r₁ r₂).2.2.2
  eg_I := fun g => origR_I _ g.1.1 _ _
  eg_n := fun g => origR_n _ g.1.1 _ _
  eg_live := fun _ => rfl
  ep_orig := fun _ => rfl

/-- **The identity correspondence of two canonical starts at two samples** (the same base parameters `P` with
any two window radii `RT.withRq bp P ω₁ 0`, `RT.withRq bp P ω₂ 0`; same numerics, mask, offset, volume, plus
label). Every index type of the start is a function of the roster, which reads `SB.K P`, the mask and `L`
only; all four bijections are identities. -/
def startIso :
    LocIso (UL L) (FC.fstartY (PX.RT.withRq bp P ω₁ 0) n μ ω o L plus)
      (FC.fstartY (PX.RT.withRq bp P ω₂ 0) n μ ω' o L plus) :=
  isoRq P n μ ω ω' o L plus (PX.RT.rqW bp P ω₁ 0) (PX.RT.rqW bp P ω₂ 0)

/-- The atom bijection of `startIso` is the identity. -/
theorem eaU_startIso (j : (Fin L ⊕ Fin (L + 1)) ⊕ PosIdxY (FC.sOutYm P μ o L)) :
    eaU (startIso bp P n μ ω₁ ω₂ ω ω' o L plus) j = j := rfl

/-- The bijection of the ordinary records of `startIso` is the identity. -/
theorem eoU_startIso (i : OrdIdxY (FC.sOutYm P μ o L)) :
    eoU (startIso bp P n μ ω₁ ω₂ ω ω' o L plus) i = i := rfl

/-- The bijection of the pending records of `startIso` is the identity. -/
theorem ep_startIso (q : PSub (UL L) (FC.fstartY (PX.RT.withRq bp P ω₁ 0) n μ ω o L plus)) :
    (((startIso bp P n μ ω₁ ω₂ ω ω' o L plus).ep q).1 : PendIdxY (FC.sOrigsYm P μ o L)) = q.1 := rfl

/-- **The canonical start has no table atom** (bare terms and positive atoms only). -/
theorem start_not_table (j : (FC.fstartY P n μ ω o L plus).st.aIdx) :
    ¬ ((FC.fstartY P n μ ω o L plus).st.atom j).IsTable := by
  rcases j with b | i
  · rintro ⟨K, ρ, h⟩
    have h' : AtomKind.bare b = AtomKind.table K ρ := h
    cases h'
  · rintro ⟨K, ρ, h⟩
    have h' : AtomKind.pos (posRT _ i.1).deg (rlo _ i.1.2) ((posRT _ i.1).wt : ℝ)
        (SB.buf (posRT _ i.1).visit) = AtomKind.table K ρ := h
    cases h'

end Iso

/-! ## (b) The bare atoms -/

section Bare
variable {L : ℕ}

/-- **The coordinate a bare term reads** (at offset `0`): the field of its site, or its bond. -/
def bareC : Fin L ⊕ Fin (L + 1) → ℤ × Fin 3
  | .inl i => ((i.val : ℤ), 0)
  | .inr k => ((k.val : ℤ) - 1, 2)

theorem bareC_injective : Function.Injective (bareC : Fin L ⊕ Fin (L + 1) → ℤ × Fin 3) := by
  rintro (i | k) (i' | k') h
  · have h1 : (i.val : ℤ) = (i'.val : ℤ) := congrArg Prod.fst h
    exact congrArg Sum.inl (Fin.ext (by exact_mod_cast h1))
  · have h2 : (0 : Fin 3) = 2 := congrArg Prod.snd h
    exact absurd h2 (by decide)
  · have h2 : (2 : Fin 3) = 0 := congrArg Prod.snd h
    exact absurd h2 (by decide)
  · have h1 : (k.val : ℤ) - 1 = (k'.val : ℤ) - 1 := congrArg Prod.fst h
    exact congrArg Sum.inr (Fin.ext (by omega))

/-- At most one bare term reads a given coordinate. -/
theorem sum_bare_le (k : ℤ × Fin 3) :
    ∑ b : Fin L ⊕ Fin (L + 1), (if k = bareC b then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter fun b : Fin L ⊕ Fin (L + 1) => k = bareC b).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => bareC_injective
      ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
  exact_mod_cast h

/-- The input extended by `0` off the coordinates of `box e` (the fields and bonds of `ofBox e x`). -/
def ext0 (e : CD.Key) (x : coords e → ℝ) (k : ℤ × Fin 3) : ℝ := if h : k ∈ coords e then x ⟨k, h⟩ else 0

theorem ext0_mem (e : CD.Key) (x : coords e → ℝ) {k : ℤ × Fin 3} (h : k ∈ coords e) :
    ext0 e x k = x ⟨k, h⟩ := by
  unfold ext0
  rw [dite_eq_left h]

theorem ext0_not_mem (e : CD.Key) (x : coords e → ℝ) {k : ℤ × Fin 3} (h : k ∉ coords e) :
    ext0 e x k = 0 := by
  unfold ext0
  rw [dite_eq_right h]

theorem field_ofBox (e : CD.Key) (x : coords e → ℝ) (z : ℤ) : field (ofBox e x) z = ext0 e x (z, 0) := by
  by_cases hz : z ∈ CD.box e
  · rw [QUT1Zero.field_ofBox_mem e x hz, ext0_mem e x (Finset.mem_product.2 ⟨hz, Finset.mem_univ _⟩)]
  · rw [QUT1Zero.field_ofBox_not_mem e x hz, ext0_not_mem e x fun h => hz (Finset.mem_product.1 h).1]

theorem bond_ofBox (e : CD.Key) (x : coords e → ℝ) (z : ℤ) : bond (ofBox e x) z = ext0 e x (z, 2) := by
  by_cases hz : z ∈ CD.box e
  · rw [QUT1Zero.bond_ofBox_mem e x hz, ext0_mem e x (Finset.mem_product.2 ⟨hz, Finset.mem_univ _⟩)]
  · rw [QUT1Zero.bond_ofBox_not_mem e x hz, ext0_not_mem e x fun h => hz (Finset.mem_product.1 h).1]

theorem abs_spinSign (b : Fin 2) : |spinSign b| = 1 := by
  unfold spinSign
  split_ifs
  · exact abs_one
  · rw [abs_neg, abs_one]

theorem abs_leftSpin_le (s : Config L) (k : Fin (L + 1)) : |leftSpin s k| ≤ 1 := by
  unfold leftSpin
  refine Fin.cases ?_ (fun i => ?_) k
  · rw [Fin.cases_zero, abs_one]
  · rw [Fin.cases_succ, abs_spinSign]

theorem abs_rightSpin_le (s : Config L) (k : Fin (L + 1)) : |rightSpin s k| ≤ 1 := by
  unfold rightSpin
  refine Fin.lastCases ?_ (fun i => ?_) k
  · rw [Fin.lastCases_last, abs_one]
  · rw [Fin.lastCases_castSucc, abs_spinSign]

/-- Two real diagonal operators whose entries differ by at most `B` differ by at most `B` in operator norm. -/
theorem norm_diag_sub_le {ι : Type} [Fintype ι] [DecidableEq ι] (g g' : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ s, |g' s - g s| ≤ B) :
    ‖(diagonal fun s => ((g' s : ℝ) : ℂ)) - (diagonal fun s => ((g s : ℝ) : ℂ) : Matrix ι ι ℂ)‖ ≤ B := by
  rw [Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hB).2 fun s => ?_
  show ‖((g' s : ℝ) : ℂ) - ((g s : ℝ) : ℂ)‖ ≤ B
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact h s

/-- **(b) A bare atom moves by at most the move of the one coordinate it reads** (two-point, exact route: the
bare terms are linear in the coordinates; no derivative, no segment). The right side is `0` when `bareC b` is
not a coordinate of `box e` (`ext0_not_mem`). -/
theorem bare_move (e : CD.Key) (x y : coords e → ℝ) (b : Fin L ⊕ Fin (L + 1)) :
    ‖bareTerm (ofBox e y) 0 b - bareTerm (ofBox e x) 0 b‖ ≤
      |ext0 e x (bareC b) - ext0 e y (bareC b)| := by
  rcases b with i | k
  · show ‖(diagonal fun s : Config L =>
          ((field (ofBox e y) (0 + (i.val : ℤ)) * spinSign (s i) : ℝ) : ℂ)) -
        (diagonal fun s : Config L =>
          ((field (ofBox e x) (0 + (i.val : ℤ)) * spinSign (s i) : ℝ) : ℂ))‖ ≤
      |ext0 e x ((i.val : ℤ), 0) - ext0 e y ((i.val : ℤ), 0)|
    refine norm_diag_sub_le _ _ (abs_nonneg _) fun s => ?_
    rw [zero_add, field_ofBox, field_ofBox, ← sub_mul, abs_mul, abs_spinSign, mul_one, abs_sub_comm]
  · show ‖(diagonal fun s : Config L =>
          ((bond (ofBox e y) (0 + (k.val : ℤ) - 1) * leftSpin s k * rightSpin s k : ℝ) : ℂ)) -
        (diagonal fun s : Config L =>
          ((bond (ofBox e x) (0 + (k.val : ℤ) - 1) * leftSpin s k * rightSpin s k : ℝ) : ℂ))‖ ≤
      |ext0 e x ((k.val : ℤ) - 1, 2) - ext0 e y ((k.val : ℤ) - 1, 2)|
    refine norm_diag_sub_le _ _ (abs_nonneg _) fun s => ?_
    rw [zero_add, bond_ofBox, bond_ofBox, ← sub_mul, ← sub_mul, abs_mul, abs_mul]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (abs_leftSpin_le s k) (abs_nonneg _))
      (abs_rightSpin_le s k) (abs_nonneg _) (mul_nonneg (abs_nonneg _) zero_le_one)).trans (le_of_eq ?_)
    rw [mul_one, mul_one, abs_sub_comm]

/-- (b), in the columns: a bare atom moves by at most `Σ_{c ∈ S} [c reads it] · |x c − y c|`, when `x` and
`y` agree off `S`. -/
theorem bare_move_cols (e : CD.Key) (S : Finset (coords e)) (x y : coords e → ℝ)
    (hoff : ∀ k, k ∉ S → x k = y k) (b : Fin L ⊕ Fin (L + 1)) :
    ‖bareTerm (ofBox e y) 0 b - bareTerm (ofBox e x) 0 b‖ ≤
      ∑ c ∈ S, (if c.1 = bareC b then (1 : ℝ) else 0) * |x c - y c| := by
  have hnn : ∀ c ∈ S, 0 ≤ (if c.1 = bareC b then (1 : ℝ) else 0) * |x c - y c| := fun c _ =>
    mul_nonneg (by split_ifs <;> norm_num) (abs_nonneg _)
  refine (bare_move e x y b).trans ?_
  by_cases hb : bareC b ∈ coords e
  · rw [ext0_mem e x hb, ext0_mem e y hb]
    by_cases hS : (⟨bareC b, hb⟩ : coords e) ∈ S
    · refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn hS)
      rw [ite_eq_left rfl, one_mul]
    · rw [hoff _ hS, sub_self, abs_zero]
      exact Finset.sum_nonneg hnn
  · rw [ext0_not_mem e x hb, ext0_not_mem e y hb, sub_self, abs_zero]
    exact Finset.sum_nonneg hnn

/-- The envelope of a bare atom at a nonpositive floor is `W`. -/
theorem one_le_env {W ε us f : ℝ} (hW : 1 ≤ W) (hf : f ≤ 0) : 1 ≤ QPS2.env W ε us 1 0 0 f := by
  unfold QPS2.env
  have h0 : max (max (((0 : ℕ) : ℝ)) (((0 : ℕ) : ℝ))) f = 0 := by
    rw [max_self, Nat.cast_zero, max_eq_left hf]
  rw [h0, mul_zero, Real.rpow_zero, abs_one, mul_one, mul_one]
  exact hW

end Bare

/-! ## (d-ii) The named two-point hypothesis on the prefix terms, and the reduction -/

/-- **NAMED HYPOTHESIS (not proved): the two-point bound of the prefix terms of a canonical start**, generic
columns. Coefficients `va`, `vo`, `vp ≥ 0` for the positive atoms, the ordinary records and the pending records
of the start at the mask `μ` with
* the two-point norm bound of the VALUES of the prefix sectors behind the names, between the samples `ω`, `ω'`;
* the envelope with the SYNTACTIC weight and the degree of the roster term (atom: the least value of `φ c` on
  its support `suppY`; record: `φ c` at its anchor, the left end of its visit);
* the sectors over every finite set of names.
It is `QFEcFrz.Inv` restricted to the prefix items (`inv_startIso`). -/
def PrefTwoG (P : Params) (n : Numerics) (μ : ℤ → Bool) (ω ω' : Disorder) (o : ℤ) (L : ℕ)
    (W ε us : ℝ) {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (σp : Sec) : Prop :=
  ∃ (va : κ → PosIdxY (FC.sOutYm P μ o L) → ℝ) (vo : κ → OrdIdxY (FC.sOutYm P μ o L) → ℝ)
    (vp : κ → PendIdxY (FC.sOrigsYm P μ o L) → ℝ),
    (∀ c i, 0 ≤ va c i) ∧ (∀ c i, 0 ≤ vo c i) ∧ (∀ c q, 0 ≤ vp c q) ∧
    (∀ i, ‖(FC.posTermYm P n μ ω' o L i.1).value - (FC.posTermYm P n μ ω o L i.1).value‖ ≤
      ∑ c ∈ S, va c i * dv c) ∧
    (∀ i, ‖(FC.ordTermYm P n μ ω' o L i.1).value - (FC.ordTermYm P n μ ω o L i.1).value‖ ≤
      ∑ c ∈ S, vo c i * dv c) ∧
    (∀ q, ‖(FC.pendTermYm P n μ ω' o L q.1).value - (FC.pendTermYm P n μ ω o L q.1).value‖ ≤
      ∑ c ∈ S, vp c q * dv c) ∧
    (∀ c ∈ S, ∀ i, va c i ≤ QPS2.env W ε us ((posRT _ i.1).wt : ℝ) (posRT _ i.1).deg 0
      (sFloor (φ c) (suppY (FC.sOutYm P μ o L) (Sum.inr i)))) ∧
    (∀ c ∈ S, ∀ i, vo c i ≤ QPS2.env W ε us ((ordRT _ i.1).wt : ℝ) (ordRT _ i.1).deg 0
      (φ c (rlo _ i.1.2))) ∧
    (∀ c ∈ S, ∀ q, vp c q ≤ QPS2.env W ε us ((pendRT _ q.1).wt : ℝ) (pendRT _ q.1).deg 0
      (φ c (rlo _ q.1.2.2))) ∧
    (∀ c ∈ S, ∀ s : Finset (PosIdxY (FC.sOutYm P μ o L)), ∑ i ∈ s, va c i ≤ σp.a) ∧
    (∀ c ∈ S, ∀ s : Finset (OrdIdxY (FC.sOutYm P μ o L)), ∑ i ∈ s, vo c i ≤ σp.o) ∧
    (∀ c ∈ S, ∀ s : Finset (PendIdxY (FC.sOrigsYm P μ o L)), ∑ q ∈ s, vp c q ≤ σp.p)

/-- **The invariant at the identity correspondence of two canonical starts**, from a family of bare
coefficients `ub` (norm bound, envelope at weight `1` and grade `0`, column sums `≤ B`) and the named
hypothesis on the prefix terms; any ledger `tb` (the start has no table). -/
theorem inv_startIso (bp : BoxPar) (P : Params) (n : Numerics) (μ : ℤ → Bool) (ω₁ ω₂ ω ω' : Disorder)
    (o : ℤ) (L : ℕ) (plus : Config L) {W ε us : ℝ} {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ)
    (dv : κ → ℝ) {B : ℝ} {σp : Sec}
    (tb : κ → (FC.fstartY (PX.RT.withRq bp P ω₁ 0) n μ ω o L plus).st.aIdx → ℝ)
    (ub : κ → Fin L ⊕ Fin (L + 1) → ℝ) (hub0 : ∀ c b, 0 ≤ ub c b)
    (hub1 : ∀ b, ‖bareTerm ω' o b - bareTerm ω o b‖ ≤ ∑ c ∈ S, ub c b * dv c)
    (hub2 : ∀ c ∈ S, ∀ b, ub c b ≤ QPS2.env W ε us 1 0 0
      (sFloor (φ c) (suppY (FC.sOutYm P μ o L) (Sum.inl b))))
    (hub3 : ∀ c ∈ S, ∑ b, ub c b ≤ B)
    (hpref : PrefTwoG P n μ ω ω' o L W ε us S φ dv σp) :
    QFEcFrz.Inv W ε us S φ dv ⟨B + σp.a, σp.o, σp.p⟩ tb (startIso bp P n μ ω₁ ω₂ ω ω' o L plus) := by
  obtain ⟨va, vo, vp, hva, hvo, hvp, h1a, h1o, h1p, h2a, h2o, h2p, h3a, h3o, h3p⟩ := hpref
  refine ⟨fun c (j : (Fin L ⊕ Fin (L + 1)) ⊕ PosIdxY (FC.sOutYm P μ o L)) => Sum.elim (ub c) (va c) j,
    vo, fun c q => vp c q.1, ?_, hvo, fun c q => hvp c q.1, ?_, fun i => h1o i, fun q => h1p q.1, ?_,
    fun c hc i => h2o c hc i, fun c hc q => h2p c hc q.1, ?_, fun c hc s => h3o c hc s, ?_⟩
  · intro c j
    rcases j with b | i
    · exact hub0 c b
    · exact hva c i
  · intro j
    rcases j with b | i
    · exact hub1 b
    · exact h1a i
  · intro c hc j
    refine le_trans ?_ (le_of_eq (QFEcFrz.aBd_ntab
      (start_not_table (PX.RT.withRq bp P ω₁ 0) n μ ω o L plus j)).symm)
    rcases j with b | i
    · exact hub2 c hc b
    · exact h2a c hc i
  · intro c hc
    refine (Fintype.sum_sum_type _).trans_le ?_
    exact add_le_add (hub3 c hc) (h3a c hc _)
  · intro c hc s
    exact sum_le_of_inj (vp c)
      (fun q : PSub (UL L) (FC.fstartY (PX.RT.withRq bp P ω₁ 0) n μ ω o L plus) => q.1)
      Subtype.val_injective s _ (h3p c hc)

section Row
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- **(a) The identity correspondence of the two starts of an all-frozen Type I pair** (the start does not read
the frames `p`, the table modes `cn`, nor the window radius of `F.Pr γ ω`). -/
def e0 (cn : TabMode) (p : Bix → unitaryGroup (Config L) ℂ) (x y : coords e → ℝ) :
    LocIso (UL L) ((frzTwo F par' γ L e r cn p x y).rA 0).Y ((frzTwo F par' γ L e r cn p x y).rB 0).Y :=
  startIso F.bp (F.P γ) (F.n γ) (maskL e r) (ofBox e x) (ofBox e y) (ofBox e x) (ofBox e y) 0 L (F.plus L)

/-- **NAMED HYPOTHESIS (not proved): the two-point bound of the prefix terms of a Type I pair** `x`, `y`
(`PrefTwoG` at the rule's base parameters `F.P γ`, the local mask `maskL e r`, the samples `ofBox e x`,
`ofBox e y`, column distances `|x c − y c|`). -/
def PrefTwo (W ε us : ℝ) (S : Finset (coords e)) (φ : coords e → Fin L → ℝ) (σp : Sec)
    (x y : coords e → ℝ) : Prop :=
  PrefTwoG (F.P γ) (F.n γ) (maskL e r) (ofBox e x) (ofBox e y) 0 L W ε us S φ (fun k => |x k - y k|) σp

/-- **(d-ii) REDUCTION: the start leaf of a Type I pair from the two-point hypothesis on the prefix terms.**
`W ≥ 1`; `x = y` off `S`; for every column `c ∈ S` and the bare term `b` reading it, `φ c ≤ 0` at one site of
`b`; start budget `σ0 = (1 + σp.a, σp.o, σp.p)`. -/
theorem startTy_of_pref (cn : TabMode) (p : Bix → unitaryGroup (Config L) ℂ) {W ε us : ℝ}
    {S : Finset (coords e)} {φ : coords e → Fin L → ℝ} {σp : Sec} {x y : coords e → ℝ}
    (hW : 1 ≤ W) (hε : 0 ≤ ε) (hoff : ∀ k, k ∉ S → x k = y k)
    (hφ : ∀ c ∈ S, ∀ b : Fin L ⊕ Fin (L + 1), c.1 = bareC b → ∃ i ∈ bareSites b, φ c i ≤ 0)
    (hpref : PrefTwo F γ L e r W ε us S φ σp x y) :
    QFEtStmt.StartTy F par' γ L e r cn p W ε us S φ ⟨1 + σp.a, σp.o, σp.p⟩ x y := by
  have hub0 : ∀ (c : coords e) (b : Fin L ⊕ Fin (L + 1)),
      0 ≤ (if c.1 = bareC b then (1 : ℝ) else 0) := fun c b => by split_ifs <;> norm_num
  have hub2 : ∀ c ∈ S, ∀ b : Fin L ⊕ Fin (L + 1), (if c.1 = bareC b then (1 : ℝ) else 0) ≤
      QPS2.env W ε us 1 0 0
        (sFloor (φ c) (suppY (FC.sOutYm (F.P γ) (maskL e r) 0 L) (Sum.inl b))) := by
    intro c hc b
    by_cases hb : c.1 = bareC b
    · rw [ite_eq_left hb]
      obtain ⟨i, hi, hφi⟩ := hφ c hc b hb
      have hmem : i ∈ suppY (FC.sOutYm (F.P γ) (maskL e r) 0 L) (Sum.inl b) :=
        Finset.mem_union_right _ hi
      exact one_le_env hW ((QFEcFrz.sFloor_le (φ c) hmem).trans hφi)
    · rw [ite_eq_right hb]
      exact QPS2.env_nonneg (zero_le_one.trans hW) hε _ _ _ _
  exact ⟨e0 F par' γ L e r cn p x y,
    inv_startIso F.bp (F.P γ) (F.n γ) (maskL e r) (ofBox e x) (ofBox e y) (ofBox e x) (ofBox e y) 0 L
      (F.plus L) S φ (fun k => |x k - y k|) _ (fun c b => if c.1 = bareC b then (1 : ℝ) else 0) hub0
      (bare_move_cols e S x y hoff) hub2 (fun c _ => sum_bare_le c.1) hpref⟩

/-- **The start leaf on a radial pair** `y = dil S u x` (the pairs of the engine). -/
theorem startTy_dil (cn : TabMode) (p : Bix → unitaryGroup (Config L) ℂ) {W ε us : ℝ}
    {S : Finset (coords e)} {φ : coords e → Fin L → ℝ} {σp : Sec} {x : coords e → ℝ} (u : ℝ)
    (hW : 1 ≤ W) (hε : 0 ≤ ε)
    (hφ : ∀ c ∈ S, ∀ b : Fin L ⊕ Fin (L + 1), c.1 = bareC b → ∃ i ∈ bareSites b, φ c i ≤ 0)
    (hpref : PrefTwo F γ L e r W ε us S φ σp x (dil S u x)) :
    QFEtStmt.StartTy F par' γ L e r cn p W ε us S φ ⟨1 + σp.a, σp.o, σp.p⟩ x (dil S u x) :=
  startTy_of_pref F par' γ L e r cn p hW hε (fun k hk => by simp [dil, hk]) hφ hpref

/-- **(e) Consumer check**: with the pass leaf at the same start budget, the conclusion of the reduction is
accepted by `QFEtStmt.leafTy_of_start_pass`. -/
theorem leafTy_of_pref (cn : TabMode) (p : Bix → unitaryGroup (Config L) ℂ) {W ε us : ℝ}
    {S : Finset (coords e)} {φ : coords e → Fin L → ℝ} {σp : Sec} {g : ℕ → Sec → Sec}
    {x y : coords e → ℝ} (hW : 1 ≤ W) (hε : 0 ≤ ε) (hoff : ∀ k, k ∉ S → x k = y k)
    (hφ : ∀ c ∈ S, ∀ b : Fin L ⊕ Fin (L + 1), c.1 = bareC b → ∃ i ∈ bareSites b, φ c i ≤ 0)
    (hpref : PrefTwo F γ L e r W ε us S φ σp x y)
    (hp : QFEtStmt.PassTy F par' γ L e r cn p W ε us S φ ⟨1 + σp.a, σp.o, σp.p⟩ g x y) :
    QFEtEng.LeafTy F par' γ L e r cn p W ε us S φ x y :=
  QFEtStmt.leafTy_of_start_pass F par' γ L e (startTy_of_pref F par' γ L e r cn p hW hε hoff hφ hpref) hp

end Row

/-! ## Consumer check at the row level, and the replacement class -/

/-- **The replacement class of columns (proposal; see the worker's report):** `S` contains no coordinate of
the collar block `lo e` (the one site of `box e` outside `Q = resBox e`, which the local mask marks hard while
its block is only in the unit box on `Dr''`). On paper `PrefTwo` holds with constants fixed before the pair on
the radial pairs of a `D ⊆ Dr''` for such `S`; it fails without it (mechanism: `QFEtStartCollar`). -/
def CollarFree (e : CD.Key) (S : Finset (coords e)) : Prop := ∀ c ∈ S, c.1.1 ≠ CD.lo e

section Eng
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`QFEtEng.engLeaves_F3g` accepts the reduction**: at an `F3g` row, `PrefTwo` and the pass leaf at every
radial pair of `D ⊆ Dr''` (start budget `(1 + σp.a, σp.o, σp.p)`, any growth law `g`) give the row-level leaves
of record of the frozen engine. `S` and `D` are parameters, so any restriction on the pairs or on the columns
(for instance `CollarFree e S`) enters only through the proof of `hpref`. -/
theorem engLeaves_F3g_of_pref {P : DisorderLaw} {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    {D : Set (coords e → ℝ)}
    (hD : D ⊆ Dr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    (T : Bix → Prop) (S : Finset (coords e)) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode)
    {W ε us : ℝ} (φ : coords e → Fin L → ℝ) (σp : Sec) (g : ℕ → Sec → Sec) (hW : 1 ≤ W) (hε : 0 ≤ ε)
    (hφ : ∀ c ∈ S, ∀ b : Fin L ⊕ Fin (L + 1), c.1 = bareC b → ∃ i ∈ bareSites b, φ c i ≤ 0)
    (hpref : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      PrefTwo (QXFinal3.F3g Crec P QUConst.qStar) γ L e r.1 W ε us S φ σp x (dil S u x))
    (hpass : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      QFEtStmt.PassTy (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 cn
        (piM (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T Rx cn x x)
        W ε us S φ ⟨1 + σp.a, σp.o, σp.p⟩ g x (dil S u x)) :
    QFEcFrz.EngLeaves (QPFRow.rowI (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) cn
      (QFEtEng.PrD D S) S
      (fun x => piM (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T Rx cn x x)
      W ε us φ :=
  QFEtEng.engLeaves_F3g hγ hne hD T S Rx cn φ fun x hx u hu hux =>
    QFEtStmt.leafTy_of_start_pass _ _ _ _ _
      (startTy_dil (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 cn
        (piM (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T Rx cn x x) u hW hε hφ
        (hpref x hx u hu hux))
      (hpass x hx u hu hux)

end Eng

/-! ## The route of a two-point bound: the coordinate box of a radial pair stays in the product domain -/

/-- **House rule, discharged for the prefix.** For a radial pair `x`, `dil S u x` of a `D ⊆ Dr''`, every
point `z` of the coordinate box between them (`z c` between `x c` and `u · x c` on `S`, `z = x` off `S`) lies
in the product domain `Prod (Ar τ₀ e r)` (unit box; `τ₀ ≤ |Γ|` at the hard sites of `Q`, `|Γ| < τ₀` at its
soft sites). So a derivative bound valid on the product domain may be integrated along any coordinate path
from `x` to `dil S u x`. (It says nothing about the collar block `lo e`, which the product domain does not
bound from below.) -/
theorem box_mem_prod {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {r : RowKey''} {D : Set (coords e → ℝ)} (hD : D ⊆ Dr'' F par' γ L e n r) (S : Finset (coords e))
    {x : coords e → ℝ} (hx : x ∈ D) {u : ℝ} (hu : 0 < u) (hux : dil S u x ∈ D) (z : coords e → ℝ)
    (hzS : ∀ c ∈ S, z c ∈ Set.uIcc (x c) (u * x c)) (hz : ∀ c, c ∉ S → z c = x c) :
    z ∈ QPDR.Prod (QPDRA.Ar (F.n γ).τ0 e r.1) := by
  have hDP : D ⊆ QPDR.Prod (QPDRA.Ar (F.n γ).τ0 e r.1) := fun w hw =>
    QPRLK.Dr''_sub F par' γ L e n r (hD hw)
  intro c
  by_cases hc : c ∈ S
  · have h2 := hDP hux c
    have hyc : dil S u x c = u * x c := by simp [dil, hc]
    rw [hyc] at h2
    exact QPDRA.Ar_ray (F.n γ).τ0 e r.1 c (x c) (hDP hx c) u hu h2 (hzS c hc)
  · rw [hz c hc]
    exact hDP hx c

end QFEtStart
