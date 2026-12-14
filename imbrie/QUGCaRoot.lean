import imbrie.QPDRL
import imbrie.QUGCaGate
import imbrie.QPT1Price
import imbrie.QPDRARow
import imbrie.QPRLKey
import imbrie.QPDRA2Ext

/-! # QUGCaRoot · ring births: the weighted root lemma and the statements the late route needs

Round of 2026-12-07 19:00, item 2, row `QUGCa` (`UP_BRIEF2.md`; upstream's paused package DR-GC).
Log: `QU_GCA_log.md`.

**Abstract part.** The root of the frame route of `QPDRL` (`pairLip_of_frames`), in the based and
per-birth form of `handoff_DRO2.md`:
* **`pairLip_of_weightedFrames`**: `g y = Φ y (π x y)`, `g x = Φ x (π x x)` (based gauge), the
  frozen-frame bound at the base frame, a sensitivity `|Φ y (π x y) − Φ y (π x x)| ≤ Σ_b J_b(y)
  dist(π x y b, π x x b)` with per-birth weights depending on the point `y`, and an endpoint bound
  needed **only where `J_b(y) ≠ 0`**; conclusion: `PairLip` at the rate `β c + Σ_b J̄_b M_b c`;
* `pairLip_of_productFrames`: weights `J_b(y)` and endpoint moduli `M_b(y)` both depending on `y`,
  only `J_b(y) M_b(y) ≤ N_b` asked (gate weights, and the gap weights `J_b(y) ∝ gap_b(y)` that
  `QU_GCC_log.md` (F1) finds for the frozen-frame `Φ`);
* `pairLip_of_readFrames`: the same with `J_b(y) = J̄_b` where `b`'s frame is read at `y` and `0`
  elsewhere (for ring births: read = gate open at `y`); `Collapse` (the exact form of gate collapse:
  `Φ y` does not read the frames of the births that are closed at `y`),
  `sens_of_collapse`, `pairLip_of_collapse`.

**Row part** (the statements the late route needs from ring births, consistent with DR-O2's design):
`bix` (the births read by the row's state), `Tested` (box in `Q`), `Reads` (tested, or gate open),
**`RingCollapseStmt Φ`** (gate collapse for DR-O2's `Φ`), `RingInertΦStmt Φ` (`Φ` reads only the tested
births' frames, the frozen-frame form of `QUGCb`'s inertness), and
**`pairLip_Fe_of_ringCollapse`** (the row's pair bound from the root lemma, with endpoint bounds asked
only for the births read at `y`). Whether `RingCollapseStmt` holds for DR-O2's `Φ`: see the log
(verdict: not a consequence of gate collapse; it holds if the ring births are inert). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel

namespace QUGCaRoot
open QPT1Price QPDRA QPRLK QPDRA2

/-! ## 1. The weighted root lemma -/

section Abstract
variable {κ ι Fm : Type*} [PseudoMetricSpace Fm]

theorem rhoW_nonneg {S : Finset κ} {M : κ → ℝ} (hM : ∀ c ∈ S, 0 ≤ M c) (x y : κ → ℝ) :
    0 ≤ rho S M x y :=
  Finset.sum_nonneg fun c hc => mul_nonneg (hM c hc) (abs_nonneg _)

theorem sum_mul_rho (S : Finset κ) (I : Finset ι) (w : ι → ℝ) (M : ι → κ → ℝ) (x y : κ → ℝ) :
    ∑ b ∈ I, w b * rho S (M b) x y = rho S (fun c => ∑ b ∈ I, w b * M b c) x y := by
  unfold rho
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring

/-- **The weighted, based root lemma.** Per-birth weights `J b y` depending on the point `y`; the
endpoint bound of a birth is asked only where its weight at `y` is nonzero. -/
theorem pairLip_of_weightedFrames {A : κ → Set ℝ} {S : Finset κ} {β : κ → ℝ} {D : Set (κ → ℝ)}
    {g : (κ → ℝ) → ℝ} (I : Finset ι) (Φ : (κ → ℝ) → (ι → Fm) → ℝ)
    (π : (κ → ℝ) → (κ → ℝ) → ι → Fm) (J : ι → (κ → ℝ) → ℝ) (Jb : ι → ℝ) (M : ι → κ → ℝ)
    (hJ0 : ∀ b ∈ I, ∀ y ∈ D, 0 ≤ J b y) (hJb : ∀ b ∈ I, ∀ y ∈ D, J b y ≤ Jb b)
    (hM : ∀ b ∈ I, ∀ c ∈ S, 0 ≤ M b c)
    (hgy : ∀ x ∈ D, ∀ y ∈ D, Rel A S x y → g y = Φ y (π x y))
    (hgx : ∀ x ∈ D, g x = Φ x (π x x))
    (hfro : ∀ x ∈ D, ∀ y ∈ D, Rel A S x y → |Φ y (π x x) - Φ x (π x x)| ≤ rho S β x y)
    (hsens : ∀ x ∈ D, ∀ y ∈ D, Rel A S x y →
      |Φ y (π x y) - Φ y (π x x)| ≤ ∑ b ∈ I, J b y * dist (π x y b) (π x x b))
    (hend : ∀ x ∈ D, ∀ y ∈ D, Rel A S x y → ∀ b ∈ I, J b y ≠ 0 →
      dist (π x y b) (π x x b) ≤ rho S (M b) x y) :
    PairLip A S (fun c => β c + ∑ b ∈ I, Jb b * M b c) D g := by
  intro x hx y hy hr
  have hterm : ∀ b ∈ I, J b y * dist (π x y b) (π x x b) ≤ Jb b * rho S (M b) x y := by
    intro b hb
    have hr0 : 0 ≤ rho S (M b) x y := rhoW_nonneg (hM b hb) x y
    by_cases hJ : J b y = 0
    · rw [hJ, zero_mul]
      exact mul_nonneg ((hJ0 b hb y hy).trans (hJb b hb y hy)) hr0
    · calc J b y * dist (π x y b) (π x x b) ≤ J b y * rho S (M b) x y :=
            mul_le_mul_of_nonneg_left (hend x hx y hy hr b hb hJ) (hJ0 b hb y hy)
        _ ≤ Jb b * rho S (M b) x y := mul_le_mul_of_nonneg_right (hJb b hb y hy) hr0
  rw [hgy x hx y hy hr, hgx x hx, QPDRL.rho_add, ← sum_mul_rho]
  calc |Φ y (π x y) - Φ x (π x x)|
      ≤ |Φ y (π x y) - Φ y (π x x)| + |Φ y (π x x) - Φ x (π x x)| := abs_sub_le _ _ _
    _ ≤ ∑ b ∈ I, J b y * dist (π x y b) (π x x b) + rho S β x y :=
        add_le_add (hsens x hx y hy hr) (hfro x hx y hy hr)
    _ ≤ ∑ b ∈ I, Jb b * rho S (M b) x y + rho S β x y :=
        add_le_add (Finset.sum_le_sum hterm) le_rfl
    _ = rho S β x y + ∑ b ∈ I, Jb b * rho S (M b) x y := add_comm _ _

/-- **The product form of the root lemma**: both the weight `J b y` and the endpoint modulus
`M b y` may depend on the point `y`; only their product is bounded, `J b y · M b y c ≤ N b c`. This
covers gate weights (`J b y = 0` where the gate is closed) and gap weights (`J b y ∝ gap_b(y)` with
`M b y ∝ 1/gap_b(y)`). -/
theorem pairLip_of_productFrames {A : κ → Set ℝ} {S : Finset κ} {β : κ → ℝ} {D : Set (κ → ℝ)}
    {g : (κ → ℝ) → ℝ} (I : Finset ι) (Φ : (κ → ℝ) → (ι → Fm) → ℝ)
    (π : (κ → ℝ) → (κ → ℝ) → ι → Fm) (J : ι → (κ → ℝ) → ℝ) (M : ι → (κ → ℝ) → κ → ℝ)
    (N : ι → κ → ℝ) (hJ0 : ∀ b ∈ I, ∀ y ∈ D, 0 ≤ J b y)
    (hJM : ∀ b ∈ I, ∀ y ∈ D, ∀ c ∈ S, J b y * M b y c ≤ N b c)
    (hgy : ∀ x ∈ D, ∀ y ∈ D, Rel A S x y → g y = Φ y (π x y))
    (hgx : ∀ x ∈ D, g x = Φ x (π x x))
    (hfro : ∀ x ∈ D, ∀ y ∈ D, Rel A S x y → |Φ y (π x x) - Φ x (π x x)| ≤ rho S β x y)
    (hsens : ∀ x ∈ D, ∀ y ∈ D, Rel A S x y →
      |Φ y (π x y) - Φ y (π x x)| ≤ ∑ b ∈ I, J b y * dist (π x y b) (π x x b))
    (hend : ∀ x ∈ D, ∀ y ∈ D, Rel A S x y → ∀ b ∈ I, J b y ≠ 0 →
      dist (π x y b) (π x x b) ≤ rho S (M b y) x y) :
    PairLip A S (fun c => β c + ∑ b ∈ I, N b c) D g := by
  intro x hx y hy hr
  have hterm : ∀ b ∈ I, J b y * dist (π x y b) (π x x b) ≤ rho S (N b) x y := by
    intro b hb
    have hJr : J b y * rho S (M b y) x y ≤ rho S (N b) x y := by
      unfold rho
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c hc => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hJM b hb y hy c hc) (abs_nonneg _)
    by_cases hJ : J b y = 0
    · rw [hJ, zero_mul]
      rw [hJ, zero_mul] at hJr
      exact hJr
    · exact (mul_le_mul_of_nonneg_left (hend x hx y hy hr b hb hJ) (hJ0 b hb y hy)).trans hJr
  have hsum : ∑ b ∈ I, rho S (N b) x y = rho S (fun c => ∑ b ∈ I, N b c) x y := by
    have := sum_mul_rho S I (fun _ => (1 : ℝ)) N x y
    simpa using this
  rw [hgy x hx y hy hr, hgx x hx, QPDRL.rho_add, ← hsum]
  calc |Φ y (π x y) - Φ x (π x x)|
      ≤ |Φ y (π x y) - Φ y (π x x)| + |Φ y (π x x) - Φ x (π x x)| := abs_sub_le _ _ _
    _ ≤ ∑ b ∈ I, J b y * dist (π x y b) (π x x b) + rho S β x y :=
        add_le_add (hsens x hx y hy hr) (hfro x hx y hy hr)
    _ ≤ ∑ b ∈ I, rho S (N b) x y + rho S β x y :=
        add_le_add (Finset.sum_le_sum hterm) le_rfl
    _ = rho S β x y + ∑ b ∈ I, rho S (N b) x y := add_comm _ _

/-- **The gated root lemma**: weight `J̄_b` where the frame of `b` is read at `y` (`rd b y`), `0`
elsewhere; the endpoint bound is asked only where the frame is read. For ring births,
`rd b y` = "the gate of `b` is open at `y`", where `QUGCaGate.gap_of_birthGate_pos` gives the gaps
at `y`. -/
theorem pairLip_of_readFrames {A : κ → Set ℝ} {S : Finset κ} {β : κ → ℝ} {D : Set (κ → ℝ)}
    {g : (κ → ℝ) → ℝ} (I : Finset ι) (Φ : (κ → ℝ) → (ι → Fm) → ℝ)
    (π : (κ → ℝ) → (κ → ℝ) → ι → Fm) (rd : ι → (κ → ℝ) → Prop) (Jb : ι → ℝ) (M : ι → κ → ℝ)
    (hJb : ∀ b ∈ I, 0 ≤ Jb b) (hM : ∀ b ∈ I, ∀ c ∈ S, 0 ≤ M b c)
    (hgy : ∀ x ∈ D, ∀ y ∈ D, Rel A S x y → g y = Φ y (π x y))
    (hgx : ∀ x ∈ D, g x = Φ x (π x x))
    (hfro : ∀ x ∈ D, ∀ y ∈ D, Rel A S x y → |Φ y (π x x) - Φ x (π x x)| ≤ rho S β x y)
    (hsens : ∀ x ∈ D, ∀ y ∈ D, Rel A S x y →
      |Φ y (π x y) - Φ y (π x x)| ≤
        ∑ b ∈ I, (if rd b y then Jb b else 0) * dist (π x y b) (π x x b))
    (hend : ∀ x ∈ D, ∀ y ∈ D, Rel A S x y → ∀ b ∈ I, rd b y →
      dist (π x y b) (π x x b) ≤ rho S (M b) x y) :
    PairLip A S (fun c => β c + ∑ b ∈ I, Jb b * M b c) D g := by
  refine pairLip_of_weightedFrames I Φ π (fun b y => if rd b y then Jb b else 0) Jb M ?_ ?_ hM
    hgy hgx hfro hsens ?_
  · intro b hb y _
    split_ifs
    · exact hJb b hb
    · exact le_rfl
  · intro b hb y _
    split_ifs
    · exact le_rfl
    · exact hJb b hb
  · intro x hx y hy hr b hb hJ
    by_cases h : rd b y
    · exact hend x hx y hy hr b hb h
    · exact absurd (by simp [h]) hJ

/-- **Gate collapse, exact form**: on `D`, `Φ y` reads the frame of `b ∈ I` only where `rd b y`
(two frame tuples that agree on the births read at `y` give the same value). -/
def Collapse (I : Finset ι) (Φ : (κ → ℝ) → (ι → Fm) → ℝ) (D : Set (κ → ℝ))
    (rd : ι → (κ → ℝ) → Prop) : Prop :=
  ∀ y ∈ D, ∀ p p' : ι → Fm, (∀ b ∈ I, rd b y → p b = p' b) → Φ y p = Φ y p'

/-- **Collapse turns a sensitivity bound into the gated one.** -/
theorem sens_of_collapse {I : Finset ι} {Φ : (κ → ℝ) → (ι → Fm) → ℝ} {D : Set (κ → ℝ)}
    {rd : ι → (κ → ℝ) → Prop} (hcol : Collapse I Φ D rd) {Jb : ι → ℝ}
    (hsens : ∀ y ∈ D, ∀ p p' : ι → Fm, |Φ y p - Φ y p'| ≤ ∑ b ∈ I, Jb b * dist (p b) (p' b)) :
    ∀ y ∈ D, ∀ p p' : ι → Fm,
      |Φ y p - Φ y p'| ≤ ∑ b ∈ I, (if rd b y then Jb b else 0) * dist (p b) (p' b) := by
  intro y hy p p'
  set p'' : ι → Fm := fun b => if rd b y then p' b else p b with hp''
  have e : Φ y p' = Φ y p'' := hcol y hy p' p'' fun b _ hb => by simp [hp'', hb]
  rw [e]
  refine (hsens y hy p p'').trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
  by_cases hb : rd b y
  · simp [hp'', hb]
  · simp [hp'', hb]

/-- **The root lemma under gate collapse**: a sensitivity bound for all frame tuples, collapse, and
endpoint bounds only for the births read at `y`. -/
theorem pairLip_of_collapse {A : κ → Set ℝ} {S : Finset κ} {β : κ → ℝ} {D : Set (κ → ℝ)}
    {g : (κ → ℝ) → ℝ} (I : Finset ι) (Φ : (κ → ℝ) → (ι → Fm) → ℝ)
    (π : (κ → ℝ) → (κ → ℝ) → ι → Fm) (rd : ι → (κ → ℝ) → Prop) (Jb : ι → ℝ) (M : ι → κ → ℝ)
    (hJb : ∀ b ∈ I, 0 ≤ Jb b) (hM : ∀ b ∈ I, ∀ c ∈ S, 0 ≤ M b c)
    (hgy : ∀ x ∈ D, ∀ y ∈ D, Rel A S x y → g y = Φ y (π x y))
    (hgx : ∀ x ∈ D, g x = Φ x (π x x))
    (hfro : ∀ x ∈ D, ∀ y ∈ D, Rel A S x y → |Φ y (π x x) - Φ x (π x x)| ≤ rho S β x y)
    (hsens : ∀ y ∈ D, ∀ p p' : ι → Fm, |Φ y p - Φ y p'| ≤ ∑ b ∈ I, Jb b * dist (p b) (p' b))
    (hcol : Collapse I Φ D rd)
    (hend : ∀ x ∈ D, ∀ y ∈ D, Rel A S x y → ∀ b ∈ I, rd b y →
      dist (π x y b) (π x x b) ≤ rho S (M b) x y) :
    PairLip A S (fun c => β c + ∑ b ∈ I, Jb b * M b c) D g :=
  pairLip_of_readFrames I Φ π rd Jb M hJb hM hgy hgx hfro
    (fun x _ y hy _ => sens_of_collapse hcol hsens y hy (π x y) (π x x)) hend

end Abstract

/-! ## 2. The statements at a row -/

section Row
variable (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ)
  (r : RowKey'')

/-- The index of a birth read by the row's state: its history clock and `(C, B, S)`. -/
abbrev Bix := ℕ × (PP.Iv × PP.Iv × PP.Iv)

/-- **The births read by the row's state** (`bix` of `handoff_DRO2.md`): the births of the local
history at the clocks before the row's clock. -/
def bix : Finset Bix :=
  (Finset.range (jOf F.par e)).biUnion fun k =>
    ((I1OpRun.birthsAt (QPRLT1.decH r.1.1) k).toFinset).image fun q => (k, q)

/-- **A tested birth at `x`**: its box lies in `Q`, so `Dr''` tests its gap (`BirthTestsIn`). The
other births of `bix` are the ring births of the brief (`QPDRO1.boxS_not_sub_resBox`). -/
def Tested (b : Bix) (x : coords e → ℝ) : Prop :=
  (I1WRun.boxS F.bp (F.Pr γ (QPRLT1.ofBox e x)) 0 L (QUDRBirth.zL F par' γ L e r.1 b.1 x).st.k
    b.2.2.2).sites ⊆ QPT1Def.resBox e

/-- **The frame of `b` is read at `y`**: `b` is tested, or its gate is open at `y`. -/
def Reads (b : Bix) (y : coords e → ℝ) : Prop :=
  Tested F par' γ L e r b y ∨ 0 < QUGCaGate.gateL F par' γ L e r.1 b.1 b.2 y

/-- **FROZEN. Gate collapse at ring births** (`handoff_DRGC.md` (b)), for DR-O2's
frame-parametrised row value `Φ` (frames indexed by `bix`, `handoff_DRO2.md`): at every point `y`
of `Dr''`, `Φ y` does not read the frame of a ring birth (box not in `Q`) whose gate is zero at
`y`. NOT a consequence of gate collapse for DR-O2's `Φ` as designed: see the log, verdict. -/
def RingCollapseStmt {Fm : Type*} (Φ : (coords e → ℝ) → (Bix → Fm) → ℝ) : Prop :=
  Collapse (bix F e r) Φ (Dr'' F par' γ L e n r) (Reads F par' γ L e r)

/-- **Inertness in the ring frames** (the frozen-frame form of `QUGCb`'s route): `Φ y` reads only the
frames of the tested births. Stronger than `RingCollapseStmt`. -/
def RingInertΦStmt {Fm : Type*} (Φ : (coords e → ℝ) → (Bix → Fm) → ℝ) : Prop :=
  Collapse (bix F e r) Φ (Dr'' F par' γ L e n r) (Tested F par' γ L e r)

/-- **The row's pair bound from gate collapse at ring births** (the root lemma at the row): the
based gauge, the frozen-frame bound, a sensitivity bound for all frame tuples, `RingCollapseStmt`,
and endpoint bounds only for the births read at `y` (tested: gaps `≥ 2 g_B` at both ends; ring births
with open gate at `y`: gaps `> g_B` at `y`, `QUGCaGate.slice_gaps_Dr`). -/
theorem pairLip_Fe_of_ringCollapse {Fm : Type*} [PseudoMetricSpace Fm] {S : Finset (coords e)}
    {β : coords e → ℝ} (Φ : (coords e → ℝ) → (Bix → Fm) → ℝ)
    (π : (coords e → ℝ) → (coords e → ℝ) → Bix → Fm) (Jb : Bix → ℝ) (M : Bix → coords e → ℝ)
    (hJb : ∀ b ∈ bix F e r, 0 ≤ Jb b) (hM : ∀ b ∈ bix F e r, ∀ c ∈ S, 0 ≤ M b c)
    (hgy : ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
      Rel (Ar (F.n γ).τ0 e r.1) S x y → QUT1Ref.Fe F par' γ L e r.1 y = Φ y (π x y))
    (hgx : ∀ x ∈ Dr'' F par' γ L e n r, QUT1Ref.Fe F par' γ L e r.1 x = Φ x (π x x))
    (hfro : ∀ p : Bix → Fm,
      PairLip (Ar (F.n γ).τ0 e r.1) S β (Dr'' F par' γ L e n r) (fun z => Φ z p))
    (hsens : ∀ y ∈ Dr'' F par' γ L e n r, ∀ p p' : Bix → Fm,
      |Φ y p - Φ y p'| ≤ ∑ b ∈ bix F e r, Jb b * dist (p b) (p' b))
    (hcol : RingCollapseStmt F par' γ L e n r Φ)
    (hend : ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
      Rel (Ar (F.n γ).τ0 e r.1) S x y → ∀ b ∈ bix F e r, Reads F par' γ L e r b y →
        dist (π x y b) (π x x b) ≤ rho S (M b) x y) :
    PairLip (Ar (F.n γ).τ0 e r.1) S (fun c => β c + ∑ b ∈ bix F e r, Jb b * M b c)
      (Dr'' F par' γ L e n r) (QUT1Ref.Fe F par' γ L e r.1) :=
  pairLip_of_collapse (bix F e r) Φ π (Reads F par' γ L e r) Jb M hJb hM hgy hgx
    (fun x hx y hy hr => hfro (π x x) x hx y hy hr) hsens hcol hend

end Row

end QUGCaRoot
