import imbrie.QPFRowI
import imbrie.QPFRowII
import imbrie.QCRad
import imbrie.QPRun
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QPDRA2Ext
import imbrie.QPFRow
import imbrie.QPDRCert
import imbrie.QPDRALine
import imbrie.QUBxRowsDR
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertB
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCSel
import imbrie.QPT1Price
import imbrie.QPRLKey
import imbrie.QCRem
import imbrie.SLRows
import imbrie.SMRows
import imbrie.QPT2Moment

/-! # QPFRowRad · the generic formal row on a pair set: radial (Type I) and joint-dilation (Type II) forms

Round of 2026-12-08 (log `QP_FROWRAD_log.md`). Compatibility of Dan's radial two-point form (`QCRad`) with
our consumer.

**Finding (Type II consumer).** `QPBXTCCertP.LinesPairStmtP` feeds `selCert_field_P` only through
`LinesPair.toSplit` (McShane extension, `QPDRA2.ext_eq`, which reads the pair bound at EVERY line-connected
pair of `dom`) and `QPDR.KeptRowsDR`'s `ClassSplit`, whose `lip` is `RadLip` on the whole product box. A split
controls the remainder at every pair of `dom` whose coordinates agree off the pivots and have the same strict
sign on them (`pair_of_split`, proved below): so the TYPED consumer needs general (same-orthant) pairs. The
measure estimate behind it (`QPT2Moment.Cert.dominance`, `SMRows.RowsExpandOn`, `SMTypeII.price`) reads only
pairs `(x, dilB b u x)` of `dom`, `b` the pivot blocks of one group, `u` one positive factor PER ROW of the
group (`JointP`). For a group of one row that is Dan's ray; for a group of several rows it is not one ray.

**Content.**
* §1 Pair sets: `RadP D S` (Dan's: `y = dil S u x`), `JointP D b` (ours: `y = dilB b u x`), with
  `radP_eq_jointP` (Dan's radial pairs ARE the joint pairs of the one-block map `blockOf S`), `rho_dil`,
  `rho_dilB`, and line-connectedness `rel_of_radP`, `rel_of_jointP` (ray-convex box). Rays to joint pairs:
  `jointLip_of_blockRays` (single-block radial bounds give the joint bound on a domain that contains the
  vertices of the block path, `VtxClosed`).
* §2 The generic statements on a pair set `Pr` and a point set `D` (`GaugeGR`, `LeadGaugeGR`, `SensGR`,
  `SensPsiGR`, `EndGR`, `ProdGR`, `FrozenGR`, `FrozenPsiGR`; bundle `RowBoundGR`), the root lemma
  `bound_of_productFrames` (any pair set; `QCRad.rad_of_productFrames` is the case `RadP`), the assembly
  `bound_of_GR`, `bound_of_rowBoundGR`, and (a) pair form ⇒ pair-set form (`*_of_G`, `rowBoundGR_of_G`).
* §3 Our consumer re-routed: `LinesJoint` (lead + joint-dilation bound on `dom`), `jointOfPair`,
  `rowsExpandOn_of_joint`, `dominance_of_joint`, `filt_of_planJoint` (the Y filter = the certificate the
  measure estimate uses), `LinesJointStmtP` (frozen), `SelCertFStmt` (SEL-CERT with `filt` in place of
  `KeptRowsDR`), `selCertF_of_selCert`, `selCertF_of_partsJ`, `selCertF_F3J`; necessity `pair_of_split`.
* §4 Type II instance: `FrozenRowsJ` (frozen), `linesJoint_of_rows`, `linesJointP_of_rows`, and
  `frozenRowsJ_of_G` (our pair-form generic statements give it).
* §5 Type I instance: `coreRowRad_of_GR`, `freeRowRad_of_GR`: the `RadP` forms at `rowI` are the inputs of
  `QCRad.coreRowRad_of_psi` / `freeRowRad_of_phi`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QUO2aRun QUO2a QPDRA2

namespace QPFRowRad
open QPFRow

/-! ## 1. Pair sets -/

section Pairs
variable {κ : Type*}

/-- **Dan's radial pairs on `D`**: `y = dil S u x`, `u > 0`, both in `D`. -/
def RadP [DecidableEq κ] (D : Set (κ → ℝ)) (S : Finset κ) (x y : κ → ℝ) : Prop :=
  x ∈ D ∧ y ∈ D ∧ ∃ u : ℝ, 0 < u ∧ y = SLPolar.dil S u x

/-- **Joint-dilation pairs on `D`**: `y = dilB b u x`, one positive factor per block, both in `D`
(the pairs `SMRows.RowsExpandOn` reads). -/
def JointP {ι : Type*} (D : Set (κ → ℝ)) (b : κ → Option ι) (x y : κ → ℝ) : Prop :=
  x ∈ D ∧ y ∈ D ∧ ∃ u : ι → ℝ, (∀ w, 0 < u w) ∧ y = SLRows.dilB b u x

/-- The one-block map of a coordinate set. -/
def blockOf [DecidableEq κ] (S : Finset κ) : κ → Option Unit := fun k => if k ∈ S then some () else none

theorem dilB_blockOf [DecidableEq κ] (S : Finset κ) (u : Unit → ℝ) (x : κ → ℝ) :
    SLRows.dilB (blockOf S) u x = SLPolar.dil S (u ()) x := by
  funext k
  by_cases h : k ∈ S <;> simp [SLRows.dilB, blockOf, SLPolar.dil, h]

/-- **Dan's radial pairs are the joint pairs of the one-block map.** -/
theorem radP_eq_jointP [DecidableEq κ] (D : Set (κ → ℝ)) (S : Finset κ) :
    RadP D S = JointP D (blockOf S) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨hx, hy, u, hu, rfl⟩
    exact ⟨hx, hy, fun _ => u, fun _ => hu, (dilB_blockOf S (fun _ => u) x).symm⟩
  · rintro ⟨hx, hy, u, hu, rfl⟩
    exact ⟨hx, hy, u (), hu (), dilB_blockOf S u x⟩

theorem rho_dil [DecidableEq κ] (S : Finset κ) (β : κ → ℝ) (x : κ → ℝ) (u : ℝ) :
    rho S β x (SLPolar.dil S u x) = (∑ c ∈ S, β c * |x c|) * |u - 1| := by
  unfold rho
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc => ?_
  have e : x c - SLPolar.dil S u x c = -((u - 1) * x c) := by
    simp only [SLPolar.dil, hc, ↓reduceIte]; ring
  rw [e, abs_neg, abs_mul]
  ring

theorem dilB_apply {ι : Type*} (b : κ → Option ι) (u : ι → ℝ) (x : κ → ℝ) (k : κ) :
    SLRows.dilB b u x k = QPDR.fac b u k * x k := by
  rw [QPDR.dilB_eq_rdil]; rfl

theorem rho_dilB [Fintype κ] {ι : Type*} (b : κ → Option ι) (β : κ → ℝ) (x : κ → ℝ) (u : ι → ℝ) :
    rho (QPDR.piv b) β x (SLRows.dilB b u x) =
      ∑ c ∈ QPDR.piv b, β c * |QPDR.fac b u c - 1| * |x c| := by
  unfold rho
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [dilB_apply]
  have e : x c - QPDR.fac b u c * x c = -((QPDR.fac b u c - 1) * x c) := by ring
  rw [e, abs_neg, abs_mul, mul_assoc]

theorem fac_pos {ι : Type*} (b : κ → Option ι) {u : ι → ℝ} (hu : ∀ w, 0 < u w) (k : κ) :
    0 < QPDR.fac b u k := by
  unfold QPDR.fac
  cases b k <;> simp [hu]

/-- Radial pairs of `D ⊆ Π A` (ray-convex sections) are line-connected. -/
theorem rel_of_radP [DecidableEq κ] {A : κ → Set ℝ} {D : Set (κ → ℝ)} {S : Finset κ}
    (hD : D ⊆ QPDR.Prod A) (hray : ∀ k, QPDRA.RayConv (A k)) {x y : κ → ℝ} (h : RadP D S x y) :
    Rel A S x y := by
  obtain ⟨hx, hy, u, hu, rfl⟩ := h
  refine ⟨fun k hk => by simp [SLPolar.dil, hk], fun c hc => ?_⟩
  have hyc : SLPolar.dil S u x c = u * x c := by simp [SLPolar.dil, hc]
  rw [hyc]
  have h2 := hD hy c
  rw [hyc] at h2
  exact hray c (x c) (hD hx c) u hu h2

/-- Joint pairs of `D ⊆ Π A` (ray-convex sections) are line-connected over the pivot coordinates. -/
theorem rel_of_jointP [Fintype κ] {ι : Type*} {A : κ → Set ℝ} {D : Set (κ → ℝ)} {b : κ → Option ι}
    (hD : D ⊆ QPDR.Prod A) (hray : ∀ k, QPDRA.RayConv (A k)) {x y : κ → ℝ} (h : JointP D b x y) :
    Rel A (QPDR.piv b) x y := by
  obtain ⟨hx, hy, u, hu, rfl⟩ := h
  refine ⟨fun k hk => ?_, fun c _ => ?_⟩
  · have hb : b k = none := by
      by_contra hne
      exact hk (by simp [QPDR.piv, Option.ne_none_iff_isSome.mp hne])
    rw [dilB_apply]
    simp [QPDR.fac, hb]
  · rw [dilB_apply]
    have h2 := hD hy c
    rw [dilB_apply] at h2
    exact hray c (x c) (hD hx c) _ (fac_pos b hu c) h2

/-! ### When single-block rays give joint pairs -/

section Rays
variable [Fintype κ] [DecidableEq κ] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The block of `w`. -/
def bset (b : κ → Option ι) (w : ι) : Finset κ := Finset.univ.filter fun k => b k = some w

/-- The factors `u` on the rows of `A`, `1` elsewhere. -/
def restr (u : ι → ℝ) (A : Finset ι) : ι → ℝ := fun w => if w ∈ A then u w else 1

/-- **Closure of `D` under partial joint dilations**: with `x` and `dilB b u x` in `D`, every vertex
`dilB b (restr u A) x` of the block path is in `D`. -/
def VtxClosed (D : Set (κ → ℝ)) (b : κ → Option ι) : Prop :=
  ∀ x ∈ D, ∀ u : ι → ℝ, (∀ w, 0 < u w) → SLRows.dilB b u x ∈ D →
    ∀ A : Finset ι, SLRows.dilB b (restr u A) x ∈ D

omit [Fintype ι] in
theorem dilB_restr_insert (b : κ → Option ι) (u : ι → ℝ) {A : Finset ι} {a : ι} (ha : a ∉ A)
    (x : κ → ℝ) :
    SLRows.dilB b (restr u (insert a A)) x =
      SLPolar.dil (bset b a) (u a) (SLRows.dilB b (restr u A) x) := by
  funext k
  rcases hk : b k with _ | w
  · simp [SLRows.dilB, SLPolar.dil, bset, hk]
  · by_cases hw : w = a
    · subst hw
      simp [SLRows.dilB, SLPolar.dil, bset, hk, restr, ha]
    · simp [SLRows.dilB, SLPolar.dil, bset, hk, restr, hw]

omit [DecidableEq κ] [Fintype ι] in
theorem dilB_restr_apply_of_not_mem (b : κ → Option ι) (u : ι → ℝ) {A : Finset ι} {a : ι}
    (ha : a ∉ A) (x : κ → ℝ) {k : κ} (hk : k ∈ bset b a) :
    SLRows.dilB b (restr u A) x k = x k := by
  have hk' : b k = some a := (Finset.mem_filter.1 hk).2
  simp [SLRows.dilB, hk', restr, ha]

omit [DecidableEq κ] in
theorem sum_piv_fiber {M : Type*} [AddCommMonoid M] (b : κ → Option ι) (f : κ → M) :
    ∑ c ∈ QPDR.piv b, f c = ∑ w, ∑ c ∈ bset b w, f c := by
  have h1 : ∑ c ∈ QPDR.piv b, f c = ∑ c, if (b c).isSome then f c else 0 := by
    rw [QPDR.piv, Finset.sum_filter]
  have h2 : ∑ c, (if (b c).isSome then f c else 0) =
      ∑ o : Option ι, ∑ c ∈ Finset.univ.filter (fun c => b c = o),
        (if (b c).isSome then f c else 0) :=
    (Finset.sum_fiberwise Finset.univ b _).symm
  rw [h1, h2, Fintype.sum_option]
  have h3 : ∑ c ∈ Finset.univ.filter (fun c => b c = none), (if (b c).isSome then f c else 0) = 0 :=
    Finset.sum_eq_zero fun c hc => by simp [(Finset.mem_filter.1 hc).2]
  rw [h3, zero_add]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun c hc => ?_
  simp [(Finset.mem_filter.1 hc).2]

/-- **Single-block rays give the joint bound on a vertex-closed domain**: if `g` obeys the radial bound
along the block of every row (Dan's form with `S` one block) on `D`, and `D` contains the vertices of the
block path between its joint pairs, then `g` obeys the joint bound on `D`. -/
theorem jointLip_of_blockRays (b : κ → Option ι) (β : κ → ℝ) (D : Set (κ → ℝ)) (g : (κ → ℝ) → ℝ)
    (hvtx : VtxClosed D b)
    (hray : ∀ w x y, RadP D (bset b w) x y → |g y - g x| ≤ rho (bset b w) β x y) :
    ∀ x y, JointP D b x y → |g y - g x| ≤ rho (QPDR.piv b) β x y := by
  rintro x y ⟨hx, hy, u, hu, rfl⟩
  have key : ∀ A : Finset ι, |g (SLRows.dilB b (restr u A) x) - g x| ≤
      ∑ w ∈ A, (∑ c ∈ bset b w, β c * |x c|) * |u w - 1| := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      have : SLRows.dilB b (restr u ∅) x = x := by
        funext k; rcases hk : b k with _ | w <;> simp [SLRows.dilB, hk, restr]
      simp [this]
    | insert a A ha ih =>
      have hz := hvtx x hx u hu hy A
      have hz' := hvtx x hx u hu hy (insert a A)
      rw [dilB_restr_insert b u ha] at hz' ⊢
      have step := hray a _ _ ⟨hz, hz', u a, hu a, rfl⟩
      rw [rho_dil] at step
      have e : ∑ c ∈ bset b a, β c * |SLRows.dilB b (restr u A) x c| =
          ∑ c ∈ bset b a, β c * |x c| :=
        Finset.sum_congr rfl fun c hc => by rw [dilB_restr_apply_of_not_mem b u ha x hc]
      rw [e] at step
      rw [Finset.sum_insert ha]
      calc _ ≤ |g (SLPolar.dil (bset b a) (u a) (SLRows.dilB b (restr u A) x)) -
              g (SLRows.dilB b (restr u A) x)| + |g (SLRows.dilB b (restr u A) x) - g x| :=
            abs_sub_le _ _ _
        _ ≤ _ := add_le_add step ih
  have hfin : restr u Finset.univ = u := by funext w; simp [restr]
  have k := key Finset.univ
  rw [hfin] at k
  refine k.trans (le_of_eq ?_)
  rw [rho_dilB, sum_piv_fiber]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' : b c = some w := (Finset.mem_filter.1 hc).2
  have hf : QPDR.fac b u c = u w := by unfold QPDR.fac; rw [hc']
  rw [hf]; ring

end Rays

end Pairs

/-! ## 2. The generic statements on a pair set -/

section Root
variable {κ ι Fm : Type*} [Dist Fm]

/-- **The product-frames root lemma on an arbitrary pair set** (the algebra of
`QUGCaRoot.pairLip_of_productFrames` and `QCRad.rad_of_productFrames`): every hypothesis is asked only at
the pairs of `Pr` (and the weights at their second points). -/
theorem bound_of_productFrames (Pr : (κ → ℝ) → (κ → ℝ) → Prop) (D : Set (κ → ℝ)) (S : Finset κ)
    (g : (κ → ℝ) → ℝ) (I : Finset ι) (Ψ : (κ → ℝ) → (ι → Fm) → ℝ) (π : (κ → ℝ) → (κ → ℝ) → ι → Fm)
    (J : ι → (κ → ℝ) → ℝ) (Me : ι → (κ → ℝ) → κ → ℝ) (N : ι → κ → ℝ) (βF β : κ → ℝ)
    (hPD : ∀ x y, Pr x y → y ∈ D)
    (hJ0 : ∀ b ∈ I, ∀ y ∈ D, 0 ≤ J b y)
    (hprod : ∀ b ∈ I, ∀ y ∈ D, ∀ c ∈ S, J b y * Me b y c ≤ N b c)
    (hgy : ∀ x y, Pr x y → g y = Ψ y (π x y))
    (hgx : ∀ x y, Pr x y → g x = Ψ x (π x x))
    (hfro : ∀ x y, Pr x y → |Ψ y (π x x) - Ψ x (π x x)| ≤ rho S βF x y)
    (hsens : ∀ x y, Pr x y →
      |Ψ y (π x y) - Ψ y (π x x)| ≤ ∑ b ∈ I, J b y * dist (π x y b) (π x x b))
    (hend : ∀ x y, Pr x y → ∀ b ∈ I, dist (π x y b) (π x x b) ≤ rho S (Me b y) x y)
    (hclos : ∀ c ∈ S, βF c + ∑ b ∈ I, N b c ≤ β c) :
    ∀ x y, Pr x y → |g y - g x| ≤ rho S β x y := by
  intro x y hxy
  have hy := hPD x y hxy
  have hterm : ∀ b ∈ I, J b y * dist (π x y b) (π x x b) ≤ rho S (N b) x y := by
    intro b hb
    calc J b y * dist (π x y b) (π x x b) ≤ J b y * rho S (Me b y) x y :=
          mul_le_mul_of_nonneg_left (hend x y hxy b hb) (hJ0 b hb y hy)
      _ = ∑ c ∈ S, J b y * Me b y c * |x c - y c| := by
          unfold rho; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by ring
      _ ≤ rho S (N b) x y :=
          Finset.sum_le_sum fun c hc =>
            mul_le_mul_of_nonneg_right (hprod b hb y hy c hc) (abs_nonneg _)
  have e1 : g y - g x = (Ψ y (π x y) - Ψ y (π x x)) + (Ψ y (π x x) - Ψ x (π x x)) := by
    rw [hgy x y hxy, hgx x y hxy]; ring
  have e2 : ∑ b ∈ I, rho S (N b) x y + rho S βF x y =
      ∑ c ∈ S, (βF c + ∑ b ∈ I, N b c) * |x c - y c| := by
    unfold rho
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_mul]; ring
  calc |g y - g x| ≤ |Ψ y (π x y) - Ψ y (π x x)| + |Ψ y (π x x) - Ψ x (π x x)| := by
        rw [e1]; exact abs_add_le _ _
    _ ≤ ∑ b ∈ I, rho S (N b) x y + rho S βF x y :=
        add_le_add ((hsens x y hxy).trans (Finset.sum_le_sum hterm)) (hfro x y hxy)
    _ = ∑ c ∈ S, (βF c + ∑ b ∈ I, N b c) * |x c - y c| := e2
    _ ≤ rho S β x y :=
        Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_right (hclos c hc) (abs_nonneg _)

end Root

section Stmts
variable {ρ : FormalRow} (rt : RouteG ρ)

/-- **P3b (gauge) on a pair set**: at the diagonal of `D` and at the pairs of `Pr`. -/
def GaugeGR (D : Set (ρ.κ → ℝ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) : Prop :=
  (∀ x ∈ D, val ρ x = FeG ρ (gaugeProvG ρ rt.T rt.pv x x) rt.cn x) ∧
    ∀ x y, Pr x y → val ρ y = FeG ρ (gaugeProvG ρ rt.T rt.pv x y) rt.cn y

/-- The gauge clause of a frame-dependent leading part on a pair set. -/
def LeadGaugeGR (D : Set (ρ.κ → ℝ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop)
    (Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ) (lead : (ρ.κ → ℝ) → ℝ) : Prop :=
  (∀ x ∈ D, Lam x (piR rt x x) = lead x) ∧ ∀ x y, Pr x y → Lam y (piR rt x y) = lead y

/-- **P5 (sensitivity) on a pair set.** -/
def SensGR (D : Set (ρ.κ → ℝ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (J : Bix → (ρ.κ → ℝ) → ℝ) :
    Prop :=
  (∀ b ∈ IxG rt, ∀ y ∈ D, 0 ≤ J b y) ∧
    ∀ x y, Pr x y → |PhiR rt y (piR rt x y) - PhiR rt y (piR rt x x)| ≤
      ∑ b ∈ IxG rt, J b y * dist (piR rt x y b) (piR rt x x b)

/-- P5 for `Ψ = Φ − Lam` on a pair set. -/
def SensPsiGR (D : Set (ρ.κ → ℝ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop)
    (Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ) (J : Bix → (ρ.κ → ℝ) → ℝ) : Prop :=
  (∀ b ∈ IxG rt, ∀ y ∈ D, 0 ≤ J b y) ∧
    ∀ x y, Pr x y →
      |(PhiR rt y (piR rt x y) - Lam y (piR rt x y)) - (PhiR rt y (piR rt x x) - Lam y (piR rt x x))| ≤
        ∑ b ∈ IxG rt, J b y * dist (piR rt x y b) (piR rt x x b)

/-- **P6 (endpoint) on a pair set.** -/
def EndGR (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ) (M : Bix → (ρ.κ → ℝ) → ρ.κ → ℝ) :
    Prop :=
  ∀ x y, Pr x y → ∀ b ∈ IxG rt, dist (piR rt x y b) (piR rt x x b) ≤ rho S (M b y) x y

/-- **P7 (product) on `D`, over the coordinates of `S`.** -/
def ProdGR (D : Set (ρ.κ → ℝ)) (S : Finset ρ.κ) (J : Bix → (ρ.κ → ℝ) → ℝ)
    (M : Bix → (ρ.κ → ℝ) → ρ.κ → ℝ) (N : Bix → ρ.κ → ℝ) : Prop :=
  ∀ b ∈ IxG rt, ∀ y ∈ D, ∀ c ∈ S, J b y * M b y c ≤ N b c

/-- **P4 (frozen) on a pair set.** -/
def FrozenGR (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (lead : (ρ.κ → ℝ) → ℝ) (S : Finset ρ.κ)
    (β : ρ.κ → ℝ) : Prop :=
  ∀ x y, Pr x y →
    |(PhiR rt y (piR rt x x) - lead y) - (PhiR rt x (piR rt x x) - lead x)| ≤ rho S β x y

/-- P4 for `Ψ = Φ − Lam` on a pair set. -/
def FrozenPsiGR (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ)
    (S : Finset ρ.κ) (β : ρ.κ → ℝ) : Prop :=
  ∀ x y, Pr x y →
    |(PhiR rt y (piR rt x x) - Lam y (piR rt x x)) - (PhiR rt x (piR rt x x) - Lam x (piR rt x x))| ≤
      rho S β x y

theorem sensPsiGR_of_sensGR {D : Set (ρ.κ → ℝ)} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {J : Bix → (ρ.κ → ℝ) → ℝ} (lead : (ρ.κ → ℝ) → ℝ) (h : SensGR rt D Pr J) :
    SensPsiGR rt D Pr (fun y _ => lead y) J :=
  ⟨h.1, fun x y hxy => by
    simp only [sub_sub_sub_cancel_right]
    exact h.2 x y hxy⟩

theorem leadGaugeGR_const (D : Set (ρ.κ → ℝ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop)
    (lead : (ρ.κ → ℝ) → ℝ) : LeadGaugeGR rt D Pr (fun y _ => lead y) lead :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

end Stmts

variable {ρ : FormalRow}

/-- **The per-row bundle on a pair set**: a route, a frame-dependent leading part with its gauge clause,
weights, moduli, products and a frozen rate, with P3b, P5, P6, P7 and P4 on `(D, Pr)` and the closure at
`rate`. -/
def RowBoundGR (ρ : FormalRow) (D : Set (ρ.κ → ℝ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop)
    (lead : (ρ.κ → ℝ) → ℝ) (S : Finset ρ.κ) (rate : ρ.κ → ℝ) : Prop :=
  ∃ (rt : RouteG ρ) (Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ) (J : Bix → (ρ.κ → ℝ) → ℝ)
    (M : Bix → (ρ.κ → ℝ) → ρ.κ → ℝ) (N : Bix → ρ.κ → ℝ) (β : ρ.κ → ℝ),
    GaugeGR rt D Pr ∧ LeadGaugeGR rt D Pr Lam lead ∧ SensPsiGR rt D Pr Lam J ∧ EndGR rt Pr S M ∧
      ProdGR rt D S J M N ∧ FrozenPsiGR rt Pr Lam S β ∧ ClosureG rt S β N rate

section Assembly
variable {rt : RouteG ρ} {D : Set (ρ.κ → ℝ)} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}

theorem basedGR (hg : GaugeGR rt D Pr) {x y : ρ.κ → ℝ} (h : Pr x y) :
    val ρ y = PhiR rt y (piR rt x y) := by
  rw [hg.2 x y h]
  exact (phi_piG ρ _ _ _ x y).symm

theorem basedGR_self (hg : GaugeGR rt D Pr) {x : ρ.κ → ℝ} (hx : x ∈ D) :
    val ρ x = PhiR rt x (piR rt x x) := by
  rw [hg.1 x hx]
  exact (phi_piG ρ _ _ _ x x).symm

/-- **The generic assembly on a pair set.** -/
theorem bound_of_GR {Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ} {lead : (ρ.κ → ℝ) → ℝ}
    {S : Finset ρ.κ} {β rate : ρ.κ → ℝ} {J : Bix → (ρ.κ → ℝ) → ℝ} {M : Bix → (ρ.κ → ℝ) → ρ.κ → ℝ}
    {N : Bix → ρ.κ → ℝ} (hPD : ∀ x y, Pr x y → x ∈ D ∧ y ∈ D)
    (hg : GaugeGR rt D Pr) (hl : LeadGaugeGR rt D Pr Lam lead) (hs : SensPsiGR rt D Pr Lam J)
    (he : EndGR rt Pr S M) (hp : ProdGR rt D S J M N) (hf : FrozenPsiGR rt Pr Lam S β)
    (hc : ClosureG rt S β N rate) :
    ∀ x y, Pr x y → |(val ρ y - lead y) - (val ρ x - lead x)| ≤ rho S rate x y :=
  bound_of_productFrames Pr D S (fun x => val ρ x - lead x) (IxG rt)
    (fun y p => PhiR rt y p - Lam y p) (piR rt) J M N β rate (fun x y h => (hPD x y h).2) hs.1 hp
    (fun x y h => by
      show val ρ y - lead y = PhiR rt y (piR rt x y) - Lam y (piR rt x y)
      rw [basedGR hg h, hl.2 x y h])
    (fun x y h => by
      show val ρ x - lead x = PhiR rt x (piR rt x x) - Lam x (piR rt x x)
      rw [basedGR_self hg (hPD x y h).1, hl.1 x (hPD x y h).1])
    hf hs.2 he hc

theorem bound_of_rowBoundGR {lead : (ρ.κ → ℝ) → ℝ} {S : Finset ρ.κ} {rate : ρ.κ → ℝ}
    (hPD : ∀ x y, Pr x y → x ∈ D ∧ y ∈ D) (h : RowBoundGR ρ D Pr lead S rate) :
    ∀ x y, Pr x y → |(val ρ y - lead y) - (val ρ x - lead x)| ≤ rho S rate x y := by
  obtain ⟨rt, Lam, J, M, N, β, hg, hl, hs, he, hp, hf, hc⟩ := h
  exact bound_of_GR hPD hg hl hs he hp hf hc

end Assembly

/-! ### (a) The pair form gives the form on every pair set inside `dom` -/

section PairToR
variable {rt : RouteG ρ} {D : Set (ρ.κ → ℝ)} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ}

theorem gaugeGR_of_G (hDd : D ⊆ ρ.dom) (hPd : ∀ x y, Pr x y → x ∈ ρ.dom ∧ y ∈ ρ.dom)
    (h : GaugeG rt) : GaugeGR rt D Pr :=
  ⟨fun x hx => h x (hDd hx) x (hDd hx), fun x y hp => h x (hPd x y hp).1 y (hPd x y hp).2⟩

theorem leadGaugeGR_of_G {Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ} {lead : (ρ.κ → ℝ) → ℝ}
    (hDd : D ⊆ ρ.dom) (hPd : ∀ x y, Pr x y → x ∈ ρ.dom ∧ y ∈ ρ.dom) (h : LeadGaugeG rt Lam lead) :
    LeadGaugeGR rt D Pr Lam lead :=
  ⟨fun x hx => h x (hDd hx) x (hDd hx), fun x y hp => h x (hPd x y hp).1 y (hPd x y hp).2⟩

theorem sensPsiGR_of_G {Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ} {J : Bix → (ρ.κ → ℝ) → ℝ}
    (hDd : D ⊆ ρ.dom) (hPr : ∀ x y, Pr x y → x ∈ ρ.dom ∧ y ∈ ρ.dom ∧ Rel ρ.box S x y)
    (h : SensPsiG rt Lam J) : SensPsiGR rt D Pr Lam J :=
  ⟨fun b hb y hy => h.1 b hb y (hDd hy), fun x y hp =>
    h.2 S x (hPr x y hp).1 y (hPr x y hp).2.1 (hPr x y hp).2.2⟩

theorem endGR_of_G {M : Bix → (ρ.κ → ℝ) → ρ.κ → ℝ}
    (hPr : ∀ x y, Pr x y → x ∈ ρ.dom ∧ y ∈ ρ.dom ∧ Rel ρ.box S x y) (h : EndG rt M) :
    EndGR rt Pr S M :=
  fun x y hp b hb => h S x (hPr x y hp).1 y (hPr x y hp).2.1 (hPr x y hp).2.2 b hb

theorem prodGR_of_G {J : Bix → (ρ.κ → ℝ) → ℝ} {M : Bix → (ρ.κ → ℝ) → ρ.κ → ℝ} {N : Bix → ρ.κ → ℝ}
    (hDd : D ⊆ ρ.dom) (h : ProdG rt J M N) : ProdGR rt D S J M N :=
  fun b hb y hy c _ => h b hb y (hDd hy) c

theorem frozenPsiGR_of_G {Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ} {β : ρ.κ → ℝ}
    (hPr : ∀ x y, Pr x y → x ∈ ρ.dom ∧ y ∈ ρ.dom ∧ Rel ρ.box S x y) (h : FrozenPsiG rt Lam S β) :
    FrozenPsiGR rt Pr Lam S β :=
  fun x y hp => h x (hPr x y hp).1 y (hPr x y hp).2.1 (hPr x y hp).2.2

/-- **(a) The pair form gives the bundle on any pair set of line-connected points of `dom`** (frame-free
leading part, as in `QPFRow.pairLipG_rate`). -/
theorem rowBoundGR_of_G {lead : (ρ.κ → ℝ) → ℝ} {β rate : ρ.κ → ℝ} {J : Bix → (ρ.κ → ℝ) → ℝ}
    {M : Bix → (ρ.κ → ℝ) → ρ.κ → ℝ} {N : Bix → ρ.κ → ℝ}
    (hDd : D ⊆ ρ.dom) (hPr : ∀ x y, Pr x y → x ∈ ρ.dom ∧ y ∈ ρ.dom ∧ Rel ρ.box S x y)
    (hg : GaugeG rt) (hs : SensG rt J) (he : EndG rt M) (hp : ProdG rt J M N)
    (hf : FrozenG rt lead S β) (hc : ClosureG rt S β N rate) :
    RowBoundGR ρ D Pr lead S rate := by
  have hPd : ∀ x y, Pr x y → x ∈ ρ.dom ∧ y ∈ ρ.dom := fun x y h => ⟨(hPr x y h).1, (hPr x y h).2.1⟩
  exact ⟨rt, fun y _ => lead y, J, M, N, β, gaugeGR_of_G hDd hPd hg,
    leadGaugeGR_of_G hDd hPd (leadGaugeG_const rt lead),
    sensPsiGR_of_G hDd hPr (sensPsiG_of_sensG rt lead hs), endGR_of_G hPr he, prodGR_of_G hDd hp,
    frozenPsiGR_of_G hPr hf, hc⟩

end PairToR

/-! ## 3. Our consumer: what it reads, and the re-route through joint dilations -/

section Consumer
open QPDR QPDR.CertSplit QPDRA SLRows SMRows QPT2Moment QUBxRowsDR QPBXTCCertP QPBXTCCert
open QPRun QPT2Cat QPT2Cover QPBXT QPBXTC QPBXTCStop CLEx QPBXTCSel

/-- **The joint-dilation bound on `D`** over the pivot coordinates of the block map `b`. -/
def JointLip {κ ι : Type*} [Fintype κ] (b : κ → Option ι) (β : κ → ℝ) (D : Set (κ → ℝ))
    (g : (κ → ℝ) → ℝ) : Prop :=
  ∀ x y, JointP D b x y → |g y - g x| ≤ rho (piv b) β x y

/-- **What the typed consumer reads: every same-orthant pair.** A `ClassSplit` (the content of
`QPDR.KeptRowsDR`, hence of `SelCertStmt` and `selCert_field_P`) bounds the remainder of row `v` at every
pair `x, y` of `dom` that agree off the pivot coordinates of `v`'s group and, on them, are equal or of the
same strict sign (`QPDR.incr_le` along the coordinate path in `Π A`). So a radial-only bound cannot
produce the typed consumer. -/
theorem pair_of_split {c : CertClass} {K : Consts} (s : ClassSplit c K) (v : Fin c.rows)
    {x y : c.coords → ℝ} (hx : x ∈ c.dom) (hy : y ∈ c.dom)
    (hoff : ∀ k, k ∉ piv (c.pivot (c.group v)) → x k = y k)
    (hsgn : ∀ k, x k = y k ∨ 0 < x k * y k) :
    |(c.row v y - s.Λ v y) - (c.row v x - s.Λ v x)| ≤
      rho (piv (c.pivot (c.group v))) (s.β v) x y := by
  set r : c.coords → ℝ := fun k => if x k = y k then 1 else y k / x k with hr
  have hrx : rdil r x = y := by
    funext k
    simp only [rdil, hr]
    by_cases h : x k = y k
    · simp [h]
    · have hx0 : x k ≠ 0 := by
        rcases hsgn k with h' | h'
        · exact absurd h' h
        · intro h0; rw [h0, zero_mul] at h'; exact lt_irrefl _ h'
      simp only [h, ↓reduceIte]
      field_simp
  have hpos : ∀ k, 0 < r k := by
    intro k
    simp only [hr]
    by_cases h : x k = y k
    · simp [h]
    · simp only [h, ↓reduceIte]
      rcases hsgn k with h' | h'
      · exact absurd h' h
      · have hx2 : 0 < x k * x k := by
          rcases lt_trichotomy (x k) 0 with h0 | h0 | h0
          · exact mul_pos_of_neg_of_neg h0 h0
          · rw [h0, zero_mul] at h'; exact absurd h' (lt_irrefl _)
          · exact mul_pos h0 h0
        have : y k / x k = (x k * y k) / (x k * x k) := by
          have hx0 : x k ≠ 0 := fun h0 => by rw [h0, mul_zero] at hx2; exact lt_irrefl _ hx2
          field_simp
        rw [this]; exact div_pos h' hx2
  have hroff : ∀ k, k ∉ piv (c.pivot (c.group v)) → r k = 1 := fun k hk => by
    simp [hr, hoff k hk]
  have h := incr_le s.A (piv (c.pivot (c.group v))) (fun x => c.row v x - s.Λ v x) (s.β v) (s.lip v) r
    hpos hroff (s.hD hx) (by rw [hrx]; exact s.hD hy)
  rw [hrx] at h
  refine h.trans (le_of_eq ?_)
  unfold rho
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : |r k - 1| * |x k| = |x k - y k| := by
    rw [← abs_mul, ← hrx]
    simp only [rdil]
    rw [← abs_neg]; congr 1; ring
  rw [mul_assoc, e]

/-- **Weighted row dominance from the joint-dilation bound** (`QPDR.rowsExpandOn_of_split` with the
remainder bound read at the joint pair directly: no product box, no extension). -/
theorem rowsExpandOn_of_joint {κ ι : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (b : κ → Option ι) (U : Finset ι) (D : Set (κ → ℝ))
    (F : (κ → ℝ) → ι → ℝ) (Λ : ι → (κ → ℝ) → ℝ)
    (g g' : ι → ℝ) (β : ι → κ → ℝ) (hblk : ∀ c i, b c = some i → i ∈ U)
    (hom : ∀ v ∈ U, ∀ x ∈ D, ∀ u : ι → ℝ, (∀ w, 0 < u w) → dilB b u x ∈ D →
      Λ v (dilB b u x) = u v * Λ v x)
    (gap : ∀ v ∈ U, ∀ x ∈ D, ∀ N, IsNorm b x v N → g' v * N ≤ |Λ v x|)
    (hβ : ∀ v c, 0 ≤ β v c)
    (joint : ∀ v ∈ U, JointLip b (β v) D (fun x => F x v - Λ v x))
    (hg : ∀ v ∈ U, g v ≤ g' v - blk b β v v) :
    RowsExpandOn b U D F g (blk b β) := by
  intro x hx u hu hux N hN v hv
  have hN0 : ∀ k ∈ U, 0 ≤ N k := fun k hk => by
    obtain ⟨-, j, -, hj⟩ := hN k hk; rw [← hj]; exact abs_nonneg _
  have hG := joint v hv x (dilB b u x) ⟨hx, hux, u, hu, rfl⟩
  rw [rho_dilB] at hG
  have hsum : ∑ c ∈ piv b, β v c * |fac b u c - 1| * |x c| ≤
      ∑ k ∈ U, blk b β v k * (|u k - 1| * N k) := by
    have hmaps : ∀ c ∈ piv b, b c ∈ U.image some := by
      intro c hc
      have hc' : (b c).isSome := (Finset.mem_filter.mp hc).2
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hc'
      rw [hi]; exact Finset.mem_image_of_mem _ (hblk c i hi)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps,
      Finset.sum_image (fun _ _ _ _ h => Option.some_injective _ h)]
    refine Finset.sum_le_sum fun k hk => ?_
    unfold blk
    rw [Finset.sum_mul]
    have hsub : (piv b).filter (fun c => b c = some k) =
        Finset.univ.filter (fun c => b c = some k) := by
      ext c
      simp only [piv, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; simp [h]
    rw [hsub]
    refine Finset.sum_le_sum fun c hc => ?_
    have hck : b c = some k := (Finset.mem_filter.mp hc).2
    have hfc : fac b u c = u k := by unfold fac; rw [hck]
    rw [hfc]
    have := (hN k hk).1 c hck
    calc β v c * |u k - 1| * |x c| ≤ β v c * |u k - 1| * N k :=
          mul_le_mul_of_nonneg_left this (mul_nonneg (hβ v c) (abs_nonneg _))
      _ = β v c * (|u k - 1| * N k) := by ring
  rw [← Finset.add_sum_erase _ _ hv] at hsum
  have hL : |Λ v (dilB b u x) - Λ v x| = |u v - 1| * |Λ v x| := by
    rw [hom v hv x hx u hu hux, ← abs_mul]; congr 1; ring
  have hgap := mul_le_mul_of_nonneg_left (gap v hv x hx (N v) (hN v hv)) (abs_nonneg (u v - 1))
  have tri : |Λ v (dilB b u x) - Λ v x| ≤ |F (dilB b u x) v - F x v| +
      |(F (dilB b u x) v - Λ v (dilB b u x)) - (F x v - Λ v x)| := by
    have e : Λ v (dilB b u x) - Λ v x = (F (dilB b u x) v - F x v) -
        ((F (dilB b u x) v - Λ v (dilB b u x)) - (F x v - Λ v x)) := by ring
    rw [e]; exact abs_sub _ _
  have hgv := mul_le_mul_of_nonneg_right (hg v hv)
    (mul_nonneg (abs_nonneg (u v - 1)) (hN0 v hv))
  have hG' : |(F (dilB b u x) v - Λ v (dilB b u x)) - (F x v - Λ v x)| ≤
      blk b β v v * (|u v - 1| * N v) +
        ∑ k ∈ U.erase v, blk b β v k * (|u k - 1| * N k) := hG.trans hsum
  nlinarith [hL, hgap, tri, hgv, hG']

variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
  {C : I1BRun.Consts} {dstar : ℝ}

/-- **LINES, joint-dilation form**: a leading part per row with gap at least the plan's `g'`, and the
remainder bound at the joint-dilation pairs of `dom` of the row's group, at the plan's rates. No product box,
no extension, no pair of `dom` other than `(x, dilB b u x)`. -/
structure LinesJoint (P : Plan T F γ L e n c C dstar) where
  lead : ∀ v, Lead (cc T F γ L e n c P.d) v
  lead_g' : ∀ v, P.g' v ≤ (lead v).g'
  joint : ∀ v, JointLip (P.d.pivot (P.d.group v)) (fun k => (P.kind v k).rate C dstar)
    (cc T F γ L e n c P.d).dom (fun x => (cc T F γ L e n c P.d).row v x - (lead v).Λ x)

/-- The pair form gives the joint form (joint pairs of `dom ⊆ Π A` are line-connected). -/
def jointOfPair {P : Plan T F γ L e n c C dstar} (H : LinesPair P) : LinesJoint P where
  lead := H.lead
  lead_g' := H.lead_g'
  joint := fun v x y hxy => H.pair v x hxy.1 y hxy.2.1 (rel_of_jointP H.hD H.ray hxy)

/-- **DR's split in joint form** (`QPDR.CertSplit.ClassSplit` without the product box, the extension and
`RadLip`: the remainder is bounded at the joint-dilation pairs of `dom` only). -/
structure ClassJoint (c : CertClass) (K : Consts) where
  Λ : Fin c.rows → (c.coords → ℝ) → ℝ
  g' : Fin c.rows → ℝ
  β : Fin c.rows → c.coords → ℝ
  w : Fin c.rows → ℝ
  hblk : ∀ j k i, c.pivot j k = some i → c.group i = j
  hom : ∀ v, ∀ x ∈ c.dom, ∀ u : Fin c.rows → ℝ, (∀ w, 0 < u w) →
    dilB (c.pivot (c.group v)) u x ∈ c.dom → Λ v (dilB (c.pivot (c.group v)) u x) = u v * Λ v x
  gap : ∀ v, ∀ x ∈ c.dom, ∀ N, IsNorm (c.pivot (c.group v)) x v N → g' v * N ≤ |Λ v x|
  β_nonneg : ∀ v k, 0 ≤ β v k
  joint : ∀ v, JointLip (c.pivot (c.group v)) (β v) c.dom (fun x => c.row v x - Λ v x)
  slope_le : ∀ v, c.slope v ≤ g' v - blk (c.pivot (c.group v)) β v v
  w_pos : ∀ v, 0 < w v
  weights : ∀ v, ∑ k ∈ (Finset.univ.filter (c.group · = c.group v)).erase v,
    blk (c.pivot (c.group v)) β v k * w k ≤ K.ηJ * (c.slope v * w v)

/-- A split gives the joint form (`QPDR.incr_le` along the coordinate path). -/
def ClassJoint.ofSplit {c : CertClass} {K : Consts} (s : ClassSplit c K) : ClassJoint c K where
  Λ := s.Λ
  g' := s.g'
  β := s.β
  w := s.w
  hblk := s.hblk
  hom := s.hom
  gap := s.gap
  β_nonneg := s.β_nonneg
  joint := fun v x y hxy => by
    obtain ⟨hx, hy, u, hu, rfl⟩ := hxy
    have h := incr_le s.A (piv (c.pivot (c.group v))) (fun x => c.row v x - s.Λ v x) (s.β v) (s.lip v)
      (fac (c.pivot (c.group v)) u) (fac_pos _ hu)
      (fun k hk => by
        have hb : c.pivot (c.group v) k = none := by
          by_contra hne
          exact hk (by simp [piv, Option.ne_none_iff_isSome.mp hne])
        simp [fac, hb])
      (s.hD hx) (by rw [← dilB_eq_rdil]; exact s.hD hy)
    rw [← dilB_eq_rdil] at h
    rw [rho_dilB]
    exact h
  slope_le := s.slope_le
  w_pos := s.w_pos
  weights := s.weights

/-- **`Cert.dominance` from the joint form** (`QPDR.CertSplit.dominance_of_split` re-routed). -/
theorem dominance_of_joint {c : CertClass} {K : Consts} (s : ClassJoint c K) :
    ∃ (w : Fin c.rows → ℝ) (α : Fin c.rows → Fin c.rows → ℝ),
      (∀ i, 0 < w i) ∧ (∀ v k, 0 ≤ α v k) ∧
      (∀ v, ∑ k ∈ (Finset.univ.filter (c.group · = c.group v)).erase v, α v k * w k ≤
        K.ηJ * (c.slope v * w v)) ∧
      ∀ j, RowsExpandOn (c.pivot j) (Finset.univ.filter (c.group · = j)) c.dom
        (fun x i => c.row i x) c.slope α := by
  refine ⟨s.w, fun v k => blk (c.pivot (c.group v)) s.β v k, s.w_pos,
    fun v k => Finset.sum_nonneg fun x _ => s.β_nonneg v x, s.weights, fun j => ?_⟩
  have key := rowsExpandOn_of_joint (c.pivot j) (Finset.univ.filter (c.group · = j)) c.dom
    (fun x i => c.row i x) s.Λ c.slope s.g' s.β
    (fun k i h => by simp [s.hblk j k i h])
    (fun v hv x hx u hu hux => by
      have hvj : c.group v = j := (Finset.mem_filter.mp hv).2
      have := s.hom v x hx u hu (hvj ▸ hux); rw [hvj] at this; exact this)
    (fun v hv x hx N hN => by
      have hvj : c.group v = j := (Finset.mem_filter.mp hv).2
      exact s.gap v x hx N (hvj ▸ hN))
    s.β_nonneg
    (fun v hv => by
      have hvj : c.group v = j := (Finset.mem_filter.mp hv).2
      have := s.joint v; rw [hvj] at this; exact this)
    (fun v hv => by
      have hvj : c.group v = j := (Finset.mem_filter.mp hv).2
      have := s.slope_le v; rw [hvj] at this; exact this)
  intro x hx u hu hux N hN v hv
  have hvj : c.group v = j := (Finset.mem_filter.mp hv).2
  have := key x hx u hu hux N hN v hv
  simp only [hvj] at this ⊢
  exact this

/-- **A certified class from the joint form and the non-derivative checks** (`cert_of_split` re-routed). -/
theorem cert_of_joint {c : CertClass} {K : Consts} {ε : ℝ} {n : ℕ} (s : ClassJoint c K)
    (meas_dom : MeasurableSet c.dom) (meas_row : ∀ i, Measurable (c.row i))
    (rows_le : (c.rows : ℝ) ≤ K.V * n) (q_le : (c.q : ℝ) ≤ K.V * n)
    (groups_pos : 0 < c.groups) (groups_le : c.groups ≤ K.GH)
    (coords_le : (c.coords.card : ℝ) ≤ K.Cκ * n)
    (pivot_ne : ∀ i, ∃ k, c.pivot (c.group i) k = some i)
    (tags_le : ((∑ i, c.tag i : ℕ) : ℝ) ≤ K.Csig * n)
    (dim_le : ∀ i, (c.dim i : ℝ) ≤ K.CR * max 1 (c.tag i : ℝ))
    (slope_ge : ∀ i, K.g0 * ε ^ (K.κB * c.tag i) ≤ c.slope i) : c.Cert K ε n :=
  ⟨meas_dom, meas_row, rows_le, q_le, groups_pos, groups_le, coords_le, pivot_ne, tags_le, dim_le,
    slope_ge, dominance_of_joint s⟩

/-- The joint form of a plan's lines is a joint split of its certificate class. -/
def LinesJoint.toClassJoint {P : Plan T F γ L e n c C dstar} (H : LinesJoint P) :
    ClassJoint (cc T F γ L e n c P.d) (kOf T F γ) where
  Λ := fun v => (H.lead v).Λ
  g' := fun v => (H.lead v).g'
  β := fun v k => (P.kind v k).rate C dstar
  w := P.w
  hblk := P.hblk
  hom := fun v => (H.lead v).hom
  gap := fun v => (H.lead v).gap
  β_nonneg := fun _ _ => PK.rate_nonneg C dstar _
  joint := H.joint
  slope_le := fun v => le_trans (P.slope_le v) (sub_le_sub_right (H.lead_g' v) _)
  w_pos := P.w_pos
  weights := P.weights

/-- **The Y filter (the certificate the measure estimate uses) from a plan and its joint-form lines.** -/
theorem filt_of_planJoint (P : Plan T F γ L e n c C dstar) (H : LinesJoint P)
    (hmd : MeasurableSet (cc T F γ L e n c (bareData (QuC e) c.rows.length)).dom)
    (hmr : ∀ i, Measurable ((cc T F γ L e n c (bareData (QuC e) c.rows.length)).row i))
    (hrows : (c.rows.length : ℝ) ≤ (kOf T F γ).V * n)
    (hco : ((crd (QuC e)).card : ℝ) ≤ (kOf T F γ).Cκ * n) (hV : 0 ≤ T.K.V) :
    filt T F γ L e n c :=
  ⟨P.d, cert_of_joint H.toClassJoint hmd hmr hrows (q_le T F γ L (QuC e) (Qu e) c n P.d hV)
    P.groups_pos P.groups_le (by simpa [toCert] using hco) P.pivot_ne P.tags_le P.dim_le P.slope_ge⟩

end Consumer

/-! ### The frozen joint-form statements at the selection level -/

section Sel
open QPDR QPBXTCCertP QPBXTCCert QPBXTCCertB QPRun QPT2Cat QPT2Cover QPBXT QPBXTC
  QPBXTCStop CLEx QPBXTCSel
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (T2 : T2Par) (k : QUY2Erase.YConsts)
  (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ)

/-- **DR-LINES, joint-dilation form** (frozen): `LinesPairStmtP` with `LinesJoint` in place of
`LinesPair`. -/
def LinesJointStmtP : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ (pv : PX.FH.BirthRec → Bool), ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ (keep : SInfo L → Bool)
          (P : Plan T2 F γ L (key F γ ω L j i) (grade F γ ω L j i) (recC F γ L ω j i pv keep τ) C dstar),
          AdmP G P → Nonempty (LinesJoint P)

/-- **SEL-CERT, filter form**: `QPBXTCSel.SelCertStmt` with the Y filter `filt` (a certificate) in place
of `KeptRowsDR` (a certificate with a split). `filt` is what `QPDR.cert_of_kept` hands to
`QPT2Code.RestHyp.cert`. -/
def SelCertFStmt : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), ∃ pv : PX.FH.BirthRec → Bool,
      CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ keep : SInfo L → Bool,
          Nonempty (QUY2Erase.YCert (copiesOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep (toL τ))
            (grade F γ ω L j i) k) ∧
          filt T2 F γ L (key F γ ω L j i) (grade F γ ω L j i)
            (toClass (QPBX.recSt F γ L ω j i (codeOfC F γ L ω j i pv keep τ)))

variable {F γ cut T2 k G C dstar}

theorem linesJointP_of_linesPairP (h : LinesPairStmtP F γ cut T2 G C dstar) :
    LinesJointStmtP F γ cut T2 G C dstar := by
  intro L ω j i t hf pv τ hτ hne keep P hA
  obtain ⟨H⟩ := h L ω j i t hf pv τ hτ hne keep P hA
  exact ⟨jointOfPair H⟩

/-- The typed SEL-CERT gives the filter form (`V ≥ 0`). -/
theorem selCertF_of_selCert (hV : 0 ≤ T2.K.V) (h : SelCertStmt F γ cut T2 k) :
    SelCertFStmt F γ cut T2 k := by
  intro L ω j i t
  obtain ⟨pv, hpv⟩ := h L ω j i t
  refine ⟨pv, fun hf τ hτ hne => ?_⟩
  obtain ⟨keep, hY, hK⟩ := hpv hf τ hτ hne
  exact ⟨keep, hY, filt_of_kept hV hK⟩

/-- **SEL-CERT, filter form, from Y-TRI and the joint-form DR-LINES** (`selCert_of_partsP` re-routed). -/
theorem selCertF_of_partsJ (hV : 0 ≤ T2.K.V)
    (hrows : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ∀ (pv : PX.FH.BirthRec → Bool), ∀ τ ∈ ltYCx F γ cut L ω j i t, ∀ keep : SInfo L → Bool,
          ((recC F γ L ω j i pv keep τ).rows.length : ℝ) ≤ (kOf T2 F γ).V * grade F γ ω L j i)
    (hco : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ((crd (QuC (key F γ ω L j i))).card : ℝ) ≤ (kOf T2 F γ).Cκ * grade F γ ω L j i)
    (hY : YTriStmtP F γ cut T2 k G C dstar) (hL : LinesJointStmtP F γ cut T2 G C dstar)
    (hM : MeasStmt F γ cut T2) : SelCertFStmt F γ cut T2 k := by
  intro L ω j i t
  obtain ⟨pv, hpv⟩ := hY L ω j i t
  refine ⟨pv, fun hf τ hτ hne => ?_⟩
  obtain ⟨keep, hYc, P, hA⟩ := hpv hf τ hτ hne
  obtain ⟨H⟩ := hL L ω j i t hf pv τ hτ hne keep P.toPlan hA
  obtain ⟨hmd, hmr⟩ := hM L ω j i t hf pv τ hτ hne keep
  exact ⟨keep, hYc, filt_of_planJoint P.toPlan H hmd hmr (hrows L ω j i t hf pv τ hτ keep)
    (hco L ω j i t hf) hV⟩

/-- **The filter form of SEL-CERT at `F3 P qStar`** (`selCert_F3P` re-routed; `V ≥ 0` as a hypothesis). -/
theorem selCertF_F3J (P : DisorderLaw) {γ : ℝ} (hγ : (QXFinal3.F3 P QUConst.qStar).InRange γ)
    {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} (hV : 0 ≤ (QXFinal3.T3 P QUConst.qStar).K.V)
    (hY : YTriStmtP (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
      QPBXY.kT G C dstar)
    (hL : LinesJointStmtP (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar) G C
        dstar) :
    SelCertFStmt (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
      QPBXY.kT := by
  have hTL := QPBXTCCresFin.treeLink_F3O (Pd := P) (q := QUConst.qStar) hγ
  refine selCertF_of_partsJ hV ?_ ?_ hY hL (QPMR2.measStmt_F3O P γ)
  · intro L ω j i t hf pv τ hτ keep
    exact recRows_lex hγ hf (hTL L ω j i t hf) hτ pv keep
  · intro L ω j i t hf
    exact coords_F3 P QUConst.qStar (QUConst.condQ_qStar P).S_pos hγ L ω j i t hf

end Sel

/-! ## 4. The Type II instance: joint pairs of `D_c` at `rowII` -/

section TypeII
open QPDR QPBXTCCertP QPBXTCCert QPBXTCCertB QUBxRowsDR QPRun QPT2Cat QPT2Cover QPBXT QPBXTC
  QPBXTCStop CLEx QPBXTCSel
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (G : DRGeoP) (Λp : LeadProv) (C : I1BRun.Consts) (dstar : ℝ)

/-- **The frozen per-record statement of the joint route** (FROZEN): for every admissible plan, row `v`
and own-block witness `o`, the bundle `RowBoundGR` at the Type II row of `v`, on `D_c`, at the JOINT
pairs of the pivot blocks of `v`'s group, with the witness's leading part, over the group's pivot
coordinates, at the plan's rates. -/
def FrozenRowsJ (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) : Prop :=
  ∀ P : Plan T F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (o : OwnW), OwnAt G P v o →
    RowBoundGR (rowII T F γ L e c (c.rows.get v)) (domR T F γ L e c)
      (JointP (domR T F γ L e c) (P.d.pivot (P.d.group v)))
      (OwnW.lead Λp L e c (c.rows.get v) o) (piv (P.d.pivot (P.d.group v)))
      (fun k => (P.kind v k).rate C dstar)

variable {T F γ G Λp C dstar}

/-- **(b) The joint-form lines of a record from FREE-COEF, CORE-LEAD and the joint bundle.** -/
theorem linesJoint_of_rows (hϑ : T.ϑ = T.fp.ϑ) {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    (hF : FreeCoefR Λp L e n c) (hC : CoreLeadR T F γ G C dstar Λp L e n c)
    (hR : FrozenRowsJ T F γ G Λp C dstar L e n c) (P : Plan T F γ L e n c C dstar) (hA : AdmP G P) :
    Nonempty (LinesJoint P) := by
  have hex : ∀ v : Fin c.rows.length, ∃ o, OwnAt G P v o := fun v => exists_ownAt (hA.1 v).1
  choose o ho using hex
  have hl := fun v => exists_lead hF hC hA v (ho v)
  choose l hlg hlΛ using hl
  refine ⟨⟨l, hlg, fun v x y hxy => ?_⟩⟩
  have key := bound_of_rowBoundGR (fun x y h => ⟨h.1, h.2.1⟩) (hR P hA v (o v) (ho v)) x y hxy
  rw [val_rowII hϑ, val_rowII hϑ] at key
  show |((cc T F γ L e n c P.d).row v y - (l v).Λ y) - ((cc T F γ L e n c P.d).row v x - (l v).Λ x)| ≤ _
  rw [hlΛ v x, hlΛ v y]
  exact key

/-- **(b) The joint-form DR-LINES from the ladder with the joint bundle.** -/
theorem linesJointP_of_rows (cut : CutFam F γ) (hϑ : T.ϑ = T.fp.ϑ)
    (hF : AllRec F γ cut (FreeCoefR Λp)) (hC : AllRec F γ cut (CoreLeadR T F γ G C dstar Λp))
    (hR : AllRec F γ cut (FrozenRowsJ T F γ G Λp C dstar)) :
    LinesJointStmtP F γ cut T G C dstar := by
  intro L ω j i t hf pv τ hτ hne keep P hA
  exact linesJoint_of_rows hϑ (hF L ω j i t hf pv τ hτ hne keep) (hC L ω j i t hf pv τ hτ hne keep)
    (hR L ω j i t hf pv τ hτ hne keep) P hA

/-- **(a) at the Type II rows**: the pair-form generic statements of `QPFRowII.linesPairP_of_G` give the
joint bundle (joint pairs of `D_c ⊆ Π AII` are line-connected, `AII` ray-convex). -/
theorem frozenRowsJ_of_G {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class} (Gd : GenII T F γ L e c)
    (hG : ∀ h ∈ c.rows, GaugeG (Gd.rt h)) (hS : ∀ h ∈ c.rows, SensG (Gd.rt h) (Gd.J h))
    (hE : ∀ h ∈ c.rows, EndG (Gd.rt h) (Gd.M h))
    (hP : ∀ h ∈ c.rows, ProdG (Gd.rt h) (Gd.J h) (Gd.M h) (Gd.N h))
    (hZ : FrozenRowsII G Λp C dstar n Gd) : FrozenRowsJ T F γ G Λp C dstar L e n c := by
  intro P hA v o ho
  obtain ⟨βf, hf, hc⟩ := hZ P hA v o ho
  have hmem : c.rows.get v ∈ c.rows := List.get_mem _ _
  exact rowBoundGR_of_G subset_rfl
    (fun x y h => ⟨h.1, h.2.1, rel_of_jointP (dom_sub_AII T F γ L e c) (AII_ray _ e c) h⟩)
    (hG _ hmem) (hS _ hmem) (hE _ hmem) (hP _ hmem) hf hc

end TypeII

/-! ## 5. The Type I instance: Dan's radial inputs at `rowI` -/

section TypeI
open QPT1Price QPDR QPDRA QPRLK QPDRA2 SLPolar QCRem QCRad
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Rt : Route F} {L : ℕ} {e : CD.Key} {n : ℕ}
  {r : RowKey''}

/-- **(d) A pure-core row of Dan's certificate from the radial generic statements at `rowI`** (through
`QCRad.coreRowRad_of_psi`; the pair set is `RadP D M.S`, the leading part Dan's `Λ` at one core datum). -/
def coreRowRad_of_GR (cd : CoreDat L) {D : Set (coords e → ℝ)} (M : QUDRBirth.CoreM4 F γ e n D)
    (Fx : (coords e → ℝ) → ℝ) (ext : ∀ x ∈ D, Fx x = QUT1Ref.Fe F par' γ L e r.1 x)
    (Jf : Bix → (coords e → ℝ) → ℝ) (Mf : Bix → (coords e → ℝ) → coords e → ℝ)
    (Nf : Bix → coords e → ℝ) (βF β : coords e → ℝ)
    (hg : GaugeGR (routeI F par' γ Rt L e n r) D (RadP D M.S))
    (hl : LeadGaugeGR (routeI F par' γ Rt L e n r) D (RadP D M.S)
      (Lam F par' γ L e r.1 cd (Rt.T L e r) (Rt.cn L e r)) (eigΛ M.K M.ia M.ib))
    (hs : SensPsiGR (routeI F par' γ Rt L e n r) D (RadP D M.S)
      (Lam F par' γ L e r.1 cd (Rt.T L e r) (Rt.cn L e r)) Jf)
    (he : EndGR (routeI F par' γ Rt L e n r) (RadP D M.S) M.S Mf)
    (hp : ProdGR (routeI F par' γ Rt L e n r) D M.S Jf Mf Nf)
    (hf : FrozenPsiGR (routeI F par' γ Rt L e n r) (RadP D M.S)
      (Lam F par' γ L e r.1 cd (Rt.T L e r) (Rt.cn L e r)) M.S βF)
    (hc : ClosureG (routeI F par' γ Rt L e n r) M.S βF Nf β)
    (β_nonneg : ∀ c ∈ M.S, 0 ≤ β c)
    (budget : ∑ c ∈ M.S, β c ≤ 1 / 5 * (F.P γ).ε ^ (F.bp.κB * M.m)) :
    QCPair.CoreRowRad F γ e n D Fx :=
  coreRowRad_of_psi (par' := par') (Rt := Rt) (r := r) cd M Fx ext Jf Mf Nf βF β hs.1 hp
    (fun x hx u hu hux => by
      have hxy : RadP D M.S x (dil M.S u x) := ⟨hx, hux, u, hu, rfl⟩
      have h1 := basedGR hg hxy
      rw [val_rowI] at h1
      rw [h1, ← hl.2 x _ hxy]
      rfl)
    (fun x hx => by
      have h1 := basedGR_self hg hx
      rw [val_rowI] at h1
      rw [h1, ← hl.1 x hx]
      rfl)
    (fun x hx u hu hux => by
      have h := hf x _ ⟨hx, hux, u, hu, rfl⟩
      rw [rho_dil] at h
      exact h)
    (fun x hx u hu hux => hs.2 x _ ⟨hx, hux, u, hu, rfl⟩)
    (fun x hx u hu hux b hb => by
      have h := he x _ ⟨hx, hux, u, hu, rfl⟩ b hb
      rw [rho_dil] at h
      exact h)
    hc β_nonneg budget

/-- **(d) A free-label row of Dan's certificate from the radial generic statements at `rowI`** (through
`QCRad.freeRowRad_of_phi`; pair set `RadP D {k₀}`, leading part `a x_{k₀}`, closure at `2/5`). -/
def freeRowRad_of_GR (k₀ : coords e) (a : ℝ) (ha : |a| = 2) {D : Set (coords e → ℝ)}
    (Fx : (coords e → ℝ) → ℝ) (ext : ∀ x ∈ D, Fx x = QUT1Ref.Fe F par' γ L e r.1 x)
    (Jf : Bix → (coords e → ℝ) → ℝ) (Mf : Bix → (coords e → ℝ) → coords e → ℝ)
    (Nf : Bix → coords e → ℝ) (βf : ℝ)
    (hg : GaugeGR (routeI F par' γ Rt L e n r) D (RadP D {k₀}))
    (hs : SensGR (routeI F par' γ Rt L e n r) D (RadP D {k₀}) Jf)
    (he : EndGR (routeI F par' γ Rt L e n r) (RadP D {k₀}) {k₀} Mf)
    (hp : ProdGR (routeI F par' γ Rt L e n r) D {k₀} Jf Mf Nf)
    (hf : FrozenGR (routeI F par' γ Rt L e n r) (RadP D {k₀}) (fun y => a * y k₀) {k₀} (fun _ => βf))
    (hc : ClosureG (routeI F par' γ Rt L e n r) {k₀} (fun _ => βf) Nf (fun _ => 2 / 5)) :
    QCPair.FreeRowRad e D Fx :=
  freeRowRad_of_phi (F := F) (par' := par') (γ := γ) (Rt := Rt) (L := L) (n := n) (r := r) k₀ a ha Fx
    ext Jf Mf Nf βf hs.1 hp
    (fun x hx u hu hux => by
      rw [← val_rowI]
      exact basedGR hg ⟨hx, hux, u, hu, rfl⟩)
    (fun x hx => by
      rw [← val_rowI]
      exact basedGR_self hg hx)
    (fun x hx u hu hux => by
      have h := hf x _ ⟨hx, hux, u, hu, rfl⟩
      rw [rho_dil] at h
      exact h)
    (fun x hx u hu hux => hs.2 x _ ⟨hx, hux, u, hu, rfl⟩)
    (fun x hx u hu hux b hb => by
      have h := he x _ ⟨hx, hux, u, hu, rfl⟩ b hb
      rw [rho_dil] at h
      exact h)
    (hc k₀ (Finset.mem_singleton_self _))

end TypeI

end QPFRowRad
