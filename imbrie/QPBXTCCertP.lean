import imbrie.QPBXTCCertB
import imbrie.QPBXTCCresFin
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCSel
import imbrie.QPBXTCCert
import imbrie.QPDRCert
import imbrie.QPDRACert
import imbrie.QUBxRowsDR

/-! # QPBXTCCertP · DR-LINES checked and repaired: refutation tool, pair form, admissibility, sufficiency

Round of 2026-12-08 night, after `QPBXTCCertB` and Dan's paper plan `QU_PLAN_LINES.md` (unchecked; where
this file relies on it, it says so). Log: `QP_CERTP_log.md`. Ladder for the rest: `QPBXTCCertPL.lean`.

**Refutation tool (§1, the plan's A1, proved).** Every `ClassSplit` of a certificate class gives, for one
row `v` and a dilation of ONE block of its group by `u`, between two points of `dom`:
* own block: `slope_v |u−1| N ≤ |ΔF_v| ≤ |u−1| (|Λ_v x| + blk_vv N)` (`split_lower`, `split_upper_own`);
* another block `w ≠ v`: `|ΔF_v| ≤ blk_vw |u−1| N` (`split_upper_off`).
Hence three witness predicates refute a split, and so `Lines P` and `LinesPair P` (whose split has the
plan's rates): `RayJump` (the row jumps along its own ray inside `dom`: D1), `SlowRay` (the row grows
slower than its slope along its own ray: D2), `FastEntry` (an off-block entry above its rate: D4).
`not_linesStmtC_of_witness`: a capped shell with a `GeoOKC` plan carrying one of them refutes
`QPBXTCCertB.LinesStmtC`.

**Repairs (§§2–3).**
* D3: `LinesPair` (pair bound on `dom` only; `lead_g'` relaxed to `≤`) with `LinesPair.toSplit` (McShane,
  `QPDRA2Ext`; no `0 < b̃`), `keptRowsDR_of_planPair`, and `linesPair_of_lines` (the old form implies the
  new one, `0 < b̃`).
* D1: `ReadCov` (every birth read by a kept row before its clock is a recorded pivot or `G.inert`);
  `PivCov` and `readCov_of_pivCov` (with the paper's pivot rule only the non-`BoxOK` births need `inert`).
* D2: `G.safe` in `CoreOwnAtP` (DR (9.1)/BW (68)).
* D4: `G.dist` reads the coordinate `(site, channel)`.
`DRGeoP` (`dist`, `cg`, `safe`, `inert`), `GeoOKP`, `AdmP = GeoOKP ∧ ReadCov`.

**Frozen statements and sufficiency (§4).** `YTriStmtP`, `LinesPairStmtP`; `selCert_of_partsP`;
**`selCert_field_P`**: the field `sel_cert` (exact type of `QUFinO.RemainingNowOG.sel_cert`) from
`YTriStmtP` and `LinesPairStmtP` alone (SPINE, COINC are `QPBXTCCresFin.spine_F3`/`coinc_F3`, via
`treeLink_F3O`; MEAS is `QPMR2.measStmt_F3O`; no `0 < b̃`). Old ⇒ new: `linesPairP_of_linesC`
(`LinesStmtC dR` gives `LinesPairStmtP` at `ofC dR safe inert`, every `safe`, `inert`), `yTriC_of_yTriP`.

**Non-vacuity (§5).** `admPlan_exists_T3`: a one-row record with an `AdmP` triangular plan at `T3 P q`,
every `G`, `C`, `d*`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPT2Code QPBXT
  QPBXTC QPBXTCStop

namespace QPBXTCCertP

open CLEx QPBXTCSel QPBXTCCert QPBXTCCertB

/-! ## 1. What a split implies along one block: the refutation tool -/

section Split
open QPDR QPDR.CertSplit ImbrieModel.SLRows QPT2Moment Finset

/-- The dilation factors that move the block of one row `w` only (by `u`). -/
def uAt {ι : Type*} [DecidableEq ι] (w : ι) (u : ℝ) : ι → ℝ := fun z => if z = w then u else 1

theorem uAt_pos {ι : Type*} [DecidableEq ι] (w : ι) {u : ℝ} (hu : 0 < u) (z : ι) : 0 < uAt w u z := by
  by_cases h : z = w <;> simp [uAt, h, hu]

theorem uAt_self {ι : Type*} [DecidableEq ι] (w : ι) (u : ℝ) : uAt w u w = u := by simp [uAt]

theorem uAt_ne {ι : Type*} [DecidableEq ι] {w z : ι} (u : ℝ) (h : z ≠ w) : uAt w u z = 1 := by
  simp [uAt, h]

/-- **Presented lines give the pair bound** on any `D ⊆ Prod A` (`QPDRA.lineRate_of_pres`, then
`QPDRA2.pair_of_line`). -/
theorem pairLip_of_presLines {κ : Type*} [DecidableEq κ] {A : κ → Set ℝ} {S : Finset κ} {β : κ → ℝ}
    {D : Set (κ → ℝ)} {G : (κ → ℝ) → ℝ} (Pk : κ → (ℝ → ℝ) → ℝ → Prop)
    (hP : ∀ c ∈ S, ∀ ψ s, Pk c ψ s → |deriv ψ s| ≤ β c) (hD : D ⊆ QPDR.Prod A)
    (lip : ∀ z ∈ QPDR.Prod A, ∀ c ∈ S, ∀ a b : ℝ, Set.uIcc a b ⊆ A c →
      ∃ K : NNReal, LipschitzOnWith K (fun s => G (Function.update z c s)) (Set.uIcc a b))
    (pres : ∀ z ∈ QPDR.Prod A, ∀ c ∈ S, ∀ᵐ s, s ∈ A c → Pk c (fun s => G (Function.update z c s)) s) :
    QPDRA2.PairLip A S β D G :=
  fun _ hx _ _ hrel => QPDRA2.pair_of_line lip (QPDRA.lineRate_of_pres Pk hP pres) (hD hx) hrel

/-- **The McShane extension of a pair-bounded function has DR's radial increments on the product box**
(ray-convex sections). -/
theorem radLip_ext {κ : Type*} [DecidableEq κ] {A : κ → Set ℝ} {S : Finset κ} {β : κ → ℝ}
    {D : Set (κ → ℝ)} {g : (κ → ℝ) → ℝ} (hβ : ∀ c ∈ S, 0 ≤ β c) (hray : ∀ k, QPDRA.RayConv (A k))
    (hg : QPDRA2.PairLip A S β D g) : QPDR.RadLip (QPDR.Prod A) S (QPDRA2.ext A S β D g) β := by
  intro z hz k hk u hu hmem
  have hzk : z k ∈ A k := hz k
  have huk : u * z k ∈ A k := by simpa using hmem k
  have hseg := hray k (z k) hzk u hu huk
  have hrel := QPDRA2.rel_update (S := S) (fun j => hz j) hk hseg
  rw [Function.update_eq_self] at hrel
  have h := QPDRA2.ext_abs hβ hg hrel
  have hrho := QPDRA2.rho_update (β := β) z hk (z k) (u * z k)
  rw [Function.update_eq_self] at hrho
  rw [hrho] at h
  have e1 : |z k - u * z k| = |u - 1| * |z k| := by
    rw [← abs_mul, ← abs_neg]; congr 1; ring
  rw [e1, ← mul_assoc] at h
  exact h

variable {c : CertClass} {K : Consts}

/-- **The remainder of row `v` along the dilation of the block of `w`** (one block of its group): at most
`blk_vw · |u − 1| · N`, `N` bounding the block of `w` at `x` (`incr_le` on the coordinate path). -/
theorem split_rem_le (s : ClassSplit c K) (v w : Fin c.rows) {x : c.coords → ℝ} (hx : x ∈ c.dom)
    {u : ℝ} (hu : 0 < u) (hy : dilB (c.pivot (c.group v)) (uAt w u) x ∈ c.dom) {N : ℝ}
    (hN : ∀ k, c.pivot (c.group v) k = some w → |x k| ≤ N) :
    |(c.row v (dilB (c.pivot (c.group v)) (uAt w u) x) -
        s.Λ v (dilB (c.pivot (c.group v)) (uAt w u) x)) - (c.row v x - s.Λ v x)| ≤
      blk (c.pivot (c.group v)) s.β v w * (|u - 1| * N) := by
  set b := c.pivot (c.group v) with hbdef
  have hfac : ∀ k, 0 < fac b (uAt w u) k := fun k => by
    rcases hb : b k with _ | w'
    · simp [fac, hb]
    · simp only [fac, hb]; exact uAt_pos w hu w'
  have hoff : ∀ k, k ∉ piv b → fac b (uAt w u) k = 1 := fun k hk => by
    rcases hb : b k with _ | w'
    · simp [fac, hb]
    · exact absurd (by simp [piv, hb]) hk
  have hW := s.hD hx
  have hW' := s.hD hy
  rw [dilB_eq_rdil] at hW' ⊢
  have hG := incr_le s.A (piv b) (fun x => c.row v x - s.Λ v x) (s.β v) (s.lip v)
    (fac b (uAt w u)) hfac hoff hW hW'
  refine le_trans hG ?_
  have hterm : ∀ k ∈ piv b, s.β v k * |fac b (uAt w u) k - 1| * |x k| ≤
      if b k = some w then s.β v k * (|u - 1| * N) else 0 := by
    intro k _
    have hβ := s.β_nonneg v k
    rcases hb : b k with _ | w'
    · simp [fac, hb]
    · by_cases hw : w' = w
      · subst hw
        have hxN := hN k hb
        simp only [fac, hb, uAt_self, ↓reduceIte]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxN (abs_nonneg _)) hβ
      · simp [fac, hb, uAt_ne u hw, hw]
  have hsub : (piv b).filter (fun k => b k = some w) = univ.filter (fun k => b k = some w) := by
    ext k
    simp only [piv, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; simp [h]
  calc ∑ k ∈ piv b, s.β v k * |fac b (uAt w u) k - 1| * |x k|
      ≤ ∑ k ∈ piv b, (if b k = some w then s.β v k * (|u - 1| * N) else 0) :=
        Finset.sum_le_sum hterm
    _ = ∑ k ∈ (piv b).filter (fun k => b k = some w), s.β v k * (|u - 1| * N) :=
        (Finset.sum_filter _ _).symm
    _ = blk b s.β v w * (|u - 1| * N) := by rw [hsub]; unfold blk; rw [Finset.sum_mul]

theorem blk_nonneg (s : ClassSplit c K) (v w : Fin c.rows) :
    0 ≤ blk (c.pivot (c.group v)) s.β v w :=
  Finset.sum_nonneg fun k _ => s.β_nonneg v k

/-- **Lower bound along the own block** (the row expands at its slope). -/
theorem split_lower (s : ClassSplit c K) (v : Fin c.rows) {x : c.coords → ℝ} (hx : x ∈ c.dom)
    {u : ℝ} (hu : 0 < u) (hy : dilB (c.pivot (c.group v)) (uAt v u) x ∈ c.dom) {N : ℝ}
    (hN : IsNorm (c.pivot (c.group v)) x v N) :
    c.slope v * (|u - 1| * N) ≤
      |c.row v (dilB (c.pivot (c.group v)) (uAt v u) x) - c.row v x| := by
  have hG := split_rem_le s v v hx hu hy (fun k hk => hN.1 k hk)
  have hΛ : s.Λ v (dilB (c.pivot (c.group v)) (uAt v u) x) = u * s.Λ v x := by
    have := s.hom v x hx (uAt v u) (uAt_pos v hu) hy
    rwa [uAt_self] at this
  have hgap := s.gap v x hx N hN
  have hsl := s.slope_le v
  have hN0 : 0 ≤ N := by
    obtain ⟨-, k, -, hk⟩ := hN; rw [← hk]; exact abs_nonneg _
  have hL : |s.Λ v (dilB (c.pivot (c.group v)) (uAt v u) x) - s.Λ v x| = |u - 1| * |s.Λ v x| := by
    rw [hΛ, ← abs_mul]; congr 1; ring
  have tri := abs_sub_le (s.Λ v (dilB (c.pivot (c.group v)) (uAt v u) x) - s.Λ v x)
    (c.row v (dilB (c.pivot (c.group v)) (uAt v u) x) - c.row v x) 0
  have e1 : |(s.Λ v (dilB (c.pivot (c.group v)) (uAt v u) x) - s.Λ v x) -
      (c.row v (dilB (c.pivot (c.group v)) (uAt v u) x) - c.row v x)| =
      |(c.row v (dilB (c.pivot (c.group v)) (uAt v u) x) -
        s.Λ v (dilB (c.pivot (c.group v)) (uAt v u) x)) - (c.row v x - s.Λ v x)| := by
    rw [← abs_neg]; congr 1; ring
  rw [e1, sub_zero, sub_zero] at tri
  have h1 := mul_le_mul_of_nonneg_right hsl (mul_nonneg (abs_nonneg (u - 1)) hN0)
  have h2 := mul_le_mul_of_nonneg_left hgap (abs_nonneg (u - 1))
  linarith only [h1, h2, hL, tri, hG]

/-- **Upper bound along the own block.** -/
theorem split_upper_own (s : ClassSplit c K) (v : Fin c.rows) {x : c.coords → ℝ} (hx : x ∈ c.dom)
    {u : ℝ} (hu : 0 < u) (hy : dilB (c.pivot (c.group v)) (uAt v u) x ∈ c.dom) {N : ℝ}
    (hN : ∀ k, c.pivot (c.group v) k = some v → |x k| ≤ N) :
    |c.row v (dilB (c.pivot (c.group v)) (uAt v u) x) - c.row v x| ≤
      |u - 1| * |s.Λ v x| + blk (c.pivot (c.group v)) s.β v v * (|u - 1| * N) := by
  have hG := split_rem_le s v v hx hu hy hN
  have hΛ : s.Λ v (dilB (c.pivot (c.group v)) (uAt v u) x) = u * s.Λ v x := by
    have := s.hom v x hx (uAt v u) (uAt_pos v hu) hy
    rwa [uAt_self] at this
  have e : c.row v (dilB (c.pivot (c.group v)) (uAt v u) x) - c.row v x =
      ((c.row v (dilB (c.pivot (c.group v)) (uAt v u) x) -
        s.Λ v (dilB (c.pivot (c.group v)) (uAt v u) x)) - (c.row v x - s.Λ v x)) +
        (u - 1) * s.Λ v x := by rw [hΛ]; ring
  rw [e]
  calc _ ≤ _ + |(u - 1) * s.Λ v x| := abs_add_le _ _
    _ ≤ _ := by rw [abs_mul]; linarith

/-- **Upper bound along another block of the group** (`Λ_v` does not move). -/
theorem split_upper_off (s : ClassSplit c K) (v w : Fin c.rows) (hw : w ≠ v)
    {x : c.coords → ℝ} (hx : x ∈ c.dom) {u : ℝ} (hu : 0 < u)
    (hy : dilB (c.pivot (c.group v)) (uAt w u) x ∈ c.dom) {N : ℝ}
    (hN : ∀ k, c.pivot (c.group v) k = some w → |x k| ≤ N) :
    |c.row v (dilB (c.pivot (c.group v)) (uAt w u) x) - c.row v x| ≤
      blk (c.pivot (c.group v)) s.β v w * (|u - 1| * N) := by
  have hG := split_rem_le s v w hx hu hy hN
  have hΛ : s.Λ v (dilB (c.pivot (c.group v)) (uAt w u) x) = s.Λ v x := by
    have := s.hom v x hx (uAt w u) (uAt_pos w hu) hy
    rwa [uAt_ne u (Ne.symm hw), one_mul] at this
  rw [hΛ] at hG
  have e : c.row v (dilB (c.pivot (c.group v)) (uAt w u) x) - c.row v x =
      (c.row v (dilB (c.pivot (c.group v)) (uAt w u) x) - s.Λ v x) - (c.row v x - s.Λ v x) := by ring
  rw [e]; exact hG

/-- **D1's witness**: row `v` jumps along the dilation of its own block, inside `dom`, at `x`. -/
def RayJump (c : CertClass) (v : Fin c.rows) : Prop :=
  ∃ x ∈ c.dom, ∃ J : ℝ, 0 < J ∧ ∀ δ : ℝ, 0 < δ → ∃ u : ℝ, 0 < u ∧ |u - 1| < δ ∧
    dilB (c.pivot (c.group v)) (uAt v u) x ∈ c.dom ∧
    J ≤ |c.row v (dilB (c.pivot (c.group v)) (uAt v u) x) - c.row v x|

/-- **D2's witness**: row `v` grows along its own block by less than `s₀ |u − 1| N` between two points
of `dom` (`N` the block's sup norm). -/
def SlowRay (c : CertClass) (v : Fin c.rows) (s₀ : ℝ) : Prop :=
  ∃ x ∈ c.dom, ∃ u : ℝ, 0 < u ∧ dilB (c.pivot (c.group v)) (uAt v u) x ∈ c.dom ∧ ∃ N : ℝ,
    IsNorm (c.pivot (c.group v)) x v N ∧
    |c.row v (dilB (c.pivot (c.group v)) (uAt v u) x) - c.row v x| < s₀ * (|u - 1| * N)

/-- **D4's witness**: row `v` moves along the block of another row `w` of its group by more than
`r |u − 1| N` between two points of `dom`. -/
def FastEntry (c : CertClass) (v w : Fin c.rows) (r : ℝ) : Prop :=
  ∃ x ∈ c.dom, ∃ u : ℝ, 0 < u ∧ dilB (c.pivot (c.group v)) (uAt w u) x ∈ c.dom ∧ ∃ N : ℝ,
    (∀ k, c.pivot (c.group v) k = some w → |x k| ≤ N) ∧
    r * (|u - 1| * N) < |c.row v (dilB (c.pivot (c.group v)) (uAt w u) x) - c.row v x|

theorem not_split_of_rayJump {v : Fin c.rows} (h : RayJump c v) (s : ClassSplit c K) : False := by
  obtain ⟨x, hx, J, hJ, hδ⟩ := h
  set b := c.pivot (c.group v)
  set N : ℝ := ∑ k ∈ univ.filter (fun k => b k = some v), |x k|
  have hN : ∀ k, b k = some v → |x k| ≤ N := fun k hk =>
    Finset.single_le_sum (f := fun k => |x k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set M : ℝ := |s.Λ v x| + blk b s.β v v * N
  have hM : 0 ≤ M := add_nonneg (abs_nonneg _) (mul_nonneg (blk_nonneg s v v) hN0)
  obtain ⟨u, hu, hδu, hy, hJu⟩ := hδ (J / (M + 1)) (div_pos hJ (by linarith))
  have hup := split_upper_own s v hx hu hy hN
  have h1 : |u - 1| * |s.Λ v x| + blk b s.β v v * (|u - 1| * N) = |u - 1| * M := by ring
  rw [h1] at hup
  have h2 : |u - 1| * M < J := by
    calc |u - 1| * M ≤ |u - 1| * (M + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < J / (M + 1) * (M + 1) := mul_lt_mul_of_pos_right hδu (by linarith)
      _ = J := div_mul_cancel₀ J (by linarith)
  linarith

theorem not_split_of_slowRay {v : Fin c.rows} (s : ClassSplit c K) (h : SlowRay c v (c.slope v)) :
    False := by
  obtain ⟨x, hx, u, hu, hy, N, hN, hlt⟩ := h
  have := split_lower s v hx hu hy hN
  linarith

theorem not_split_of_fastEntry {v w : Fin c.rows} (hw : w ≠ v) (s : ClassSplit c K)
    (h : FastEntry c v w (blk (c.pivot (c.group v)) s.β v w)) : False := by
  obtain ⟨x, hx, u, hu, hy, N, hN, hlt⟩ := h
  have := split_upper_off s v w hw hx hu hy hN
  linarith

end Split

/-! ## 2. The repaired geometry and admissibility (D1, D2, D4) -/

section Geo
open QPDR QPDR.CertSplit QUBxRowsDR

variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}

/-- **DR's parameters, repaired.** `dist c h k`: the distance at which the entry of row `h` of class `c`
at the COORDINATE `k = (site, channel)` is an upper entry (D4: at a bond-halo site the bond channel is
at distance `0` while the field channel is not; DR (8.2), (8.6)); `cg`: normalised core gap; `safe c h b`:
DR's safe-pivot condition for the pivot birth `b` of row `h` (D2: DR (9.1) = BW (68), equal contexts, not
superseded); `inert c h b`: the birth `b`, untested in `D_c`, does not move row `h` (D1: the inertness of
the non-`BoxOK` births, the plan's A10/Q-A2; Type I's ring inertness). DR's to fix. -/
structure DRGeoP where
  dist : T2Class → KRow → ℤ × Fin 3 → ℝ
  cg : ℝ
  safe : T2Class → KRow → PX.FH.BirthRec → Prop
  inert : T2Class → KRow → PX.FH.BirthRec → Prop

/-- A site-only geometry, with any `safe` and `inert`. -/
def DRGeoP.ofC (G : DRGeoC) (safe inert : T2Class → KRow → PX.FH.BirthRec → Prop) : DRGeoP :=
  ⟨fun c h k => G.dist c h k.1, G.cg, safe, inert⟩

/-- `FreeOwn` at a named site `s`. -/
def FreeOwnAt {C : I1BRun.Consts} {dstar : ℝ} (P : Plan T F γ L e n c C dstar)
    (v : Fin c.rows.length) (s : ℤ) : Prop :=
  ∃ a : ℝ, |a| = 2 ∧ s ∈ act (c.rows.get v) ∧
    (∀ b ∈ c.hist, b.k < (c.rows.get v).t → ¬ InQ b s) ∧
    (∀ k, P.d.pivot (P.d.group v) k = some v ↔ k.1 = (s, 0)) ∧
    P.d.tag v = 0 ∧ (∀ k, P.d.pivot (P.d.group v) k = some v → P.kind v k = .free a) ∧ P.g' v ≤ |a|

/-- **A safe core own block at a named pivot birth `b`** (`CoreOwn` plus `G.safe`, D2). -/
def CoreOwnAtP (G : DRGeoP) {C : I1BRun.Consts} {dstar : ℝ} (P : Plan T F γ L e n c C dstar)
    (v : Fin c.rows.length) (b : PX.FH.BirthRec) : Prop :=
  b ∈ c.piv ∧ b.k < (c.rows.get v).t ∧ (∃ x ∈ act (c.rows.get v), InQ b x) ∧
    G.safe c (c.rows.get v) b ∧
    (∀ k, P.d.pivot (P.d.group v) k = some v ↔ (k.1.1 ∈ QUBxRowsRef.bbox F γ L b.k b.S ∨
      (k.1 = ((-1 : ℤ), 2) ∧ (0 : ℤ) ∈ QUBxRowsRef.bbox F γ L b.k b.S))) ∧
    P.d.tag v = (F.P γ).a (b.k + 1) ∧
    (∀ k, P.d.pivot (P.d.group v) k = some v → P.kind v k = .core (P.d.tag v)) ∧
    P.g' v ≤ G.cg * (F.P γ).ε ^ ((kOf T F γ).κB * P.d.tag v)

def CoreOwnP (G : DRGeoP) {C : I1BRun.Consts} {dstar : ℝ} (P : Plan T F γ L e n c C dstar)
    (v : Fin c.rows.length) : Prop := ∃ b, CoreOwnAtP G P v b

theorem coreOwn_of_coreOwnP {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ}
    {P : Plan T F γ L e n c C dstar} {v : Fin c.rows.length} (h : CoreOwnP G P v) :
    CoreOwn G.cg P v := by
  obtain ⟨b, h1, h2, h3, -, h5, h6, h7, h8⟩ := h
  exact ⟨b, h1, h2, h3, h5, h6, h7, h8⟩

/-- **Geometric admissibility, repaired** (D2: safe core pivots; D4: the kind of an off-block
coordinate from the channel-aware distance). -/
def GeoOKP (G : DRGeoP) {C : I1BRun.Consts} {dstar : ℝ} (P : Plan T F γ L e n c C dstar) : Prop :=
  ∀ v : Fin c.rows.length, (FreeOwn P v ∨ CoreOwnP G P v) ∧
    ∀ k w, P.d.pivot (P.d.group v) k = some w → w ≠ v →
      P.kind v k = if 0 < G.dist c (c.rows.get v) k.1 then .up (G.dist c (c.rows.get v) k.1) else .low

/-- **D1: every birth a kept row reads before its clock is tested in `D_c` or inert for it.** -/
def ReadCov (G : DRGeoP) (c : T2Class) : Prop :=
  ∀ h ∈ c.rows, ∀ b ∈ c.hist, b.k < h.t → b ∈ c.piv ∨ G.inert c h b

/-- **The repaired admissibility of a plan** (what Y promises and DR-LINES may assume). -/
def AdmP (G : DRGeoP) {C : I1BRun.Consts} {dstar : ℝ} (P : Plan T F γ L e n c C dstar) : Prop :=
  GeoOKP G P ∧ ReadCov G c

/-- At a site-only geometry the repaired admissibility implies the old one. -/
theorem geoOKC_of_geoOKP {dR : DRGeoC} {safe inert : T2Class → KRow → PX.FH.BirthRec → Prop}
    {C : I1BRun.Consts} {dstar : ℝ} {P : Plan T F γ L e n c C dstar}
    (h : GeoOKP (DRGeoP.ofC dR safe inert) P) : GeoOKC dR P := by
  intro v
  obtain ⟨h1, h2⟩ := h v
  refine ⟨h1.imp id coreOwn_of_coreOwnP, fun k w hk hw => ?_⟩
  exact h2 k w hk hw

end Geo

/-! ## 3. LINES in pair form (D3) -/

section Pair
open QPDR QPDR.CertSplit QPDRA ImbrieModel.SLRows ImbrieModel.SMRows QPT2Moment QUBxRowsDR

variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}

/-- **LINES, pair form**: a product box containing `dom` with ray-convex sections, a leading part per
row with gap at least the plan's `g'`, and the pairwise remainder bound on `dom` at the plan's rates
over the pivot coordinates of the row's group (`QPDRA2.PairLip`). No presentation by an abstract run,
nothing off `dom` (D3). -/
structure LinesPair {C : I1BRun.Consts} {dstar : ℝ} (P : Plan T F γ L e n c C dstar) where
  A : (cc T F γ L e n c P.d).coords → Set ℝ
  hD : (cc T F γ L e n c P.d).dom ⊆ QPDR.Prod A
  ray : ∀ k, RayConv (A k)
  lead : ∀ v, Lead (cc T F γ L e n c P.d) v
  lead_g' : ∀ v, P.g' v ≤ (lead v).g'
  pair : ∀ v, QPDRA2.PairLip A (piv (P.d.pivot (P.d.group v))) (fun k => (P.kind v k).rate C dstar)
    (cc T F γ L e n c P.d).dom (fun x => (cc T F γ L e n c P.d).row v x - (lead v).Λ x)

/-- The McShane extension of row `v`'s remainder (`QPDRA2.ext`). -/
def LinesPair.E {C : I1BRun.Consts} {dstar : ℝ} {P : Plan T F γ L e n c C dstar} (H : LinesPair P)
    (v : Fin (cc T F γ L e n c P.d).rows) : ((cc T F γ L e n c P.d).coords → ℝ) → ℝ :=
  QPDRA2.ext H.A (piv ((cc T F γ L e n c P.d).pivot ((cc T F γ L e n c P.d).group v)))
    (fun k => (P.kind v k).rate C dstar)
    (cc T F γ L e n c P.d).dom (fun x => (cc T F γ L e n c P.d).row v x - (H.lead v).Λ x)

theorem LinesPair.E_eq {C : I1BRun.Consts} {dstar : ℝ} {P : Plan T F γ L e n c C dstar}
    (H : LinesPair P) (v : Fin (cc T F γ L e n c P.d).rows) {x : (cc T F γ L e n c P.d).coords → ℝ}
    (hx : x ∈ (cc T F γ L e n c P.d).dom) :
    H.E v x = (cc T F γ L e n c P.d).row v x - (H.lead v).Λ x :=
  QPDRA2.ext_eq (fun _ _ => PK.rate_nonneg C dstar _) (H.pair v) hx (H.hD hx)

/-- **DR's split from the pair form** (the plan's A0; McShane; no `0 < b̃`): `Λ'_v = F_v − E_v` with
`E_v` the extension of the remainder; on `dom` it is the lead's `Λ_v`. -/
def LinesPair.toSplit {C : I1BRun.Consts} {dstar : ℝ} {P : Plan T F γ L e n c C dstar}
    (H : LinesPair P) : ClassSplit (cc T F γ L e n c P.d) (kOf T F γ) where
  A := H.A
  hD := H.hD
  Λ := fun v x => (cc T F γ L e n c P.d).row v x - H.E v x
  g' := fun v => (H.lead v).g'
  β := fun v k => (P.kind v k).rate C dstar
  w := P.w
  hblk := P.hblk
  hom := fun v x hx u hu hux => by
    have e1 := H.E_eq v hx
    have e2 := H.E_eq v hux
    have h3 := (H.lead v).hom x hx u hu hux
    show (cc T F γ L e n c P.d).row v (dilB _ u x) - H.E v (dilB _ u x) =
      u v * ((cc T F γ L e n c P.d).row v x - H.E v x)
    linear_combination -e2 + u v * e1 + h3
  gap := fun v x hx N hN => by
    have e1 := H.E_eq v hx
    have h3 := (H.lead v).gap x hx N hN
    show (H.lead v).g' * N ≤ |(cc T F γ L e n c P.d).row v x - H.E v x|
    have e : (cc T F γ L e n c P.d).row v x - H.E v x = (H.lead v).Λ x := by rw [e1]; ring
    rw [e]; exact h3
  β_nonneg := fun _ _ => PK.rate_nonneg C dstar _
  lip := fun v => by
    have h := radLip_ext (fun _ _ => PK.rate_nonneg C dstar _) H.ray (H.pair v)
    have hEq : (fun x => (cc T F γ L e n c P.d).row v x -
        ((cc T F γ L e n c P.d).row v x - H.E v x)) = H.E v := funext fun x => sub_sub_cancel _ _
    show QPDR.RadLip _ _ (fun x => (cc T F γ L e n c P.d).row v x -
        ((cc T F γ L e n c P.d).row v x - H.E v x)) _
    rw [hEq]
    exact h
  slope_le := fun v => le_trans (P.slope_le v) (sub_le_sub_right (H.lead_g' v) _)
  w_pos := P.w_pos
  weights := P.weights

/-- **`KeptRowsDR` from a plan and its pair-form lines** (no `0 < b̃`). -/
theorem keptRowsDR_of_planPair {C : I1BRun.Consts} {dstar : ℝ}
    (P : Plan T F γ L e n c C dstar) (H : LinesPair P)
    (hmd : MeasurableSet (cc T F γ L e n c (bareData (QuC e) c.rows.length)).dom)
    (hmr : ∀ i, Measurable ((cc T F γ L e n c (bareData (QuC e) c.rows.length)).row i))
    (hrows : (c.rows.length : ℝ) ≤ (kOf T F γ).V * n)
    (hco : ((crd (QuC e)).card : ℝ) ≤ (kOf T F γ).Cκ * n) :
    QPDR.KeptRowsDR T F γ L e n c :=
  ⟨P.d, hmd, hmr, hrows, P.groups_pos, P.groups_le, by simpa [toCert] using hco, P.pivot_ne,
    P.tags_le, P.dim_le, P.slope_ge, ⟨H.toSplit⟩⟩

/-- **The typed `Lines` implies the pair form** (`0 < b̃`; FTC along the coordinate path,
`QPDRA2.pair_of_line`): nothing is lost by the restatement. -/
def linesPair_of_lines {C : I1BRun.Consts} {dstar : ℝ} (hbt : 0 < C.bt)
    {P : Plan T F γ L e n c C dstar} (H : Lines P) : LinesPair P where
  A := H.A
  hD := H.hD
  ray := H.ray
  lead := H.lead
  lead_g' := fun v => le_of_eq (H.lead_g' v).symm
  pair := fun v =>
    pairLip_of_presLines (G := fun x => (cc T F γ L e n c P.d).row v x - (H.lead v).Λ x)
      (fun k => (P.kind v k).Pres C dstar) (fun k _ _ _ h => PK.deriv_le hbt (P.kind v k) h)
      H.hD (H.lip v) (H.pres v)

/-- **The obstruction to lines of a plan**: one of the three witnesses at some row. -/
def Obstr {C : I1BRun.Consts} {dstar : ℝ} (P : Plan T F γ L e n c C dstar) : Prop :=
  ∃ v, RayJump (cc T F γ L e n c P.d) v ∨ SlowRay (cc T F γ L e n c P.d) v (P.d.slope v) ∨
    ∃ w, w ≠ v ∧ FastEntry (cc T F γ L e n c P.d) v w
      (blk (P.d.pivot (P.d.group v)) (fun v k => (P.kind v k).rate C dstar) v w)

theorem not_split_of_obstr {C : I1BRun.Consts} {dstar : ℝ} {P : Plan T F γ L e n c C dstar}
    (h : Obstr P) (s : ClassSplit (cc T F γ L e n c P.d) (kOf T F γ))
    (hβ : s.β = fun v k => (P.kind v k).rate C dstar) : False := by
  obtain ⟨v, h | h | ⟨w, hw, h⟩⟩ := h
  · exact not_split_of_rayJump h s
  · exact not_split_of_slowRay s h
  · have h' := not_split_of_fastEntry (K := kOf T F γ) hw s
    rw [hβ] at h'
    exact h' h

/-- **An obstruction refutes the pair form.** -/
theorem not_linesPair_of_obstr {C : I1BRun.Consts} {dstar : ℝ} {P : Plan T F γ L e n c C dstar}
    (h : Obstr P) (H : LinesPair P) : False :=
  not_split_of_obstr h H.toSplit rfl

/-- **An obstruction refutes the typed `Lines`.** -/
theorem not_lines_of_obstr {C : I1BRun.Consts} {dstar : ℝ} (hbt : 0 < C.bt)
    {P : Plan T F γ L e n c C dstar} (h : Obstr P) (H : Lines P) : False :=
  not_split_of_obstr h (H.toRowsData.toSplit hbt) rfl

end Pair

/-! ## 4. The frozen statements, the assembly, old ⇒ new -/

section Frozen
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (T2 : T2Par) (k : QUY2Erase.YConsts)
  (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ)

/-- **Y-TRI, repaired admissibility** (`YTriStmtC` with `AdmP G`: the plan's own blocks are free or SAFE
cores, its off-block kinds come from the channel-aware distance, and every birth a kept row reads before
its clock is a pivot or inert). Paper route: `QPBXTCCertB.YTriStmtC`'s, plus (9.1) for the core pivots
(CP2-B §8.4, DR §9) and the inertness of the non-`BoxOK` births (paper rule `pv = true`,
`readCov_of_pivCov`). Ladder: `QPBXTCCertPL`. -/
def YTriStmtP : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), ∃ pv : PX.FH.BirthRec → Bool,
      CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ keep : SInfo L → Bool,
          Nonempty (QUY2Erase.YCert (copiesOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep (toL τ))
            (grade F γ ω L j i) k) ∧
          ∃ P : TriPlan T2 F γ L (key F γ ω L j i) (grade F γ ω L j i) (recC F γ L ω j i pv keep τ)
            C dstar, AdmP G P.toPlan

/-- **DR-LINES, repaired** (pair form on `dom`, for plans admissible at `G`). Paper route: DR (8.3),
(8.4), (8.6), (9.1), (10.1)–(10.4) through the frame route (`QPBXTCCertPL.linesPairP_of_ladder`). -/
def LinesPairStmtP : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ (pv : PX.FH.BirthRec → Bool), ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ (keep : SInfo L → Bool)
          (P : Plan T2 F γ L (key F γ ω L j i) (grade F γ ω L j i) (recC F γ L ω j i pv keep τ) C dstar),
          AdmP G P → Nonempty (LinesPair P)

variable {F γ cut T2 k G C dstar}

/-- **SEL-CERT from the repaired parts** (any family, cut, `T2`, `k`; no `0 < b̃`). -/
theorem selCert_of_partsP
    (hrows : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ∀ (pv : PX.FH.BirthRec → Bool), ∀ τ ∈ ltYCx F γ cut L ω j i t, ∀ keep : SInfo L → Bool,
          ((recC F γ L ω j i pv keep τ).rows.length : ℝ) ≤ (kOf T2 F γ).V * grade F γ ω L j i)
    (hco : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ((crd (QuC (key F γ ω L j i))).card : ℝ) ≤ (kOf T2 F γ).Cκ * grade F γ ω L j i)
    (hY : YTriStmtP F γ cut T2 k G C dstar) (hL : LinesPairStmtP F γ cut T2 G C dstar)
    (hM : MeasStmt F γ cut T2) : SelCertStmt F γ cut T2 k := by
  intro L ω j i t
  obtain ⟨pv, hpv⟩ := hY L ω j i t
  refine ⟨pv, fun hf τ hτ hne => ?_⟩
  obtain ⟨keep, hYc, P, hA⟩ := hpv hf τ hτ hne
  obtain ⟨H⟩ := hL L ω j i t hf pv τ hτ hne keep P.toPlan hA
  obtain ⟨hmd, hmr⟩ := hM L ω j i t hf pv τ hτ hne keep
  exact ⟨keep, hYc, keptRowsDR_of_planPair P.toPlan H hmd hmr (hrows L ω j i t hf pv τ hτ keep)
    (hco L ω j i t hf)⟩

/-- **Old DR-LINES ⇒ repaired DR-LINES** at the site-only lift of its geometry, for every `safe`, `inert`
(`0 < b̃`). -/
theorem linesPairP_of_linesC {dR : DRGeoC} (safe inert : T2Class → KRow → PX.FH.BirthRec → Prop)
    (hbt : 0 < C.bt) (h : LinesStmtC F γ cut T2 dR C dstar) :
    LinesPairStmtP F γ cut T2 (DRGeoP.ofC dR safe inert) C dstar := by
  intro L ω j i t hf pv τ hτ hne keep P hA
  obtain ⟨H⟩ := h L ω j i t hf pv τ hτ hne keep P (geoOKC_of_geoOKP hA.1)
  exact ⟨linesPair_of_lines hbt H⟩

/-- **Repaired Y-TRI ⇒ old Y-TRI** at the site-only lift (the repairs add obligations to Y only). -/
theorem yTriC_of_yTriP {dR : DRGeoC} {safe inert : T2Class → KRow → PX.FH.BirthRec → Prop}
    (h : YTriStmtP F γ cut T2 k (DRGeoP.ofC dR safe inert) C dstar) :
    YTriStmtC F γ cut T2 k dR C dstar := by
  intro L ω j i t
  obtain ⟨pv, hpv⟩ := h L ω j i t
  refine ⟨pv, fun hf τ hτ hne => ?_⟩
  obtain ⟨keep, hY, P, hA⟩ := hpv hf τ hτ hne
  exact ⟨keep, hY, P, geoOKC_of_geoOKP hA.1⟩

/-- **The conditional refutation of the typed DR-LINES** (the plan's A1, `not_linesStmtC_of_witness`):
a capped shell, a pivot rule, a surviving term, a selection and a `GeoOKC` plan with an obstruction
(`RayJump`: D1; `SlowRay`: D2; `FastEntry`: D4) refute `LinesStmtC`. -/
theorem not_linesStmtC_of_witness {dR : DRGeoC} (hbt : 0 < C.bt)
    (hw : ∃ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t ∧
      ∃ (pv : PX.FH.BirthRec → Bool) (τ : CLEx L), τ ∈ ltYCx F γ cut L ω j i t ∧ lEvalC τ ≠ 0 ∧
        ∃ (keep : SInfo L → Bool)
          (P : Plan T2 F γ L (key F γ ω L j i) (grade F γ ω L j i) (recC F γ L ω j i pv keep τ) C dstar),
          GeoOKC dR P ∧ Obstr P) :
    ¬ LinesStmtC F γ cut T2 dR C dstar := by
  intro h
  obtain ⟨L, ω, j, i, t, hf, pv, τ, hτ, hne, keep, P, hG, hO⟩ := hw
  obtain ⟨H⟩ := h L ω j i t hf pv τ hτ hne keep P hG
  exact not_lines_of_obstr hbt hO H

/-- The same for the repaired statement (an admissible plan with an obstruction refutes it). -/
theorem not_linesPairStmtP_of_witness
    (hw : ∃ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t ∧
      ∃ (pv : PX.FH.BirthRec → Bool) (τ : CLEx L), τ ∈ ltYCx F γ cut L ω j i t ∧ lEvalC τ ≠ 0 ∧
        ∃ (keep : SInfo L → Bool)
          (P : Plan T2 F γ L (key F γ ω L j i) (grade F γ ω L j i) (recC F γ L ω j i pv keep τ) C dstar),
          AdmP G P ∧ Obstr P) :
    ¬ LinesPairStmtP F γ cut T2 G C dstar := by
  intro h
  obtain ⟨L, ω, j, i, t, hf, pv, τ, hτ, hne, keep, P, hA, hO⟩ := hw
  obtain ⟨H⟩ := h L ω j i t hf pv τ hτ hne keep P hA
  exact not_linesPair_of_obstr hO H

end Frozen

section F3

/-- **SEL-CERT at `F3 P qStar`, `γ`, from the two repaired residuals** (SPINE and COINC are proved:
`QPBXTCCresFin.treeLink_F3O`; MEAS: `QPMR2.measStmt_F3O`). -/
theorem selCert_F3P (P : DisorderLaw) {γ : ℝ} (hγ : (QXFinal3.F3 P QUConst.qStar).InRange γ)
    {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ}
    (hY : YTriStmtP (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
      QPBXY.kT G C dstar)
    (hL : LinesPairStmtP (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar) G C
        dstar) :
    SelCertStmt (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
      QPBXY.kT := by
  have hTL := QPBXTCCresFin.treeLink_F3O (Pd := P) (q := QUConst.qStar) hγ
  refine selCert_of_partsP ?_ ?_ hY hL (QPMR2.measStmt_F3O P γ)
  · intro L ω j i t hf pv τ hτ keep
    exact recRows_lex hγ hf (hTL L ω j i t hf) hτ pv keep
  · intro L ω j i t hf
    exact coords_F3 P QUConst.qStar (QUConst.condQ_qStar P).S_pos hγ L ω j i t hf

/-- **The field `sel_cert` of `QUFinO.RemainingNowOG`** (exact type; what `QPBXLab.bx_nowLab`'s `hS`
takes at each `γ`), from the repaired Y-TRI and DR-LINES at one choice of DR's parameters per `γ`. -/
theorem selCert_field_P (P : DisorderLaw)
    (hYL : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      ∃ (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ),
        YTriStmtP (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
          QPBXY.kT G C dstar ∧
        LinesPairStmtP (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
          G C dstar) :
    ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      SelCertStmt (QXFinal3.F3 P QUConst.qStar) γ
        (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
        QPBXY.kT := by
  intro γ hγ
  obtain ⟨G, C, dstar, hY, hL⟩ := hYL γ hγ
  exact selCert_F3P P hγ hY hL

end F3

/-! ## 5. The paper's pivot rule; non-vacuity -/

section Piv
variable {F : RuleFam} {γ : ℝ}

/-- **Pivot coverage** (the plan's D1 repair, used here as a sufficient condition for `ReadCov`):
every `BoxOK` birth of the local history is flagged. `fun _ => true` (the paper's rule) has it. -/
def PivCov (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (pv : PX.FH.BirthRec → Bool) : Prop :=
  ∀ b ∈ locHist F γ L ω j (key F γ ω L j i), QUBxRowsRef.BoxOK F γ L ω j (key F γ ω L j i) b →
    pv b = true

theorem pivCov_true (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) :
    PivCov F γ L ω j i (fun _ => true) := fun _ _ _ => rfl

/-- **Under pivot coverage only the non-`BoxOK` births need `inert`.** -/
theorem readCov_of_pivCov (G : DRGeoP) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {pv : PX.FH.BirthRec → Bool} {keep : SInfo L → Bool} {τ : CLEx L}
    (hpv : PivCov F γ L ω j i pv)
    (hin : ∀ h ∈ (recC F γ L ω j i pv keep τ).rows, ∀ b ∈ locHist F γ L ω j (key F γ ω L j i),
      b.k < h.t → ¬ QUBxRowsRef.BoxOK F γ L ω j (key F γ ω L j i) b →
        G.inert (recC F γ L ω j i pv keep τ) h b) :
    ReadCov G (recC F γ L ω j i pv keep τ) := by
  intro h hh b hb hbt
  have hb' : b ∈ locHist F γ L ω j (key F γ ω L j i) := by
    have e : (recC F γ L ω j i pv keep τ).hist = locHist F γ L ω j (key F γ ω L j i) :=
      QUBxRowsRef.recSt_hist F γ L ω j i _
    rw [← e]; exact hb
  by_cases hB : QUBxRowsRef.BoxOK F γ L ω j (key F γ ω L j i) b
  · left
    have e : (recC F γ L ω j i pv keep τ).piv =
        (locHist F γ L ω j (key F γ ω L j i)).filter (codeOfC F γ L ω j i pv keep τ).piv :=
      QUBxRowsRef.recSt_piv F γ L ω j i _
    rw [e, List.mem_filter]
    refine ⟨hb', ?_⟩
    show QPBXY.pivOf F γ L ω j i pv b = true
    simp [QPBXY.pivOf, hpv b hb' hB, hB]
  · exact Or.inr (hin h hh b hb' hbt hB)

end Piv

section NonVac
open QPDR QPDR.CertSplit QUBxRowsDR

/-- On the one-row record (no history, no pivots) `GeoOKC` at any site-only geometry gives `AdmP` at
every repaired geometry. -/
theorem admP_of_geoOKC_oneRow {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {x : ℤ} (G : DRGeoP) (G' : DRGeoC) {C : I1BRun.Consts} {dstar : ℝ}
    {P : Plan T F γ L e n (oneRow x) C dstar} (h : GeoOKC G' P) : AdmP G P := by
  refine ⟨fun v => ⟨?_, fun k w _ hw => absurd (Fin.ext ?_) hw⟩, ?_⟩
  · rcases (h v).1 with h1 | ⟨b, hb, -⟩
    · exact Or.inl h1
    · simp [oneRow] at hb
  · have hw := w.2; have hv := v.2
    simp only [oneRow, List.length_singleton] at hw hv
    omega
  · intro hh _ b hb
    simp [oneRow] at hb

/-- **Non-vacuity at the actual constants**: for every key `e` and site `x ∈ QuC e`, every `G`, `C`, `d*`,
the one-row record has a triangular plan at `T3 P q`, `F3 P q` that is admissible at `G` (so
`YTriStmtP`'s DR half is satisfiable with a row and `LinesPairStmtP` has content at it). -/
theorem admPlan_exists_T3 (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ)
    {x : ℤ} (hx : x ∈ QuC e) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) :
    0 < (oneRow x).rows.length ∧
      ∃ TP : TriPlan (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ L e n (oneRow x) C dstar,
        AdmP G TP.toPlan := by
  obtain ⟨hr, TP, hG⟩ := geoPlan_exists_T3 P q γ L e n hx ⟨fun _ _ _ => 0, G.cg⟩ C dstar
  exact ⟨hr, TP, admP_of_geoOKC_oneRow G _ hG⟩

end NonVac

end QPBXTCCertP
