import imbrie.QUY1Pack
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QUBxTree
import imbrie.QUY1Frontier
import imbrie.QUY1Defect

/-! # QUY1Budget · the budgets that `QUY2Erase.YCert` takes from (1.2)–(1.3) and (2.3)

Round QA, work against upstream (2026-12-07), target `QUY1`. Log: `imbrie/QU_Y1_log.md`.

`QUY2Erase.YCert` (the Y selection of one term, CP2-B §§4–9) charges two deletion sets to budgets
that come from this target (`QUY2Iface.PlyCert.ofSides`, hypotheses `hM : Σ_O m ≤ M`,
`hB : 2 C M ≤ B n`):
* (55), zero span (5.2): `Σ_Z m_Z ≤ D′ ≤ 2 q₀ n` over the maximal zero-span children `Z`
  (`QUY2Iface.budget_zspan` takes `D′ ≤ 2 q₀ n`);
* (57), prebirth (6.1): `Σ_P M_P ≤ C_G n` over the processed cells (`QUY2Iface.budget_preb`).

**Proved here.**
* `zspan_cells` (abstract, cells): an antichain of nodes of projected length `0` has mass
  `≤ D′_c = Σ m − |π I_root|` (`TA.abs_T4`); `dprime_le` : `D′_c ≤ 2Δ_c` (`TA.abs_T3`, CP2-B (1.3));
* on an actual tree (`QUY1Tree`): `dprimeT` (`D′ = mass − |π I_root|/s`), `zspan_AT`
  (`Σ_Z m_Z ≤ D′`), `dprimeT_le` (`D′ ≤ 2Δ`);
* on a capped principal (`zspan_run`): `Σ_Z m_Z ≤ D′` and `D′ ≤ 2 q₀ n`, from the leaf bound and the
  root cover (`QUY1Iface.TreeHyp`'s two clauses, here as explicit hypotheses) and the crowding test
  (`QUY1Defect.defT_le`);
* `preb_sum` : CP2-B (2.3) in the summed form `Σ_P M_P ≤ C_G n`, `C_G = 1/q₋ + (p/(p−1)) C_R/A`,
  from the owner-core data (`QUY1Pack.pack_sum`). -/

set_option autoImplicit false

noncomputable section
open Finset
open MBL ImbrieModel PX QPRun QPT2Cover QUBxTree

namespace QUY1Budget

open QUY1Frontier

section Abstract
variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

/-- `D′_c = Σ m − |π I_root|` in cells (CP2-B (1.3): `D′ = n − |π I_root|`). -/
def dprime (LP : Finset ι) (cl : ι → Finset ℕ) (ml : ι → ℕ) : ℕ :=
  ∑ l ∈ LP, ml l - (LP.biUnion cl \ rep LP cl).card

/-- **CP2-B (1.3)**: `D′ = Δ + |O| ≤ 2Δ` (`TA.abs_T3`: `|O| ≤ Δ`). -/
theorem dprime_le (LP : Finset ι) (cl : ι → Finset ℕ) (ml : ι → ℕ)
    (hle : ∀ l ∈ LP, (cl l).card ≤ ml l) : dprime LP cl ml ≤ 2 * defect LP cl ml := by
  have h3 : (rep LP cl).card ≤ defect LP cl ml := TA.abs_T3 LP cl ml hle
  have hrs : (LP.biUnion cl \ rep LP cl).card + (rep LP cl).card = (LP.biUnion cl).card :=
    card_sdiff_add_card_eq_card (rep_subset LP cl)
  have hLPc : (LP.biUnion cl).card ≤ ∑ l ∈ LP, ml l := card_biUnion_le LP cl ml hle
  have h3' : (rep LP cl).card ≤ ∑ l ∈ LP, ml l - (LP.biUnion cl).card := h3
  unfold dprime
  show _ ≤ 2 * (∑ l ∈ LP, ml l - (LP.biUnion cl).card)
  omega

/-- **Zero-span nodes** (CP2-B §5: "maximal zero-span children form an antichain, of total mass at
most `D′`"): an antichain of nodes of projected length `0` has mass `≤ D′_c` (`TA.abs_T4`). -/
theorem zspan_cells (LP : Finset ι) (cl : ι → Finset ℕ) (ml : ι → ℕ)
    (hle : ∀ l ∈ LP, (cl l).card ≤ ml l) (F : Finset κ) (G : κ → Finset ι)
    (hG : ∀ p ∈ F, G p ⊆ LP) (hdisj : (↑F : Set κ).PairwiseDisjoint G)
    (hz : ∀ p ∈ F, plen LP cl (G p) = 0) :
    ∑ p ∈ F, ∑ l ∈ G p, ml l ≤ dprime LP cl ml := by
  have h4 := TA.abs_T4 LP cl ml hle F G hG hdisj (rep LP cl)
  have e : ∑ p ∈ F, (∑ l ∈ G p, ml l - ((G p).biUnion cl \ rep LP cl).card) =
      ∑ p ∈ F, ∑ l ∈ G p, ml l := by
    refine sum_congr rfl fun p hp => ?_
    have := hz p hp
    unfold plen at this
    rw [this, Nat.sub_zero]
  rw [e] at h4
  unfold dprime
  omega

end Abstract

/-! ## On actual trees -/

/-- `D′ = mass − |π I_root|/s` of an actual tree (CP2-B (1.3)). -/
def dprimeT (t : AT) (ρ : ℕ → ℕ) (s : ℕ) : ℝ :=
  (t.mass : ℝ) - (((QUY1Tree.rootCells t ρ) \ rep (QUY1Tree.lpos t) (QUY1Tree.leafCells t ρ)).card : ℝ) / s

theorem dprimeT_mul (t : AT) (ρ : ℕ → ℕ) {s : ℕ} (hs : 0 < s)
    (hlen : ∀ l ∈ QUY1Tree.lpos t, (QUY1Tree.leafCells t ρ l).card ≤ s * QUY1Tree.leafMass t l) :
    ((dprime (QUY1Tree.lpos t) (QUY1Tree.leafCells t ρ) (fun l => s * QUY1Tree.leafMass t l) : ℕ) :
      ℝ) = s * dprimeT t ρ s := by
  have hsub : ((QUY1Tree.lpos t).biUnion (QUY1Tree.leafCells t ρ) \
      rep (QUY1Tree.lpos t) (QUY1Tree.leafCells t ρ)).card ≤
      ∑ l ∈ QUY1Tree.lpos t, s * QUY1Tree.leafMass t l :=
    (card_le_card sdiff_subset).trans (card_biUnion_le _ _ _ hlen)
  unfold dprime dprimeT QUY1Tree.rootCells
  rw [Nat.cast_sub hsub, Nat.cast_sum, QUY1Tree.mass_eq_sum t, Nat.cast_sum, mul_sub, mul_sum]
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  congr 1
  · refine sum_congr rfl fun l _ => ?_
    push_cast; ring
  · field_simp

/-- **`D′ ≤ 2Δ` on an actual tree** (CP2-B (1.3)). -/
theorem dprimeT_le (t : AT) (ρ : ℕ → ℕ) {s : ℕ} (hs : 0 < s)
    (hlen : ∀ l ∈ QUY1Tree.lpos t, (QUY1Tree.leafCells t ρ l).card ≤ s * QUY1Tree.leafMass t l) :
    dprimeT t ρ s ≤ 2 * QUY1Tree.defT t ρ s := by
  have h := dprime_le (QUY1Tree.lpos t) (QUY1Tree.leafCells t ρ)
    (fun l => s * QUY1Tree.leafMass t l) hlen
  have h' : ((dprime (QUY1Tree.lpos t) (QUY1Tree.leafCells t ρ)
      (fun l => s * QUY1Tree.leafMass t l) : ℕ) : ℝ) ≤
      2 * ((defect (QUY1Tree.lpos t) (QUY1Tree.leafCells t ρ)
        (fun l => s * QUY1Tree.leafMass t l) : ℕ) : ℝ) := by exact_mod_cast h
  rw [dprimeT_mul t ρ hs hlen, defect_mul _ _ _ hs hlen, ← QUY1Tree.defT_eq] at h'
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  nlinarith

/-- **Zero-span stops of an actual tree** (CP2-B §5): pairwise incomparable valid positions of
projected length `0` have total mass `≤ D′`. -/
theorem zspan_AT (t : AT) (ρ : ℕ → ℕ) {s : ℕ} (hs : 0 < s)
    (hlen : ∀ l ∈ QUY1Tree.lpos t, (QUY1Tree.leafCells t ρ l).card ≤ s * QUY1Tree.leafMass t l)
    {F : Finset (List ℕ)} (hv : ∀ p ∈ F, ∃ y, QUY1Tree.sub t p = some y)
    (ha : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → ¬ p <+: q)
    (hz : ∀ p ∈ F, plen (QUY1Tree.lpos t) (QUY1Tree.leafCells t ρ) (QUY1Tree.below t p) = 0) :
    (QUY1Tree.wMass t F : ℝ) ≤ dprimeT t ρ s := by
  have hdisj : (↑F : Set (List ℕ)).PairwiseDisjoint (QUY1Tree.below t) := by
    intro p hp q hq hpq
    exact QUY1Tree.below_disjoint t (ha p hp q hq hpq) (ha q hq p hp (Ne.symm hpq))
  have h := zspan_cells (QUY1Tree.lpos t) (QUY1Tree.leafCells t ρ)
    (fun l => s * QUY1Tree.leafMass t l) hlen F (QUY1Tree.below t)
    (fun p _ => QUY1Tree.below_sub t p) hdisj hz
  have h' : ((∑ p ∈ F, ∑ l ∈ QUY1Tree.below t p, s * QUY1Tree.leafMass t l : ℕ) : ℝ) ≤
      ((dprime (QUY1Tree.lpos t) (QUY1Tree.leafCells t ρ)
        (fun l => s * QUY1Tree.leafMass t l) : ℕ) : ℝ) := by exact_mod_cast h
  rw [dprimeT_mul t ρ hs hlen] at h'
  rw [QUY1Tree.wMass_eq t hv]
  have e : ((∑ p ∈ F, ∑ l ∈ QUY1Tree.below t p, s * QUY1Tree.leafMass t l : ℕ) : ℝ) =
      s * ((∑ p ∈ F, ∑ l ∈ QUY1Tree.below t p, QUY1Tree.leafMass t l : ℕ) : ℝ) := by
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
  rw [e] at h'
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  exact le_of_mul_le_mul_left h' hs'

/-! ## On a capped principal -/

section Run
variable {F : RuleFam} {γ : ℝ}

/-- **The zero-span budget of (55) at an actual capped shell**: for the principal tree, every
antichain of zero-span nodes has mass `≤ D′`, and `D′ ≤ 2 q₀ n` (CP2-B (1.2)–(1.3)), from the leaf
bound and the root cover (CP2-B §1.1; `QUY1Iface.TreeHyp`). These are the two hypotheses `hM` (with
`M = D′`) and, through `QUY2Iface.budget_zspan`, `hB` of `QUY2Iface.PlyCert.ofSides` for `YCert.zspan`. -/
theorem zspan_run {C θ0 β'' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β'' K) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (hcap : CapFail F γ L ω j i t)
    (hkc : (F.P γ).kc ≤ 1) (hs : 0 < (F.P γ).s) (hmono : Monotone (F.P γ).a) {β' q0 : ℝ}
    (hβ : 1 ≤ ((F.P γ).β - β') * (F.P γ).a 1) (hq : 1 - β' ≤ q0)
    (hlen : ∀ l ∈ QUY1Tree.lpos ((runTrees F γ ω L j).ord i),
      (QUY1Tree.leafCells ((runTrees F γ ω L j).ord i) (QUY1Tree.rootCell (St F γ ω L j)) l).card ≤
        (F.P γ).s * QUY1Tree.leafMass ((runTrees F γ ω L j).ord i) l)
    (hcov : QUY1Defect.RootCover (St F γ ω L j) ((runTrees F γ ω L j).ord i) i)
    {Fz : Finset (List ℕ)}
    (hv : ∀ p ∈ Fz, ∃ y, QUY1Tree.sub ((runTrees F γ ω L j).ord i) p = some y)
    (ha : ∀ p ∈ Fz, ∀ q ∈ Fz, p ≠ q → ¬ p <+: q)
    (hz : ∀ p ∈ Fz, plen (QUY1Tree.lpos ((runTrees F γ ω L j).ord i))
      (QUY1Tree.leafCells ((runTrees F γ ω L j).ord i) (QUY1Tree.rootCell (St F γ ω L j)))
      (QUY1Tree.below ((runTrees F γ ω L j).ord i) p) = 0) :
    (QUY1Tree.wMass ((runTrees F γ ω L j).ord i) Fz : ℝ) ≤
        dprimeT ((runTrees F γ ω L j).ord i) (QUY1Tree.rootCell (St F γ ω L j)) (F.P γ).s ∧
      dprimeT ((runTrees F γ ω L j).ord i) (QUY1Tree.rootCell (St F γ ω L j)) (F.P γ).s ≤
        2 * q0 * grade F γ ω L j i := by
  refine ⟨zspan_AT _ _ hs hlen hv ha hz, ?_⟩
  have h1 := dprimeT_le ((runTrees F γ ω L j).ord i) (QUY1Tree.rootCell (St F γ ω L j)) hs hlen
  have h2 := QUY1Defect.defT_le h hcap hkc hs hmono hβ hq hcov
  linarith

end Run

/-! ## The prebirth budget -/

/-- **CP2-B (2.3), summed**: owner tags in `[0, M_max]`, `M_max ≤ n/q₋`, the separation count
`N(t) ≤ 1 + (R′/A) t^{−p}`, `R′ ≤ C_R n`: `Σ_P M_P ≤ C_G n`, `C_G = 1/q₋ + (p/(p−1)) C_R/A` (the
hypothesis `hM` of `QUY2Iface.PlyCert.ofSides` for `YCert.preb`, with `M = C_G n`). -/
theorem preb_sum (Pc : Finset ℕ) (M : ℕ → ℕ) (Mmax : ℕ) {p A R' CR qm : ℝ} (n : ℝ)
    (hp : 1 < p) (hA : 0 < A) (hR' : 0 ≤ R') (hqm : 0 < qm) (hmax : ∀ P ∈ Pc, M P ≤ Mmax)
    (hMmax : (Mmax : ℝ) ≤ n / qm) (hRn : R' ≤ CR * n)
    (hsep : ∀ t : ℕ, 1 ≤ t → ((Pc.filter fun P => t ≤ M P).card : ℝ) ≤ 1 + R' / A * (t : ℝ) ^ (-p)) :
    ∑ P ∈ Pc, (M P : ℝ) ≤ (1 / qm + p / (p - 1) * CR / A) * n := by
  have hc : 0 ≤ R' / A := div_nonneg hR' hA.le
  have h1 := QUY1Pack.pack_sum Pc M Mmax hp hc hmax hsep
  rw [Nat.cast_sum] at h1
  have hp1 : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  have h2 : R' / A * (p / (p - 1)) ≤ CR * n / A * (p / (p - 1)) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hRn hA.le) hp1.le
  have e : (1 / qm + p / (p - 1) * CR / A) * n = n / qm + CR * n / A * (p / (p - 1)) := by
    field_simp
  rw [e]
  linarith

end QUY1Budget
