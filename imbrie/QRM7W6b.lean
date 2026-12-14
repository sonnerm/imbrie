import imbrie.QRM7CS
import imbrie.QRM7W6
import imbrie.QRM7W2
import imbrie.QRM7W11
import imbrie.QRFootW
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QXFinal3
import imbrie.QPBXTCCertYC
import imbrie.QUY2Erase
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QRL6

/-! # QRM7W6b · M7 W6: per-end charging and `SumBoundR … .preb 484`

Round of 2026-12-09 (night). Log: `QR_M7_W6_log.md`. New file; no existing file edited.

**§1 Pure.** `w6_bins`: copies of grade in `[1, cap]`, at most 18 per dyadic bin, have total grade `≤ 72·cap`.
`w6_stopsum`: at most three copies per charged position, grade `≤ K·m(pos)`, give total `≤ 3K Σ m`.

**§2 The core theorem `w6_sumBound_preb`** (generic family, oracle `Z`, `ps = psProj`). A preb copy is a non-root
node `σ` with `psProj`: a birth `b` of `histF`, `σ.clock ≤ b.k`, footprint points `x₁, x₂`, a cell site `y` of `b`,
`π x₁ ≤ π y + s`, `π y ≤ π x₂ + s`. It is charged
* to a stop family when `Z σ` holds (hypothesis `StopFamRK`, the `d = 1` statement of W7 for all `zsStop₀` copies);
* otherwise (a cell site `y < L`) to an end `π P ± s` of the strip of the root cell `P = cb b` (`BirthCellR`'s cell), where the node's
  projected hull lies (`ProjWideR`: a non-stop node of grade `> 144` has two footprint sites at projected distance
  `≥ 2s + 1`, so its hull cannot sit inside the strip), with cap `min(n, 2 M_P)` (L6a bracket, `w6_cap_F3g`) and
  total `≤ 72·cap` per end (point ply, 18 per bin, `PointPlyZ`).
* a cell site `y ≥ L` (clip-to-Λ repair; no range hypothesis) has root cell `0` and projection `0`, so
  `π x₁ ≤ s ≤ π z₂` and the hull contains `s`: one extra end with cap `n` (`PointPlyZ` at `u = s`, total `≤ 72 n`).
Total `≤ 288·Σ_P min(n, M_P) + 72 n + 3 K W n` (row condition `288 (1 + ε) + 72 + 3 K W ≤ 484`).

**§3 The consumer `w6_sumBoundR_F3g`** at `F3g Crec P qStar`, `cutYO (2/3)`, `kTg`, `prPaper KA p'`, `zsQ₀`,
`psProj`, and `w6_budPrebR_F3g` via `budPrebR_of_sum`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT2Cat QPT2Cover QPBXT
  QPBXTC QPBXTCStop QXFinal3

namespace QRM7

open PX.FH CLEx QPBXTCCertYC
  QUY2Erase QPBXTCCls QPClsWin QRL6

/-! ## 1. Pure counting -/

theorem w6_geom (B : ℕ) : ∑ b ∈ Finset.range (B + 1), (2 : ℝ) ^ (b + 1) ≤ 2 ^ (B + 2) := by
  induction B with
  | zero => norm_num
  | succ B ih =>
    rw [Finset.sum_range_succ]
    have : (2 : ℝ) ^ (B + 1 + 2) = 2 * 2 ^ (B + 2) := by ring
    have h2 : (2 : ℝ) ^ (B + 1 + 1) = 2 ^ (B + 2) := by ring
    rw [this, h2]
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (B + 2)]

/-- **Total grade from a ply of 18 per dyadic bin**: grades in `[1, cap]`, at most 18 copies per bin, total
`≤ 72·cap`. -/
theorem w6_bins {ι : Type} (T : Finset ι) (g : ι → ℕ) (cap : ℕ) (h1 : ∀ v ∈ T, 1 ≤ g v ∧ g v ≤ cap)
    (h18 : ∀ b : ℕ, (T.filter fun v => Nat.log 2 (g v) = b).card ≤ 18) :
    ∑ v ∈ T, (g v : ℝ) ≤ 72 * cap := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  obtain ⟨v0, hv0⟩ := hT
  have hcap : 1 ≤ cap := (h1 v0 hv0).1.trans (h1 v0 hv0).2
  set B := Nat.log 2 cap with hB
  have hmaps : ∀ v ∈ T, Nat.log 2 (g v) ∈ Finset.range (B + 1) := by
    intro v hv
    rw [Finset.mem_range]
    have := Nat.log_mono_right (b := 2) (h1 v hv).2
    omega
  have hfib : ∑ b ∈ Finset.range (B + 1), ∑ v ∈ T.filter (fun v => Nat.log 2 (g v) = b), (g v : ℝ) =
      ∑ v ∈ T, (g v : ℝ) := Finset.sum_fiberwise_of_maps_to hmaps _
  rw [← hfib]
  have hbin : ∀ b ∈ Finset.range (B + 1),
      ∑ v ∈ T.filter (fun v => Nat.log 2 (g v) = b), (g v : ℝ) ≤ 18 * 2 ^ (b + 1) := by
    intro b _
    calc ∑ v ∈ T.filter (fun v => Nat.log 2 (g v) = b), (g v : ℝ)
        ≤ ∑ v ∈ T.filter (fun v => Nat.log 2 (g v) = b), (2 : ℝ) ^ (b + 1) := by
          refine Finset.sum_le_sum fun v hv => ?_
          obtain ⟨hvT, hvb⟩ := Finset.mem_filter.mp hv
          have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (g v)
          rw [hvb] at this
          exact_mod_cast this.le
      _ = ((T.filter fun v => Nat.log 2 (g v) = b).card : ℝ) * 2 ^ (b + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 18 * 2 ^ (b + 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h18 b) (by positivity)
  calc ∑ b ∈ Finset.range (B + 1), ∑ v ∈ T.filter (fun v => Nat.log 2 (g v) = b), (g v : ℝ)
      ≤ ∑ b ∈ Finset.range (B + 1), 18 * (2 : ℝ) ^ (b + 1) := Finset.sum_le_sum hbin
    _ = 18 * ∑ b ∈ Finset.range (B + 1), (2 : ℝ) ^ (b + 1) := by rw [Finset.mul_sum]
    _ ≤ 18 * 2 ^ (B + 2) := mul_le_mul_of_nonneg_left (w6_geom B) (by norm_num)
    _ = 72 * (2 : ℝ) ^ B := by ring
    _ ≤ 72 * cap := by
        have : (2 : ℝ) ^ B ≤ cap := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        linarith

/-- **Three copies per position**: total grade `≤ 3 K Σ_f m f`. -/
theorem w6_stopsum {ι : Type} (S : Finset ι) (g : ι → ℕ) (pos : ι → List ℕ) (Fs : Finset (List ℕ))
    (m : List ℕ → ℕ) {K : ℝ} (hK : 0 ≤ K) (h1 : ∀ v ∈ S, pos v ∈ Fs ∧ (g v : ℝ) ≤ K * m (pos v))
    (h3 : ∀ f ∈ Fs, (S.filter fun v => pos v = f).card ≤ 3) :
    ∑ v ∈ S, (g v : ℝ) ≤ 3 * (K * ∑ f ∈ Fs, (m f : ℝ)) := by
  have e : ∑ v ∈ S, (g v : ℝ) = ∑ f ∈ Fs, ∑ v ∈ S.filter fun v => pos v = f, (g v : ℝ) :=
    (Finset.sum_fiberwise_of_maps_to (fun v hv => (h1 v hv).1) _).symm
  rw [e]
  calc ∑ f ∈ Fs, ∑ v ∈ S.filter fun v => pos v = f, (g v : ℝ)
      ≤ ∑ f ∈ Fs, 3 * (K * (m f : ℝ)) := by
        refine Finset.sum_le_sum fun f hf => ?_
        calc ∑ v ∈ S.filter fun v => pos v = f, (g v : ℝ)
            ≤ ∑ v ∈ S.filter fun v => pos v = f, (K * (m f : ℝ)) := by
              refine Finset.sum_le_sum fun v hv => ?_
              obtain ⟨hvS, hvf⟩ := Finset.mem_filter.mp hv
              have := (h1 v hvS).2
              rw [hvf] at this
              exact this
          _ = ((S.filter fun v => pos v = f).card : ℝ) * (K * m f) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 3 * (K * (m f : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast h3 f hf) (mul_nonneg hK (Nat.cast_nonneg _))
    _ = 3 * (K * ∑ f ∈ Fs, (m f : ℝ)) := by rw [← Finset.mul_sum, ← Finset.mul_sum]

/-! ## 2. The hypotheses and the core theorem -/

section Core
variable (F : RuleFam) (γ : ℝ)

/-- **STOP-FAMILY (W7's `d = 1`, for every `Z`-copy; leaf shared with W7).** At every surviving term of a capped
shell, the non-root tagged copies of a node with `Z` (for `Z = zsQ₀`: the node's own principal `q ++ [0]` is a
weak stop) are charged to a finite set `Fs` of positions of the root's actual tree, at most three copies per
position, each of grade `≤ K ·` the mass of its position, and the weak-stop mass of `Fs` is `≤ W n`.
This is `ZspanFamRK` (`QRM7W7K`) with the class set `{zspan}` replaced by `{non-root ∧ Z}`; the proof of
`zspanFamRK_F3g` reads nothing else from a copy than `rootInfo ≠ some σ` and `zsQ₀ σ` (`w7g_eff_zspan`). -/
def StopFamRK (cut : CutFam F γ) (Z : ZsO F γ) (W K : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ (Fs : Finset (List ℕ)) (pos : Fin (tagF (F := F) (γ := γ) ω τ).length → List ℕ),
          (∀ v : Fin (tagF (F := F) (γ := γ) ω τ).length,
            rootInfo τ ≠ some ((tagF (F := F) (γ := γ) ω τ).get v).1 →
            Z L ω j i t τ ((tagF (F := F) (γ := γ) ω τ).get v).1 →
              pos v ∈ Fs ∧ (gr (tagF (F := F) (γ := γ) ω τ) v : ℝ) ≤
                K * QUY1Tree.msub (QPBXY.rootT F γ L ω j i) (pos v)) ∧
          (∀ f ∈ Fs, (Finset.univ.filter fun v : Fin (tagF (F := F) (γ := γ) ω τ).length =>
            (rootInfo τ ≠ some ((tagF (F := F) (γ := γ) ω τ).get v).1 ∧
              Z L ω j i t τ ((tagF (F := F) (γ := γ) ω τ).get v).1) ∧ pos v = f).card ≤ 3) ∧
          (QUY1Tree.wMass (QPBXY.rootT F γ L ω j i) Fs : ℝ) ≤ W * grade F γ ω L j i

/-- **PROJECTED WIDTH (leaf; paper CP2-B §2.1)**: a non-root node that is not `Z` (for `Z = zsQ₀`: its principal
is not a weak stop, so not `θ`-dense) and has grade `> 144` has two footprint sites at projected distance
`≥ 2s + 1` (`plen > m_v/3 > 48` cells; its footprint reaches all its leaf cells), so its projected hull cannot sit
inside a strip `[π y − s, π y + s]`. -/
def ProjWideR (cut : CutFam F γ) (Z : ZsO F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ x ∈ tagF (F := F) (γ := γ) ω τ, rootInfo τ ≠ some x.1 → ¬ Z L ω j i t τ x.1 → 144 < x.1.grade →
          ∃ z₁ z₂ : ℤ, FootN x.1 z₁ ∧ FootN x.1 z₂ ∧
            piS (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) z₁ + 2 * (F.P γ).s + 1 ≤
              piS (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) z₂

/-- **The root-cell form of `CoreSepR`** used by W6 (clause 3 clipped to Λ): root cells `Pc` holding every birth of `histF` (one cell for
all its sites) with `tg b ≤ M_P`, and `Σ_P min(n, M_P) ≤ (1 + ε) n`. -/
def CoreSumR (ε : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∃ (Pc : Finset ℕ) (cb : PX.FH.BirthRec → ℕ) (M : ℕ → ℕ),
        (∀ b ∈ histF F γ L ω j i, cb b ∈ Pc ∧ tgF F γ b ≤ M (cb b) ∧
          ∀ y : ℤ, InCell b y → y < (L : ℤ) → QUY1Tree.rootCell (St F γ ω L j) y.toNat = cb b) ∧
        ∑ P ∈ Pc, (min (grade F γ ω L j i) (M P) : ℝ) ≤ (1 + ε) * grade F γ ω L j i

variable {F γ}

/-- **`SumBoundR … .preb 484` from the per-end point ply** (generic family, oracle `Z`, `ps = psProj`). -/
theorem w6_sumBound_preb {cut : CutFam F γ} {k : YConsts} {pr : ClsPar} {Z : ZsO F γ} {W K ε Cw : ℝ}
    (hn0 : 144 ≤ k.n0) (hK : 0 ≤ K) (hrow : 288 * (1 + ε) + 72 + 3 * K * W ≤ 484)
    (hPP : QRL6V2.PointPlyZ F γ cut Z) (hG : W11Grade F γ cut)
    (hClk : RowClockWinR F γ cut k pr Z (psProj F γ) Cw)
    (hcap : ∀ b : PX.FH.BirthRec, (F.P γ).a (b.k + 2) ≤ 2 * tgF F γ b)
    (hmono : ∀ m m' : ℕ, m ≤ m' → (F.P γ).a m ≤ (F.P γ).a m')
    (hCore : CoreSumR F γ ε) (hWide : ProjWideR F γ cut Z) (hStop : StopFamRK F γ cut Z W K) :
    SumBoundR F γ cut k (clsW F γ pr Z (psProj F γ)) .preb 484 := by
  intro L ω j i t hf τ hτ hne
  set tl := tagF (F := F) (γ := γ) ω τ with htl
  set S := clsSet tl (effF (i := i) (t := t) k (clsW F γ pr Z (psProj F γ)) τ) .preb with hS
  have key : ∀ v ∈ S, rootInfo τ ≠ some (tl.get v).1 ∧ psProj F γ L ω j i t τ (tl.get v).1 ∧
      144 < (tl.get v).1.grade := by
    intro v hv
    have hv' : effC k (clsW F γ pr Z (psProj F γ) L ω j i t τ (tl.get v).1) (tl.get v).1 = some .preb :=
      (Finset.mem_filter.mp hv).2
    obtain ⟨-, h2, h3⟩ := (effC_some_iff k (by decide)).mp hv'
    have h4 := (clsW_psProj_preb_iff (F := F) (γ := γ) (pr := pr) (zs := Z) (i := i) (t := t) τ
      (tl.get v).1).mp h3
    exact ⟨h4.1, h4.2, by omega⟩
  have hgn : ∀ v : Fin tl.length, (gr tl v : ℝ) ≤ grade F γ ω L j i := fun v => by
    exact_mod_cast hG L ω j i t hf τ hτ hne _ (List.get_mem _ _)
  refine ⟨fun v _ => hgn v, ?_⟩
  set n : ℝ := (grade F γ ω L j i : ℝ) with hn
  have hn0' : 0 ≤ n := Nat.cast_nonneg _
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun v => Z L ω j i t τ (tl.get v).1)
    (fun v => (gr tl v : ℝ))
  rw [← hsplit]
  -- the stops
  obtain ⟨Fs, pos, hpos, h3, hmass⟩ := hStop L ω j i t hf τ hτ hne
  have hstop : ∑ v ∈ S.filter (fun v => Z L ω j i t τ (tl.get v).1), (gr tl v : ℝ) ≤ 3 * (K * (W * n)) := by
    have h := w6_stopsum (S.filter (fun v => Z L ω j i t τ (tl.get v).1)) (gr tl) pos Fs
      (QUY1Tree.msub (QPBXY.rootT F γ L ω j i)) hK
      (fun v hv => by
        obtain ⟨hvS, hvZ⟩ := Finset.mem_filter.mp hv
        exact hpos v (key v hvS).1 hvZ)
      (fun f hf' => le_trans (Finset.card_le_card (fun v hv => by
        obtain ⟨hv1, hv2⟩ := Finset.mem_filter.mp hv
        obtain ⟨hvS, hvZ⟩ := Finset.mem_filter.mp hv1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(key v hvS).1, hvZ⟩, hv2⟩)) (h3 f hf'))
    have hw : (∑ f ∈ Fs, (QUY1Tree.msub (QPBXY.rootT F γ L ω j i) f : ℝ)) =
        (QUY1Tree.wMass (QPBXY.rootT F γ L ω j i) Fs : ℝ) := by
      unfold QUY1Tree.wMass; push_cast; rfl
    rw [hw] at h
    refine h.trans ?_
    have := mul_le_mul_of_nonneg_left hmass hK
    linarith
  -- the non-stops
  obtain ⟨Pc, cb, M, hb, hsum⟩ := hCore L ω j i t hf
  set ρ := QUY1Tree.rootCell (St F γ ω L j) with hρ
  set O := repF F γ L ω j i with hO
  set s := (F.P γ).s with hs
  set endU : ℕ × Bool → ℕ := fun e => if e.2 then projC O e.1 + s else projC O e.1 - s with hendU
  set E : Finset (ℕ × Bool) := Pc ×ˢ (Finset.univ : Finset Bool) with hE
  set N0 := S.filter (fun v => ¬ Z L ω j i t τ (tl.get v).1) with hN0
  have claim : ∀ v ∈ N0, (∃ e ∈ E, (gr tl v) ≤ min (grade F γ ω L j i) (2 * M e.1) ∧
      ProjHull ρ O (tl.get v).1 (endU e)) ∨ ProjHull ρ O (tl.get v).1 s := by
    intro v hv
    obtain ⟨hvS, hvZ⟩ := Finset.mem_filter.mp hv
    obtain ⟨hr, hps, hg144⟩ := key v hvS
    have hmem : tl.get v ∈ tl := List.get_mem _ _
    unfold psProj PrebProjN at hps
    obtain ⟨b, hb', hclk, x1, x2, y, hx1, hx2, hy, h1, h2⟩ := hps
    obtain ⟨hbP, hbM, hbc⟩ := hb b hb'
    replace h1 : piS ρ O x1 ≤ piS ρ O y + s := h1
    replace h2 : piS ρ O y ≤ piS ρ O x2 + s := h2
    obtain ⟨z1, z2, hz1, hz2, hz⟩ := hWide L ω j i t hf τ hτ hne (tl.get v) hmem hr hvZ hg144
    replace hz : piS ρ O z1 + 2 * s + 1 ≤ piS ρ O z2 := hz
    by_cases hyL : y < (L : ℤ)
    swap
    · -- a cell site outside `Λ` has root cell `0` and projection `0`: the hull contains `s`
      right
      have hρ0 : ρ y.toNat = 0 := by
        have hn : ¬ y.toNat < L := by omega
        simp [hρ, QUY1Tree.rootCell, hn]
      have hπ0 : piS ρ O y = 0 := by simp [piS, hρ0, projC]
      rw [hπ0] at h1
      exact ⟨x1, z2, hx1, hz2, by omega, by omega⟩
    left
    have hρy : ρ y.toNat = cb b := hbc y hy hyL
    have hπy : piS ρ O y = projC O (cb b) := by simp [piS, hρy]
    rw [hπy] at h1 h2
    have hclk' : (tl.get v).2.t = (tl.get v).1.clock := (tagged_spec hmem).1
    have hbr := (hClk L ω j i t hf τ hτ hne (tl.get v) hmem hr).2.1
    have hcl : (tl.get v).1.grade < 2 * M (cb b) := by
      have e1 : (tl.get v).1.grade < (F.P γ).a ((tl.get v).2.t + 2) := hbr
      have e2 := hmono ((tl.get v).2.t + 2) (b.k + 2) (by omega)
      have e3 := hcap b
      omega
    have hgle : (gr tl v) ≤ grade F γ ω L j i := hG L ω j i t hf τ hτ hne _ hmem
    have hcapv : (gr tl v) ≤ min (grade F γ ω L j i) (2 * M (cb b)) :=
      le_min hgle (le_of_lt hcl)
    by_cases hA : piS ρ O z1 + s ≤ projC O (cb b)
    · refine ⟨(cb b, false), Finset.mem_product.mpr ⟨hbP, Finset.mem_univ _⟩, hcapv, ?_⟩
      refine ⟨z1, x2, hz1, hx2, ?_, ?_⟩ <;> simp only [hendU] <;> simp <;> omega
    · refine ⟨(cb b, true), Finset.mem_product.mpr ⟨hbP, Finset.mem_univ _⟩, hcapv, ?_⟩
      refine ⟨x1, z2, hx1, hz2, ?_, ?_⟩ <;> simp only [hendU] <;> simp <;> omega
  set N := N0.filter (fun v => ∃ e ∈ E, (gr tl v) ≤ min (grade F γ ω L j i) (2 * M e.1) ∧
      ProjHull ρ O (tl.get v).1 (endU e)) with hN
  set N2 := N0.filter (fun v => ¬ ∃ e ∈ E, (gr tl v) ≤ min (grade F γ ω L j i) (2 * M e.1) ∧
      ProjHull ρ O (tl.get v).1 (endU e)) with hN2
  -- the copies outside `Λ`: one extra end `s`, cap `n`
  have hout : ∑ v ∈ N2, (gr tl v : ℝ) ≤ 72 * n := by
    have hN2' : ∀ v ∈ N2, v ∈ S ∧ ProjHull ρ O (tl.get v).1 s := by
      intro v hv
      obtain ⟨hv0, hne'⟩ := Finset.mem_filter.mp hv
      rcases claim v hv0 with h | h
      · exact absurd h hne'
      · exact ⟨(Finset.mem_filter.mp hv0).1, h⟩
    have := w6_bins N2 (gr tl) (grade F γ ω L j i) (fun v hv => by
        have h144 := (key v (hN2' v hv).1).2.2
        exact ⟨by have : gr tl v = (tl.get v).1.grade := rfl; omega,
          hG L ω j i t hf τ hτ hne _ (List.get_mem _ _)⟩)
      (fun b => by
        refine le_trans (Finset.card_le_card ?_) (hPP L ω j i t hf τ hτ hne s b)
        intro v hv
        obtain ⟨hv1, hv2⟩ := Finset.mem_filter.mp hv
        obtain ⟨hvS, hvZ⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hv1).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (key v hvS).1, hvZ, hv2, (hN2' v hv1).2⟩)
    exact this
  -- choose an end for every non-stop copy
  let f : Fin tl.length → ℕ × Bool := fun v =>
    if h : v ∈ N then Classical.choose (Finset.mem_filter.mp h).2 else (0, false)
  have hf_spec : ∀ v ∈ N, f v ∈ E ∧ (gr tl v) ≤ min (grade F γ ω L j i) (2 * M (f v).1) ∧
      ProjHull ρ O (tl.get v).1 (endU (f v)) := by
    intro v hv
    have := Classical.choose_spec (Finset.mem_filter.mp hv).2
    simpa [f, hv] using this
  have hmaps : ∀ v ∈ N, f v ∈ E := fun v hv => (hf_spec v hv).1
  have hfib : ∑ e ∈ E, ∑ v ∈ N.filter (fun v => f v = e), (gr tl v : ℝ) = ∑ v ∈ N, (gr tl v : ℝ) :=
    Finset.sum_fiberwise_of_maps_to hmaps _
  have hend : ∀ e ∈ E, ∑ v ∈ N.filter (fun v => f v = e), (gr tl v : ℝ) ≤
      72 * ((min (grade F γ ω L j i) (2 * M e.1) : ℕ) : ℝ) := by
    intro e he
    refine w6_bins (N.filter (fun v => f v = e)) (gr tl) (min (grade F γ ω L j i) (2 * M e.1)) ?_ ?_
    · intro v hv
      obtain ⟨hvN, hfv⟩ := Finset.mem_filter.mp hv
      have h144 := (key v (Finset.mem_filter.mp (Finset.mem_filter.mp hvN).1).1).2.2
      have hsp := (hf_spec v hvN).2.1
      rw [hfv] at hsp
      exact ⟨by have : gr tl v = (tl.get v).1.grade := rfl; omega, hsp⟩
    · intro b
      refine le_trans (Finset.card_le_card ?_) (hPP L ω j i t hf τ hτ hne (endU e) b)
      intro v hv
      obtain ⟨hv1, hv2⟩ := Finset.mem_filter.mp hv
      obtain ⟨hvN, hfv⟩ := Finset.mem_filter.mp hv1
      obtain ⟨hvS, hvZ⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hvN).1
      have hph := (hf_spec v hvN).2.2
      rw [hfv] at hph
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (key v hvS).1, hvZ, hv2, hph⟩
  have hnonstop : ∑ v ∈ N, (gr tl v : ℝ) ≤ 144 * ∑ P ∈ Pc, (min n (2 * (M P : ℝ))) := by
    rw [← hfib]
    calc ∑ e ∈ E, ∑ v ∈ N.filter (fun v => f v = e), (gr tl v : ℝ)
        ≤ ∑ e ∈ E, 72 * ((min (grade F γ ω L j i) (2 * M e.1) : ℕ) : ℝ) := Finset.sum_le_sum hend
      _ = 144 * ∑ P ∈ Pc, (min n (2 * (M P : ℝ))) := by
          rw [hE, Finset.sum_product, Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
          push_cast
          rw [hn]
          ring
  have hcs := w6_capsum Pc M (grade F γ ω L j i)
  have hsplit2 := Finset.sum_filter_add_sum_filter_not N0 (fun v => ∃ e ∈ E,
    (gr tl v) ≤ min (grade F γ ω L j i) (2 * M e.1) ∧ ProjHull ρ O (tl.get v).1 (endU e))
    (fun v => (gr tl v : ℝ))
  have hsum' : ∑ P ∈ Pc, (min n (M P : ℝ)) ≤ (1 + ε) * n := hsum
  have hcs' : ∑ P ∈ Pc, (min n (2 * (M P : ℝ))) ≤ 2 * ∑ P ∈ Pc, (min n (M P : ℝ)) := hcs
  nlinarith

end Core

/-! ## 3. The consumer at `F3g Crec P qStar` -/

section Consumer
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- The `W11Grade` bound at `F3g` from `QRM7.grade_tags_ltYCx_F3g` (W2, unconditional). -/
theorem w6_grade_F3g {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ} (cut : CutFam (F3g Crec P q) γ) :
    W11Grade (F3g Crec P q) γ cut := by
  intro L ω j i t hf τ hτ hne x hx
  exact grade_tags_ltYCx_F3g cut hf hτ hne _ _ x hx

/-- **`CoreSumR` at F3g** with `ε = 1/100` (`C_R = 145410`, `A = 10^16`, `p = 13/10`). -/
theorem w6_coreSum_F3g (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    : CoreSumR (F3g Crec P QUConst.qStar) γ (1 / 100) := by
  intro L ω j i t hf
  have hS := (QUConst.condQ_qStarg (Crec := Crec) P).S_pos
  obtain ⟨Pc, cb, M, hb, hs⟩ := coreSum_F3g hS hγ hf
  refine ⟨Pc, cb, M, hb, hs.trans ?_⟩
  have hp : (F3g Crec P QUConst.qStar).par.p = 13 / 10 := rfl
  rw [hp]
  have hn0 : (0 : ℝ) ≤ grade (F3g Crec P QUConst.qStar) γ ω L j i := Nat.cast_nonneg _
  refine mul_le_mul_of_nonneg_right ?_ hn0
  norm_num

/-- **M7 W6: `SumBoundR … .preb 484` at the consumer's objects.** Leaves:
`ProjWideR` (paper CP2-B §2.1), `StopFamRK` (W7's `d = 1`, `W = 3/20`, `K = 4`). Everything else is proved:
`HistSpanR` (`histSpanR_F3g`), `CoreSepR`, the point ply `QRFootW.pointPlyV2_final`, the L6a bracket
`QRL6A.l6a`, the grade bound `grade_tags_ltYCx_F3g`, the cap `w6_cap_F3g`. -/
theorem w6_sumBoundR_F3g (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) (KA p' : ℝ)
    (hW : ProjWideR (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QRL6V2.zsQ₀ Crec P γ))
    (hS : StopFamRK (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QRL6V2.zsQ₀ Crec P γ) (3 / 20) 4) :
    SumBoundR (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QPBXY.kTg Crec)
      (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') (QRL6V2.zsQ₀ Crec P γ)
        (psProj (F3g Crec P QUConst.qStar) γ)) .preb 484 :=
  w6_sumBound_preb (ε := 1 / 100) (W := 3 / 20) (K := 4) (Cw := 10000)
    (by norm_num [QPBXY.kTg, QPBXY.kT]) (by norm_num) (by norm_num)
    (QRFootW.pointPlyV2_final P γ hγ) (w6_grade_F3g _)
    (QRL6A.l6a P γ KA p' hγ _ _)
    (fun b => by exact_mod_cast w6_cap_F3g (Crec := Crec) (P := P) (q := QUConst.qStar) (γ := γ) b)
    (fun m m' h => by
      rcases h.lt_or_eq with h | h
      · exact (I1Geom.a_strictMono (F3g Crec P QUConst.qStar).par h).le
      · rw [h])
    (w6_coreSum_F3g P hγ) hW hS

/-- **M7 W6: `BudPrebR` at the consumer's objects** (`budPrebR_of_sum` at `T = 484`, `kTg_rows`). -/
theorem w6_budPrebR_F3g (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) (KA p' : ℝ)
    (hW : ProjWideR (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QRL6V2.zsQ₀ Crec P γ))
    (hS : StopFamRK (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QRL6V2.zsQ₀ Crec P γ) (3 / 20) 4) :
    BudPrebR (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QPBXY.kTg Crec)
      (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') (QRL6V2.zsQ₀ Crec P γ)
        (psProj (F3g Crec P QUConst.qStar) γ)) :=
  budPrebR_of_sum (kTg_rows Crec).1 (kTg_rows Crec).2.1 (w6_sumBoundR_F3g P hγ KA p' hW hS)

end Consumer

end QRM7
