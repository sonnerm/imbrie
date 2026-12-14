import imbrie.FCRun
import imbrie.I1WAgree
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1WRun

/-! # QFGeoGOneCore · gate persistence along `FC.wRunC` and the box geometry (log `QF_GEO_GONE_log.md`)

Task `geo-r1-gone` (leaf `QFGeoFrz.HLFGateOneQStmt`), pieces that do not read the class machinery:

* `setGates_mem'` : the last birth of a list writing the key `key` is a birth with `q.2.1 = key` (the version of
  `I1WAgree.setGates_of_mem` that also returns the key identity);
* `wRunC_core_gate` : **gate persistence.** Along `FC.wRunC` from a start register without cores, every core `Pc` of
  the register at clock `j` was written by a birth `q` of some clock `m < j` of `H` (`q.2.1 = Pc.iv`), and the stored
  gate of `Pc.iv` at clock `j` is `birthGate` of that birth at the state after the completed pass of clock `m`;
* `mem_sites_boxOf`, `sites_nonneg`, `sites_box_mono` : the interval arithmetic of `boxOf 0 L S r` (the artifact of
  `Ival.ofEnds` when the padded interval misses `[0, L-1]` is ruled out by a site `p ∈ [0, L-1]` in the guard and by
  `0 ≤ S.hi`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QFGeoGOneCore

open ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1OpRun I1WRun
open Birth.Stage (Numerics)

variable {L : ℕ}

/-! ## 1. Gate persistence -/

/-- The last birth of `bs` writing `key` has `q.2.1 = key`, and the folded gate map at `key` is its gate. -/
theorem setGates_mem' (W : WPar) (ω : Disorder) (o : ℤ) (Z : GState L) :
    ∀ (bs : List (PP.Iv × PP.Iv × PP.Iv)) (gt : PP.Iv → ℝ × ℝ) (key : PP.Iv),
      (∃ q ∈ bs, q.2.1 = key) →
        ∃ q ∈ bs, q.2.1 = key ∧ setGates W ω o Z gt bs key = birthGate W ω o Z q := by
  intro bs
  induction bs with
  | nil => intro gt key h; obtain ⟨q, hq, -⟩ := h; exact absurd hq List.not_mem_nil
  | cons q bs ih =>
    intro gt key h
    show ∃ q' ∈ q :: bs, q'.2.1 = key ∧
      setGates W ω o Z (Function.update gt q.2.1 (birthGate W ω o Z q)) bs key = birthGate W ω o Z q'
    by_cases hb : ∃ q' ∈ bs, q'.2.1 = key
    · obtain ⟨q', hq', he1, he⟩ := ih _ key hb
      exact ⟨q', List.mem_cons_of_mem _ hq', he1, he⟩
    · push Not at hb
      obtain ⟨q0, hq0, he⟩ := h
      rcases List.mem_cons.mp hq0 with h0 | hq0
      · have hqq : q0 = q := h0
        rw [hqq] at he
        refine ⟨q, List.mem_cons_self, he, ?_⟩
        rw [I1WAgree.setGates_of_not_mem W ω o Z bs _ key hb, ← he, Function.update_self]
      · exact absurd he (hb q0 hq0)

/-- **Gate persistence along the completed run.** From a start register without cores, every core of the register
at clock `j` was written by a birth `q` of a clock `m < j` (`q.2.1 = Pc.iv`) and the stored gate of `Pc.iv` is the
gate of that birth, read at the state after the completed pass of clock `m`. -/
theorem wRunC_core_gate (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ)
    (Y0 : GState L) (F0 : PP.Reg) (hF0 : F0.cores = []) (H : I1Hist.Hist) :
    ∀ (j : ℕ) (Pc : PP.Core), Pc ∈ (FC.wRunC par W D ω o Y0 F0 H j).F.cores →
      ∃ m, m < j ∧ ∃ q ∈ birthsAt H m, q.2.1 = Pc.iv ∧
        (FC.wRunC par W D ω o Y0 F0 H j).gt Pc.iv =
          birthGate W ω o (FC.wPassC par W (FC.wRunC par W D ω o Y0 F0 H m)) q := by
  intro j
  induction j with
  | zero =>
    intro Pc hPc
    have h0 : Pc ∈ F0.cores := hPc
    rw [hF0] at h0
    exact absurd h0 List.not_mem_nil
  | succ j ih =>
    intro Pc hPc
    have hc' : Pc ∈ (commitBs (cfg W.par (FC.wRunC par W D ω o Y0 F0 H j).Y.st.k)
        (FC.wRunC par W D ω o Y0 F0 H j).F (birthsAt H j)).cores := hPc
    have hg : (FC.wRunC par W D ω o Y0 F0 H (j + 1)).gt =
        setGates W ω o (FC.wPassC par W (FC.wRunC par W D ω o Y0 F0 H j))
          (FC.wRunC par W D ω o Y0 F0 H j).gt (birthsAt H j) := rfl
    by_cases hnew : ∃ q ∈ birthsAt H j, q.2.1 = Pc.iv
    · obtain ⟨q, hq, he1, he2⟩ := setGates_mem' W ω o
        (FC.wPassC par W (FC.wRunC par W D ω o Y0 F0 H j)) (birthsAt H j)
        (FC.wRunC par W D ω o Y0 F0 H j).gt Pc.iv hnew
      refine ⟨j, Nat.lt_succ_self j, q, hq, he1, ?_⟩
      rw [hg]
      exact he2
    · push Not at hnew
      rcases I1WAgree.mem_cores_commitBs _ _ _ Pc hc' with hold | ⟨q, hq, he⟩
      · obtain ⟨m, hm, q, hq, he1, he2⟩ := ih Pc hold
        refine ⟨m, Nat.lt_succ_of_lt hm, q, hq, he1, ?_⟩
        rw [hg, I1WAgree.setGates_of_not_mem W ω o
          (FC.wPassC par W (FC.wRunC par W D ω o Y0 F0 H j)) (birthsAt H j)
          (FC.wRunC par W D ω o Y0 F0 H j).gt Pc.iv hnew]
        exact he2
      · exact absurd he.symm (hnew q hq)

/-! ## 2. The arithmetic of `boxOf 0 L S r` -/

/-- Membership in the sites of the box `boxOf 0 L S r`, in integers. -/
theorem mem_sites_boxOf (L : ℕ) (S : PP.Iv) (r : ℕ) (x : ℤ) :
    x ∈ (boxOf 0 L S r).sites ↔
      max (S.lo - (r : ℤ)) 0 ≤ x ∧
        x ≤ max (S.lo - (r : ℤ)) 0 +
          ((min (S.hi + (r : ℤ)) ((L : ℤ) - 1) - max (S.lo - (r : ℤ)) 0).toNat : ℤ) := by
  have hS := S.le
  unfold boxOf
  simp only [Birth.Geometry.Ival.clip, Birth.Geometry.Ival.ofEnds, Birth.Geometry.Ival.pad,
    Birth.Geometry.Ival.hi, Birth.Geometry.Ival.sites, absIv, Finset.mem_Icc]
  constructor <;> intro h <;> omega

/-- The sites of a box are nonnegative (the box is clipped to `[0, L-1]` from the left). -/
theorem sites_nonneg {L : ℕ} {S : PP.Iv} {r : ℕ} {x : ℤ} (h : x ∈ (boxOf 0 L S r).sites) : 0 ≤ x := by
  rw [mem_sites_boxOf] at h
  omega

/-- **Box monotonicity.** If the site `p ∈ [0, L-1]` lies in the `r`-box of `S` (with `0 ≤ S.hi`, so the clipped box
is not the artifact point `{0}`) and in the block `B ⊆ S'`, `|S'| ≤ g`, then the `s`-box of `S'` lies in the `R`-box
of `S` as soon as `r + g + s ≤ R`. -/
theorem sites_box_mono {L : ℕ} {S S' B : PP.Iv} {p : ℤ} {r g s R : ℕ}
    (hp0 : 0 ≤ p) (hpL : p ≤ (L : ℤ) - 1) (hpS : p ∈ (boxOf 0 L S r).sites) (hS0 : 0 ≤ S.hi)
    (hpB : B.lo ≤ p ∧ p ≤ B.hi) (hB : B.Sub S') (hlen : S'.len ≤ g) (hR : r + g + s ≤ R) :
    (boxOf 0 L S' s).sites ⊆ (boxOf 0 L S R).sites := by
  have hSle := S.le
  have hS'le := S'.le
  rw [mem_sites_boxOf] at hpS
  have h1 : S.lo - (r : ℤ) ≤ p := by omega
  have h2 : p ≤ S.hi + (r : ℤ) := by omega
  clear hpS
  obtain ⟨hB1, hB2⟩ := hpB
  obtain ⟨hB3, hB4⟩ := hB
  have hl : S'.hi - S'.lo + 1 ≤ (g : ℤ) := by
    unfold PP.Iv.len at hlen
    omega
  intro x hx
  rw [mem_sites_boxOf] at hx ⊢
  have hxa : 0 ≤ x ∧ S'.lo - (s : ℤ) ≤ x := by
    obtain ⟨h, -⟩ := hx
    omega
  have hxb : x ≤ S'.hi + (s : ℤ) ∧ x ≤ (L : ℤ) - 1 := by
    obtain ⟨-, h⟩ := hx
    omega
  clear hx
  omega

end QFGeoGOneCore
