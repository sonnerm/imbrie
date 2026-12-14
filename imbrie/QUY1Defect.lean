import imbrie.QUY1Tree
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QPKeys
import imbrie.QUBxTree
import imbrie.QUBxTreeRun

/-! # QUY1Defect · CP2-B (1.2): `Δ ≤ q₀ n` for the principal of an actual capped shell

Round QA, work against upstream (2026-12-07), target `QUY1`. Log: `imbrie/QU_Y1_log.md`.

**Source.** CP2-B §1.2 (1.2): "Write `R = |I_root|`, `Δ = n − R`. The noncrowding test says
`R > ⌊βn⌋`, at the same phase and in this same metric. … `a_0 ≥ 1/(β − β′)` and `β′ ≥ 1 − q_0`
give `0 ≤ Δ < (1 − β)n + 1 ≤ (1 − β′)n ≤ q_0 n`."

**The Lean crowding test** (`PX.Weak.Crowded`, amendment 2.2) is `k_c ≤ k ∧ |Σ_g| ≤ s ⌊β n⌋`, with
`|Σ_g|` the number of cells of the principal's booking in the frozen partition. At an actual capped
shell (`QPT2Cover.CapFail`) the principal is selected and not crowded; the state after `j` steps is
at PX clock `j + 1 ≥ 1`, so with `k_c ≤ 1` (the family `PT` has `k_c = 1`, `QPConstEx.PT_kc`) the
test is active and gives `|Σ_g| > s ⌊βn⌋`.

**Proved** (no hypothesis beyond the constants):
* `book_gt` : `s ⌊βn⌋ < |Σ_g|` at every actual capped shell (`k_c ≤ 1`);
* `defBook_le` : `Δ_book := n − |Σ_g|/s ≤ q₀ n` under `1 ≤ (β − β′) a_1` and `1 − β′ ≤ q₀`
  (the selection gives `n ≥ a_k ≥ a_1`; Lean's `a_1` is the paper's `a_0`, `a_0 = 22` being
  `a_pre`); at T\* these are `(39/40 − 19/20)·40 = 1` and `1 − 19/20 = 1/20`;
* `defT_le_defBook` : the tree's defect `Δ = n − |I_root|/s` (`QUY1Tree.defT`) is `≤ Δ_book` as soon
  as the root cells of the principal tree's leaves cover the booking (`RootCover`, CP2-B §1.1:
  "every node's interval is the union of the intervals of its descendant leaves"; an explicit
  hypothesis: see the log for the long-seed convention of `QUBxTree`);
* `defT_le` : `Δ ≤ q₀ n` for the principal tree, from the two. -/

set_option autoImplicit false

noncomputable section
open Finset
open ImbrieModel PX QPRun QUBxTree QPT2Cover

namespace QUY1Defect

variable {F : RuleFam} {γ : ℝ}

/-- The booking defect `Δ_book = n − |Σ_g|/s` of a record (cells of the frozen partition). -/
def defBook {L : ℕ} (X : State L) (s : ℕ) (i : X.ord.idx) : ℝ :=
  ((X.ord.entry i).grade : ℝ) - ((X.ord.entry i).book.card : ℝ) / s

/-- **The crowding test at an actual capped shell** (`k_c ≤ 1`): the principal's booking has more
than `s ⌊βn⌋` cells. -/
theorem book_gt {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} (hcap : CapFail F γ L ω j i t) (hkc : (F.P γ).kc ≤ 1) :
    (F.P γ).s * ⌊(F.P γ).β * (grade F γ ω L j i : ℝ)⌋₊ < ((St F γ ω L j).ord.entry i).book.card := by
  obtain ⟨-, -, -, hnc, -, -⟩ := hcap
  have hk : (St F γ ω L j).k = j + 1 := QPKeys.clock F γ ω L j
  have hkc' : (F.Pr γ ω).kc ≤ ((St F γ ω L j).k : ℕ∞) := by
    rw [hk]
    have : (F.Pr γ ω).kc = (F.P γ).kc := rfl
    rw [this]
    refine hkc.trans ?_
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
  by_contra hle
  push Not at hle
  exact hnc ⟨hkc', hle⟩

/-- The selection floor: a selected principal of the state after `j` steps (PX clock `j + 1 ≥ 1`)
has grade `≥ a_1` (the paper's `a_0`; `a_1 = 40` at T\*, `QPConstEx.aT_one`). -/
theorem a1_le_grade {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} (hcap : CapFail F γ L ω j i t)
    (hmono : Monotone (F.P γ).a) : (F.P γ).a 1 ≤ grade F γ ω L j i := by
  obtain ⟨-, -, hsel, -⟩ := hcap
  have h1 := (QUBxTreeRun.mem_sel (F.Pr γ ω) hsel).1
  have h2 : (F.Pr γ ω).a (St F γ ω L j).k = (F.P γ).a (St F γ ω L j).k := rfl
  have hk : (St F γ ω L j).k = j + 1 := QPKeys.clock F γ ω L j
  rw [h2, hk] at h1
  exact le_trans (hmono (Nat.succ_le_succ (Nat.zero_le j))) h1

/-- **CP2-B (1.2) for the booking**: at an actual capped shell, with `k_c ≤ 1`, `s > 0`,
`1 ≤ (β − β′) a_1` (the paper's `a_0 ≥ 1/(β − β′)`) and `1 − β′ ≤ q₀` (schedule monotone),
`Δ_book = n − |Σ_g|/s ≤ q₀ n`. -/
theorem defBook_le {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} (hcap : CapFail F γ L ω j i t) (hkc : (F.P γ).kc ≤ 1)
    (hs : 0 < (F.P γ).s) (hmono : Monotone (F.P γ).a) {β' q0 : ℝ}
    (hβ : 1 ≤ ((F.P γ).β - β') * (F.P γ).a 1) (hq : 1 - β' ≤ q0) :
    defBook (St F γ ω L j) (F.P γ).s i ≤ q0 * grade F γ ω L j i := by
  have hb := book_gt hcap hkc
  have ha := a1_le_grade hcap hmono
  set n : ℕ := grade F γ ω L j i with hn
  set s : ℕ := (F.P γ).s with hsdef
  set β : ℝ := (F.P γ).β with hβdef
  set c : ℕ := ((St F γ ω L j).ord.entry i).book.card with hc
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hfl : β * n < (⌊β * (n : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  -- `c ≥ s ⌊βn⌋ + 1`, so `c / s ≥ ⌊βn⌋`
  have hcs : (s : ℝ) * ⌊β * (n : ℝ)⌋₊ ≤ c := by
    have : s * ⌊β * (n : ℝ)⌋₊ ≤ c := hb.le
    exact_mod_cast this
  have hR : (⌊β * (n : ℝ)⌋₊ : ℝ) ≤ (c : ℝ) / s := by
    rw [le_div_iff₀ hs']
    linarith
  -- `a_0 ≤ n` and `(β − β′) a_0 ≥ 1`
  have ha' : (((F.P γ).a 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast ha
  have ha0 : (0 : ℝ) ≤ ((F.P γ).a 1 : ℕ) := Nat.cast_nonneg _
  have hbb : 0 < β - β' := by
    by_contra hneg
    push Not at hneg
    have : (β - β') * (((F.P γ).a 1 : ℕ) : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg ha0
    linarith
  have h1 : (1 : ℝ) ≤ (β - β') * n := hβ.trans (mul_le_mul_of_nonneg_left ha' hbb.le)
  unfold defBook
  show (n : ℝ) - (c : ℝ) / s ≤ q0 * n
  have h2 : (1 - β') * (n : ℝ) ≤ q0 * n := mul_le_mul_of_nonneg_right hq hn0
  linarith [sub_mul β β' (n : ℝ), sub_mul (1 : ℝ) β' (n : ℝ)]


/-- **Root cover** (CP2-B §1.1, "every node's interval is the union of the intervals of its
descendant leaves; coarsening preserves these unions exactly"): the cells of the record's booking (in
the frozen partition) are root cells of the leaves of its tree. -/
def RootCover {L : ℕ} (X : State L) (t : AT) (i : X.ord.idx) : Prop :=
  (X.ord.entry i).book.image Fin.val ⊆ QUY1Tree.rootCells t (QUY1Tree.rootCell X)

/-- **The tree's defect is at most the booking defect** under the root cover. -/
theorem defT_le_defBook {L : ℕ} (X : State L) (t : AT) (i : X.ord.idx)
    (hm : t.mass = (X.ord.entry i).grade) {s : ℕ} (hs : 0 < s) (hcov : RootCover X t i) :
    QUY1Tree.defT t (QUY1Tree.rootCell X) s ≤ defBook X s i := by
  have hinj : Set.InjOn (fun c : Fin X.part.n => (c : ℕ)) ↑((X.ord.entry i).book) :=
    fun a _ b _ hab => Fin.ext hab
  have h1 : ((X.ord.entry i).book.image Fin.val).card = (X.ord.entry i).book.card :=
    card_image_of_injOn hinj
  have h2 := card_le_card hcov
  rw [h1] at h2
  have h2' : ((X.ord.entry i).book.card : ℝ) ≤
      ((QUY1Tree.rootCells t (QUY1Tree.rootCell X)).card : ℝ) := by exact_mod_cast h2
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  unfold QUY1Tree.defT defBook
  rw [hm]
  have : ((X.ord.entry i).book.card : ℝ) / s ≤
      ((QUY1Tree.rootCells t (QUY1Tree.rootCell X)).card : ℝ) / s :=
    div_le_div_of_nonneg_right h2' hs'.le
  linarith

/-- **CP2-B (1.2) for the principal tree of an actual capped shell**: under the root cover,
`Δ = n − |I_root|/s ≤ q₀ n`. -/
theorem defT_le {C θ0 β'' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β'' K) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (hcap : CapFail F γ L ω j i t)
    (hkc : (F.P γ).kc ≤ 1) (hs : 0 < (F.P γ).s) (hmono : Monotone (F.P γ).a) {β' q0 : ℝ}
    (hβ : 1 ≤ ((F.P γ).β - β') * (F.P γ).a 1) (hq : 1 - β' ≤ q0)
    (hcov : RootCover (St F γ ω L j) ((runTrees F γ ω L j).ord i) i) :
    QUY1Tree.defT ((runTrees F γ ω L j).ord i) (QUY1Tree.rootCell (St F γ ω L j)) (F.P γ).s ≤
      q0 * grade F γ ω L j i := by
  have hm := (QUBxTreeRun.good_runTrees h hcap.1 L j).mord i
  exact (defT_le_defBook (St F γ ω L j) _ i hm hs hcov).trans
    (defBook_le hcap hkc hs hmono hβ hq)

end QUY1Defect
