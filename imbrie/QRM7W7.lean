import imbrie.QRM7
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2Cover
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCCertYC
import imbrie.QUY2Erase

/-! # QRM7W7 · M7 W7: the zero-span clause at `zs = zsStop₀`

Round of 2026-12-09 (second M7 round). Log: `QR_M7_log.md` §10. New file.

**§1 A ply clause with a small master cap (proved).** `budZspanR_of_fam`: if at every surviving term the copies of
class `zspan` are charged to a finite set of positions `F` of the root's actual tree, at most three copies per
position, each of grade at most the mass of its position, and the weak-stop mass of `F` is at most `W n`, then
`BudZspanR` holds as soon as `W + 6W/P₀ ≤ 4C_chq₀` (`plyFree` with master cap `X₀ = W n`, total grade `≤ 3Wn`).
At `kTg`: `W = 3q₀ = 3/20` gives `0.1533 ≤ 0.8211` (`kTg_zspan_row`).

**§2 The structural leaf (frozen).** `ZspanFamR … W`: the charging above, at `zs`, with `F` a weak-stop family
(`QUY1Sharp.Stops23`, pairwise incomparable): the d = 1 statement. At `zsStop₀` the family is the set of principal
positions `[0,0] ++ q ++ [0]` of the exposed zero-span occurrences. Paper route (log §10): the shell's principal is
`.offd (e.ord i)`, a split vertex over the record's note; a record note whose word sits at a `StopAt` position is
cut by `cutYO` (an uncut note satisfies `TL.note`'s key match, which makes `StopNoteO` true), so nothing below an
exposed zero-span node's principal is exposed, and the principal positions are pairwise incomparable.
`zspanFam_mass`: from `Stops23` and `QUY1Sharp.frontier_AT_23`, `wMass ≤ 3 defT`, so `W = 3q₀` follows from
`defT ≤ q₀ n` (`QUY1Defect.defT_le`).

**§3 Structural steps (proved).** `w7_below_split`, `w7_stopClass_split`: a weak stop at a split vertex is a weak
stop at its child (so `Dense`, which is not hereditary, still passes from `q ++ [0]` to the principal's word at
`q ++ [0, 0]`); `w7_cut_of_stop`: a note whose key sits at a `StopAt` word is cut by `cutYO`. What is not in Lean is
the TREE-LINK glue (an exposed `zsStop₀` node's principal note is uncut only if its body is not a word), the same
glue as `QRL6C.tagPF_shO`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPT2Cover QPBXTCStop

namespace QRM7

open PX.FH QPBXTC.CLEx QPBXTCCertYC QUY2Erase

/-! ## 1. Zero span from a charged weak-stop family -/

section Fam
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (k : YConsts)

/-- **The charging of the zero-span copies to weak-stop positions** (frozen shape): at every surviving term
of every capped shell, a finite set `Fs` of positions of the root's actual tree and a position for every
zero-span copy, in `Fs`, with at most three copies per position, each of grade at most the mass of its
position; and the weak-stop mass of `Fs` is at most `W n`. -/
def ZspanFamR (cls : YClassR F γ) (W : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ (Fs : Finset (List ℕ)) (pos : Fin (tagF (F := F) (γ := γ) ω τ).length → List ℕ),
          (∀ x ∈ clsSet (tagF (F := F) (γ := γ) ω τ) (effF (i := i) (t := t) k cls τ) .zspan,
            pos x ∈ Fs ∧ gr (tagF (F := F) (γ := γ) ω τ) x ≤ QUY1Tree.msub (QPBXY.rootT F γ L ω j i) (pos x)) ∧
          (∀ f ∈ Fs, ((clsSet (tagF (F := F) (γ := γ) ω τ) (effF (i := i) (t := t) k cls τ) .zspan).filter
            fun x => pos x = f).card ≤ 3) ∧
          (QUY1Tree.wMass (QPBXY.rootT F γ L ω j i) Fs : ℝ) ≤ W * grade F γ ω L j i

variable {F γ cut k}

/-- **The zero-span clause from the charging** (any classification): `W + 6W/P₀ ≤ 4C_ch q₀`. -/
theorem budZspanR_of_fam {cls : YClassR F γ} {W : ℝ} (hP : 1 ≤ k.P0) (hW0 : 0 ≤ W)
    (hW : W + 2 / k.P0 * (3 * W) ≤ 4 * k.Cch * k.q0) (h : ZspanFamR F γ cut k cls W) :
    BudZspanR F γ cut k cls := by
  intro L ω j i t hf τ hτ hne
  obtain ⟨Fs, pos, hpos, h3, hmass⟩ := h L ω j i t hf τ hτ hne
  set S := clsSet (tagF (F := F) (γ := γ) ω τ) (effF (i := i) (t := t) k cls τ) .zspan with hS
  set T := QPBXY.rootT F γ L ω j i
  set n : ℝ := grade F γ ω L j i
  have hn : 0 ≤ n := Nat.cast_nonneg _
  -- each position's mass is at most the weak-stop mass
  have hm_le : ∀ f ∈ Fs, (QUY1Tree.msub T f : ℝ) ≤ QUY1Tree.wMass T Fs := by
    intro f hf
    unfold QUY1Tree.wMass
    exact_mod_cast Finset.single_le_sum (f := fun p => QUY1Tree.msub T p) (fun _ _ => Nat.zero_le _) hf
  -- the total grade is at most three times the weak-stop mass
  have hsum : ∑ x ∈ S, (gr (tagF (F := F) (γ := γ) ω τ) x : ℝ) ≤ 3 * (W * n) := by
    have e : ∑ x ∈ S, (gr (tagF (F := F) (γ := γ) ω τ) x : ℝ) =
        ∑ f ∈ Fs, ∑ x ∈ S.filter fun x => pos x = f, (gr (tagF (F := F) (γ := γ) ω τ) x : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to (fun x hx => (hpos x hx).1) _).symm
    rw [e]
    calc ∑ f ∈ Fs, ∑ x ∈ S.filter fun x => pos x = f, (gr (tagF (F := F) (γ := γ) ω τ) x : ℝ)
        ≤ ∑ f ∈ Fs, 3 * (QUY1Tree.msub T f : ℝ) := by
          refine Finset.sum_le_sum fun f hf => ?_
          calc ∑ x ∈ S.filter fun x => pos x = f, (gr (tagF (F := F) (γ := γ) ω τ) x : ℝ)
              ≤ ∑ x ∈ S.filter fun x => pos x = f, (QUY1Tree.msub T f : ℝ) := by
                refine Finset.sum_le_sum fun x hx => ?_
                obtain ⟨hxS, hxf⟩ := Finset.mem_filter.mp hx
                have := (hpos x hxS).2
                rw [hxf] at this
                exact_mod_cast this
            _ = ((S.filter fun x => pos x = f).card : ℝ) * QUY1Tree.msub T f := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 3 * (QUY1Tree.msub T f : ℝ) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast h3 f hf) (Nat.cast_nonneg _)
      _ = 3 * (QUY1Tree.wMass T Fs : ℝ) := by
          rw [← Finset.mul_sum]; unfold QUY1Tree.wMass; push_cast; rfl
      _ ≤ 3 * (W * n) := by linarith
  refine ⟨plyFree k.P0 hP (W * n) _ _ (mul_nonneg hW0 hn)
    (fun x hx => effC_pos k _ _ _ (Finset.mem_filter.mp hx).2) (fun x hx => ?_) ?_⟩
  · have h1 := (hpos x hx).2
    have h2 := hm_le _ (hpos x hx).1
    have h1' : (gr (tagF (F := F) (γ := γ) ω τ) x : ℝ) ≤ QUY1Tree.msub T (pos x) := by exact_mod_cast h1
    linarith
  · have hP' : (0 : ℝ) ≤ 2 / k.P0 := by positivity
    have := mul_le_mul_of_nonneg_left hsum hP'
    nlinarith [mul_le_mul_of_nonneg_right hW hn]

end Fam

/-- **The row at `kTg`**: `W = 3q₀ = 3/20`: `3/20 + 6·(3/20)/270 ≤ 4C_chq₀ = 0.8211`. Also the generous
`W = 4/5`. -/
theorem kTg_zspan_row (Crec : QRPC.ConstRec) :
    (3 / 20 : ℝ) + 2 / ((QPBXY.kTg Crec).P0 : ℝ) * (3 * (3 / 20)) ≤ 4 * (QPBXY.kTg Crec).Cch * (QPBXY.kTg Crec).q0 ∧
    (4 / 5 : ℝ) + 2 / ((QPBXY.kTg Crec).P0 : ℝ) * (3 * (4 / 5)) ≤ 4 * (QPBXY.kTg Crec).Cch * (QPBXY.kTg Crec).q0 := by
  constructor <;> norm_num [QPBXY.kTg, QPBXY.kT]

/-! ## 2. The weak-stop mass of a stop family -/

/-- **`W = 3q₀` from the frontier and the defect**: a `Stops23` family at `θ = 2/3` has `wMass ≤ 3 defT`
(`QUY1Sharp.frontier_AT_23`), so `defT ≤ q₀ n` gives `wMass ≤ 3q₀ n`. -/
theorem zspanFam_mass (t : QUBxTree.AT) (ρ : ℕ → ℕ) {s : ℕ} (hs : 3 ≤ s)
    (hlen : ∀ l ∈ QUY1Tree.lpos t, (QUY1Tree.leafCells t ρ l).card ≤ s * QUY1Tree.leafMass t l)
    {Fs : Finset (List ℕ)} (hF : QUY1Sharp.Stops23 t ρ s (2 / 3) Fs) {q0 n : ℝ}
    (hΔ : QUY1Tree.defT t ρ s ≤ q0 * n) :
    (QUY1Tree.wMass t Fs : ℝ) ≤ 3 * q0 * n := by
  have h := QUY1Sharp.frontier_AT_23 t ρ hs hlen (by norm_num) le_rfl hF
  have e : (2 : ℝ) / (2 / 3) = 3 := by norm_num
  rw [e] at h
  linarith

/-! ## 3. The structural steps of d = 1 at `zsStop₀` -/

/-- **A split vertex has the leaves of its child**: `below t p = below t (p ++ [0])` when `p` is a split. -/
theorem w7_below_split {t y : QUBxTree.AT} {p : List ℕ} {b : Bool} (h : QUY1Tree.sub t p = some (.split b y)) :
    QUY1Tree.below t p = QUY1Tree.below t (p ++ [0]) := by
  have h0 : QUY1Tree.sub t (p ++ [0]) = some y := by
    rw [QUY1Tree.sub_append, h]; rfl
  rw [QUY1Tree.below_eq h, QUY1Tree.below_eq h0]
  ext l
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hr' : r ∈ (QUY1Tree.lpos y).image (List.cons 0) := hr
    obtain ⟨r', hr2, rfl⟩ := Finset.mem_image.mp hr'
    exact ⟨r', hr2, by simp⟩
  · rintro ⟨r, hr, rfl⟩
    refine ⟨0 :: r, ?_, by simp⟩
    show 0 :: r ∈ (QUY1Tree.lpos y).image (List.cons 0)
    exact Finset.mem_image_of_mem _ hr

/-- **A weak stop at a split vertex is a weak stop at its child** (all three classes read `below` only). This
is the step that `Dense` (not hereditary in general) needs: the principal `.offd (e.ord i)` of a shell is a
split vertex, so `zsStop₀`'s `StopAt (q ++ [0])` gives `StopAt (q ++ [0, 0])` at the principal's word. -/
theorem w7_stopClass_split {t y : QUBxTree.AT} {ρ : ℕ → ℕ} {s : ℕ} {θ : ℝ} {p : List ℕ} {b : Bool}
    (h : QUY1Tree.sub t p = some (.split b y)) (hs : QUY1Sharp.StopClass23 t ρ s θ p) :
    QUY1Sharp.StopClass23 t ρ s θ (p ++ [0]) := by
  unfold QUY1Sharp.StopClass23 QUY1Sharp.OneCell at hs ⊢
  rw [← w7_below_split h]
  exact hs

section Cut
variable {F : RuleFam} {γ θ : ℝ}

/-- **A note matched at a weak stop is cut** by `cutYO`: if the word at a `StopAt` position `p` carries the
key of `m` and `m`'s grade is below the root's, then `cutYO` cuts `m`. With `TL.note` (an uncut note over a word
matches the word's key at its position) this is why nothing below the principal of an exposed `zsStop₀` node is
exposed. -/
theorem w7_cut_of_stop {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    (t : ShellIx (St F γ ω L j).aIdx) {m : Note L} {p : List ℕ} {y : QUBxTree.AT}
    (hg : m.grade < grade F γ ω L j i) (hy : QUY1Tree.sub (QPBXY.rootT F γ L ω j i) p = some y)
    (hk : QPBXY.atKey y = some (QPBXY.noteKey m)) (hs : QPBXY.StopAt F γ θ L ω j i p) :
    QPBXTCLink.cutYO F γ θ L ω j i t m = true :=
  decide_eq_true (Or.inl ⟨hg, p, y, hy, hk, hs⟩)

end Cut

end QRM7
