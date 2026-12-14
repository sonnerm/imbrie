import imbrie.QPBXBitsChk
import imbrie.QUPortFlow
import imbrie.QPBXFlowBits
import imbrie.QPBXMEx
import imbrie.QPBXRunBits
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QUBxTree
import imbrie.QUY1Tree

/-! # QPBXBitsGeo · BITS-RUN, the geometric half: the reduction to site geometry (package BITS-GEO)

Round QA (2026-12-08), package **BITS-GEO**; log `QP_BITSGEO_log.md`.

`QPBXRun.BitsTreeStmt` (the frozen geometric half of BITS-RUN) is reduced here to **statements in
sites** about the connector-exposing expressions of the run, with no strengthened tree match:

* `bitsE cut e x`, `anchE cut e`: the bits and the anchor of the canonical labelings of `e` (all
  labelings have the same shadow bits, **`bitsB_toL_labelingsC`**, as `opsB_toL_labelingsC`).
* `GeoC R Λ e` (**the geometry of an expression**, intrinsic: no tree, no cut): every word sits
  under its creation note `m`; each of its colleague shells `σ` has `σ.S ≠ ∅`, `σ.S ⊆ m.ext`
  (**the link**: the window lies in the word's creation booking), `min σ.S ∈ Λ` (**the nest**: the
  anchors of the words of a scope lie in the scope's container `Λ`), at most three row windows inside
  `[min σ.S, max σ.S]`, clock `≤ m.k`, `hull σ.S ≤ R m.k`, and its principal and connectors satisfy
  `GeoC` for a container `Λ'` within distance `< R m.k` of `min σ.S`.
* **`bits_TL`** (the induction, the pattern of `QPBXRun.ops_TL`): under `TL` (structure, cut, and
  the key link `atKey = noteKey` of every uncut creation note), `WordLen B` of the tree (every word's
  creation booking is an interval of `≤ B · mass` sites, `QUPortWord.word_runTrees`) and `GeoC`,
  `bitsE cut e x ≤ phiB A B C K g b y` whenever the container is within `R b` of the cursor `x`,
  under the constant conditions `CondB` (`nbits (R b) ≤ A + B b`,
  `21 nbits (R c) + 9 nbits c + β c ≤ C + B c`, `B·g c ≤ 2^{β c}`, `K ≥ 1`).
* **`bitsTree_of_geo`**: `BitsTreeStmt` from TREE-LINK at the rule's cut, `CondB`, the root
  condition `CondRoot`, and three residuals in sites: `RootWinStmt` (root hull `≤ R (j+1)`),
  `RootOffStmt` (G4: root anchor within `R (j+1)` of `lo(key) + 1`), `GeoRunStmt` (G2 + G3 and G1 at
  nested shells: `GeoC R Λ` of the root principal, container within `R (j+1)` of the root anchor).
* §7: the constants at `F3` (`R c = 2^{ρ+c}`, `β c = c + 19`, `A = ρ+1`, `B = 31`, `C = 21ρ+40`,
  `K = 1`, `D = 3ρ`, from `B₀ ≤ 2^{13}` and `a^sh_c ≤ 2^{c+6}`), and the headline
  **`bitsRun_F3O_geo`**: `BitsRunStmtC (YRuleF3CO γ) Kb` for every `Kb ≥ 7217` from `SpineStmt`,
  `CoincStmt` and the three residuals at a scale `ρ ≤ 333`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW QPBXM QPT2Cover QPBXT QPBXTC QUBxTree QPBXRun QPT2Cat QUY1Tree

namespace QPBXBitsGeo

open QPBXTC.CLEx (toL)

variable {L : ℕ}

/-! ## 1. The bits of the labelings of an expression -/

/-- The bits of the rows of a shell tag at the cursor `c'` (`QPBXFlow.rowBits` of a shell kind). -/
def rowS (σ : SInfo L) (c' : ℤ) : ℕ :=
  (σ.wins.map fun I => nbits σ.clock + nbits (I.lo - c').natAbs + nbits (I.hi - I.lo).toNat).sum

theorem rowBits_shell (σ : SInfo L) (c : ℝ) (κ : Config L → Config L → ℝ) (n : ℕ)
    (cs : Fin n → TEx L) (c' : ℤ) : QPBXFlow.rowBits (.shell σ c κ n cs) c' = rowS σ c' := rfl

/-- **The anchor of the canonical labelings of `e`** (`QPBXW3.anch ∘ toL`). -/
def anchE (cut : Note L → Bool) : CEx L → Option ℤ
  | .tex _ => none
  | .leaf _ _ => none
  | .res .. => none
  | .pinch e => anchE cut e
  | .offd e => anchE cut e
  | .conj _ e => anchE cut e
  | .note m e => if cut m then none else anchE cut e
  | .word _ s _ _ => anchE cut s
  | .shell σ _ _ p _ _ _ => if h : (img σ.S).Nonempty then some ((img σ.S).min' h) else anchE cut p

/-- The anchor of the `k`-th colleague slot of a word at the cursor `x`. -/
def wAnch (cut : Note L → Bool) (c : ℝ) (s : CEx L) (m : ℕ) (sh : Fin m → CEx L) (k : Fin m)
    (x : ℤ) : ℤ :=
  if h : (img ((stdPlanC cut).kidSites (.word c s m sh) (k.val + 1))).Nonempty then
    (img ((stdPlanC cut).kidSites (.word c s m sh) (k.val + 1))).min' h
  else (anchE cut (sh k)).getD x

/-- **The bits of the canonical labelings of `e`** at the cursor `x` (`bitsB ∘ toL`). -/
def bitsE (cut : Note L → Bool) : CEx L → ℤ → ℕ
  | .tex _, _ => 0
  | .leaf _ _, _ => 0
  | .res .., _ => 0
  | .pinch e, x => bitsE cut e x
  | .offd e, x => bitsE cut e x
  | .conj _ e, x => bitsE cut e x
  | .note m e, x => if cut m then 0 else bitsE cut e x
  | .word c s m sh, x => bitsE cut s x +
      QPBXFlow.gapsZ x ((List.ofFn fun k : Fin m => wAnch cut c s m sh k x).insertionSort (· ≤ ·)) +
      ∑ k : Fin m, QPBXFlow.slotB (img ((stdPlanC cut).kidSites (.word c s m sh) (k.val + 1)))
        (fun _ => 0) (fun c' => bitsE cut (sh k) c') (wAnch cut c s m sh k x)
  | .shell σ _ _ p n _ cs, x =>
      QPBXFlow.slotB (img σ.S) (fun c' => 3 * rowS σ c') (fun c' => bitsE cut p c') x +
      QPBXFlow.gapsZ x ((List.ofFn fun k : Fin n => (anchE cut (cs k)).getD x).insertionSort (· ≤ ·)) +
      ∑ k : Fin n, bitsE cut (cs k) ((anchE cut (cs k)).getD x)

theorem img_empty : img (∅ : Finset (Fin L)) = ∅ := by simp [img]

/-- The seed slot of a word is unlabeled. -/
theorem kid_word0 (cut : Note L → Bool) (c : ℝ) (s : CEx L) (m : ℕ) (sh : Fin m → CEx L) :
    (stdPlanC cut).kidSites (.word c s m sh) 0 = ∅ := by
  unfold stdPlanC
  dsimp only
  split
  · rename_i h _; cases h
  · rename_i h; simp at h
  · rfl

theorem slotB_empty (rows inner : ℤ → ℕ) (c : ℤ) :
    QPBXFlow.slotB (img (∅ : Finset (Fin L))) rows inner c = rows c + inner c := by
  simp [QPBXFlow.slotB, img_empty]

/-- **Every canonical labeling of `e` has anchor `anchE cut e` and bits `bitsE cut e`.** -/
theorem bitsB_toL_labelingsC (cut : Note L → Bool) :
    ∀ e : CEx L, ∀ τ ∈ labelingsC (stdPlanC cut) e,
      QPBXW3.anch (toL τ) = anchE cut e ∧ ∀ x, QPBXFlow.bitsB (toL τ) x = bitsE cut e x
  | .tex e, a, ha => by
      simp only [labelingsC, List.mem_singleton] at ha; subst ha
      exact ⟨rfl, fun _ => rfl⟩
  | .leaf k X, a, ha => by
      simp only [labelingsC, List.mem_singleton] at ha; subst ha
      exact ⟨rfl, fun _ => rfl⟩
  | .res lg e n sh D, a, ha => by
      simp only [labelingsC, List.mem_singleton] at ha; subst ha
      exact ⟨rfl, fun _ => rfl⟩
  | .pinch e, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w, -, b, hb, rfl⟩ := ha
      obtain ⟨h1, h2⟩ := bitsB_toL_labelingsC cut e b hb
      refine ⟨?_, fun x => ?_⟩
      · simp only [toL, QPBXW3.anch, anchE, h1]
        rfl
      · show QPBXFlow.slotB (img ∅) _ _ x = _
        rw [slotB_empty]
        simp [QPBXFlow.rowBits, h2, bitsE]
  | .offd e, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w, -, b, hb, rfl⟩ := ha
      obtain ⟨h1, h2⟩ := bitsB_toL_labelingsC cut e b hb
      refine ⟨?_, fun x => ?_⟩
      · simp only [toL, QPBXW3.anch, anchE, h1]
        rfl
      · show QPBXFlow.slotB (img ∅) _ _ x = _
        rw [slotB_empty]
        simp [QPBXFlow.rowBits, h2, bitsE]
  | .conj T e, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w, -, b, hb, rfl⟩ := ha
      obtain ⟨h1, h2⟩ := bitsB_toL_labelingsC cut e b hb
      refine ⟨?_, fun x => ?_⟩
      · simp only [toL, QPBXW3.anch, anchE, h1]
        rfl
      · show QPBXFlow.slotB (img ∅) _ _ x = _
        rw [slotB_empty]
        simp [QPBXFlow.rowBits, h2, bitsE]
  | .note m e, a, ha => by
      by_cases hc : cut m = true
      · simp only [labelingsC, stdPlanC, hc, ite_true, List.mem_singleton] at ha
        subst ha
        exact ⟨by simp [toL, QPBXW3.anch, anchE, hc], fun x => by simp [toL, QPBXFlow.bitsB, bitsE, hc]⟩
      · simp only [labelingsC, stdPlanC, hc, Bool.false_eq_true, ite_false, List.mem_flatMap,
          List.mem_map] at ha
        obtain ⟨w, -, b, hb, rfl⟩ := ha
        obtain ⟨h1, h2⟩ := bitsB_toL_labelingsC cut e b hb
        refine ⟨?_, fun x => ?_⟩
        · simp only [toL, QPBXW3.anch, anchE, h1, hc]
          rfl
        · show QPBXFlow.slotB (img ∅) _ _ x = _
          rw [slotB_empty]
          simp [QPBXFlow.rowBits, h2, bitsE, hc]
  | .word c s m sh, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w0, -, a0, ha0, f, hf, rfl⟩ := ha
      obtain ⟨h01, h02⟩ := bitsB_toL_labelingsC cut s a0 ha0
      have hk : ∀ k, (f k).1.1 = (stdPlanC cut).kidSites (.word c s m sh) (k.val + 1) ∧
          QPBXW3.anch (toL (f k).2) = anchE cut (sh k) ∧
          ∀ x, QPBXFlow.bitsB (toL (f k).2) x = bitsE cut (sh k) x := by
        intro k
        have hk := QPBXT.mem_choices_iff hf k
        simp only [List.mem_flatMap, List.mem_map] at hk
        obtain ⟨w, -, b, hb, hfk⟩ := hk
        rw [← hfk]
        exact ⟨rfl, bitsB_toL_labelingsC cut (sh k) b hb⟩
      have h0 : (stdPlanC cut).kidSites (.word c s m sh) 0 = ∅ := kid_word0 cut c s m sh
      refine ⟨?_, fun x => ?_⟩
      · simp only [toL, QPBXW3.anch, anchE, h0, img_empty, Finset.not_nonempty_empty, dite_false,
          h01]
      · simp only [toL, QPBXFlow.bitsB, bitsE, h0, slotB_empty, h02, zero_add]
        have hA : ∀ k : Fin m, (if h : (img (f k).1.1).Nonempty then (img (f k).1.1).min' h
            else (QPBXW3.anch (toL (f k).2)).getD x) = wAnch cut c s m sh k x := by
          intro k
          rw [(hk k).2.1]
          unfold wAnch
          rw [(hk k).1]
        simp only [hA]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [(hk k).1]
        congr 1
        funext c'
        exact (hk k).2.2 c'
  | .shell σ c κ0 p n nums cs, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w0, -, a0, ha0, f, hf, rfl⟩ := ha
      obtain ⟨h01, h02⟩ := bitsB_toL_labelingsC cut p a0 ha0
      have hk : ∀ k, (f k).1.1 = ∅ ∧
          QPBXW3.anch (toL (f k).2) = anchE cut (cs k) ∧
          ∀ x, QPBXFlow.bitsB (toL (f k).2) x = bitsE cut (cs k) x := by
        intro k
        have hk := QPBXT.mem_choices_iff hf k
        simp only [List.mem_flatMap, List.mem_map] at hk
        obtain ⟨w, -, b, hb, hfk⟩ := hk
        rw [← hfk]
        exact ⟨rfl, bitsB_toL_labelingsC cut (cs k) b hb⟩
      have h0 : (stdPlanC cut).kidSites (.shell σ c κ0 p n nums cs) 0 = σ.S := rfl
      refine ⟨?_, fun x => ?_⟩
      · simp only [toL, QPBXW3.anch, anchE, img_empty, Finset.not_nonempty_empty, dite_false, h0,
          h01]
      · simp only [toL, QPBXFlow.bitsB, bitsE, h0, slotB_empty, zero_add, h02, rowBits_shell]
        have hA : ∀ k : Fin n, (if h : (img (f k).1.1).Nonempty then (img (f k).1.1).min' h
            else (QPBXW3.anch (toL (f k).2)).getD x) = (anchE cut (cs k)).getD x := by
          intro k
          rw [(hk k).2.1, (hk k).1, img_empty]
          simp
        simp only [hA]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [(hk k).1, slotB_empty, (hk k).2.2]
        exact zero_add _

/-! ## 2. Gaps, hulls, rows -/

theorem nbits_natAbs_le {z x : ℤ} {r : ℕ} (h : |z - x| < r) : nbits (z - x).natAbs ≤ nbits r := by
  apply QPBXFlowBits.nbits_mono
  have : ((z - x).natAbs : ℤ) = |z - x| := Int.natCast_natAbs _
  omega

/-- **Sorted gaps** from `p` inside `[p, U]`: `≤ len · β + (U − p)/2^β`. -/
theorem gapsZ_sorted (β : ℕ) : ∀ (xs : List ℤ) (p U : ℤ), (p :: xs).Pairwise (· ≤ ·) →
    (∀ z ∈ xs, z ≤ U) → p ≤ U →
      (QPBXFlow.gapsZ p xs : ℝ) ≤ xs.length * β + ((U - p : ℤ) : ℝ) / 2 ^ β
  | [], p, U, _, _, hpU => by
      have : (0 : ℝ) ≤ ((U - p : ℤ) : ℝ) / 2 ^ β := by
        apply div_nonneg _ (by positivity); exact_mod_cast (by omega : (0 : ℤ) ≤ U - p)
      simp only [QPBXFlow.gapsZ, Nat.cast_zero, List.length_nil, zero_mul, zero_add]
      exact this
  | x :: xs, p, U, hs, hU, hpU => by
      have hpx : p ≤ x := List.rel_of_pairwise_cons hs (by simp)
      have hs' : (x :: xs).Pairwise (· ≤ ·) := (List.pairwise_cons.1 hs).2
      have hxU : x ≤ U := hU x (by simp)
      have ih := gapsZ_sorted β xs x U hs' (fun z hz => hU z (List.mem_cons_of_mem _ hz)) hxU
      have h1 := QUPortFlow.nbits_le_add_div_real (x - p).natAbs β
      have hab : (((x - p).natAbs : ℕ) : ℝ) = ((x - p : ℤ) : ℝ) := by
        rw [show (x - p).natAbs = (x - p).toNat from by omega]
        have : (((x - p).toNat : ℕ) : ℤ) = x - p := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [hab] at h1
      simp only [QPBXFlow.gapsZ, Nat.cast_add, List.length_cons, Nat.cast_succ]
      have e : ((U - p : ℤ) : ℝ) = ((x - p : ℤ) : ℝ) + ((U - x : ℤ) : ℝ) := by push_cast; ring
      rw [e, add_div]
      linarith only [h1, ih]

/-- **The gaps of a word's sorted anchors** from the cursor `x`: the first gap `≤ nbits r` if
every anchor is within `r` of the cursor, the rest `≤ len · β + span/2^β` if every anchor lies in
`[lo, lo + span]`. -/
theorem gapsZ_bound (xs : List ℤ) (x lo : ℤ) (r β span : ℕ) (hr : ∀ z ∈ xs, |z - x| < r)
    (hin : ∀ z ∈ xs, lo ≤ z ∧ z ≤ lo + span) :
    (QPBXFlow.gapsZ x (xs.insertionSort (· ≤ ·)) : ℝ) ≤ nbits r + xs.length * β + (span : ℝ) / 2 ^ β := by
  have hperm : (xs.insertionSort (· ≤ ·)).Perm xs := List.perm_insertionSort _ _
  have hsorted : (xs.insertionSort (· ≤ ·)).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have hlen := hperm.length_eq
  have hsp : (0 : ℝ) ≤ (span : ℝ) / 2 ^ β := by positivity
  cases hys : xs.insertionSort (· ≤ ·) with
  | nil => simp [QPBXFlow.gapsZ]; positivity
  | cons y ys =>
    rw [hys] at hperm hsorted hlen
    have hy : y ∈ xs := hperm.mem_iff.1 (by simp)
    have h1 := nbits_natAbs_le (hr y hy)
    obtain ⟨hy1, hy2⟩ := hin y hy
    have h2 := gapsZ_sorted β ys y (lo + span) hsorted
      (fun z hz => (hin z (hperm.mem_iff.1 (List.mem_cons_of_mem _ hz))).2) hy2
    have h3 : ((lo + span - y : ℤ) : ℝ) ≤ span := by
      have : lo + span - y ≤ (span : ℤ) := by omega
      exact_mod_cast this
    have h4 : ((lo + span - y : ℤ) : ℝ) / 2 ^ β ≤ (span : ℝ) / 2 ^ β :=
      div_le_div_of_nonneg_right h3 (by positivity)
    simp only [QPBXFlow.gapsZ, Nat.cast_add]
    rw [← hlen]
    have h1' : (nbits (y - x).natAbs : ℝ) ≤ nbits r := by exact_mod_cast h1
    simp only [List.length_cons, Nat.cast_succ]
    have hb : (0 : ℝ) ≤ β := Nat.cast_nonneg _
    linarith only [hb, h1', h2, h4]

/-- A constant list has gap cost `0`. -/
theorem gapsZ_const (a : ℤ) : ∀ n : ℕ, QPBXFlow.gapsZ a (List.replicate n a) = 0
  | 0 => rfl
  | n + 1 => by
      simp only [List.replicate_succ, QPBXFlow.gapsZ, sub_self, Int.natAbs_zero]
      rw [gapsZ_const a n]
      simp [nbits]

theorem gapsZ_sort_const (a : ℤ) (n : ℕ) (f : Fin n → ℤ) (hf : ∀ k, f k = a) :
    QPBXFlow.gapsZ a ((List.ofFn f).insertionSort (· ≤ ·)) = 0 := by
  have hperm : ((List.ofFn f).insertionSort (· ≤ ·)).Perm (List.ofFn f) := List.perm_insertionSort _ _
  have hrep : List.ofFn f = List.replicate n a := by
    apply List.eq_replicate_iff.2
    refine ⟨by simp, fun b hb => ?_⟩
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hb
    exact hf k
  rw [hrep] at hperm
  have : (List.replicate n a).insertionSort (· ≤ ·) = List.replicate n a := by
    rw [hrep] at *
    exact List.eq_replicate_iff.2 ⟨by rw [hperm.length_eq, List.length_replicate],
      fun b hb => List.eq_of_mem_replicate (hperm.mem_iff.1 hb)⟩
  rw [hrep, this, gapsZ_const]

/-- The least and largest site of a label set (as integers; `0` if empty). -/
def smin (S : Finset (Fin L)) : ℤ := if h : (img S).Nonempty then (img S).min' h else 0
def smax (S : Finset (Fin L)) : ℤ := if h : (img S).Nonempty then (img S).max' h else 0

theorem mem_img' {S : Finset (Fin L)} {x : ℤ} : x ∈ img S ↔ ∃ s ∈ S, ((s : ℕ) : ℤ) = x := by
  simp [img]

theorem img_nonempty {S : Finset (Fin L)} (h : S.Nonempty) : (img S).Nonempty := by
  obtain ⟨s, hs⟩ := h
  exact ⟨((s : ℕ) : ℤ), mem_img'.2 ⟨s, hs, rfl⟩⟩

theorem dite_pos' {p : Prop} [Decidable p] {α : Sort*} (h : p) (a : p → α) (b : ¬ p → α) :
    dite p a b = a h := by simp [h]

theorem smin_eq {S : Finset (Fin L)} (h : S.Nonempty) :
    smin S = (img S).min' (img_nonempty h) := by
  unfold smin; rw [dite_pos' (img_nonempty h)]

theorem smax_eq {S : Finset (Fin L)} (h : S.Nonempty) :
    smax S = (img S).max' (img_nonempty h) := by
  unfold smax; rw [dite_pos' (img_nonempty h)]

theorem smin_mem {S : Finset (Fin L)} (h : S.Nonempty) : smin S ∈ img S := by
  rw [smin_eq h]; exact Finset.min'_mem _ _

theorem hullLen_eq {S : Finset (Fin L)} (h : S.Nonempty) :
    (QPBXFlow.hullLen (img S) : ℤ) = smax S - smin S + 1 := by
  unfold QPBXFlow.hullLen
  rw [smax_eq h, smin_eq h, dite_pos' (img_nonempty h)]
  have := Finset.min'_le_max' (img S) (img_nonempty h)
  push_cast
  rw [Int.toNat_of_nonneg (by omega)]

/-- **The row and slot bits of a shell** at its own anchor: `≤ 21 nbits(hull) + 9 nbits(clock)`. -/
theorem shell_rows_le (σ : SInfo L) (hne : σ.S.Nonempty) (hw : σ.wins.length ≤ 3)
    (hin : ∀ I ∈ σ.wins, smin σ.S ≤ I.lo ∧ I.hi ≤ smax σ.S) {k H : ℕ} (hk : σ.clock ≤ k)
    (hH : QPBXFlow.hullLen (img σ.S) ≤ H) :
    3 * nbits ((smin σ.S - smin σ.S).natAbs + QPBXFlow.hullLen (img σ.S)) + 3 * rowS σ (smin σ.S) ≤
      21 * nbits H + 9 * nbits k := by
  have hhull := hullLen_eq hne
  have h0 : 3 * nbits ((smin σ.S - smin σ.S).natAbs + QPBXFlow.hullLen (img σ.S)) ≤ 3 * nbits H := by
    simp only [sub_self, Int.natAbs_zero, zero_add]
    exact Nat.mul_le_mul_left _ (QPBXFlowBits.nbits_mono hH)
  have hrow : ∀ I ∈ σ.wins, nbits σ.clock + nbits (I.lo - smin σ.S).natAbs +
      nbits (I.hi - I.lo).toNat ≤ nbits k + 2 * nbits H := by
    intro I hI
    obtain ⟨h1, h2⟩ := hin I hI
    have hI' := I.le
    have e1 : nbits (I.lo - smin σ.S).natAbs ≤ nbits H := by
      apply QPBXFlowBits.nbits_mono
      have : ((I.lo - smin σ.S).natAbs : ℤ) = I.lo - smin σ.S := Int.natAbs_of_nonneg (by omega)
      have : ((QPBXFlow.hullLen (img σ.S) : ℕ) : ℤ) ≤ H := by exact_mod_cast hH
      omega
    have e2 : nbits (I.hi - I.lo).toNat ≤ nbits H := by
      apply QPBXFlowBits.nbits_mono
      have : ((QPBXFlow.hullLen (img σ.S) : ℕ) : ℤ) ≤ H := by exact_mod_cast hH
      omega
    have e3 := QPBXFlowBits.nbits_mono hk
    omega
  have hsum : rowS σ (smin σ.S) ≤ σ.wins.length * (nbits k + 2 * nbits H) := by
    unfold rowS
    have := List.sum_le_length_nsmul (σ.wins.map fun I => nbits σ.clock +
      nbits (I.lo - smin σ.S).natAbs + nbits (I.hi - I.lo).toNat) (nbits k + 2 * nbits H)
      (fun x hx => by
        obtain ⟨I, hI, rfl⟩ := List.mem_map.1 hx
        exact hrow I hI)
    simpa using this
  have : σ.wins.length * (nbits k + 2 * nbits H) ≤ 3 * (nbits k + 2 * nbits H) :=
    Nat.mul_le_mul_right _ hw
  omega

/-- `phiB` is nonnegative. -/
theorem phiB_nonneg {A B C K : ℝ} {g : ℕ → ℕ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∀ (b : ℕ) (t : AT), 0 ≤ phiB A B C K g b t
  | _, .leaf .. => le_rfl
  | b, .word c _ _ _ y gs => by
      have h1 := phiB_nonneg (g := g) hA hB hC hK b y
      have h2 := phiB_nonneg (g := g) hA hB hC hK c gs
      simp only [phiB]
      have : 0 ≤ K * ((y.mass + gs.mass : ℕ) : ℝ) / (g c : ℝ) := by positivity
      have : 0 ≤ B * (b : ℝ) := by positivity
      linarith
  | _, .gnil => le_rfl
  | b, .gcons _ _ _ p cs r => by
      have := phiB_nonneg (g := g) hA hB hC hK b p
      have := phiB_nonneg (g := g) hA hB hC hK b cs
      have := phiB_nonneg (g := g) hA hB hC hK b r
      have : 0 ≤ B * (b : ℝ) := by positivity
      simp only [phiB]; linarith
  | _, .cnil => le_rfl
  | b, .ccons y r => by
      have := phiB_nonneg (g := g) hA hB hC hK b y
      have := phiB_nonneg (g := g) hA hB hC hK b r
      simp only [phiB]; linarith
  | b, .split _ y => by simpa [phiB] using phiB_nonneg (g := g) hA hB hC hK b y

/-! ## 3. The geometry of an expression -/

/-- **The shape facts of a colleague shell** of a word of clock `k`: nonempty label set, at most
three row windows inside `[min S, max S]`, clock `≤ k`, hull `≤ R k`. -/
structure ShOK (R : ℕ → ℕ) (k : ℕ) (σ : SInfo L) : Prop where
  ne : σ.S.Nonempty
  wins : σ.wins.length ≤ 3
  rows : ∀ I ∈ σ.wins, smin σ.S ≤ I.lo ∧ I.hi ≤ smax σ.S
  clock : σ.clock ≤ k
  hull : QPBXFlow.hullLen (img σ.S) ≤ R k

mutual
/-- **The geometry of an expression** with container `Λ` (all colleague anchors of the words of its
seed chain lie in `Λ`), intrinsic (no tree, no cut). -/
inductive GeoC (R : ℕ → ℕ) : Finset ℤ → CEx L → Prop
  | tex {Λ : Finset ℤ} {e : TEx L} : GeoC R Λ (.tex e)
  | leaf {Λ : Finset ℤ} {k : LeafKind} {X : Op L} : GeoC R Λ (.leaf k X)
  | res {Λ : Finset ℤ} {lg : Bool} {e : CEx L} {n : ℕ} {sh : Fin n → CEx L} {D : Op L} :
      GeoC R Λ (.res lg e n sh D)
  | pinch {Λ : Finset ℤ} {e : CEx L} : GeoC R Λ e → GeoC R Λ (.pinch e)
  | offd {Λ : Finset ℤ} {e : CEx L} : GeoC R Λ e → GeoC R Λ (.offd e)
  | conj {Λ : Finset ℤ} {T : Op L} {e : CEx L} : GeoC R Λ e → GeoC R Λ (.conj T e)
  | note {Λ : Finset ℤ} {m : Note L} {e : CEx L} : GeoC R Λ e → GeoC R Λ (.note m e)
  | word {Λ : Finset ℤ} {m : Note L} {c : ℝ} {s : CEx L} {n : ℕ} {sh : Fin n → CEx L} :
      GeoC R Λ s → GeoCG R m Λ (List.ofFn sh) → GeoC R Λ (.note m (.word c s n sh))
/-- The colleagues of a word under its creation note `m`. -/
inductive GeoCG (R : ℕ → ℕ) : Note L → Finset ℤ → List (CEx L) → Prop
  | nil {m : Note L} {Λ : Finset ℤ} : GeoCG R m Λ []
  | cons {m : Note L} {Λ : Finset ℤ} {σ : SInfo L} {c : ℝ} {κ0 : Config L → Config L → ℝ}
      {prin : CEx L} {n : ℕ} {nums : Fin n → NumD L} {cs : Fin n → CEx L} {rest : List (CEx L)}
      (Λ' : Finset ℤ) :
      ShOK R m.k σ → σ.S ⊆ m.ext → smin σ.S ∈ Λ → (∀ z ∈ Λ', |z - smin σ.S| < R m.k) →
      GeoC R Λ' prin → GeoCC R Λ' (List.ofFn cs) → GeoCG R m Λ rest →
      GeoCG R m Λ (.shell σ c κ0 prin n nums cs :: rest)
/-- The connectors of a colleague. -/
inductive GeoCC (R : ℕ → ℕ) : Finset ℤ → List (CEx L) → Prop
  | nil {Λ : Finset ℤ} : GeoCC R Λ []
  | cons {Λ : Finset ℤ} {e : CEx L} {rest : List (CEx L)} :
      GeoC R Λ e → GeoCC R Λ rest → GeoCC R Λ (e :: rest)
end

/-! ## 4. The exposed region -/

section Region
variable {t : AT} {cut : Note L → Bool} {Cls : List ℕ → Prop}

theorem not_TL_ref {p : List ℕ} {X : Op L} : ¬ TL t cut Cls p (.leaf .ref X) := by
  intro h; cases h

/-- A word of the exposed region has unlabeled colleague slots (its seed is not a `ref` leaf). -/
theorem kid_word_succ {p : List ℕ} {c : ℝ} {s : CEx L} {m : ℕ} {sh : Fin m → CEx L}
    (hs : TL t cut Cls p s) (k : ℕ) : (stdPlanC cut).kidSites (.word c s m sh) (k + 1) = ∅ := by
  unfold stdPlanC
  dsimp only
  split
  · rename_i h _; cases h
  · rename_i h1 h2
    cases h1
    exact absurd hs not_TL_ref
  · rfl

/-- **The exposed region has no anchor** (no exposed shell outside colleague lists). -/
theorem anchE_TL : ∀ {p : List ℕ} {e : CEx L}, TL t cut Cls p e → anchE cut e = none
  | _, _, .noteCut hc _ => by simp [anchE, hc]
  | _, _, .note hc h _ => by simp [anchE, hc, anchE_TL h]
  | _, _, .conj h => by simp [anchE, anchE_TL h]
  | _, _, .start _ => rfl
  | _, _, .table _ => rfl
  | _, _, .res _ => rfl
  | _, _, .pinch _ h => by simp [anchE, anchE_TL h]
  | _, _, .offd _ h => by simp [anchE, anchE_TL h]
  | _, _, .crowd _ hc => by simp [anchE, hc]
  | _, _, .word _ h _ => by simp [anchE, anchE_TL h]

/-- The connectors of a colleague have no anchor. -/
theorem anchE_TLC_mem : ∀ {p : List ℕ} {l : List (CEx L)}, TLC t cut Cls p l →
    ∀ e ∈ l, anchE cut e = none
  | _, _, .nil _, e, he => by simp at he
  | _, _, .cons _ h hr, e, he => by
      rcases List.mem_cons.1 he with rfl | he
      · exact anchE_TL h
      · exact anchE_TLC_mem hr e he

end Region

/-- The anchors of the colleagues of a word lie in `Λ` and in the creation booking. -/
theorem geoCG_mem {R : ℕ → ℕ} {cut : Note L → Bool} {m : Note L} {Λ : Finset ℤ} :
    ∀ {l : List (CEx L)}, GeoCG R m Λ l → ∀ e ∈ l, ∃ σ : SInfo L, σ.S.Nonempty ∧ σ.S ⊆ m.ext ∧
      smin σ.S ∈ Λ ∧ anchE cut e = some (smin σ.S)
  | _, .nil, e, he => by simp at he
  | _, .cons (σ := σ) _ hsh hext hΛ _ _ _ hr, e, he => by
      rcases List.mem_cons.1 he with rfl | he
      · refine ⟨σ, hsh.ne, hext, hΛ, ?_⟩
        simp only [anchE, smin_eq hsh.ne, dite_pos' (img_nonempty hsh.ne)]
      · exact geoCG_mem hr e he

/-- Inversion of `GeoC` at a note: a generic note, or a creation note over a word. -/
theorem geoC_note_inv {R : ℕ → ℕ} {Λ : Finset ℤ} {m : Note L} {e : CEx L}
    (h : GeoC R Λ (.note m e)) : GeoC R Λ e ∨ ∃ (c : ℝ) (s : CEx L) (n : ℕ) (sh : Fin n → CEx L),
      e = .word c s n sh ∧ GeoC R Λ s ∧ GeoCG R m Λ (List.ofFn sh) := by
  cases h with
  | note h => exact Or.inl h
  | word hs hc => exact Or.inr ⟨_, _, _, _, rfl, hs, hc⟩

/-! ## 5. The induction -/

/-- **The constant conditions** of the reduction: the first gap of a word in a scope of clock `b`
costs `≤ A + B b` (`nbits (R b)`); a colleague of a word of clock `c` costs `≤ C + B c` (its slot and
rows `21 nbits (R c) + 9 nbits c`, its share `β c` of the sorted gaps); the concave rest of the
gaps is `≤ K M/g c` when `B_w g c ≤ 2^{β c}` (`B_w`: the word-booking constant of `WordLen`). -/
structure CondB (R β : ℕ → ℕ) (Bw : ℝ) (g : ℕ → ℕ) (A B C K : ℝ) : Prop where
  hA : 0 ≤ A
  hB : 0 ≤ B
  hC : 0 ≤ C
  hK : 1 ≤ K
  hg : ∀ c, 1 ≤ g c
  first : ∀ b, (nbits (R b) : ℝ) ≤ A + B * b
  node : ∀ c, ((21 * nbits (R c) + 9 * nbits c + β c : ℕ) : ℝ) ≤ C + B * c
  wexp : ∀ c, Bw * g c ≤ 2 ^ β c

theorem mem_natSites {S : Finset (Fin L)} {s : Fin L} (h : s ∈ S) : (s : ℕ) ∈ QPBXY.natSites S := by
  simp [QPBXY.natSites]; exact ⟨s, h, rfl⟩

/-- The sites of a nonempty interval of naturals lie in `[min, min + card]`. -/
theorem le_min_add_card {iv : Finset ℕ} (hI : QUPortLen.IvN iv) (hne : iv.Nonempty) {y : ℕ}
    (hy : y ∈ iv) : iv.min' hne ≤ y ∧ y ≤ iv.min' hne + iv.card := by
  refine ⟨iv.min'_le y hy, ?_⟩
  have hsup : Finset.Icc (iv.min' hne) (iv.max' hne) ⊆ iv := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hx
    exact hI _ (iv.min'_mem hne) _ (iv.max'_mem hne) x h1 h2
  have hc2 := Finset.card_le_card hsup
  rw [Nat.card_Icc] at hc2
  have := iv.le_max' y hy
  omega

section Ind
variable {R β : ℕ → ℕ} {Bw : ℝ} {g : ℕ → ℕ} {A B C K : ℝ} (hc : CondB R β Bw g A B C K)
  {t : AT} {cut : Note L → Bool} {Cls : List ℕ → Prop}
include hc

set_option linter.unusedSectionVars false in
mutual
/-- **BITS against the tree** (the pattern of `QPBXRun.ops_TL`): the bits of the exposed region of
`e` at `p` from the cursor `x` are at most the BITS budget of the subtree at the scope clock `b`,
when the container of `e` is within `R b` of the cursor. -/
theorem bits_TL : ∀ {p : List ℕ} {e : CEx L}, TL t cut Cls p e → ∀ {y : AT}, sub t p = some y →
    QUPortWord.WordLen Bw y → ∀ {Λ : Finset ℤ} {x : ℤ} {b : ℕ}, GeoC R Λ e →
      (∀ z ∈ Λ, |z - x| < R b) → (bitsE cut e x : ℝ) ≤ phiB A B C K g b y
  | _, _, .noteCut hcut _, y, _, _, _, _, b, _, _ => by
      simp only [bitsE, hcut, ite_true, Nat.cast_zero]
      exact phiB_nonneg hc.hA hc.hB hc.hC (by linarith [hc.hK]) b y
  | p, .note m e, .note hcut h hkey, y, hy, hW, Λ, x, b, hG, hΛ => by
      have hb : bitsE cut (.note m e) x = bitsE cut e x := by
        simp only [bitsE, hcut, Bool.false_eq_true, ite_false]
      rw [hb]
      rcases geoC_note_inv hG with hG' | ⟨c, s, n, sh, he, hGs, hGc⟩
      · exact bits_TL h hy hW hG' hΛ
      · rw [he]
        exact bits_TLW h he (hkey (by rw [he]; trivial)) hy hW hGs hGc hΛ
  | _, _, .conj h, y, hy, hW, Λ, x, b, hG, hΛ => by
      cases hG with
      | conj hG' => simpa [bitsE] using bits_TL h hy hW hG' hΛ
  | _, _, .start _, y, _, _, _, _, b, _, _ => by
      simp only [bitsE, Nat.cast_zero]
      exact phiB_nonneg hc.hA hc.hB hc.hC (by linarith [hc.hK]) b y
  | _, _, .table _, y, _, _, _, _, b, _, _ => by
      simp only [bitsE, Nat.cast_zero]
      exact phiB_nonneg hc.hA hc.hB hc.hC (by linarith [hc.hK]) b y
  | _, _, .res _, y, _, _, _, _, b, _, _ => by
      simp only [bitsE, Nat.cast_zero]
      exact phiB_nonneg hc.hA hc.hB hc.hC (by linarith [hc.hK]) b y
  | _, _, .pinch hs h, y, hy, hW, Λ, x, b, hG, hΛ => by
      rw [hs] at hy
      cases hy
      cases hG with
      | pinch hG' => simpa [bitsE, phiB] using bits_TL h (QPBXTCSel.sub_child hs 0) hW hG' hΛ
  | _, _, .offd hs h, y, hy, hW, Λ, x, b, hG, hΛ => by
      rw [hs] at hy
      cases hy
      cases hG with
      | offd hG' => simpa [bitsE, phiB] using bits_TL h (QPBXTCSel.sub_child hs 0) hW hG' hΛ
  | _, _, .crowd _ hcut, y, _, _, _, _, b, _, _ => by
      simp only [bitsE, hcut, ite_true, Nat.cast_zero]
      exact phiB_nonneg hc.hA hc.hB hc.hC (by linarith [hc.hK]) b y
  | _, _, .word _ _ _, _, _, _, _, _, _, hG, _ => by cases hG
/-- **A word under its uncut creation note `m`**: first gap, sorted gaps, colleagues. -/
theorem bits_TLW : ∀ {p : List ℕ} {e : CEx L}, TL t cut Cls p e →
    ∀ {c : ℝ} {s : CEx L} {n : ℕ} {sh : Fin n → CEx L}, e = .word c s n sh → ∀ {m : Note L},
    (∃ y, sub t p = some y ∧ QPBXY.atKey y = some (QPBXY.noteKey m)) → ∀ {y : AT},
    sub t p = some y → QUPortWord.WordLen Bw y → ∀ {Λ : Finset ℤ} {x : ℤ} {b : ℕ}, GeoC R Λ s →
      GeoCG R m Λ (List.ofFn sh) → (∀ z ∈ Λ, |z - x| < R b) →
        (bitsE cut (.word c s n sh) x : ℝ) ≤ phiB A B C K g b y
  | _, _, .noteCut .., _, _, _, _, heq, _, _, _, _, _, _, _, _, _, _, _ => by cases heq
  | _, _, .note .., _, _, _, _, heq, _, _, _, _, _, _, _, _, _, _, _ => by cases heq
  | _, _, .conj .., _, _, _, _, heq, _, _, _, _, _, _, _, _, _, _, _ => by cases heq
  | _, _, .start .., _, _, _, _, heq, _, _, _, _, _, _, _, _, _, _, _ => by cases heq
  | _, _, .table .., _, _, _, _, heq, _, _, _, _, _, _, _, _, _, _, _ => by cases heq
  | _, _, .res .., _, _, _, _, heq, _, _, _, _, _, _, _, _, _, _, _ => by cases heq
  | _, _, .pinch .., _, _, _, _, heq, _, _, _, _, _, _, _, _, _, _, _ => by cases heq
  | _, _, .offd .., _, _, _, _, heq, _, _, _, _, _, _, _, _, _, _, _ => by cases heq
  | _, _, .crowd .., _, _, _, _, heq, _, _, _, _, _, _, _, _, _, _, _ => by cases heq
  | p, _, .word (c := c) (s := s) (m := n) (sh := sh) hs' hseed hcols, _, _, _, _, heq, m, hkey, y,
      hy, hW, Λ, x, b, hGs, hGc, hΛ => by
          cases heq
          rename_i c' sk iv x0 ys gs
          rw [hs'] at hy
          cases hy
          obtain ⟨y', hy', hk⟩ := hkey
          rw [hs'] at hy'
          cases hy'
          simp only [QPBXY.atKey, QPBXY.noteKey, Option.some.injEq, Prod.mk.injEq] at hk
          obtain ⟨hck, hM, hiv⟩ := hk
          obtain ⟨⟨hI, hne, hcard⟩, hWs, hWg⟩ := hW
          -- the seed and the colleagues
          have hsub0 : sub t (p ++ [0]) = some ys := QPBXTCSel.sub_child hs' 0
          have hsub1 : sub t (p ++ [1]) = some gs := QPBXTCSel.sub_child hs' 1
          have h1 : (bitsE cut s x : ℝ) ≤ phiB A B C K g b ys := bits_TL hseed hsub0 hWs hGs hΛ
          have h2 : ((List.ofFn sh).map fun e => (bitsE cut e ((anchE cut e).getD x) : ℝ) +
              β m.k).sum ≤ phiB A B C K g m.k gs := bits_TLG hcols hsub1 hWg hGc x
          rw [← hck] at h2
          -- the slots
          have hwA : ∀ k : Fin n, wAnch cut c s n sh k x = (anchE cut (sh k)).getD x := by
            intro k
            unfold wAnch
            rw [kid_word_succ hseed k.val, img_empty]
            simp
          have hslot : ∀ k : Fin n, QPBXFlow.slotB
              (img ((stdPlanC cut).kidSites (.word c s n sh) (k.val + 1))) (fun _ => 0)
              (fun c' => bitsE cut (sh k) c') (wAnch cut c s n sh k x) =
                bitsE cut (sh k) ((anchE cut (sh k)).getD x) := by
            intro k
            rw [kid_word_succ hseed k.val, slotB_empty, hwA]
            exact zero_add _
          -- the gaps
          set M : ℕ := ys.mass + gs.mass with hMdef
          have hgap := gapsZ_bound (List.ofFn fun k : Fin n => (anchE cut (sh k)).getD x) x
            ((iv.min' hne : ℕ) : ℤ) (R b) (β c') iv.card
            (fun z hz => by
              obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hz
              obtain ⟨σ, -, -, hσΛ, hσa⟩ :=
                geoCG_mem (cut := cut) hGc (sh k) (List.mem_ofFn.2 ⟨k, rfl⟩)
              rw [hσa]
              exact hΛ _ hσΛ)
            (fun z hz => by
              obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hz
              obtain ⟨σ, hσne, hσext, -, hσa⟩ :=
                geoCG_mem (cut := cut) hGc (sh k) (List.mem_ofFn.2 ⟨k, rfl⟩)
              rw [hσa]
              obtain ⟨s0, hs0, hs0e⟩ := mem_img'.1 (smin_mem hσne)
              simp only [Option.getD_some]
              rw [← hs0e]
              have hiv' : (s0 : ℕ) ∈ iv := by rw [hiv]; exact mem_natSites (hσext hs0)
              obtain ⟨e1, e2⟩ := le_min_add_card hI hne hiv'
              constructor <;> omega)
          rw [List.length_ofFn] at hgap
          have hgc : (0 : ℝ) < g c' := by exact_mod_cast hc.hg c'
          have hMn : (0 : ℝ) ≤ M := Nat.cast_nonneg _
          have hpow : (0 : ℝ) < 2 ^ β c' := by positivity
          have hrest : (iv.card : ℝ) / 2 ^ β c' ≤ K * (M : ℝ) / g c' := by
            rw [div_le_div_iff₀ hpow hgc]
            calc
              (iv.card : ℝ) * g c' ≤ Bw * M * g c' := mul_le_mul_of_nonneg_right hcard hgc.le
              _ = M * (Bw * g c') := by rw [mul_comm Bw, mul_assoc]
              _ ≤ M * 2 ^ β c' := mul_le_mul_of_nonneg_left (hc.wexp c') hMn
              _ ≤ K * M * 2 ^ β c' :=
                mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hMn hc.hK) hpow.le
          -- assembly
          have hsum : (∑ k : Fin n, QPBXFlow.slotB
              (img ((stdPlanC cut).kidSites (.word c s n sh) (k.val + 1))) (fun _ => 0)
              (fun c' => bitsE cut (sh k) c') (wAnch cut c s n sh k x) : ℕ) =
                ∑ k : Fin n, bitsE cut (sh k) ((anchE cut (sh k)).getD x) :=
            Finset.sum_congr rfl fun k _ => hslot k
          have hlist : (((List.ofFn sh).map fun e => (bitsE cut e ((anchE cut e).getD x) : ℝ) +
              β c').sum) = (∑ k : Fin n, (bitsE cut (sh k) ((anchE cut (sh k)).getD x) : ℝ)) +
                n * β c' := by
            rw [List.map_ofFn, List.sum_ofFn]
            simp only [Function.comp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
          have hfA : (List.ofFn fun k : Fin n => wAnch cut c s n sh k x) =
              List.ofFn fun k : Fin n => (anchE cut (sh k)).getD x := by
            congr 1; funext k; exact hwA k
          have hR := hc.first b
          simp only [bitsE, phiB, hfA]
          rw [hsum]
          push_cast
          rw [hlist] at h2
          have hM' : (M : ℝ) = (ys.mass : ℝ) + gs.mass := by rw [hMdef]; push_cast; ring
          rw [hM'] at hrest
          linarith
/-- The colleagues of a word of clock `m.k`, each placed at its own anchor, with its share `β` of
the sorted gaps. -/
theorem bits_TLG : ∀ {p : List ℕ} {l : List (CEx L)}, TLG t cut Cls p l → ∀ {y : AT},
    sub t p = some y → QUPortWord.WordLen Bw y → ∀ {m : Note L} {Λ : Finset ℤ}, GeoCG R m Λ l →
      ∀ x : ℤ, ((l.map fun e => (bitsE cut e ((anchE cut e).getD x) : ℝ) + β m.k).sum) ≤
        phiB A B C K g m.k y
  | _, _, .nil hs, y, hy, _, _, _, _, _ => by
      rw [hs] at hy; cases hy; simp [phiB]
  | _, _, .cons (σ := σ) (c := c0) (κ0 := κ0) (n := n0) (nums := nums) (cs := cs) (prin := prin)
      hs hprin hconns hrest, y, hy, hW, m, Λ, hG, x => by
      rw [hs] at hy
      cases hy
      obtain ⟨hWp, hWc, hWr⟩ := hW
      cases hG with
      | cons Λ' hsh hext hΛ hΛ' hGp hGc hGr =>
        have hne := hsh.ne
        have h1 := bits_TL hprin (QPBXTCSel.sub_child hs 0) hWp hGp hΛ'
        have h2 := bits_TLC hconns (QPBXTCSel.sub_child hs 1) hWc hGc hΛ'
        have h3 := bits_TLG hrest (QPBXTCSel.sub_child hs 2) hWr hGr x
        have hnone : ∀ k, anchE cut (cs k) = none := fun k =>
          anchE_TLC_mem hconns (cs k) (List.mem_ofFn.2 ⟨k, rfl⟩)
        have ha : (anchE cut (.shell σ c0 κ0 prin n0 nums cs)).getD x = smin σ.S := by
          simp only [anchE, smin_eq hne, dite_pos' (img_nonempty hne), Option.getD_some]
        have hrows := shell_rows_le σ hne hsh.wins hsh.rows hsh.clock hsh.hull
        have hnode := hc.node m.k
        have hconn : (∑ k, bitsE cut (cs k) ((anchE cut (cs k)).getD (smin σ.S)) : ℕ) =
            ((List.ofFn cs).map fun e => bitsE cut e (smin σ.S)).sum := by
          rw [List.map_ofFn, List.sum_ofFn]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [hnone k]
        have hgz : QPBXFlow.gapsZ (smin σ.S) ((List.ofFn fun k => (anchE cut (cs k)).getD
            (smin σ.S)).insertionSort (· ≤ ·)) = 0 :=
          gapsZ_sort_const _ _ _ fun k => by simp [hnone k]
        have hslot : QPBXFlow.slotB (img σ.S) (fun c' => 3 * rowS σ c') (fun c' => bitsE cut prin c')
            (smin σ.S) = 3 * nbits ((smin σ.S - smin σ.S).natAbs + QPBXFlow.hullLen (img σ.S)) +
              3 * rowS σ (smin σ.S) + bitsE cut prin (smin σ.S) := by
          unfold QPBXFlow.slotB
          rw [dite_pos' (img_nonempty hne), ← smin_eq hne]
        have hcast : (((List.ofFn cs).map fun e => bitsE cut e (smin σ.S)).sum : ℝ) =
            (((List.ofFn cs).map fun e => (bitsE cut e (smin σ.S) : ℝ)).sum) := by
          rw [Nat.cast_list_sum, List.map_map]; rfl
        simp only [List.map_cons, List.sum_cons, phiB]
        rw [ha]
        simp only [bitsE]
        rw [hslot, hgz, hconn]
        have hrows' : ((3 * nbits ((smin σ.S - smin σ.S).natAbs + QPBXFlow.hullLen (img σ.S)) +
            3 * rowS σ (smin σ.S) : ℕ) : ℝ) ≤ ((21 * nbits (R m.k) + 9 * nbits m.k : ℕ) : ℝ) := by
          exact_mod_cast hrows
        push_cast at hrows' hnode h2 ⊢
        rw [← hcast] at h2
        push_cast at h2
        linarith
/-- The connectors of a colleague, at the colleague's anchor. -/
theorem bits_TLC : ∀ {p : List ℕ} {l : List (CEx L)}, TLC t cut Cls p l → ∀ {y : AT},
    sub t p = some y → QUPortWord.WordLen Bw y → ∀ {Λ : Finset ℤ} {x : ℤ} {b : ℕ}, GeoCC R Λ l →
      (∀ z ∈ Λ, |z - x| < R b) → ((l.map fun e => (bitsE cut e x : ℝ)).sum) ≤ phiB A B C K g b y
  | _, _, .nil hs, y, hy, _, _, _, _, _, _ => by
      rw [hs] at hy; cases hy; simp [phiB]
  | _, _, .cons hs h hrest, y, hy, hW, Λ, x, b, hG, hΛ => by
      rw [hs] at hy
      cases hy
      cases hG with
      | cons hGe hGr =>
        have h1 := bits_TL h (QPBXTCSel.sub_child hs 0) hW.1 hGe hΛ
        have h2 := bits_TLC hrest (QPBXTCSel.sub_child hs 1) hW.2 hGr hΛ
        simp only [List.map_cons, List.sum_cons, phiB]
        linarith
end

end Ind

/-! ## 6. The root -/

/-- **The bits of a root-shaped shell** (opaque connectors) at the cursor `x`: its slot from `x`,
its rows, and the principal's bits from the shell's own anchor. -/
theorem bitsE_root (cut : Note L → Bool) (σ : SInfo L) (hne : σ.S.Nonempty) (c : ℝ)
    (κ0 : Config L → Config L → ℝ) (e0 : CEx L) (n : ℕ) (nums : Fin n → NumD L)
    (cs : Fin n → TEx L) (x : ℤ) :
    bitsE cut (.shell σ c κ0 (.offd e0) n nums (fun k => .tex (cs k))) x =
      3 * nbits ((smin σ.S - x).natAbs + QPBXFlow.hullLen (img σ.S)) + 3 * rowS σ (smin σ.S) +
        bitsE cut e0 (smin σ.S) := by
  have hgz : QPBXFlow.gapsZ x ((List.ofFn fun k : Fin n =>
      (anchE cut (CEx.tex (cs k))).getD x).insertionSort (· ≤ ·)) = 0 :=
    gapsZ_sort_const _ _ _ fun k => rfl
  simp only [bitsE]
  rw [hgz]
  unfold QPBXFlow.slotB
  rw [dite_pos' (img_nonempty hne), ← smin_eq hne]
  simp

/-- The root's slot and rows: `≤ 3 nbits (2 R) + 21 nbits R + 9 nbits k` when its anchor is within
`R` of the cursor. -/
theorem root_rows_le (σ : SInfo L) {R k : ℕ} (hsh : ShOK (fun _ => R) k σ) {x : ℤ}
    (hx : |smin σ.S - x| < R) :
    3 * nbits ((smin σ.S - x).natAbs + QPBXFlow.hullLen (img σ.S)) + 3 * rowS σ (smin σ.S) ≤
      3 * nbits (2 * R) + 21 * nbits R + 9 * nbits k := by
  have h1 := shell_rows_le σ hsh.ne hsh.wins hsh.rows hsh.clock hsh.hull
  have h2 : nbits ((smin σ.S - x).natAbs + QPBXFlow.hullLen (img σ.S)) ≤ nbits (2 * R) := by
    apply QPBXFlowBits.nbits_mono
    have : ((smin σ.S - x).natAbs : ℤ) = |smin σ.S - x| := Int.natCast_natAbs _
    have h3 : QPBXFlow.hullLen (img σ.S) ≤ R := hsh.hull
    omega
  omega

theorem depths_le {ι : Type} (t : ShellIx ι) :
    ∀ p ∈ QPBXT.depths t, p.1 ≤ QLWin.dl t ∧ p.2 ≤ QLWin.dr t := by
  cases t <;> simp [QPBXT.depths, QLWin.dl, QLWin.dr]

theorem winS_mono {Pt : PX.Partition L} {B : Finset (Fin Pt.n)} {l r l' r' : ℕ} (hl : l ≤ l')
    (hr : r ≤ r') : QLWin.winS Pt B l r ⊆ QLWin.winS Pt B l' r' := by
  intro s hs
  rw [QLWin.mem_winS] at hs ⊢
  omega

/-- A window of a set `S` of sites, nonempty and inside `S`, has its hull inside `[min S, max S]`. -/
theorem ivOf_in {S W : Finset (Fin L)} (hW : W.Nonempty) (hWS : W ⊆ S) :
    smin S ≤ (QPBXT.ivOf W).lo ∧ (QPBXT.ivOf W).hi ≤ smax S := by
  have hS : S.Nonempty := hW.mono hWS
  unfold QPBXT.ivOf
  rw [dite_pos' hW, smin_eq hS, smax_eq hS]
  refine ⟨Finset.min'_le _ _ (mem_img'.2 ⟨W.min' hW, hWS (W.min'_mem hW), rfl⟩),
    Finset.le_max' _ _ (mem_img'.2 ⟨W.max' hW, hWS (W.max'_mem hW), rfl⟩)⟩

/-- **The row windows of a run-state shell lie in `[min σ.S, max σ.S]`** when the booking's
physical sites are nonempty (every window contains them). -/
theorem sinfo_rows (P : Params) (j : ℕ) (Y : GState L) (i : Y.st.ord.idx)
    (t : ShellIx Y.st.aIdx)
    (hne : (QLWin.winS Y.st.part (Y.st.ord.entry i).book 0 0).Nonempty) :
    (QPBXT.sinfo P j Y i t).S.Nonempty ∧ ∀ I ∈ (QPBXT.sinfo P j Y i t).wins,
      smin (QPBXT.sinfo P j Y i t).S ≤ I.lo ∧ I.hi ≤ smax (QPBXT.sinfo P j Y i t).S := by
  refine ⟨hne.mono (winS_mono (Nat.zero_le _) (Nat.zero_le _)), fun I hI => ?_⟩
  simp only [QPBXT.sinfo, List.mem_map] at hI ⊢
  obtain ⟨p, hp, rfl⟩ := hI
  obtain ⟨h1, h2⟩ := depths_le t p hp
  exact ivOf_in (hne.mono (winS_mono (Nat.zero_le _) (Nat.zero_le _))) (winS_mono h1 h2)

/-- The physical sites of a booking lie in its window `(0, 0)`. -/
theorem phys_sub_winS00 (Pt : PX.Partition L) (B : Finset (Fin Pt.n)) :
    Pt.phys B ⊆ QLWin.winS Pt B 0 0 := by
  intro s hs
  have hc := Pt.mem_phys.1 hs
  have hB : B.Nonempty := ⟨_, hc⟩
  rw [QLWin.mem_winS]
  unfold PX.lo PX.hi
  rw [dite_pos' hB, dite_pos' hB]
  exact ⟨by simpa using Fin.le_def.1 (B.min'_le _ hc), Fin.le_def.1 (B.le_max' _ hc)⟩

/-- **The root conditions** (G4 and the root slot): `3 nbits (2 R k) + 21 nbits (R k) + 9 nbits k
≤ D + C + 2 B k`. -/
def CondRoot (R : ℕ → ℕ) (B C D : ℝ) : Prop :=
  ∀ k, ((3 * nbits (2 * R k) + 21 * nbits (R k) + 9 * nbits k : ℕ) : ℝ) ≤ D + C + 2 * B * k

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par}

/-- The tag of the root shell `(i, t)` after `j` steps. -/
abbrev sigR (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx)
    (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx) : SInfo L :=
  QPBXT.sinfo ((QXFinal3.F3 P q).Pr γ ω) j ((QXFinal3.F3 P q).runAt γ ω L j).1 i t

/-- **G1 at the root, open part**: the root window's hull is `≤ R (j + 1)`. (The other fields of
`ShOK` are proved, `shOK_root`: the window is nonempty, at most three row windows, inside
`[min σ.S, max σ.S]`, clock `j ≤ j + 1`.) -/
def RootWinStmt (R : ℕ → ℕ) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx)
    (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx), CapFail (QXFinal3.F3 P q) γ L ω j i t →
      QPBXFlow.hullLen (img (sigR (P := P) (q := q) γ L ω j i t).S) ≤ R (j + 1)

/-- **G4 (the root offset)**: the root window's least site is within `R (j + 1)` of the cursor
`lo(key) + 1`. -/
def RootOffStmt (R : ℕ → ℕ) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx)
    (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx), CapFail (QXFinal3.F3 P q) γ L ω j i t →
      |smin (sigR (P := P) (q := q) γ L ω j i t).S -
        (CD.lo (key (QXFinal3.F3 P q) γ ω L j i) + 1)| < R (j + 1)

/-- **G2 + G3 (and G1 at nested shells)**: the root principal's expression has the geometry
`GeoC R Λ` for a container `Λ` within `R (j + 1)` of the root window's least site. -/
def GeoRunStmt (R : ℕ → ℕ) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx)
    (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx), CapFail (QXFinal3.F3 P q) γ L ω j i t →
      ∃ Λ : Finset ℤ, (∀ z ∈ Λ, |z - smin (sigR (P := P) (q := q) γ L ω j i t).S| < R (j + 1)) ∧
        GeoC R Λ ((texCAt (QXFinal3.F3 P q) γ ω L j).ord i)

/-- **The root's shape facts**: from `RootWinStmt`, with the window count and the clock proved. -/
theorem shOK_root {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ) {R : ℕ → ℕ}
    (hW : RootWinStmt (P := P) (q := q) R γ) (L : ℕ)
    (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx)
    (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx) (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t) :
    ShOK (fun _ => R (j + 1)) (j + 1) (sigR (P := P) (q := q) γ L ω j i t) := by
  have hhull := hW L ω j i t hf
  have hb : I1RPShell.Book ((QXFinal3.F3 P q).runAt γ ω L j).1 :=
    QPBXTCRows.book_of_wf (QUWt.wf_runAt (QXFinal.legal_X _ hγ) hf.1 L j)
  have hne0 : (QLWin.winS (St (QXFinal3.F3 P q) γ ω L j).part
      ((St (QXFinal3.F3 P q) γ ω L j).ord.entry i).book 0 0).Nonempty :=
    ⟨_, phys_sub_winS00 _ _ (hb.anchor i)⟩
  obtain ⟨hne, hrows⟩ := sinfo_rows _ j _ i t hne0
  refine ⟨hne, ?_, hrows, ?_, hhull⟩
  · simpa [QPBXT.sinfo] using QPBXTCSel.depths_length_le t
  · show j ≤ j + 1
    omega

/-- **`BitsTreeStmt` from the site geometry** (every rule of `F3` whose cut satisfies TREE-LINK):
the constants `A B C K D` within the frozen caps, `CondB` with the word-booking constant
`B₀(par, 19/20)` of `QUPortWord.word_runTrees`, the root condition, and the three residuals. -/
theorem bitsTree_of_geo {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ)
    (Y : YRuleC (QXFinal3.F3 P q) γ) (Cls : ∀ (L : ℕ) (ω : Disorder) (j : ℕ),
      (St (QXFinal3.F3 P q) γ ω L j).ord.idx → List ℕ → Prop)
    (hTL : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx)
      (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx), CapFail (QXFinal3.F3 P q) γ L ω j i t →
        TL (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i) (Y.cut L ω j i t) (Cls L ω j i) []
          ((texCAt (QXFinal3.F3 P q) γ ω L j).ord i))
    {R β : ℕ → ℕ} {A B C K D : ℝ}
    (hc : CondB R β (QUPortLen.B0 (QXFinal3.F3 P q).par (19 / 20)) QPConstEx.ashT A B C K)
    (hroot : CondRoot R B C D)
    (hA' : A ≤ 1000) (hB' : B ≤ 1000) (hC' : C ≤ 10000) (hK' : K ≤ 100) (hD : 0 ≤ D)
    (hD' : D ≤ 1000)
    (hW : RootWinStmt (P := P) (q := q) R γ) (hO : RootOffStmt (P := P) (q := q) R γ)
    (hG : GeoRunStmt (P := P) (q := q) R γ) :
    BitsTreeStmt Y := by
  have hc0 := hc
  refine ⟨A, B, C, K, D, hc0.hA, hA', hc0.hB, hB', hc0.hC, hC', by linarith [hc0.hK], hK', hD, hD',
    ?_⟩
  intro L ω j i t hf τ hτ
  have hω : AJGood.UnitBox ω := hf.1
  have hτ' : τ ∈ labelingsC (stdPlanC (Y.cut L ω j i t))
      (texShellAtC (QXFinal3.F3 P q) γ ω L j i t) := (List.mem_filter.mp hτ).1
  rw [(bitsB_toL_labelingsC _ _ τ hτ').2]
  have hsh := shOK_root hγ hW L ω j i t hf
  have hne := hsh.ne
  have hb : bitsE (Y.cut L ω j i t) (texShellAtC (QXFinal3.F3 P q) γ ω L j i t)
      (CD.lo (key (QXFinal3.F3 P q) γ ω L j i) + 1) =
      3 * nbits ((smin (sigR (P := P) (q := q) γ L ω j i t).S -
          (CD.lo (key (QXFinal3.F3 P q) γ ω L j i) + 1)).natAbs +
          QPBXFlow.hullLen (img (sigR (P := P) (q := q) γ L ω j i t).S)) +
        3 * rowS (sigR (P := P) (q := q) γ L ω j i t) (smin (sigR (P := P) (q := q) γ L ω j i t).S) +
        bitsE (Y.cut L ω j i t) ((texCAt (QXFinal3.F3 P q) γ ω L j).ord i)
          (smin (sigR (P := P) (q := q) γ L ω j i t).S) :=
    bitsE_root _ _ hne _ _ _ _ _ _ _
  rw [hb]
  have hr := root_rows_le _ hsh (hO L ω j i t hf)
  have hr' := hroot (j + 1)
  obtain ⟨Λ, hΛ, hGe⟩ := hG L ω j i t hf
  have hWd := (QUPortWord.word_runTrees (QXFinal.legal_X _ hγ) hω L j).ord i
  have hash : ((QXFinal3.F3 P q).Pr γ ω).ashell = QPConstEx.ashT :=
    funext fun k => QUWt.F3_ashell P q γ ω k
  rw [hash]
  have h1 := bits_TL hc (hTL L ω j i t hf) (y := QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i) rfl
    hWd hGe (b := j + 1) hΛ
  have hr'' : ((3 * nbits ((smin (sigR (P := P) (q := q) γ L ω j i t).S -
          (CD.lo (key (QXFinal3.F3 P q) γ ω L j i) + 1)).natAbs +
          QPBXFlow.hullLen (img (sigR (P := P) (q := q) γ L ω j i t).S)) +
        3 * rowS (sigR (P := P) (q := q) γ L ω j i t)
          (smin (sigR (P := P) (q := q) γ L ω j i t).S) : ℕ) : ℝ) ≤
      ((3 * nbits (2 * R (j + 1)) + 21 * nbits (R (j + 1)) + 9 * nbits (j + 1) : ℕ) : ℝ) := by
    exact_mod_cast hr
  push_cast at hr'' hr' h1 ⊢
  linarith

end F3

/-! ## 7. The constants at `F3` -/

/-- The scale of the geometry: `R c = 2^{ρ + c}` (`ρ`: the logarithm of the geometric constant). -/
def Rρ (ρ : ℕ) (c : ℕ) : ℕ := 2 ^ (ρ + c)

/-- The share of a colleague in the sorted gaps: `β c = c + 19` (`B₀ a_c^sh ≤ 2^{13} 2^{c+6}`). -/
def βF (c : ℕ) : ℕ := c + 19

theorem aT_le_pow : ∀ k : ℕ, QPConstEx.aT k ≤ 2 ^ (k + 6)
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
      have ih : QPConstEx.aT (n + 1) ≤ 2 ^ (n + 7) := aT_le_pow (n + 1)
      rw [QPConstEx.aT_succ_succ, show n + 2 + 6 = (n + 7) + 1 from rfl, pow_succ]
      omega

theorem ashT_le_aT (k : ℕ) : QPConstEx.ashT k ≤ QPConstEx.aT k := by
  unfold QPConstEx.ashT
  split_ifs with h
  · subst h; exact le_rfl
  · apply Nat.floor_le_of_le
    have : (0 : ℝ) ≤ QPConstEx.aT k := Nat.cast_nonneg _
    linarith

/-- **The word-booking constant at `F3`**: `B₀ = (4/3)(30 + 216·40/1.7 + 216/(1.7·0.95)) ≈ 6995 ≤ 2^{13}`. -/
theorem B0_F3_le {P : DisorderLaw} {q : QXFinal3.Par} :
    QUPortLen.B0 (QXFinal3.F3 P q).par (19 / 20) ≤ 2 ^ 13 := by
  unfold QUPortLen.B0
  show 4 / 3 * (30 + QPConstEx.parT.G * QPConstEx.parT.a 1 / QPConstEx.parT.qm +
    QPConstEx.parT.G / (QPConstEx.parT.qm * (19 / 20))) ≤ 2 ^ 13
  rw [QPConstEx.parT_G, QPConstEx.parT_qm, QPConstEx.parT_a, QPConstEx.aT_one]
  norm_num

theorem nbits_pow_le (n : ℕ) : nbits (2 ^ n) ≤ n + 1 :=
  nbits_le_of_lt_pow (Nat.pow_lt_pow_right (by norm_num) (by omega))

theorem nbits_two_pow_le (n : ℕ) : nbits (2 * 2 ^ n) ≤ n + 2 := by
  apply nbits_le_of_lt_pow
  rw [show n + 2 = (n + 1) + 1 from rfl, pow_succ, pow_succ]
  have : 0 < 2 ^ n := Nat.pos_of_ne_zero (by positivity)
  omega

theorem nbits_le_self (n : ℕ) : nbits n ≤ n := nbits_le_of_lt_pow (Nat.lt_two_pow_self)

/-- **`CondB` at `F3`** with `R = Rρ ρ`, `β = βF`, `A = ρ + 1`, `B = 31`, `C = 21ρ + 40`, `K = 1`. -/
theorem condB_F3 {P : DisorderLaw} {q : QXFinal3.Par} (ρ : ℕ) :
    CondB (Rρ ρ) βF (QUPortLen.B0 (QXFinal3.F3 P q).par (19 / 20)) QPConstEx.ashT
      ((ρ : ℝ) + 1) 31 (21 * ρ + 40) 1 where
  hA := by positivity
  hB := by norm_num
  hC := by positivity
  hK := le_rfl
  hg := fun c => by
    rcases c with _ | c
    · decide
    · have h := QPConstEx.ashT_ge (c + 1)
      have h2 : (40 : ℝ) ≤ QPConstEx.aT (c + 1) := by exact_mod_cast QPConstEx.aT_ge c
      have : (1 : ℝ) ≤ QPConstEx.ashT (c + 1) := by linarith
      exact_mod_cast this
  first := fun b => by
    have h := nbits_pow_le (ρ + b)
    have h' : ((nbits (Rρ ρ b) : ℕ) : ℝ) ≤ ((ρ + b + 1 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    have : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    linarith
  node := fun c => by
    have h1 := nbits_pow_le (ρ + c)
    have h2 := nbits_le_self c
    have h : 21 * nbits (Rρ ρ c) + 9 * nbits c + βF c ≤ 21 * ρ + 40 + 31 * c := by
      unfold βF Rρ; omega
    have h' : ((21 * nbits (Rρ ρ c) + 9 * nbits c + βF c : ℕ) : ℝ) ≤
        ((21 * ρ + 40 + 31 * c : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h' ⊢
    linarith
  wexp := fun c => by
    have h1 := B0_F3_le (P := P) (q := q)
    have h2 : QPConstEx.ashT c ≤ 2 ^ (c + 6) := le_trans (ashT_le_aT c) (aT_le_pow c)
    have h2' : (QPConstEx.ashT c : ℝ) ≤ 2 ^ (c + 6) := by exact_mod_cast h2
    have h0 : (0 : ℝ) ≤ QPConstEx.ashT c := Nat.cast_nonneg _
    calc QUPortLen.B0 (QXFinal3.F3 P q).par (19 / 20) * (QPConstEx.ashT c : ℝ)
        ≤ 2 ^ 13 * (QPConstEx.ashT c : ℝ) := mul_le_mul_of_nonneg_right h1 h0
      _ ≤ 2 ^ 13 * 2 ^ (c + 6) := mul_le_mul_of_nonneg_left h2' (by norm_num)
      _ = 2 ^ βF c := by unfold βF; rw [← pow_add]; ring_nf

/-- **The root condition at `F3`** with `D = 3ρ`. -/
theorem condRoot_F3 (ρ : ℕ) : CondRoot (Rρ ρ) 31 (21 * ρ + 40) (3 * ρ) := by
  intro k
  have h1 := nbits_two_pow_le (ρ + k)
  have h2 := nbits_pow_le (ρ + k)
  have h3 := nbits_le_self k
  have h : 3 * nbits (2 * Rρ ρ k) + 21 * nbits (Rρ ρ k) + 9 * nbits k ≤ 24 * ρ + 33 * k + 27 := by
    unfold Rρ; omega
  have h' : ((3 * nbits (2 * Rρ ρ k) + 21 * nbits (Rρ ρ k) + 9 * nbits k : ℕ) : ℝ) ≤
      ((24 * ρ + 33 * k + 27 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h' ⊢
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  linarith

section Head
variable {P : DisorderLaw} {q : QXFinal3.Par}

/-- **`BitsTreeStmt` at `YRuleF3CO`** from TREE-LINK's two open inputs and the three geometric
residuals at the scale `R = 2^{ρ + c}`, `ρ ≤ 333`. -/
theorem bitsTree_F3O_geo (γ : ℝ) (hγ : (QXFinal3.F3 P q).InRange γ)
    (hS : QPBXTCLink.SpineStmt (QXFinal3.F3 P q) γ)
    (hC : QPBXTCLink.CoincStmt (QXFinal3.F3 P q) γ (2 / 3)) (ρ : ℕ) (hρ : ρ ≤ 333)
    (hW : RootWinStmt (P := P) (q := q) (Rρ ρ) γ) (hO : RootOffStmt (P := P) (q := q) (Rρ ρ) γ)
    (hG : GeoRunStmt (P := P) (q := q) (Rρ ρ) γ) :
    BitsTreeStmt (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) := by
  have hρ' : (ρ : ℝ) ≤ 333 := by exact_mod_cast hρ
  exact bitsTree_of_geo hγ _ _ (QPBXTCLink.treeLink_F3O_of γ hγ hS hC) (condB_F3 ρ)
    (condRoot_F3 ρ) (by linarith) (by norm_num) (by linarith) (by norm_num) (by positivity)
    (by linarith) hW hO hG

/-- **BITS-RUN at `YRuleF3CO`, every `Kb ≥ 7217`**, from `SpineStmt`, `CoincStmt` and the three
geometric residuals `RootWinStmt`, `RootOffStmt`, `GeoRunStmt` at a scale `ρ ≤ 333`. -/
theorem bitsRun_F3O_geo (γ : ℝ) (hγ : (QXFinal3.F3 P q).InRange γ)
    (hS : QPBXTCLink.SpineStmt (QXFinal3.F3 P q) γ)
    (hC : QPBXTCLink.CoincStmt (QXFinal3.F3 P q) γ (2 / 3)) (ρ : ℕ) (hρ : ρ ≤ 333)
    (hW : RootWinStmt (P := P) (q := q) (Rρ ρ) γ) (hO : RootOffStmt (P := P) (q := q) (Rρ ρ) γ)
    (hG : GeoRunStmt (P := P) (q := q) (Rρ ρ) γ) {Kb : ℝ} (hKb : 7217 ≤ Kb) :
    BitsRunStmtC (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) Kb :=
  QPBXBitsChk.bitsRun_F3O_K γ hγ (bitsTree_F3O_geo γ hγ hS hC ρ hρ hW hO hG) hKb

/-- **BITS-RUN at `YRuleF3CO`, `45000`** (the constant of `QPBXLab.bx_nowLab`). -/
theorem bitsRun_F3O_geo_45000 (γ : ℝ) (hγ : (QXFinal3.F3 P q).InRange γ)
    (hS : QPBXTCLink.SpineStmt (QXFinal3.F3 P q) γ)
    (hC : QPBXTCLink.CoincStmt (QXFinal3.F3 P q) γ (2 / 3)) (ρ : ℕ) (hρ : ρ ≤ 333)
    (hW : RootWinStmt (P := P) (q := q) (Rρ ρ) γ) (hO : RootOffStmt (P := P) (q := q) (Rρ ρ) γ)
    (hG : GeoRunStmt (P := P) (q := q) (Rρ ρ) γ) :
    BitsRunStmtC (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) 45000 :=
  bitsRun_F3O_geo γ hγ hS hC ρ hρ hW hO hG (by norm_num)

end Head

end QPBXBitsGeo

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

section
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : QXFinal3.Par}

abbrev QPBXBitsGeo.sigRg (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx)
    (t : ShellIx (St (QXFinal3.F3g Crec P q) γ ω L j).aIdx) : SInfo L :=
  QPBXT.sinfo ((QXFinal3.F3g Crec P q).Pr γ ω) j ((QXFinal3.F3g Crec P q).runAt γ ω L j).1 i t

def QPBXBitsGeo.RootWinStmtg (R : ℕ → ℕ) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx)
    (t : ShellIx (St (QXFinal3.F3g Crec P q) γ ω L j).aIdx), CapFail (QXFinal3.F3g Crec P q) γ L ω j i t →
      QPBXFlow.hullLen (img (sigRg Crec (P := P) (q := q) γ L ω j i t).S) ≤ R (j + 1)

def QPBXBitsGeo.RootOffStmtg (R : ℕ → ℕ) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx)
    (t : ShellIx (St (QXFinal3.F3g Crec P q) γ ω L j).aIdx), CapFail (QXFinal3.F3g Crec P q) γ L ω j i t →
      |smin (sigRg Crec (P := P) (q := q) γ L ω j i t).S -
        (CD.lo (key (QXFinal3.F3g Crec P q) γ ω L j i) + 1)| < R (j + 1)

def QPBXBitsGeo.GeoRunStmtg (R : ℕ → ℕ) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx)
    (t : ShellIx (St (QXFinal3.F3g Crec P q) γ ω L j).aIdx), CapFail (QXFinal3.F3g Crec P q) γ L ω j i t →
      ∃ Λ : Finset ℤ, (∀ z ∈ Λ, |z - smin (sigRg Crec (P := P) (q := q) γ L ω j i t).S| < R (j + 1)) ∧
        GeoC R Λ ((texCAt (QXFinal3.F3g Crec P q) γ ω L j).ord i)

end
section
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : QXFinal3.Par}

set_option linter.unusedSectionVars false in
theorem QPBXBitsGeo.shOK_rootg {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ) {R : ℕ → ℕ}
    (hW : RootWinStmtg Crec (P := P) (q := q) R γ) (L : ℕ)
    (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx)
    (t : ShellIx (St (QXFinal3.F3g Crec P q) γ ω L j).aIdx) (hf : CapFail (QXFinal3.F3g Crec P q) γ L ω j i t) :
    ShOK (fun _ => R (j + 1)) (j + 1) (sigRg Crec (P := P) (q := q) γ L ω j i t) := by
  have hhull := hW L ω j i t hf
  have hb : I1RPShell.Book ((QXFinal3.F3g Crec P q).runAt γ ω L j).1 :=
    QPBXTCRows.book_of_wf (QUWt.wf_runAt (QXFinal.legal_X _ hγ) hf.1 L j)
  have hne0 : (QLWin.winS (St (QXFinal3.F3g Crec P q) γ ω L j).part
      ((St (QXFinal3.F3g Crec P q) γ ω L j).ord.entry i).book 0 0).Nonempty :=
    ⟨_, phys_sub_winS00 _ _ (hb.anchor i)⟩
  obtain ⟨hne, hrows⟩ := sinfo_rows _ j _ i t hne0
  refine ⟨hne, ?_, hrows, ?_, hhull⟩
  · simpa [QPBXT.sinfo] using QPBXTCSel.depths_length_le t
  · show j ≤ j + 1
    omega

theorem QPBXBitsGeo.bitsTree_of_geog {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (Y : YRuleC (QXFinal3.F3g Crec P q) γ) (Cls : ∀ (L : ℕ) (ω : Disorder) (j : ℕ),
      (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx → List ℕ → Prop)
    (hTL : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx)
      (t : ShellIx (St (QXFinal3.F3g Crec P q) γ ω L j).aIdx), CapFail (QXFinal3.F3g Crec P q) γ L ω j i t →
        TL (QPBXY.rootT (QXFinal3.F3g Crec P q) γ L ω j i) (Y.cut L ω j i t) (Cls L ω j i) []
          ((texCAt (QXFinal3.F3g Crec P q) γ ω L j).ord i))
    {R β : ℕ → ℕ} {A B C K D : ℝ}
    (hc : CondB R β (QUPortLen.B0 (QXFinal3.F3g Crec P q).par (19 / 20)) QPConstEx.ashT A B C K)
    (hroot : CondRoot R B C D)
    (hA' : A ≤ 1000) (hB' : B ≤ 1000) (hC' : C ≤ 10000) (hK' : K ≤ 100) (hD : 0 ≤ D)
    (hD' : D ≤ 1000)
    (hW : RootWinStmtg Crec (P := P) (q := q) R γ) (hO : RootOffStmtg Crec (P := P) (q := q) R γ)
    (hG : GeoRunStmtg Crec (P := P) (q := q) R γ) :
    (BitsTreeStmtg Crec) Y := by
  have hc0 := hc
  refine ⟨A, B, C, K, D, hc0.hA, hA', hc0.hB, hB', hc0.hC, hC', by linarith [hc0.hK], hK', hD, hD',
    ?_⟩
  intro L ω j i t hf τ hτ
  have hω : AJGood.UnitBox ω := hf.1
  have hτ' : τ ∈ labelingsC (stdPlanC (Y.cut L ω j i t))
      (texShellAtC (QXFinal3.F3g Crec P q) γ ω L j i t) := (List.mem_filter.mp hτ).1
  rw [(bitsB_toL_labelingsC _ _ τ hτ').2]
  have hsh := shOK_rootg hγ hW L ω j i t hf
  have hne := hsh.ne
  have hb : bitsE (Y.cut L ω j i t) (texShellAtC (QXFinal3.F3g Crec P q) γ ω L j i t)
      (CD.lo (key (QXFinal3.F3g Crec P q) γ ω L j i) + 1) =
      3 * nbits ((smin (sigRg Crec (P := P) (q := q) γ L ω j i t).S -
          (CD.lo (key (QXFinal3.F3g Crec P q) γ ω L j i) + 1)).natAbs +
          QPBXFlow.hullLen (img (sigRg Crec (P := P) (q := q) γ L ω j i t).S)) +
        3 * rowS (sigRg Crec (P := P) (q := q) γ L ω j i t) (smin (sigRg Crec (P := P) (q := q) γ L ω j i t).S) +
        bitsE (Y.cut L ω j i t) ((texCAt (QXFinal3.F3g Crec P q) γ ω L j).ord i)
          (smin (sigRg Crec (P := P) (q := q) γ L ω j i t).S) :=
    bitsE_root _ _ hne _ _ _ _ _ _ _
  rw [hb]
  have hr := root_rows_le _ hsh (hO L ω j i t hf)
  have hr' := hroot (j + 1)
  obtain ⟨Λ, hΛ, hGe⟩ := hG L ω j i t hf
  have hWd := (QUPortWord.word_runTrees (QXFinal.legal_X _ hγ) hω L j).ord i
  have hash : ((QXFinal3.F3g Crec P q).Pr γ ω).ashell = QPConstEx.ashT :=
    funext fun k => (QUWt.F3_ashellg (Crec := Crec)) P q γ ω k
  rw [hash]
  have h1 := bits_TL hc (hTL L ω j i t hf) (y := QPBXY.rootT (QXFinal3.F3g Crec P q) γ L ω j i) rfl
    hWd hGe (b := j + 1) hΛ
  have hr'' : ((3 * nbits ((smin (sigRg Crec (P := P) (q := q) γ L ω j i t).S -
          (CD.lo (key (QXFinal3.F3g Crec P q) γ ω L j i) + 1)).natAbs +
          QPBXFlow.hullLen (img (sigRg Crec (P := P) (q := q) γ L ω j i t).S)) +
        3 * rowS (sigRg Crec (P := P) (q := q) γ L ω j i t)
          (smin (sigRg Crec (P := P) (q := q) γ L ω j i t).S) : ℕ) : ℝ) ≤
      ((3 * nbits (2 * R (j + 1)) + 21 * nbits (R (j + 1)) + 9 * nbits (j + 1) : ℕ) : ℝ) := by
    exact_mod_cast hr
  push_cast at hr'' hr' h1 ⊢
  linarith

end
section
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

set_option linter.unusedSectionVars false in
theorem QPBXBitsGeo.B0_F3_leg {P : DisorderLaw} {q : QXFinal3.Par} :
    QUPortLen.B0 (QXFinal3.F3g Crec P q).par (19 / 20) ≤ 2 ^ 13 := by
  unfold QUPortLen.B0
  show 4 / 3 * (30 + QPConstEx.parT.G * QPConstEx.parT.a 1 / QPConstEx.parT.qm +
    QPConstEx.parT.G / (QPConstEx.parT.qm * (19 / 20))) ≤ 2 ^ 13
  rw [QPConstEx.parT_G, QPConstEx.parT_qm, QPConstEx.parT_a, QPConstEx.aT_one]
  norm_num

theorem QPBXBitsGeo.condB_F3g {P : DisorderLaw} {q : QXFinal3.Par} (ρ : ℕ) :
    CondB (Rρ ρ) βF (QUPortLen.B0 (QXFinal3.F3g Crec P q).par (19 / 20)) QPConstEx.ashT
      ((ρ : ℝ) + 1) 31 (21 * ρ + 40) 1 where
  hA := by positivity
  hB := by norm_num
  hC := by positivity
  hK := le_rfl
  hg := fun c => by
    rcases c with _ | c
    · decide
    · have h := QPConstEx.ashT_ge (c + 1)
      have h2 : (40 : ℝ) ≤ QPConstEx.aT (c + 1) := by exact_mod_cast QPConstEx.aT_ge c
      have : (1 : ℝ) ≤ QPConstEx.ashT (c + 1) := by linarith
      exact_mod_cast this
  first := fun b => by
    have h := nbits_pow_le (ρ + b)
    have h' : ((nbits (Rρ ρ b) : ℕ) : ℝ) ≤ ((ρ + b + 1 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    have : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    linarith
  node := fun c => by
    have h1 := nbits_pow_le (ρ + c)
    have h2 := nbits_le_self c
    have h : 21 * nbits (Rρ ρ c) + 9 * nbits c + βF c ≤ 21 * ρ + 40 + 31 * c := by
      unfold βF Rρ; omega
    have h' : ((21 * nbits (Rρ ρ c) + 9 * nbits c + βF c : ℕ) : ℝ) ≤
        ((21 * ρ + 40 + 31 * c : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h' ⊢
    linarith
  wexp := fun c => by
    have h1 := B0_F3_leg (Crec := Crec) (P := P) (q := q)
    have h2 : QPConstEx.ashT c ≤ 2 ^ (c + 6) := le_trans (ashT_le_aT c) (aT_le_pow c)
    have h2' : (QPConstEx.ashT c : ℝ) ≤ 2 ^ (c + 6) := by exact_mod_cast h2
    have h0 : (0 : ℝ) ≤ QPConstEx.ashT c := Nat.cast_nonneg _
    calc QUPortLen.B0 (QXFinal3.F3g Crec P q).par (19 / 20) * (QPConstEx.ashT c : ℝ)
        ≤ 2 ^ 13 * (QPConstEx.ashT c : ℝ) := mul_le_mul_of_nonneg_right h1 h0
      _ ≤ 2 ^ 13 * 2 ^ (c + 6) := mul_le_mul_of_nonneg_left h2' (by norm_num)
      _ = 2 ^ βF c := by unfold βF; rw [← pow_add]; ring_nf

end
section
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : QXFinal3.Par}

theorem QPBXBitsGeo.bitsTree_F3O_geog (γ : ℝ) (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (hS : QPBXTCLink.SpineStmt (QXFinal3.F3g Crec P q) γ)
    (hC : QPBXTCLink.CoincStmt (QXFinal3.F3g Crec P q) γ (2 / 3)) (ρ : ℕ) (hρ : ρ ≤ 333)
    (hW : RootWinStmtg Crec (P := P) (q := q) (Rρ ρ) γ) (hO : RootOffStmtg Crec (P := P) (q := q) (Rρ ρ) γ)
    (hG : GeoRunStmtg Crec (P := P) (q := q) (Rρ ρ) γ) :
    (BitsTreeStmtg Crec) (QPBXTCLink.YRuleF3COg Crec (P := P) (q := q) γ) := by
  have hρ' : (ρ : ℝ) ≤ 333 := by exact_mod_cast hρ
  exact bitsTree_of_geog hγ _ _ (QPBXTCLink.treeLink_F3O_ofg γ hγ hS hC) (condB_F3g (Crec := Crec) ρ)
    (condRoot_F3 ρ) (by linarith) (by norm_num) (by linarith) (by norm_num) (by positivity)
    (by linarith) hW hO hG

theorem QPBXBitsGeo.bitsRun_F3O_geog (γ : ℝ) (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (hS : QPBXTCLink.SpineStmt (QXFinal3.F3g Crec P q) γ)
    (hC : QPBXTCLink.CoincStmt (QXFinal3.F3g Crec P q) γ (2 / 3)) (ρ : ℕ) (hρ : ρ ≤ 333)
    (hW : RootWinStmtg Crec (P := P) (q := q) (Rρ ρ) γ) (hO : RootOffStmtg Crec (P := P) (q := q) (Rρ ρ) γ)
    (hG : GeoRunStmtg Crec (P := P) (q := q) (Rρ ρ) γ) {Kb : ℝ} (hKb : 7217 ≤ Kb) :
    BitsRunStmtC (QPBXTCLink.YRuleF3COg Crec (P := P) (q := q) γ) Kb :=
  QPBXBitsChk.bitsRun_F3O_Kg γ hγ (bitsTree_F3O_geog γ hγ hS hC ρ hρ hW hO hG) hKb

end
