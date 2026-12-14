import imbrie.PXSkel
import imbrie.PXHistDefs
import imbrie.PXInvGF

/-! # PXSkel · the dictionary between the skeleton and the state

State-level inventories (no hypothesis): `Skel.recInv X` (ordinary records), `Skel.posInv X`
(positive atoms), `Skel.promoted P X`, `Skel.resNew P X` (this pass's register increments). The
skeleton's inventories equal them (`skel_recInv`, `skel_posInv`, `skel_promoted`, `skel_resNew`).

* (J10) for the ledger ⇔ `recInv ≤ ofReal B` (`recInv_le_iff`, `j10ord_iff`);
* positive atoms: `posInv_eq` (= `ofReal Σ posW`), `posInv_le_Npos` (from `Hist`);
* the ledger after the weak pass: `out_recInv_le` (`recInv (Weak.out P X).st ≤ outInv`; words
  inject into the skeleton's words, `Retained ⇒ AdmFrom`, weights equal);
* registers: `inter_Npos` (equality), `inter_Nres_le` (inequality);
* the strong step: `StrongData.recInv_out` (equality, no hypothesis). -/

noncomputable section
open scoped Classical ENNReal
open Finset

namespace PX

open ImbrieModel

variable {L : ℕ}

theorem ite_pos' {c : Prop} [Decidable c] (h : c) {α : Sort*} (a b : α) : ite c a b = a := by
  simp [h]

theorem ite_neg' {c : Prop} [Decidable c] (h : ¬ c) {α : Sort*} (a b : α) : ite c a b = b := by
  simp [h]

namespace Skel

/-- `Σ_{g ∈ 𝒢, x_g = y, p_g = p} α_g` in `ℝ≥0∞`. -/
def recInv (X : State L) (y : Fin L) (p : ℕ) : ℝ≥0∞ :=
  ∑' i, if (X.ord.entry i).anchor = y ∧ (X.ord.entry i).grade = p then
    ENNReal.ofReal (X.ord.entry i).weight else 0

/-- `Σ_{d ∈ 𝒜 positive, x_d = z, p_d = j} α_d`. -/
def posInv (X : State L) (z : Fin L) (j : ℕ) : ℝ≥0∞ :=
  ∑ d : PosIx X, if posAnchor d = z ∧ (X.atom d.1).grade = j then
    ENNReal.ofReal (X.atom d.1).weight else 0

/-- Weight promoted by the weak pass at `X` (W11): short selected records. -/
def promoted (P : Params) (X : State L) (y : Fin L) (p : ℕ) : ℝ≥0∞ :=
  ∑' i, if (P.a X.k ≤ (X.ord.entry i).grade ∧ (X.ord.entry i).grade < P.b X.k) ∧
      ¬ Weak.IsLong P X i ∧ (X.ord.entry i).anchor = y ∧ (X.ord.entry i).grade = p then
    ENNReal.ofReal (X.ord.entry i).weight else 0

/-- Residual weight of all selected records (W8, W4′; W9's zero test not applied). -/
def resNew (P : Params) (X : State L) (y : Fin L) (p : ℕ) : ℝ≥0∞ :=
  ∑' i, if (P.a X.k ≤ (X.ord.entry i).grade ∧ (X.ord.entry i).grade < P.b X.k) ∧
      (X.ord.entry i).anchor = y ∧ (X.ord.entry i).grade = p then
    ENNReal.ofReal (Weak.Rweight P X i) else 0

end Skel

section Dict
variable (P : Params) (ω : Disorder) (o : ℤ) (K : Count.Consts) {X : State L}
  (hP : P.Valid) (hK : P.Compat K) (h0 : J0 ω o X) (h2 : J2 X) (h3 : J3 P X) (h4 : J4 P X)

/-! ## The skeleton's inventories are the state-level ones -/

theorem skel_recInv : (skel P ω o K X hP hK h0 h2 h3 h4).recInv = Skel.recInv X := by
  funext y p
  unfold Count.Pass.recInv Skel.recInv
  congr 1; funext i
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1

theorem skel_posInv : (skel P ω o K X hP hK h0 h2 h3 h4).posInv = Skel.posInv X := by
  funext y p
  unfold Count.Pass.posInv Skel.posInv
  congr 1; funext d
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1

theorem skel_promoted : (skel P ω o K X hP hK h0 h2 h3 h4).promoted = Skel.promoted P X := by
  funext y p
  unfold Count.Pass.promoted Skel.promoted
  congr 1; funext i
  simp only [Count.Pass.sel]
  congr 1
  simp [skel]

theorem skel_resNew : (skel P ω o K X hP hK h0 h2 h3 h4).resNew = Skel.resNew P X := by
  funext y p
  unfold Count.Pass.resNew Skel.resNew
  congr 1; funext i
  simp only [Count.Pass.sel]
  congr 1
  have hw := (h0.ord i).2.2.le
  show (if decide (Weak.IsLong P X i) = true then ENNReal.ofReal (X.ord.entry i).weight
    else ENNReal.ofReal (K.Cres * (1 + ((X.ord.entry i).grade : ℝ)) ^ 5) *
      ENNReal.ofReal (X.ord.entry i).weight) = ENNReal.ofReal (Weak.Rweight P X i)
  unfold Weak.Rweight
  by_cases hl : Weak.IsLong P X i
  · simp [hl]
  · simp only [hl, decide_false, Bool.false_eq_true, ite_false]
    rw [hK.2.2.2.1, ← ENNReal.ofReal_mul (by have := hP.Cres; positivity)]

/-! ## (J10) for the ledger in both forms -/

/-- **Finite subfamilies vs `tsum`**: for nonnegative weights and `B ≥ 0`, the per-anchor weight
of every finite subfamily is `≤ B` iff the `ℝ≥0∞` inventory is `≤ ofReal B`. -/
theorem recInv_le_iff (h0 : J0 ω o X) {B : ℝ} (hB : 0 ≤ B) (y : Fin L) (p : ℕ) :
    Skel.recInv X y p ≤ ENNReal.ofReal B ↔
      ∀ s : Finset X.ord.idx, (∀ i ∈ s, (X.ord.entry i).anchor = y ∧ (X.ord.entry i).grade = p) →
        ∑ i ∈ s, (X.ord.entry i).weight ≤ B := by
  have hw : ∀ i, 0 ≤ (X.ord.entry i).weight := fun i => (h0.ord i).2.2.le
  constructor
  · intro h s hs
    rw [← ENNReal.ofReal_le_ofReal_iff hB, ENNReal.ofReal_sum_of_nonneg fun i _ => hw i]
    refine le_trans ?_ h
    unfold Skel.recInv
    refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum s)
    exact sum_congr rfl fun i hi => by rw [ite_pos' (hs i hi)]
  · intro h
    unfold Skel.recInv
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    rw [← sum_filter, ← ENNReal.ofReal_sum_of_nonneg fun i _ => hw i]
    exact ENNReal.ofReal_le_ofReal (h _ fun i hi => (mem_filter.1 hi).2)

theorem Dprev_nonneg (P : Params) : ∀ k, 0 ≤ P.Dprev k
  | 0 => zero_le_one
  | k + 1 => mul_nonneg (Dprev_nonneg P k) (Real.exp_pos _).le

/-- **(J10) for the ledger ⇔ the skeleton's hypothesis `hrec`** at `D_{k-1} = Dprev X.k`. -/
theorem j10ord_iff (h0 : J0 ω o X) :
    (∀ (y : Fin L) (p : ℕ) (s : Finset X.ord.idx),
      (∀ i ∈ s, (X.ord.entry i).anchor = y ∧ (X.ord.entry i).grade = p) →
      ∑ i ∈ s, (X.ord.entry i).weight ≤ P.Dprev X.k ^ p) ↔
    ∀ y p, Skel.recInv X y p ≤ ENNReal.ofReal (P.Dprev X.k) ^ p := by
  have hD := Dprev_nonneg P X.k
  refine forall_congr' fun y => forall_congr' fun p => ?_
  rw [← ENNReal.ofReal_pow hD, recInv_le_iff ω o h0 (pow_nonneg hD p)]

/-! ## Positive atoms -/

theorem posW_nonneg (h0 : J0 ω o X) (a : X.aIdx) (z : Fin L) (j : ℕ) :
    0 ≤ (X.atom a).kind.posW z j := by
  unfold AtomKind.posW
  cases hk : (X.atom a).kind with
  | pos p x α I0 =>
    simp only [AtomKind.toRaw, RawKind.posW]
    split_ifs
    · exact (h0.pos a p x α I0 hk).2.le
    · exact le_rfl
  | bare src => simp [AtomKind.toRaw, RawKind.posW]
  | table c ρ => simp [AtomKind.toRaw, RawKind.posW]

/-- The positive-atom inventory is `ofReal` of `Σ_j posW(atom j)` (the left part of `Hist.posReg`). -/
theorem posInv_eq (h0 : J0 ω o X) (z : Fin L) (j : ℕ) :
    Skel.posInv X z j = ENNReal.ofReal (∑ a, (X.atom a).kind.posW z j) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ => posW_nonneg ω o h0 a z j]
  unfold Skel.posInv
  have hF : ∀ d : PosIx X, (if posAnchor d = z ∧ (X.atom d.1).grade = j then
      ENNReal.ofReal (X.atom d.1).weight else 0) = ENNReal.ofReal ((X.atom d.1).kind.posW z j) := by
    intro d
    obtain ⟨p, x, α, I0, hk⟩ := d.2
    rw [posAnchor_eq d hk]
    have hg : (X.atom d.1).grade = p := by simp [Atom.grade, hk]
    have hw : (X.atom d.1).weight = α := by simp [Atom.weight, hk]
    rw [hg, hw]
    simp only [AtomKind.posW, hk, AtomKind.toRaw, RawKind.posW]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun d _ => hF d]
  rw [← Finset.sum_subtype (univ.filter fun a => (X.atom a).IsPos) (by simp)
    (fun a => ENNReal.ofReal ((X.atom a).kind.posW z j))]
  rw [sum_filter]
  refine sum_congr rfl fun a _ => ?_
  split_ifs with ha
  · rfl
  · have : (X.atom a).kind.posW z j = 0 := by
      unfold AtomKind.posW
      cases hk : (X.atom a).kind with
      | pos p x α I0 => exact absurd ⟨p, x, α, I0, hk⟩ ha
      | bare src => rfl
      | table c ρ => rfl
    rw [this, ENNReal.ofReal_zero]

/-- **Positive atoms vs the register** (from `Hist.posReg`): `posInv ≤ ofReal N⁺`. -/
theorem posInv_le_Npos (h0 : J0 ω o X) (hH : Hist P ω o X) (z : Fin L) (j : ℕ) :
    Skel.posInv X z j ≤ ENNReal.ofReal (X.Npos z j) := by
  rw [posInv_eq ω o h0]
  obtain ⟨R, hR⟩ := hH.raw
  refine ENNReal.ofReal_le_ofReal ?_
  have hreg := hR.posReg z j
  have hraw : 0 ≤ ∑ r, (R.kind r).posW z j := by
    refine sum_nonneg fun r _ => ?_
    cases hk : R.kind r with
    | pos p x α I0 =>
      simp only [RawKind.posW]
      split_ifs
      · exact (hR.posData r p x α I0 hk).2.1
      · exact le_rfl
    | bare src => exact le_rfl
    | res p x α => exact le_rfl
    | void => exact le_rfl
  linarith

/-! ## Registers of the weak pass -/

theorem mem_short_iff (hG : X.GradedFinite) (i : X.ord.idx) :
    i ∈ Weak.short P X ↔ (P.a X.k ≤ (X.ord.entry i).grade ∧ (X.ord.entry i).grade < P.b X.k) ∧
      ¬ Weak.IsLong P X i := by
  unfold Weak.short
  rw [mem_filter, Weak.sel_eq P X hG]
  rfl

/-- **`N⁺` grows by exactly the promoted weight** (W11). -/
theorem inter_Npos (hG : X.GradedFinite) (h0 : J0 ω o X) (y : Fin L) (p : ℕ)
    (hN : 0 ≤ X.Npos y p) :
    ENNReal.ofReal ((Weak.out P X).st.Npos y p) = ENNReal.ofReal (X.Npos y p) + Skel.promoted P X y p := by
  have hw : ∀ i, 0 ≤ (X.ord.entry i).weight := fun i => (h0.ord i).2.2.le
  show ENNReal.ofReal (X.Npos y p + ∑ i ∈ (Weak.short P X).filter
      (fun i => (X.ord.entry i).anchor = y ∧ (X.ord.entry i).grade = p), (X.ord.entry i).weight) = _
  rw [ENNReal.ofReal_add hN (sum_nonneg fun i _ => hw i)]
  congr 1
  unfold Skel.promoted
  rw [tsum_eq_sum (s := Weak.short P X) (fun i hi => by
    rw [ite_neg']; intro h; exact hi ((mem_short_iff P hG i).2 ⟨h.1, h.2.1⟩))]
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hw i, sum_filter]
  refine sum_congr rfl fun i hi => ?_
  have hs := (mem_short_iff P hG i).1 hi
  by_cases h : (X.ord.entry i).anchor = y ∧ (X.ord.entry i).grade = p
  · rw [ite_pos' h, ite_pos' ⟨hs.1, hs.2, h⟩]
  · rw [ite_neg' h, ite_neg' fun h' => h h'.2.2]

/-- **`N^R` grows by at most the skeleton's `resNew`** (W9 drops zero residuals). -/
theorem inter_Nres_le (hP : P.Valid) (hG : X.GradedFinite) (h0 : J0 ω o X) (y : Fin L) (p : ℕ)
    (hN : 0 ≤ X.Nres y p) :
    ENNReal.ofReal ((Weak.out P X).st.Nres y p) ≤ ENNReal.ofReal (X.Nres y p) + Skel.resNew P X y p := by
  have hw : ∀ i, 0 ≤ Weak.Rweight P X i := fun i => (WeakA.Rweight_pos P ω o hP h0 i).le
  show ENNReal.ofReal (X.Nres y p + ∑ i ∈ (Weak.seeds P X).filter
      (fun i => (X.ord.entry i).anchor = y ∧ (X.ord.entry i).grade = p), Weak.Rweight P X i) ≤ _
  rw [ENNReal.ofReal_add hN (sum_nonneg fun i _ => hw i)]
  gcongr
  unfold Skel.resNew
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hw i, sum_filter]
  refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum (Weak.seeds P X))
  refine sum_congr rfl fun i hi => ?_
  have hsel := (Weak.sel_eq P X hG i).1 (mem_filter.1 hi).1
  by_cases h : (X.ord.entry i).anchor = y ∧ (X.ord.entry i).grade = p
  · rw [ite_pos' h, ite_pos' ⟨hsel, h⟩]
  · rw [ite_neg' h, ite_neg' fun h' => h h'.2]

/-! ## The strong step carries the ledger (6.28) -/

/-- **No weight is created by a strong step**: the ledger of `s.out` is the ledger of `I.st` with
the same grades, anchors, weights (S5). No hypothesis (neither `IsStrong` nor `Clears`). -/
theorem StrongData.recInv_out {I : Inter L} (s : StrongData I) :
    Skel.recInv s.out = Skel.recInv I.st := rfl

end Dict

end PX
