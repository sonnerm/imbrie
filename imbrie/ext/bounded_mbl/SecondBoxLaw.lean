import imbrie.ext.bounded_mbl.SecondScale
import imbrie.ext.bounded_mbl.SweepHistory

/-! # Joint probabilities for the physical boxes of the second elimination -/

open MBL MeasureTheory
open scoped ENNReal

noncomputable section
namespace BoundedMBL

/-- Every prescribed center fails the physical gap test in its clipped radius-`p` box. -/
def secondBoxFailures (J Δ g : ℝ) (L p : ℕ) (S : Finset ℕ) : Set Disorder :=
  {ω | ∀ a ∈ S, ∃ j : Fin L, j.val = a ∧
    ¬ BoxSep J Δ ω (residualStart j p) (residualLength j p) g}

theorem secondBoxFailures_mono (J Δ : ℝ) {g d : ℝ} (hd : d ≤ g) (L p : ℕ) (S : Finset ℕ) :
    secondBoxFailures J Δ d L p S ⊆ secondBoxFailures J Δ g L p S := by
  intro ω h a ha
  obtain ⟨j,hj,fail⟩ := h a ha
  exact ⟨j,hj,fun pass => fail (fun s t ne => hd.trans (pass s t ne))⟩

/-- The largest of `2*p+3` residue classes has disjoint boxes. A per-box
probability of at most `q^(2*p+3)` then pays for all prescribed centers. -/
theorem law_secondBoxFailures_of_box_bound {J Δ g : ℝ} {q : ℝ≥0∞}
    (hq : q ≤ 1) (L p : ℕ) (S : Finset ℕ)
    (hrate : ∀ o m, m ≤ 2*p+3 → law {ω | ¬BoxSep J Δ ω o m g} ≤ q^(2*p+3)) :
    law (secondBoxFailures J Δ g L p S) ≤ q^S.card := by
  classical
  obtain ⟨F,hFS,hcard,hcolor⟩ := largest_color (2*p+3) (by omega) S
  let start (a : F) := a.val-(p+1)
  let len (a : F) := min L (a.val+p+2)-start a
  have disjoint : Function.Injective (fun v : (a : F) × Fin (len a) => start v.1+v.2.val) := by
    rintro ⟨a,x⟩ ⟨b,y⟩ he
    change start a+x.val = start b+y.val at he
    have hx := x.isLt
    have hy := y.isLt
    dsimp [start,len] at he hx hy
    have hc : a.val ≡ b.val [MOD 2*p+3] := hcolor _ a.property _ b.property
    have hab : a.val = b.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hd := Nat.le_of_dvd (by omega : 0 < b.val-a.val) hc.dvd'
        omega
      · have hd := Nat.le_of_dvd (by omega : 0 < a.val-b.val) hc.symm.dvd'
        omega
    obtain rfl := Subtype.ext hab
    obtain rfl := Fin.ext (show x.val = y.val by omega)
    rfl
  have sub : secondBoxFailures J Δ g L p S ⊆
      {ω | ∀ a ∈ (Finset.univ : Finset F), ¬ BoxSep J Δ ω (start a) (len a) g} := by
    intro ω hw a _
    obtain ⟨j,hj,hbad⟩ := hw a (hFS a.property)
    simpa [residualStart,residualLength,start,len,hj] using hbad
  refine (measure_mono sub).trans ?_
  rw [law_disjoint_box_failures start len disjoint]
  calc
    _ ≤ ∏ _a : F, q^(2*p+3) := Finset.prod_le_prod fun a _ =>
      hrate (start a) (len a) (by dsimp [len,start]; omega)
    _ = q^((2*p+3)*F.card) := by simp [pow_mul]
    _ ≤ _ := pow_le_pow_of_le_one (bot_le : 0 ≤ q) hq hcard

theorem LLA.law_secondBoxFailures_le {J Δ ν C g : ℝ} (lla : LLA J Δ ν C)
    (hg : 0 < g) {q : ℝ≥0∞} (hq : q ≤ 1) (L p : ℕ) (S : Finset ℕ)
    (hrate : ∀ m ≤ 2*p+3, ENNReal.ofReal (g^ν*C^m) ≤ q^(2*p+3)) :
    law (secondBoxFailures J Δ g L p S) ≤ q^S.card := by
  apply law_secondBoxFailures_of_box_bound hq L p S
  intro o m hm
  exact (lla o m g hg).trans (hrate m hm)

/-- Gap threshold giving a prescribed positive rate `q` at radius `p`. -/
def secondBoxGap (ν C q : ℝ) (p : ℕ) : ℝ :=
  (q^(2*p+3)/(1+|C|)^(2*p+3))^ν⁻¹

theorem secondBoxGap_pos (ν C : ℝ) {q : ℝ} (hq : 0 < q) (p : ℕ) :
    0 < secondBoxGap ν C q p := by
  unfold secondBoxGap
  positivity

/-- Under LLA, one factor of `q` is charged for each prescribed failed box,
including adjacent centers and boxes at the ends of the chain. -/
theorem LLA.law_secondBoxFailures_gap_le {J Δ ν C q : ℝ} (lla : LLA J Δ ν C)
    (hν : 0 < ν) (hq : 0 < q) (hq1 : q ≤ 1) (L p : ℕ) (S : Finset ℕ) :
    law (secondBoxFailures J Δ (secondBoxGap ν C q p) L p S) ≤ (ENNReal.ofReal q)^S.card := by
  apply lla.law_secondBoxFailures_le (secondBoxGap_pos ν C hq p)
    (by simpa using ENNReal.ofReal_le_ofReal hq1) L p S
  intro m hm
  refine (box_rate (secondBoxGap_pos ν C hq p) hm).trans_eq ?_
  rw [← ENNReal.ofReal_pow hq.le]
  apply congrArg ENNReal.ofReal
  rw [secondBoxGap, Real.rpow_inv_rpow (by positivity) hν.ne']
  field_simp

end BoundedMBL
