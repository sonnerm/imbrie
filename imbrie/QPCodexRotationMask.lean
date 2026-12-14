import imbrie.QPCodexCellRuleOps
import imbrie.QPCodexCellRuleClock
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXEncFChkFix

/-! # Counting the full rule-3 rotation masks by time and site

The price fold visits each exposed rotation occurrence, including repeated
subtrees. Its reach includes the child's full rule-3 reach. A site contributes
one for each occurrence that charges it at the specified time. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX QPBXT QPBXEncFChk
open QPCodex.CellRule

namespace QPCodex.RotationMask

variable {L : ℕ}

/-- Total cardinality of the full masks over rotation occurrences. -/
def maskMass (cells : Cells L) (U : Finset ℤ) :=
  rotationCharge (fun p T R => (mask T (cells p) U R).card) U

/-- Number of rotation occurrences at time `s` whose full mask contains `x`. -/
def maskCount (clk : Clocks) (cells : Cells L) (U : Finset ℤ) (s : ℕ) (x : Fin L) :=
  rotationCharge (fun p T R =>
    if clk p = some s ∧ (x.val : ℤ) ∈ mask T (cells p) U R then 1 else 0) U

/-- The two sides of each rotation cost at most twice its number of mask sites. -/
theorem cpF3_le_maskMass (cells : Cells L) (U : Finset ℤ) :
    ∀ (a : LEx L) (p : List ℕ), cpF3 cells U a p ≤ 2 * maskMass cells U a p
  | .opq _, _ => Nat.zero_le _
  | .un k S _ _ a, p => by
      have ih := cpF3_le_maskMass cells U a (p ++ [0])
      change _ ≤ 2 * (_ + _)
      rw [Nat.mul_add]
      apply Nat.add_le_add _ ih
      cases k with
      | conj T => exact Nat.mul_le_mul_left 2 Finset.card_image_le
      | _ => exact Nat.zero_le _
  | .word _ _ _ _ a _ _ _ _ as, p => by
      change _ ≤ 2 * (_ + _)
      rw [Nat.mul_add, Finset.mul_sum]
      exact Nat.add_le_add (cpF3_le_maskMass cells U a _)
        (Finset.sum_le_sum fun k _ => cpF3_le_maskMass cells U (as k) _)

/-- Finite sums commute with the rotation-occurrence fold. -/
theorem rotationCharge_sum {α : Type*} (I : Finset α)
    (f : α → List ℕ → Op L → Finset ℤ → ℕ) (U : Finset ℤ) :
    ∀ (a : LEx L) (p : List ℕ),
      rotationCharge (fun q T R => ∑ i ∈ I, f i q T R) U a p =
        ∑ i ∈ I, rotationCharge (f i) U a p
  | .opq _, _ => by simp [rotationCharge]
  | .un k S _ _ a, p => by
      simp only [rotationCharge, rotationCharge_sum I f U a, Finset.sum_add_distrib]
      cases k <;> simp
  | .word _ _ _ _ a m _ _ _ as, p => by
      simp only [rotationCharge, rotationCharge_sum I f U a,
        fun k => rotationCharge_sum I f U (as k), Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := (univ : Finset (Fin m))) (t := I)]

private theorem coord_inj : Function.Injective (fun i : Fin L => (i.val : ℤ)) := by
  intro i k h
  change (i.val : ℤ) = (k.val : ℤ) at h
  exact Fin.ext (by exact_mod_cast h)

private theorem mask_subset (W N : Finset (Fin L)) (T : Op L) (R : Finset ℤ) :
    mask T N (img W) R ⊆ img (W ∩ N) := by
  intro z hz
  obtain ⟨i, hi, rfl⟩ := QPBXBitsGeo.mem_img'.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1
  obtain ⟨j, hj, he⟩ := QPBXBitsGeo.mem_img'.mp (Finset.mem_inter.mp hz).2
  have hji : j = i := coord_inj he
  subst j
  exact QPBXBitsGeo.mem_img'.mpr ⟨i, Finset.mem_inter.mpr ⟨hi, (Finset.mem_filter.mp hj).1⟩, rfl⟩

private theorem card_mask_eq (W N : Finset (Fin L)) (T : Op L) (R : Finset ℤ) :
    (mask T N (img W) R).card =
      ∑ x ∈ W ∩ N, if (x.val : ℤ) ∈ mask T N (img W) R then 1 else 0 := by
  let M := mask T N (img W) R
  change M.card = _
  calc
    M.card = ∑ z ∈ img (W ∩ N), if z ∈ M then 1 else 0 := by
      rw [Finset.sum_boole]
      congr 1
      ext z
      simp only [Finset.mem_filter]
      exact ⟨fun hz => ⟨mask_subset W N T R hz, hz⟩, And.right⟩
    _ = _ := by
      have himg : img (W ∩ N) = (W ∩ N).image (fun i : Fin L => (i.val : ℤ)) := by
        ext z
        exact QPBXBitsGeo.mem_img'.trans Finset.mem_image.symm
      rw [himg, Finset.sum_image (fun _ _ _ _ he => (coord_inj (L := L)) he)]

private theorem mask_price_exchange (clk : Clocks) (N : ℕ → Finset (Fin L))
    (W : Finset (Fin L)) (j : ℕ) (hlt : ∀ p s, clk p = some s → s < j)
    (p : List ℕ) (T : Op L) (R : Finset ℤ) :
    let cells := fun q => ((clk q).map N).getD ∅
    (mask T (cells p) (img W) R).card =
      ∑ s ∈ range j, ∑ x ∈ W ∩ N s,
        if clk p = some s ∧ (x.val : ℤ) ∈ mask T (cells p) (img W) R then 1 else 0 := by
  dsimp only
  have hc : clk p = none ∨ ∃ t, clk p = some t := by cases clk p <;> simp
  rcases hc with h | ⟨t, h⟩
  · simp [h, mask, keptSites, runsMeet, img]
  · simp only [h, Option.map_some, Option.getD_some]
    rw [Finset.sum_eq_single t]
    · simpa using card_mask_eq W (N t) T R
    · intro s _ hst
      simp [Ne.symm hst]
    · exact fun ht => False.elim (ht (Finset.mem_range.mpr (hlt p t h)))

/-- Exchange occurrence, time, and site sums. Each mask is paid only inside
the intersection of the root window and the cells born at its own time. -/
theorem maskMass_exchange (clk : Clocks) (N : ℕ → Finset (Fin L)) (W : Finset (Fin L))
    (j : ℕ) (hlt : ∀ p s, clk p = some s → s < j) (a : LEx L) (pos : List ℕ) :
    let cells := fun p => ((clk p).map N).getD ∅
    maskMass cells (img W) a pos =
      ∑ s ∈ range j, ∑ x ∈ W ∩ N s, maskCount clk cells (img W) s x a pos := by
  dsimp only [maskMass, maskCount]
  simp_rw [mask_price_exchange clk N W j hlt]
  rw [rotationCharge_sum]
  exact Finset.sum_congr rfl fun s _ => rotationCharge_sum _ _ _ _ _

/-- The maximum number of full masks containing one site at its birth time
for this term. The value is zero if there are no eligible time-site pairs. -/
def maxMaskCount (clk : Clocks) (cells : Cells L) (N : ℕ → Finset (Fin L))
    (W : Finset (Fin L)) (U : Finset ℤ) (j : ℕ) (a : LEx L) (p : List ℕ) : ℕ :=
  (range j).sup fun s => (W ∩ N s).sup fun x => maskCount clk cells U s x a p

theorem maskCount_le_max {clk : Clocks} {cells : Cells L} {N : ℕ → Finset (Fin L)}
    {W : Finset (Fin L)} {U : Finset ℤ} {j s : ℕ} {a : LEx L} {p : List ℕ} {x : Fin L}
    (hs : s < j) (hx : x ∈ W ∩ N s) :
    maskCount clk cells U s x a p ≤ maxMaskCount clk cells N W U j a p :=
  (Finset.le_sup (f := fun y => maskCount clk cells U s y a p) hx).trans
    (Finset.le_sup (f := fun t => (W ∩ N t).sup fun y => maskCount clk cells U t y a p)
      (Finset.mem_range.mpr hs))

end QPCodex.RotationMask
