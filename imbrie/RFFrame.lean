import imbrie.RFDefs
import imbrie.RUInst
import imbrie.PrefixInventory

/-! # RF · `FrameExp` of the prefix's start frame at general `L` (item D1 of the RU round)

* `run_U`: `(Prefix.run … m).U = frameProduct (stageRot …) m` (the frame equation).
* `genInt_total`, `genInt_skew`, `genInt_intervals`, `genInt_bounded`: a list of generators of
  one degree `d`, short, with through-site amplitude sums `≤ a`, is a skew interval interaction
  bounded at rate `lam ≥ 0` by `3 e^{lam (d+2)} a`.
* `frameExp_run`: under the prefix inventory's `Conditions` (positive `τ₀`, `ε`, a hard mask,
  amplitudes `≤ 1`, cutoff profile `≤ C`), `FrameExp (Prefix.run … m).U lam (Σ_{k<m} ell …)`,
  every `L`, every `lam ≥ 0`. Source of the strength: `Prefix.Inventory.run_inputs`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator

namespace PX.RF

open MBL ImbrieModel
open Birth.Stage (Numerics Cutoff)
open Birth.Geometry (Ival)
open Prefix.Inventory (Conditions inv amp atSite tally)

section GenInt
variable {L : ℕ}

/-! ## A list of generators as an interaction -/

theorem genInt_total (gs : List (Prefix.Generator L)) : (genInt gs).total = Prefix.total gs := by
  unfold BoundedMBL.Interaction.total Prefix.total
  simp only [genInt, List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem gs Prefix.Term.value

theorem genInt_skew (gs : List (Prefix.Generator L)) :
    star (genInt gs).total = -(genInt gs).total := by
  rw [genInt_total]
  exact Prefix.gen_total_skew gs

theorem mem_bufRegion {b : Bool} (x : Prefix.Term L b) (i : Fin L) :
    i ∈ bufRegion x ↔ Prefix.InBuffer x.visit i := by
  simp only [bufRegion, Finset.mem_filter, Finset.mem_univ, true_and]

theorem genInt_intervals (gs : List (Prefix.Generator L)) : (genInt gs).Intervals := by
  intro k _ j hj l hl m hm
  change m ∈ bufRegion _
  change j ∈ bufRegion _ at hj
  change l ∈ bufRegion _ at hl
  rw [mem_bufRegion] at hj hl ⊢
  rw [Finset.mem_Icc] at hm
  have h1 : (j.val : ℤ) ≤ m.val := by exact_mod_cast hm.1
  have h2 : (m.val : ℤ) ≤ l.val := by exact_mod_cast hm.2
  unfold Prefix.InBuffer at *
  omega

theorem card_bufRegion_le {b : Bool} (x : Prefix.Term L b) :
    (bufRegion x).card ≤ x.visit.len + 2 := by
  have h : (bufRegion x).card ≤ (Finset.Icc (x.visit.lo - 1) (x.visit.hi + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun i : Fin L => (i.val : ℤ))
    · intro i hi
      have hi' := (mem_bufRegion x i).1 hi
      unfold Prefix.InBuffer at hi'
      simp only [Finset.coe_Icc, Set.mem_Icc]
      constructor <;> omega
    · intro i _ j _ e
      simp only at e
      exact Fin.ext (by exact_mod_cast e)
  refine h.trans ?_
  rw [Int.card_Icc]
  unfold Ival.len Ival.hi
  omega

/-- If a term's buffer contains `i`, its visit contains `i − 1`, `i` or `i + 1`. -/
theorem visit_near {b : Bool} (x : Prefix.Term L b) (i : Fin L) (h : i ∈ bufRegion x) :
    x.visit.Mem ((i.val : ℤ) - 1) ∨ x.visit.Mem (i.val : ℤ) ∨ x.visit.Mem ((i.val : ℤ) + 1) := by
  rw [mem_bufRegion] at h
  unfold Prefix.InBuffer at h
  unfold Ival.Mem Ival.hi at *
  omega

/-- **The strength of one stage.** Generators of one degree `d`, short, with through-site
amplitude sums `≤ a`, are bounded at rate `lam ≥ 0` by `3 e^{lam (d+2)} a` on their buffers. -/
theorem genInt_bounded (gs : List (Prefix.Generator L)) (d : ℕ) {lam a : ℝ} (hlam : 0 ≤ lam)
    (hdeg : ∀ g ∈ gs, g.degree = d) (hshort : ∀ g ∈ gs, Prefix.Inventory.Short g)
    (hinv : ∀ z, inv gs d z ≤ a) :
    (genInt gs).Bounded lam (3 * Real.exp (lam * ((d : ℝ) + 2)) * a) := by
  intro i
  set E := Real.exp (lam * ((d : ℝ) + 2)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  let f : Prefix.Generator L → ℝ := fun g =>
    atSite d ((i.val : ℤ) - 1) g + atSite d (i.val : ℤ) g + atSite d ((i.val : ℤ) + 1) g
  have point : ∀ k : Fin gs.length,
      (if i ∈ (genInt gs).region k then (genInt gs).weight lam k else 0) ≤ E * f (gs.get k) := by
    intro k
    have hmem : gs.get k ∈ gs := List.get_mem gs k
    set g := gs.get k with hg
    have n1 := Prefix.Inventory.site_nonneg d ((i.val : ℤ) - 1) g
    have n2 := Prefix.Inventory.site_nonneg d (i.val : ℤ) g
    have n3 := Prefix.Inventory.site_nonneg d ((i.val : ℤ) + 1) g
    split_ifs with hi
    · change Real.exp (lam * ((bufRegion g).card : ℝ)) * ‖g.value‖ ≤ E * f g
      have hcard : ((bufRegion g).card : ℝ) ≤ (d : ℝ) + 2 := by
        have h1 := card_bufRegion_le g
        have h2 : g.visit.len ≤ d := (hdeg g hmem) ▸ hshort g hmem
        exact_mod_cast (show (bufRegion g).card ≤ d + 2 by omega)
      have hw : Real.exp (lam * ((bufRegion g).card : ℝ)) ≤ E :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hcard hlam)
      have hn : ‖g.value‖ ≤ amp g :=
        GraphRotation.ConnectorGraded.TailBound.op_norm_le _ _
          (Prefix.Inventory.abs_row_le_amp g)
      have hamp : amp g ≤ f g := by
        have hd := hdeg g hmem
        rcases visit_near g i hi with h | h | h
        · have e : atSite d ((i.val : ℤ) - 1) g = amp g := by
            simp only [atSite, hd, h, and_self, ↓reduceIte]
          exact e ▸ le_add_of_le_of_nonneg (le_add_of_nonneg_right n2) n3
        · have e : atSite d (i.val : ℤ) g = amp g := by
            simp only [atSite, hd, h, and_self, ↓reduceIte]
          exact e ▸ le_add_of_le_of_nonneg (le_add_of_nonneg_left n1) n3
        · have e : atSite d ((i.val : ℤ) + 1) g = amp g := by
            simp only [atSite, hd, h, and_self, ↓reduceIte]
          exact e ▸ le_add_of_nonneg_left (add_nonneg n1 n2)
      calc Real.exp (lam * ((bufRegion g).card : ℝ)) * ‖g.value‖ ≤ E * amp g :=
            mul_le_mul hw hn (norm_nonneg _) hE0
        _ ≤ E * f g := mul_le_mul_of_nonneg_left hamp hE0
    · exact mul_nonneg hE0 (add_nonneg (add_nonneg n1 n2) n3)
  have hsum : ∑ k : Fin gs.length, E * f (gs.get k) =
      E * (inv gs d ((i.val : ℤ) - 1) + inv gs d (i.val : ℤ) + inv gs d ((i.val : ℤ) + 1)) := by
    rw [← Finset.mul_sum]
    congr 1
    simp only [List.get_eq_getElem]
    rw [Fin.sum_univ_fun_getElem gs f, Prefix.Inventory.inv_tally, Prefix.Inventory.inv_tally,
      Prefix.Inventory.inv_tally, ← Prefix.Inventory.tally_add, ← Prefix.Inventory.tally_add]
    rfl
  calc (∑ k, if i ∈ (genInt gs).region k then (genInt gs).weight lam k else 0)
      ≤ ∑ k : Fin gs.length, E * f (gs.get k) := Finset.sum_le_sum fun k _ => point k
    _ = E * (inv gs d ((i.val : ℤ) - 1) + inv gs d (i.val : ℤ) + inv gs d ((i.val : ℤ) + 1)) :=
        hsum
    _ ≤ E * (a + a + a) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hinv _) (hinv _)) (hinv _)) hE0
    _ = 3 * E * a := by
        rw [show a + a + a = 3 * a from by
          rw [show (3 : ℝ) = 1 + 1 + 1 from by exact_mod_cast (rfl : 3 = 1 + 1 + 1),
            add_mul, add_mul, one_mul], mul_left_comm, ← mul_assoc]

end GenInt

/-! ## The prefix's frame -/

/-- **The frame equation**: the prefix's frame after `m` stages is the product of the stage
rotations. -/
theorem run_U (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ) (ω : Disorder)
    (o : ℤ) (L m : ℕ) :
    (Prefix.run χ n N mask γ ω o L m).U =
      BoundedMBL.frameProduct (stageRot χ n N mask γ ω o L) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show Prefix.rotation (stageGens χ n N mask γ ω o L m) * (Prefix.run χ n N mask γ ω o L m).U =
      stageRot χ n N mask γ ω o L m * BoundedMBL.frameProduct (stageRot χ n N mask γ ω o L) m
    rw [ih]
    rfl

theorem ell_nonneg {C lam B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (m : ℕ) : 0 ≤ ell C lam B m :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg 3) (Real.exp_pos _).le)
    (mul_nonneg hC (pow_nonneg (mul_nonneg (pow_nonneg
      (mul_nonneg (Nat.cast_nonneg 8) (Real.exp_pos _).le) _) hB) _))

/-- **`FrameExp` of the prefix's frame**, every `L`, every rate `lam ≥ 0`, under the inventory's
`Conditions`: `ℓ₀ = Σ_{k<m} ell C lam (|γ|/δ_*) k`. -/
theorem frameExp_run {χ : Cutoff} {n : Numerics} {mask : ℤ → Bool} {ω : Disorder} {C : ℝ}
    (h : Conditions χ n mask ω C) (N : ℕ) (γ : ℝ) (o : ℤ) (L m : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    RU.FrameExp (Prefix.run χ n N mask γ ω o L m).U lam
      (∑ k ∈ Finset.range m, ell C lam (|γ| / Prefix.Inventory.δstar n) k) := by
  rw [run_U]
  have hB : 0 ≤ |γ| / Prefix.Inventory.δstar n := div_nonneg (abs_nonneg _) h.positive.le
  refine RU.frameExp_of_frameProduct (stageInt χ n N mask γ ω o L) (stageRot χ n N mask γ ω o L)
    (ell C lam (|γ| / Prefix.Inventory.δstar n)) m (fun k _ => genInt_intervals _)
    (fun k _ => ell_nonneg h.nonneg hB k) (fun k _ => ?_) (fun k _ => ?_)
    (fun k _ => genInt_skew _)
  · have hI := Prefix.Inventory.run_inputs h N γ o L k
    have hb := genInt_bounded (stageGens χ n N mask γ ω o L k) (k + 1) hlam hI.grade hI.genShort
      hI.genInv
    have e : 3 * Real.exp (lam * (((k + 1 : ℕ) : ℝ) + 2)) *
        (C * Prefix.Inventory.base C k γ (Prefix.Inventory.δstar n) ^ (k + 1)) =
        ell C lam (|γ| / Prefix.Inventory.δstar n) k := by
      unfold ell Prefix.Inventory.base
      rw [Nat.cast_add, Nat.cast_one, add_assoc,
        show (1 : ℝ) + 2 = 3 from by exact_mod_cast (rfl : 1 + 2 = 3)]
    rw [← e]
    exact hb
  · show (Prefix.rotation (stageGens χ n N mask γ ω o L k) : Op L) =
      NormedSpace.exp (genInt (stageGens χ n N mask γ ω o L k)).total
    rw [genInt_total]
    rfl

end PX.RF
