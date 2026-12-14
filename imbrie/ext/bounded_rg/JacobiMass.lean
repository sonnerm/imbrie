import imbrie.ext.bounded_mbl.ChargeSpectrum
import imbrie.ext.properties.light_cone.LightCone

/-! # Off-diagonal mass under rotations of configuration pairs

A flip mask pairs each spin configuration with the one obtained by adding that
mask modulo two. These matchings partition all off-diagonal entries. Conjugating
within one matching can redistribute inter-pair entries, but preserves their
total squared Hilbert–Schmidt mass.
-/

open MBL MBL.Imbrie Matrix MBL.LightCone
noncomputable section
namespace BoundedRG.Jacobi
open BoundedMBL

variable {L : ℕ}

def mass (H : Op L) : ℝ := ∑ s, ∑ t, Complex.normSq (H s t)
def diagMass (H : Op L) : ℝ := ∑ s, Complex.normSq (H s s)
def offMass (H : Op L) : ℝ := mass H - diagMass H

theorem continuous_offMass : Continuous (offMass : Op L → ℝ) := by
  unfold offMass mass diagMass
  fun_prop

theorem mass_trace (H : Op L) : mass H = (H * star H).trace.re := by
  simp [mass,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.star_eq_conjTranspose,
    Complex.mul_conj]

theorem mass_rotate (U : unitaryGroup (Config L) ℂ) (H : Op L) :
    mass (inEigenbasis U H) = mass H := by
  rw [mass_trace,mass_trace,inEigenbasis,star_mul,star_mul,star_star]
  have eq : (U : Op L)*H*star (U:Op L)*((U:Op L)*(star H*star (U:Op L))) =
      (U : Op L)*(H*star H)*star (U:Op L) := by
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc (star (U:Op L)) (U:Op L),
      Unitary.coe_star_mul_self,one_mul]
  rw [eq,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,one_mul]

def offEntry (H : Op L) (s t : Config L) : ℝ := if s=t then 0 else Complex.normSq (H s t)

theorem offMass_sum (H : Op L) : offMass H = ∑ s, ∑ t, offEntry H s t := by
  have split (s t : Config L) : Complex.normSq (H s t) =
      offEntry H s t + (if t=s then Complex.normSq (H s s) else 0) := by
    by_cases eq : s=t <;> simp [offEntry,eq,Ne.symm]
  unfold offMass mass diagMass
  conv_lhs => enter [1,2,s,2,t]; rw [split]
  simp [Finset.sum_add_distrib]

theorem offMass_nonneg (H : Op L) : 0 ≤ offMass H := by
  rw [offMass_sum]
  apply Finset.sum_nonneg
  intro s _
  apply Finset.sum_nonneg
  intro t _
  unfold offEntry
  split <;> first | exact le_rfl | exact Complex.normSq_nonneg _

theorem offEntry_le (H : Op L) (s t : Config L) : offEntry H s t ≤ offMass H := by
  have pos (a b : Config L) : 0 ≤ offEntry H a b := by unfold offEntry; split <;> first | exact le_rfl | exact Complex.normSq_nonneg _
  rw [offMass_sum]
  exact (Finset.single_le_sum (fun x _ => pos s x) (Finset.mem_univ t)).trans
    (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => pos a b) (Finset.mem_univ s))

def pairLabel (d s : Config L) : Finset (Config L) := {s, s+d}

private theorem twice (d s : Config L) : s+d+d=s := by
  funext i
  change (s i+d i)+d i=s i
  generalize s i=a
  generalize d i=b
  fin_cases a <;> fin_cases b <;> decide

theorem pairLabel_eq (d s t : Config L) : pairLabel d s = pairLabel d t ↔ t=s ∨ t=s+d := by
  constructor
  · intro eq
    have h : t ∈ pairLabel d s := eq ▸ (by simp [pairLabel] : t ∈ pairLabel d t)
    simpa [pairLabel] using h
  · rintro (rfl | rfl)
    · rfl
    · simp [pairLabel,twice,Finset.pair_comm]

def pairedMass (d : Config L) (H : Op L) := ∑ s, offEntry H s (s+d)

theorem sum_pairedMass (H : Op L) : ∑ d, pairedMass d H = offMass H := by
  simp only [pairedMass,offMass_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Equiv.sum_comp (Equiv.addLeft s) (offEntry H s)

abbrev pinch (d : Config L) (H : Op L) := sectorPinch (pairLabel d) H

theorem offMass_pinch (d : Config L) (H : Op L) : offMass (pinch d H) = pairedMass d H := by
  rw [offMass_sum]
  unfold pairedMass
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_eq_single (s+d)]
  · by_cases eq : s=s+d
    · simp [offEntry,eq.symm]
    · simp [offEntry,eq,pinch,sectorPinch,pairLabel_eq]
  · intro t _ ht
    by_cases eq : s=t <;> simp [offEntry,eq,pinch,sectorPinch,pairLabel_eq,ht,Ne.symm]
  · simp

/-- A gate mixes only the two labels in each orbit of its flip mask. -/
def Paired (d : Config L) (A : Op L) : Prop :=
  ∀ s t, pairLabel d s ≠ pairLabel d t → A s t = 0

theorem pinch_rotate (d : Config L) (U : unitaryGroup (Config L) ℂ) (pair : Paired d U)
    (H : Op L) : pinch d (inEigenbasis U H) = inEigenbasis U (pinch d H) := by
  classical
  ext s t
  simp only [pinch,sectorPinch,inEigenbasis,Matrix.of_apply,Matrix.mul_apply,Finset.sum_mul,
    Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
  by_cases st : pairLabel d s = pairLabel d t <;> simp only [st,ite_true,ite_false]
  · apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    by_cases sj : pairLabel d s = pairLabel d j
    · by_cases tk : pairLabel d t = pairLabel d k
      · rw [ite_eq_left (sj.symm.trans (st.trans tk))]
      · simp [pair t k tk]
    · simp [pair s j sj]
  · symm
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro j _
    by_cases sj : pairLabel d s = pairLabel d j
    · by_cases tk : pairLabel d t = pairLabel d k
      · have jk : pairLabel d j ≠ pairLabel d k := fun h => st (sj.trans (h.trans tk.symm))
        simp [jk]
      · simp [pair t k tk]
    · simp [pair s j sj]

private theorem diagMass_pinch (d : Config L) (H : Op L) : diagMass (pinch d H) = diagMass H := by
  simp [diagMass,pinch,sectorPinch]

/-- The total descent is exactly the descent on the selected pairs.
Previously treated masks may regain entries at a later iteration. -/
theorem descent_identity (d : Config L) (U : unitaryGroup (Config L) ℂ) (pair : Paired d U)
    (H : Op L) : offMass (inEigenbasis U H) =
      offMass H - pairedMass d H + pairedMass d (inEigenbasis U H) := by
  rw [← offMass_pinch,← offMass_pinch]
  unfold offMass
  rw [diagMass_pinch,diagMass_pinch,pinch_rotate d U pair,mass_rotate,mass_rotate]
  ring

theorem exists_exact_pair_gate (d : Config L) (H : Op L) (herm : H.IsHermitian) :
    ∃ U : unitaryGroup (Config L) ℂ, Paired d U ∧ pairedMass d (inEigenbasis U H)=0 := by
  obtain ⟨U,pair,exactD⟩ := sectorFrame (pairLabel d) H herm
  refine ⟨U,pair,?_⟩
  rw [← offMass_pinch,pinch_rotate d U pair,exactD,offMass_sum]
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro t _
  by_cases eq : s=t <;> simp [offEntry,eq,diagonal_apply_ne]

end BoundedRG.Jacobi
