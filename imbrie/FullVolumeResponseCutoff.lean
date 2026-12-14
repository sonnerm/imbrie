import imbrie.FullVolumeResponse
import imbrie.ext.bounded_mbl.RangeSplit

/-! # Truncating the diagonal in an exact dressed inverse -/

noncomputable section
open MBL Matrix BoundedMBL
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FullVolumeResponse

variable {L : ℕ} {ι : Type*} [Fintype ι]

/-- Only terms that meet a flip core can affect its gaps. -/
def touching (A : Interaction L ι) (F : Finset (Fin L)) :=
  A.select fun j => ¬ Disjoint F (A.region j)

theorem touching_gap (A : Interaction L ι) (F : Finset (Fin L)) {s u : Config L}
    (agree : ∀ j ∉ F, s j = u j) :
    (touching A F).energy s-(touching A F).energy u = A.energy s-A.energy u := by
  simp only [Interaction.energy,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases dis : Disjoint F (A.region j)
  · have same : (A.term j s s).re = (A.term j u u).re :=
      A.diagonal_entry_congr j s u fun i hi => agree i (Finset.disjoint_left.mp dis.symm hi)
    simp [touching,Interaction.select,dis,same]
  · simp [touching,Interaction.select,dis]

theorem touching_energy_bound (A : Interaction L ι) (F : Finset (Fin L)) {b : ℝ}
    (bound : A.Bounded 0 b) (s : Config L) : |(touching A F).energy s| ≤ F.card*b := by
  unfold Interaction.energy
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => ?_).trans (Interaction.touch_sum bound F)
  by_cases dis : Disjoint F (A.region j)
  · simp [touching,Interaction.select,dis]
  · simp only [touching,Interaction.select,dis,not_false_eq_true,ite_true,
      Interaction.weight,zero_mul,Real.exp_zero,one_mul,ite_false]
    exact (Complex.abs_re_le_norm (A.term j s s)).trans (entry_le_norm _ _ _)

/-- A doubled floor on short gaps permits exact inversion of the full
dressed diagonal. The difference of the inverse operators depends on the
weighted tail touching the flip core, uniformly in the size of the box. -/
theorem truncated_inverse_secant (D : Interaction L ι) (e : Config L → ℝ)
    (F : Finset (Fin L)) (d : ℕ) (V : Op L) {μ b g : ℝ}
    (μ0 : 0 ≤ μ) (hg : 0 < g) (bound : D.Bounded μ b)
    (b0 : 0 ≤ b)
    (flips : ∀ s u, V s u ≠ 0 → ∀ i ∉ F, s i = u i)
    (floor : ∀ s u, V s u ≠ 0 → 2*g ≤
      |(e s+(D.short d).energy s)-(e u+(D.short d).energy u)|)
    (tail : 2*(F.card*(Real.exp (-μ*d)*b)) ≤ g) :
    ‖swGenerator (fun s => e s+D.energy s) V-
      swGenerator (fun s => e s+(D.short d).energy s) V‖ ≤
      (648/g^2)*(F.card*(Real.exp (-μ*d)*b))*‖V‖ := by
  let X := fun s => e s+D.energy s
  let Y := fun s => e s+(D.short d).energy s
  let Z := touching (D.long d) F
  let cost := (F.card:ℝ)*(Real.exp (-μ*d)*b)
  have db : (D.long d).Bounded 0 (Real.exp (-μ*d)*b) := by
    simpa only [sub_zero] using Interaction.long_bounded μ0 bound d
  have drift (s u : Config L) (nz : V s u ≠ 0) :
      (X s-X u)-(Y s-Y u) = Z.energy s-Z.energy u := by
    rw [touching_gap _ _ (flips s u nz)]
    simp only [X,Y]
    rw [D.split_energy d s,D.split_energy d u]
    ring
  have full (s u : Config L) (nz : V s u ≠ 0) : g ≤ |X s-X u| := by
    have gap := floor s u nz
    have err := Interaction.energy_difference_le db (flips s u nz)
    rw [← touching_gap _ _ (flips s u nz),← drift s u nz] at err
    have h := abs_sub (X s-X u) ((X s-X u)-(Y s-Y u))
    rw [show (X s-X u)-((X s-X u)-(Y s-Y u)) = Y s-Y u by ring] at h
    change 2*g ≤ |Y s-Y u| at gap
    linarith only [gap,err,h,tail]
  have est := active_inverse_secant X Y Z.energy V V hg (show 0 ≤ cost by positivity)
    (touching_energy_bound _ _ db)
    (fun s u h => full s u (h.elim id id))
    (fun s u h => (show g ≤ 2*g by linarith only [hg]).trans (floor s u h)) drift
  simpa only [sub_self,norm_zero,mul_zero,zero_add] using est

end ImbrieModel.Multiscale.FullVolumeResponse
