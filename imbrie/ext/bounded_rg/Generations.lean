import imbrie.ext.bounded_rg.GenerationGate
import imbrie.ext.bounded_rg.Iteration

/-! Fixed spatial sweeps, with every nonzero mask of diameter at most k
visited once at generation k. -/

open MBL MBL.Imbrie MBL.LightCone Matrix Filter
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
namespace BoundedRG.Jacobi
open BoundedMBL
variable {L : ℕ}

theorem chain_real (J Δ : ℝ) (h : ℕ → ℝ) : realEntries (chainHam J Δ L h) := by
  have site (i : Fin L) (s t : Config L) : (siteOp i (pauli 2) s t).im=0 := by
    simp only [siteOp,Matrix.of_apply]
    split
    · generalize s i=a; generalize t i=b
      fin_cases a <;> fin_cases b <;> norm_num [pauli]
    · rfl
  have pair (i j : Fin L) (ne : i≠j) (s t : Config L) :
      (hop i j s t).im=0 ∧ (zz i j s t).im=0 := by
    simp only [hop,zz,Matrix.add_apply,Anderson.siteOp_mul_siteOp_apply ne,Complex.add_im]
    split_ifs
    · generalize s i=a; generalize s j=b; generalize t i=c; generalize t j=e
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;> norm_num [pauli]
    · simp
  intro s t
  simp only [chainHam,Matrix.sum_apply,Complex.im_sum]
  apply Finset.sum_eq_zero
  intro i _
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Complex.add_im,Complex.mul_im,
    Complex.ofReal_im,site,mul_zero,zero_mul,add_zero,zero_add]
  split_ifs with hi
  · have ne : i ≠ (⟨i.val+1,hi⟩ : Fin L) := fun eq => by have := congrArg Fin.val eq; simp at this
    simp [Matrix.smul_apply,Complex.mul_im,(pair i _ ne s t).1,(pair i _ ne s t).2]
  · rfl

private def makeMask (d : {d : Config L // d≠0}) : Mask L := by
  classical
  let S := Finset.univ.filter fun i => d.val i≠0
  have nonempty : S.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp d.property
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let a := S.min' nonempty
  have ha := (Finset.mem_filter.mp (Finset.min'_mem S nonempty)).2
  refine ⟨d.val,a,?_⟩
  change d.val a≠0 at ha
  have lt := (d.val a).isLt
  exact Fin.ext (by change (d.val a).val=1; have hn : (d.val a).val≠0 := fun h => ha (Fin.ext h); omega)

def spatialMasks (L : ℕ) : List (Mask L) :=
  ((Finset.univ.toList.map (makeMask (L := L))).mergeSort fun a b => decide (a.anchor ≤ b.anchor))

theorem spatialMasks_cover (d : Config L) (hd : d≠0) : ∃ m ∈ spatialMasks L,m.bits=d := by
  let m := makeMask ⟨d,hd⟩
  refine ⟨m,(List.mergeSort_perm _ _).mem_iff.mpr ?_,rfl⟩
  exact List.mem_map.mpr ⟨⟨d,hd⟩,by simp,rfl⟩

theorem spatialMasks_once (L : ℕ) : ((spatialMasks L).map Mask.bits).Nodup := by
  apply ((List.mergeSort_perm _ _).map Mask.bits).nodup_iff.mpr
  rw [List.map_map]
  exact (Finset.nodup_toList _).map (show Function.Injective (Mask.bits ∘ makeMask (L := L))
    from fun _ _ eq => Subtype.ext eq)

def generation (L k : ℕ) : List (Mask L) :=
  (spatialMasks L).filter fun m => decide (∀ i j, m.bits i≠0 → m.bits j≠0 → i.val ≤ j.val+k)

theorem generation_full (k : ℕ) (hk : L≤k) : generation L k=spatialMasks L := by
  apply List.filter_eq_self.mpr
  intro m _
  apply decide_eq_true
  intro i j _ _
  have := i.isLt
  omega

/-- Common frame and reality of its Hamiltonian, including after every
intermediate mask in a generation. -/
structure SweepState (H : Op L) where
  frame : unitaryGroup (Config L) ℂ
  realH : realEntries (inEigenbasis frame H)

namespace SweepState
variable {H : Op L}
abbrev matrix (S : SweepState H) := inEigenbasis S.frame H
abbrev energy (S : SweepState H) := offMass S.matrix

private theorem compose (U V : unitaryGroup (Config L) ℂ) :
    inEigenbasis (U*V) H=inEigenbasis U (inEigenbasis V H) := by
  simp [inEigenbasis,Matrix.mul_assoc]

def visit (hh : H.IsHermitian) (g : ℝ) (m : Mask L) (S : SweepState H) : SweepState H where
  frame := generationRotation m g S.matrix (isHermitian_inEigenbasis hh)*S.frame
  realH := by rw [compose]; exact generation_real _ _ _ _ S.realH

theorem visit_matrix (hh : H.IsHermitian) (g : ℝ) (m : Mask L) (S : SweepState H) :
    (visit hh g m S).matrix=inEigenbasis (generationRotation m g S.matrix (isHermitian_inEigenbasis hh)) S.matrix :=
  compose .. 

private theorem mass_formula (m : Mask L) (S : SweepState H) :
    pairedMass m.bits S.matrix=∑ s,(S.matrix s (m.swap s)).re^2 := by
  unfold pairedMass
  apply Finset.sum_congr rfl
  intro s _
  rw [offEntry,ite_eq_right (show s ≠ s+m.bits from Ne.symm (m.moved s))]
  change (S.matrix s (m.swap s)).re*(S.matrix s (m.swap s)).re+
    (S.matrix s (m.swap s)).im*(S.matrix s (m.swap s)).im=_
  rw [S.realH]; ring

theorem visit_descent (hh : H.IsHermitian) {g : ℝ} (hg : 0<g) (m : Mask L) (S : SweepState H) :
    let T := visit hh g m S
    T.energy ≤ S.energy ∧ ∀ s, let v := (S.matrix s (m.swap s)).re
      4*v^4 ≤ (g^2+4*v^2)*(S.energy-T.energy) := by
  intro T
  let loss s := (S.matrix s (m.swap s)).re^2-(T.matrix s (m.swap s)).re^2
  have entry s := (generation_residual m hg S.matrix (isHermitian_inEigenbasis hh) S.realH s).2
  have h s : 4*(S.matrix s (m.swap s)).re^4 ≤ (g^2+4*(S.matrix s (m.swap s)).re^2)*loss s := by
    simpa only [loss,T,visit_matrix] using entry s
  have pos s : 0 ≤ loss s := nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ 4*(S.matrix s (m.swap s)).re^4).trans (h s)) (by positivity)
  have total : S.energy-T.energy=∑ s,loss s := by
    have e := descent_identity m.bits _ (generation_paired m g S.matrix (isHermitian_inEigenbasis hh)) S.matrix
    rw [← visit_matrix hh g m S] at e
    change T.energy=S.energy-pairedMass m.bits S.matrix+pairedMass m.bits T.matrix at e
    rw [mass_formula,mass_formula] at e
    rw [Finset.sum_sub_distrib]
    linarith
  constructor
  · exact sub_nonneg.mp (total ▸ Finset.sum_nonneg fun s _ => pos s)
  · intro s
    exact (h s).trans (mul_le_mul_of_nonneg_left ((Finset.single_le_sum (fun j _ => pos j)
      (Finset.mem_univ s)).trans_eq total.symm) (by positivity))

def sweep (hh : H.IsHermitian) (g : ℝ) : List (Mask L) → SweepState H → SweepState H
  | [], S => S
  | m::ms, S => sweep hh g ms (visit hh g m S)

theorem sweep_le (hh : H.IsHermitian) {g : ℝ} (hg : 0<g) (ms : List (Mask L)) (S : SweepState H) :
    (sweep hh g ms S).energy ≤ S.energy := by
  induction ms generalizing S with
  | nil => rfl
  | cons m ms ih => exact (ih _).trans (visit_descent hh hg m S).1

def run (hh : H.IsHermitian) (realH : realEntries H) (g : ℝ) : ℕ → SweepState H
  | 0 => ⟨1,by simpa [inEigenbasis] using realH⟩
  | k+1 => sweep hh g (generation L k) (run hh realH g k)

end SweepState
end BoundedRG.Jacobi
