import imbrie.ext.bounded_rg.Generations
import imbrie.ext.bounded_rg.MixedPivots

/-! Regeneration of a prescribed entry through a spatial sweep and the first
overlapping return in the bounded-disorder XXZ chain. -/

open MBL MBL.Imbrie MBL.LightCone Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal
noncomputable section
namespace BoundedRG.Jacobi
open BoundedMBL
variable {L : ℕ} {H : Op L}

namespace SweepState

theorem entry_formula (hh : H.IsHermitian) (g : ℝ) (m : Mask L) (S : SweepState H)
    (s t : Config L) :
    let X := S.matrix
    let θ := generationAngle m g X
    ((visit hh g m S).matrix s t).re=
      Real.cos (θ t)*(Real.cos (θ s)*(X s t).re+Real.sin (θ s)*(X (m.swap s) t).re)+
      Real.sin (θ t)*(Real.cos (θ s)*(X s (m.swap t)).re+Real.sin (θ s)*(X (m.swap s) (m.swap t)).re) := by
  rw [visit_matrix]
  change ((pairRows m.swap _*S.matrix*star (pairRows m.swap _)) s t).re=_
  simp only [mul_star_pairRows,pairRows_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,mul_zero,zero_mul,sub_zero]
  ring

/-- A mask different from that of (s,t) can regenerate the entry only
via the other two rows of its pair blocks. These are actual running entries. -/
def regeneration (m : Mask L) (g : ℝ) (X : Op L) (s t : Config L) :=
  let θ := generationAngle m g X
  let u := |Real.sin (θ s)|
  let v := |Real.sin (θ t)|
  u*|(X (m.swap s) t).re| + v*|(X s (m.swap t)).re| + u*v*|(X (m.swap s) (m.swap t)).re|

theorem regenerated_entry (hh : H.IsHermitian) (g : ℝ) (m : Mask L) (S : SweepState H)
    (s t : Config L) : |((visit hh g m S).matrix s t).re| ≤
      |(S.matrix s t).re|+regeneration m g S.matrix s t := by
  let θ := generationAngle m g S.matrix
  let f i j := (S.matrix i j).re
  rw [entry_formula]
  have cosb x : |Real.cos x| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have inner j : |Real.cos (θ s)*f s j+Real.sin (θ s)*f (m.swap s) j| ≤
      |f s j|+|Real.sin (θ s)| * |f (m.swap s) j| := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (cosb _)) le_rfl
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (cosb _)).trans (inner t))
    (mul_le_mul_of_nonneg_left (inner (m.swap t)) (abs_nonneg _))).trans_eq
      (by dsimp [regeneration,θ,f]; ring)

def regenerationSum (hh : H.IsHermitian) (g : ℝ) (s t : Config L) :
    List (Mask L) → SweepState H → ℝ
  | [], _ => 0
  | m::ms, S => regeneration m g S.matrix s t + regenerationSum hh g s t ms (visit hh g m S)

/-- After an exact visit the entire regeneration before the next visit is
bounded by a finite sum, in the actual order of the intervening masks. -/
theorem between_visits (hh : H.IsHermitian) {g : ℝ} (hg : 0<g) (m : Mask L)
    (ms : List (Mask L)) (S : SweepState H) (s : Config L) (far : g ≤ |pivotGap S.matrix s (m.swap s)|) :
    let X := visit hh g m S
    |((sweep hh g ms X).matrix s (m.swap s)).re| ≤ regenerationSum hh g s (m.swap s) ms X := by
  intro X
  have bound (ls : List (Mask L)) (T : SweepState H) :
      |((sweep hh g ls T).matrix s (m.swap s)).re| ≤ |(T.matrix s (m.swap s)).re|+
        regenerationSum hh g s (m.swap s) ls T := by
    induction ls generalizing T with
    | nil => simp [sweep,regenerationSum]
    | cons k rest ih =>
      exact (ih (visit hh g k T)).trans ((add_le_add (regenerated_entry hh g k T s (m.swap s)) (le_refl (regenerationSum hh g s (m.swap s) rest (visit hh g k T)))).trans_eq (by simp [regenerationSum,add_assoc]))
  have z := (generation_residual m hg S.matrix (isHermitian_inEigenbasis hh) S.realH s).1 far
  have e : X.matrix s (m.swap s)=0 := by simpa only [X,visit_matrix] using z
  simpa only [e,Complex.zero_re,abs_zero,zero_add] using bound ms X

def entryBound (X : Op L) (B : ℝ) := ∀ s t, s≠t → |(X s t).re| ≤ B

theorem visit_entry_bound (hh : H.IsHermitian) {g B : ℝ} (hg : 0<g) (m : Mask L) (S : SweepState H)
    (hb : 0 ≤ B) (h : entryBound S.matrix B) : entryBound (visit hh g m S).matrix (2*B) := by
  intro s t ne
  by_cases same : m.swap s=t
  · subst t
    have es := (generation_residual m hg S.matrix (isHermitian_inEigenbasis hh) S.realH s).2
    rw [← visit_matrix hh g m S] at es
    have nz := nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ 4*(S.matrix s (m.swap s)).re^4).trans es)
      (by positivity)
    have sqb := pow_le_pow_left₀ (abs_nonneg _) (h _ _ ne) 2
    rw [sq_abs] at sqb
    nlinarith only [nz,sqb,hb,abs_nonneg (((visit hh g m S).matrix s (m.swap s)).re),
      sq_abs (((visit hh g m S).matrix s (m.swap s)).re)]
  · have other : s≠m.swap t := fun e => same ((congrArg m.swap e).trans (m.inv t))
    rw [entry_formula]
    exact (real_pair_mix_le _ _ _ _ (real_pair_mix_le _ _ _ _ (h _ _ ne) (h _ _ same))
      (real_pair_mix_le _ _ _ _ (h _ _ other) (h _ _ (m.inv.injective.ne ne)))).trans_eq
      (by rw [← mul_assoc,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)])

/-- Generation-one to generation-two test on two distinct masks. They
may overlap in physical space. Only the first gap on this row is tested. -/
theorem two_mask_return (hh : H.IsHermitian) {g B : ℝ} (hg : 0<g) (m k : Mask L)
    (diff : m.bits≠k.bits) (S : SweepState H) (s : Config L) (hb : 0≤B)
    (bd : entryBound S.matrix B) (weak : 2*B ≤ g) (far : g ≤ |pivotGap S.matrix s (m.swap s)|) :
    let T := visit hh g k (visit hh g m S)
    |generationAngle m g T.matrix s| ≤ 12*(B/g)^2 := by
  let X := visit hh g m S
  let t := m.swap s
  have bound := visit_entry_bound hh hg m S hb bd
  have ks : k.swap s ≠ t := fun eq => diff (add_left_cancel (show s+k.bits=s+m.bits from eq)).symm
  have kt : s ≠ k.swap t := fun eq => ks ((congrArg k.swap eq).trans (k.inv t))
  have st : s≠t := Ne.symm (m.moved s)
  let u := 2*B/g
  have theta j : |Real.sin (generationAngle k g X.matrix j)| ≤ u :=
    Real.abs_sin_le_abs.trans ((planeAngle_bound hg ..).trans (div_le_div_of_nonneg_right
      (bound j _ (Ne.symm (k.moved j))) hg.le))
  have up : 0≤u := div_nonneg (by positivity) hg.le
  have u1 : u≤1 := (div_le_one hg).mpr weak
  have gain : regeneration k g X.matrix s t ≤ 3*u*(2*B) := by
    unfold regeneration
    have one := mul_le_mul (theta s) (bound _ _ ks) (abs_nonneg _) up
    have two := mul_le_mul (theta t) (bound _ _ kt) (abs_nonneg _) up
    have prod := (mul_le_mul (theta s) (theta t) (abs_nonneg _) up).trans (mul_le_of_le_one_right up u1)
    have three := mul_le_mul prod (bound _ _ (k.inv.injective.ne st)) (abs_nonneg _) up
    linarith only [one,two,three]
  have z : X.matrix s t=0 := by
    rw [show X.matrix=(visit hh g m S).matrix from rfl,visit_matrix]
    exact (generation_residual m hg S.matrix _ S.realH s).1 far
  have ret := regenerated_entry hh g k X s t
  rw [z,Complex.zero_re,abs_zero,zero_add] at ret
  exact (planeAngle_bound hg ..).trans ((div_le_div_of_nonneg_right (ret.trans gain) hg.le).trans_eq
    (by dsimp [u]; ring))

end SweepState

theorem physical_entryBound (J Δ : ℝ) (ω : Disorder) (o L : ℕ) :
    SweepState.entryBound (boxHam J Δ ω o L) (6*|J|) := by
  intro a b ne
  have eq : boxHam J Δ ω o L a b=(Interaction.hopping J L).total a b := by
    simp [boxHam_eq_zero_add_hopping J Δ ω o,boxHam_zero_diagonal,diagonal_apply_ne _ ne,
      Interaction.hopping,Interaction.total,Matrix.sum_apply]
  rw [eq]
  exact physical_hop_amplitude_bound J a b

theorem law_bare_mask_window (J Δ : ℝ) (o : ℕ) (m : Mask L) (s : Config L) {δ : ℝ} (hδ : 0≤δ) :
    law {ω | |pivotGap (boxHam J Δ ω o L) s (m.swap s)| ≤ δ} ≤ ENNReal.ofReal (δ/2) := by
  let t := m.swap s
  let i := m.anchor
  have flip : s i≠t i := by
    change s m.anchor ≠ s m.anchor + m.bits m.anchor
    simp [m.flipped]
  have charge : |blockCharge {i} s-blockCharge {i} t|=2 := by
    simp only [blockCharge,Finset.sum_singleton]
    generalize s i=a at flip ⊢
    generalize t i=b at flip ⊢
    fin_cases a <;> fin_cases b <;> norm_num [Anderson.zsign] at *
  have neq : blockCharge {i} s≠blockCharge {i} t := by intro h; simp [h] at charge
  have law0 := law_blockCharge_sweep_gap (fun _ => id) (fun _ => 1) J Δ o 0 {i}
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) s t neq 0 δ hδ
  simpa only [pivotGap,sweepGap,hopSweep,sub_zero,Finset.card_singleton,Nat.cast_one,one_mul,charge] using law0

/-- For a prescribed starting row of bounded interacting XXZ, a singleton
field average covers the sole exceptional bare gap. All other rows,
including resonant rows of the intervening rotation, are unrestricted. -/
theorem law_two_mask_return (J Δ : ℝ) (o : ℕ) (m k : Mask L) (diff : m.bits≠k.bits)
    (s : Config L) {g : ℝ} (hg : 0<g) (weak : 12*|J| ≤ g) :
    let hh ω := boxHam_isHermitian J Δ ω o L
    let init ω := SweepState.run (hh ω) (chain_real J Δ (fun j => ω (o+j))) g 0
    let T ω := SweepState.visit (hh ω) g k (SweepState.visit (hh ω) g m (init ω))
    law {ω | 12*((6*|J|)/g)^2 < |generationAngle m g (T ω).matrix s|} ≤ ENNReal.ofReal (g/2) := by
  intro hh init T
  let t := m.swap s
  apply (measure_mono ?_).trans (law_bare_mask_window J Δ o m s hg.le)
  rintro ω big
  change 12*((6*|J|)/g)^2 < |generationAngle m g (T ω).matrix s| at big
  by_contra outside
  have far : g ≤ |pivotGap (boxHam J Δ ω o L) s t| := le_of_lt (lt_of_not_ge outside)
  have ini : (init ω).matrix=boxHam J Δ ω o L := by simp [init,SweepState.run,SweepState.matrix,inEigenbasis]
  apply big.not_ge
  refine SweepState.two_mask_return (hh ω) hg m k diff (init ω) s (by positivity) ?_ (by linarith only [weak]) ?_
  · rw [ini]; exact physical_entryBound J Δ ω o L
  · simpa only [ini] using far

end BoundedRG.Jacobi
