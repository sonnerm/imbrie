import imbrie.ext.bounded_mbl.BareElimination
import imbrie.ext.bounded_mbl.HopResampling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Field dependence of a regularized two-site rotation -/

open MBL Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section
namespace BoundedMBL

private def ramp (g x : ℝ) := min 1 (max 0 (x/g-1))
private def posInverse (g x : ℝ) := ramp g x / max g x

/-- Odd regularization of the inverse. It turns on linearly between gap
magnitudes `g` and `2g`. -/
def softInverse (g x : ℝ) := posInverse g x-posInverse g (-x)

theorem softInverse_neg (g x : ℝ) : softInverse g (-x) = -softInverse g x := by
  simp [softInverse]

private theorem ramp_mem (g x : ℝ) : 0 ≤ ramp g x ∧ ramp g x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

private theorem posInverse_zero {g x : ℝ} (hg : 0 < g) (hx : x ≤ g) : posInverse g x=0 := by
  have h : x/g-1 ≤ 0 := sub_nonpos.mpr ((div_le_one hg).mpr hx)
  simp [posInverse,ramp,max_eq_left h]

theorem softInverse_zero {g x : ℝ} (hg : 0 < g) (hx : |x| ≤ g) : softInverse g x=0 := by
  rw [softInverse,posInverse_zero hg ((abs_le.mp hx).2),posInverse_zero hg (by linarith [(abs_le.mp hx).1]),sub_self]

private theorem softInverse_pos_eq {g x : ℝ} (hg : 0 < g) (hx : 0 ≤ x) :
    softInverse g x=posInverse g x := by rw [softInverse,posInverse_zero (x := -x) hg (by linarith),sub_zero]

theorem softInverse_eq_inv {g x : ℝ} (hg : 0 < g) (hx : 2*g ≤ |x|) : softInverse g x=x⁻¹ := by
  have pos (y : ℝ) (hy : 2*g ≤ y) : softInverse g y=y⁻¹ := by
    have rat := (le_div_iff₀ hg).mpr hy
    simp [softInverse_pos_eq hg (show 0 ≤ y by linarith),posInverse,ramp,
      max_eq_right (show g ≤ y by linarith),max_eq_right (show 0 ≤ y/g-1 by linarith),
      min_eq_left (show 1 ≤ y/g-1 by linarith)]
  rcases le_total 0 x with h | h
  · exact pos x (by rwa [abs_of_nonneg h] at hx)
  · have e := pos (-x) (by rwa [abs_of_nonpos h] at hx)
    simpa [softInverse_neg] using congrArg Neg.neg e

private theorem posInverse_lip {g : ℝ} (hg : 0 < g) (x y : ℝ) :
    |posInverse g x-posInverse g y| ≤ 2/g^2*|x-y| := by
  let p := max g x
  let q := max g y
  have pg : g ≤ p := le_max_left .. 
  have qg : g ≤ q := le_max_left ..
  have pp := hg.trans_le pg
  have qp := hg.trans_le qg
  have m : |p-q| ≤ |x-y| := by simpa only [p,q,max_comm g] using abs_max_sub_max_le_abs x y g
  have r : |ramp g x-ramp g y| ≤ |x-y|/g := by
    have h₁ := abs_min_sub_min_le_max (1:ℝ) (max 0 (x/g-1)) 1 (max 0 (y/g-1))
    have h₂ := abs_max_sub_max_le_max (0:ℝ) (x/g-1) 0 (y/g-1)
    simp only [sub_self,abs_zero,sub_sub_sub_cancel_right] at h₁ h₂
    simp only [max_eq_right (b := |max 0 (x/g-1)-max 0 (y/g-1)|) (abs_nonneg _),
      max_eq_right (b := |x/g-y/g|) (abs_nonneg _)] at h₁ h₂
    exact (h₁.trans h₂).trans_eq (by rw [← sub_div,abs_div,abs_of_pos hg])
  have inv : |p⁻¹-q⁻¹| ≤ |x-y|/g^2 := by
    rw [show p⁻¹-q⁻¹=(q-p)/(p*q) by field_simp,abs_div,abs_of_pos (mul_pos pp qp),abs_sub_comm q p]
    exact div_le_div₀ (abs_nonneg _) m (sq_pos_of_pos hg) (by simpa only [sq] using mul_le_mul pg qg hg.le pp.le)
  have eq : posInverse g x-posInverse g y =
      (ramp g x-ramp g y)*p⁻¹+ramp g y*(p⁻¹-q⁻¹) := by dsimp [posInverse,p,q]; ring
  rw [eq]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr pp.le),abs_of_nonneg (ramp_mem g y).1]
  have b₁ := mul_le_mul r (inv_anti₀ hg pg) (inv_nonneg.mpr pp.le) (div_nonneg (abs_nonneg _) hg.le)
  have b₂ := mul_le_mul (ramp_mem g y).2 inv (abs_nonneg _) zero_le_one
  calc
    _ ≤ _ := add_le_add b₁ b₂
    _ = _ := by ring

theorem softInverse_lip {g : ℝ} (hg : 0 < g) (x y : ℝ) :
    |softInverse g x-softInverse g y| ≤ 4/g^2*|x-y| := by
  rw [show softInverse g x-softInverse g y=(posInverse g x-posInverse g y)-(posInverse g (-x)-posInverse g (-y))
    by unfold softInverse; ring]
  have h := posInverse_lip hg (-x) (-y)
  rw [neg_sub_neg,abs_sub_comm y x] at h
  exact (abs_sub ..).trans ((add_le_add (posInverse_lip hg x y) h).trans_eq (by ring))

theorem softInverse_bounds {g : ℝ} (hg : 0 < g) (x : ℝ) :
    |softInverse g x| ≤ 1/g ∧ |x| * |softInverse g x| ≤ 1 := by
  have pos (y : ℝ) (hy : 0 ≤ y) : |softInverse g y| ≤ 1/g ∧ |y| * |softInverse g y| ≤ 1 := by
    have a := ramp_mem g y
    have den : 0 < max g y := hg.trans_le (le_max_left ..)
    rw [softInverse_pos_eq hg hy,posInverse,abs_of_nonneg (div_nonneg a.1 den.le),abs_of_nonneg hy]
    refine ⟨div_le_div₀ zero_le_one a.2 hg (le_max_left ..),?_⟩
    rw [← mul_div_assoc,div_le_one den]
    exact (mul_le_mul_of_nonneg_left a.2 hy).trans (by simp)
  rcases le_total 0 x with h | h
  · exact pos x h
  · simpa only [softInverse_neg,abs_neg] using pos (-x) (neg_nonneg.mpr h)

/-- Exact diagonal shift produced by a real rotation through angle
`v * softInverse g d` on a pair with energy difference `d` and hopping `v`. -/
def hopShift (g v d : ℝ) :=
  v*Real.sin (2*(v*softInverse g d))-d*Real.sin (v*softInverse g d)^2

theorem hopShift_lip {g : ℝ} (hg : 0 < g) (v x y : ℝ) :
    |hopShift g v x-hopShift g v y| ≤ 17*(v/g)^2*|x-y| := by
  let θ (d : ℝ) := v*softInverse g d
  let S (d : ℝ) := Real.sin (θ d)
  have slope : |θ x-θ y| ≤ (4*|v|/g^2)*|x-y| := by
    dsimp [θ]; rw [← mul_sub,abs_mul]
    exact (mul_le_mul_of_nonneg_left (softInverse_lip hg x y) (abs_nonneg v)).trans_eq (by ring)
  have ds := (Real.abs_sin_sub_sin_le (θ x) (θ y)).trans slope
  have bd (d : ℝ) : |S d| ≤ |v|/g := by
    refine Real.abs_sin_le_abs.trans ?_
    change |v*softInverse g d| ≤ _
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (softInverse_bounds hg d).1 (abs_nonneg v)).trans_eq (by ring)
  have wd (d : ℝ) : |d*S d| ≤ |v| := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg d)).trans ?_
    change |d| * |v*softInverse g d| ≤ _
    rw [abs_mul,mul_left_comm]
    simpa using mul_le_mul_of_nonneg_left (softInverse_bounds hg d).2 (abs_nonneg v)
  have ax : |Real.sin (2*θ x)-Real.sin (2*θ y)| ≤ 2*((4*|v|/g^2)*|x-y|) := by
    refine (Real.abs_sin_sub_sin_le ..).trans ?_
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left slope (by norm_num)
  have eq : hopShift g v x-hopShift g v y =
      v*(Real.sin (2*θ x)-Real.sin (2*θ y))-
      ((x-y)*(S x*S y)+(x*S x+y*S y)*(S x-S y)) := by dsimp [hopShift,θ,S]; ring
  rw [eq]
  refine (abs_sub ..).trans ((add_le_add_right (abs_add_le ..) _).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_mul]
  have prod := mul_le_mul (bd x) (bd y) (abs_nonneg _) (div_nonneg (abs_nonneg v) hg.le)
  have sum := (abs_add_le ..).trans (add_le_add (wd x) (wd y))
  have upper := add_le_add (mul_le_mul_of_nonneg_left ax (abs_nonneg v))
    (add_le_add (mul_le_mul_of_nonneg_left prod (abs_nonneg (x-y)))
      (mul_le_mul sum ds (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))))
  exact upper.trans_eq (by rw [div_pow,← sq_abs v]; ring)

/-- A real rotation of a Hermitian pair with diagonal entries e,e' and
real hopping v has this diagonal shift at the first label. -/
theorem rotated_pair_diagonal (g v e e' : ℝ) :
    let θ := v*softInverse g (e-e')
    Real.cos θ^2*e + 2*Real.cos θ*Real.sin θ*v + Real.sin θ^2*e' =
      e+hopShift g v (e-e') := by
  dsimp only [hopShift]
  rw [Real.sin_two_mul]
  linear_combination e * Real.sin_sq_add_cos_sq (v * softInverse g (e-e'))

/-- The diagonal obtained by applying the regularized pair formula to
bare energies and a field-independent amplitude at each label. -/
def pairEnergy {L : ℕ} (Δ g : ℝ) (o : ℕ) (p : Config L → Config L)
    (v : Config L → ℝ) (ω : Disorder) (s : Config L) :=
  let e := bareEnergy Δ ω o L
  e s + hopShift g (v s) (e s-e (p s))

theorem bare_gap_field_bound {L : ℕ} (Δ : ℝ) (o : ℕ) (i : Fin L) (s t : Config L)
    (ω : Disorder) (x y : ℝ) :
    let e (z : ℝ) := bareEnergy Δ (Function.update ω (o+i.val) z) o L
    |(e x s-e x t)-(e y s-e y t)| ≤ |x-y| * 2 := by
  intro e
  rw [show e x s-e x t-(e y s-e y t)=(e x s-e y s)-(e x t-e y t) by ring]
  dsimp only [e]
  rw [bareEnergy_field_secant,bareEnergy_field_secant,← mul_sub,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  generalize s i = a
  generalize t i = b
  fin_cases a <;> fin_cases b <;> norm_num [Anderson.zsign]

theorem measurable_bareEnergy {L : ℕ} (Δ : ℝ) (o : ℕ) (u : Config L) :
    Measurable (fun ω => bareEnergy Δ ω o L u) := by
  apply Complex.measurable_re.comp
  unfold boxHam chainHam
  simp only [Matrix.sum_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact Finset.measurable_sum _ fun j _ =>
    ((Complex.measurable_ofReal.comp (measurable_pi_apply _)).mul measurable_const).add measurable_const

theorem measurable_softInverse (g : ℝ) : Measurable (softInverse g) := by
  unfold softInverse posInverse ramp
  fun_prop

theorem pairEnergy_field_bound {L : ℕ} (Δ : ℝ) {g : ℝ} (hg : 0 < g) (o : ℕ)
    (p : Config L → Config L) (v : Config L → ℝ) (ω : Disorder)
    (i : Fin L) (s : Config L) (x y : ℝ) :
    let corr z := pairEnergy Δ g o p v (Function.update ω (o+i.val) z) s -
      bareEnergy Δ (Function.update ω (o+i.val) z) o L s
    |corr x-corr y| ≤ 34*(v s/g)^2*|x-y| := by
  let e (z : ℝ) := bareEnergy Δ (Function.update ω (o+i.val) z) o L
  let d (z : ℝ) := e z s-e z (p s)
  have delta : |d x-d y| ≤ |x-y| * 2 := bare_gap_field_bound Δ o i s (p s) ω x y
  dsimp only [pairEnergy]
  simp only [add_sub_cancel_left]
  refine (hopShift_lip hg (v s) (d x) (d y)).trans ?_
  exact (mul_le_mul_of_nonneg_left delta (by positivity)).trans_eq (by ring)

theorem law_pairEnergy_gap {L : ℕ} (Δ : ℝ) {g : ℝ} (hg : 0 < g) (o : ℕ)
    (p : Config L → Config L) (v : Config L → ℝ) (small : ∀ u,34*(v u/g)^2 ≤ 1/2)
    (i : Fin L) {s t : Config L} (flip : s i ≠ t i) (c ε : ℝ) :
    law {ω | |pairEnergy Δ g o p v ω s-pairEnergy Δ g o p v ω t-c| ≤ ε} ≤
      ENNReal.ofReal ε := by
  have me := measurable_bareEnergy (L := L) Δ o
  have ms := measurable_softInverse g
  apply law_dressed_gap_of_endpoint_lipschitz _ _ Δ o i flip _ c ε
  · intro u
    unfold pairEnergy hopShift
    have md := (me u).sub (me (p u))
    fun_prop (disch := assumption)
  · intro u _ ω x y
    exact (pairEnergy_field_bound Δ hg o p v ω i u x y).trans
      ((mul_le_mul_of_nonneg_right (small u) (abs_nonneg _)).trans_eq (by ring))

def pairRows {L : ℕ} (p : Config L → Config L) (θ : Config L → ℝ) : Op L :=
  Matrix.of fun s t => (if t=s then (Real.cos (θ s):ℂ) else 0) +
    (if t=p s then (Real.sin (θ s):ℂ) else 0)

theorem pairRows_mul {L : ℕ} (p : Config L → Config L) (θ : Config L → ℝ)
    (X : Op L) (s t : Config L) :
    (pairRows p θ*X) s t = Real.cos (θ s)*X s t+Real.sin (θ s)*X (p s) t := by
  simp [pairRows,Matrix.mul_apply,add_mul,ite_mul,Finset.sum_add_distrib]

theorem mul_star_pairRows {L : ℕ} (p : Config L → Config L) (θ : Config L → ℝ)
    (X : Op L) (s t : Config L) :
    (X*star (pairRows p θ)) s t = X s t*Real.cos (θ t)+X s (p t)*Real.sin (θ t) := by
  have entry (k : Config L) : star (pairRows p θ t k) = pairRows p θ t k := by
    unfold pairRows
    simp only [of_apply]
    split_ifs <;> simp [-Complex.ofReal_cos,-Complex.ofReal_sin]
  simp only [Matrix.mul_apply,star_eq_conjTranspose,conjTranspose_apply,entry]
  simp [pairRows,mul_add,mul_ite,Finset.sum_add_distrib]

theorem pairRows_unitary {L : ℕ} (p : Config L → Config L)
    (hp : Function.Involutive p) (θ : Config L → ℝ) (odd : ∀ s, θ (p s) = -θ s) :
    pairRows p θ ∈ unitaryGroup (Config L) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext s t
  rw [mul_star_pairRows]
  by_cases eq : s=t
  · subst t
    by_cases fixed : p s=s
    · have z := odd s
      rw [fixed] at z
      simp [pairRows,fixed,show θ s=0 by linarith]
    · simp [pairRows,fixed,Ne.symm fixed,← sq]
  · by_cases partner : t=p s
    · subst t
      simp [pairRows,hp s,eq,Ne.symm eq,odd]
      ring
    · have far : p t ≠ s := fun h => partner ((hp t).symm.trans (congrArg p h))
      have distinct := hp.injective.ne (Ne.symm eq)
      simp [pairRows,eq,Ne.symm eq,partner,far,distinct]

/-- Real rotations of disjoint configuration pairs give an exact unitary
whose transformed diagonal is determined by just the two paired labels. -/
theorem pair_rotation_diagonal {L : ℕ} (H : Op L) (hH : H.IsHermitian)
    (p : Config L → Config L) (g : ℝ)
    (e v : Config L → ℝ) (diag : ∀ s,(H s s).re=e s)
    (amplitude : ∀ s,p s ≠ s → (H s (p s)).re=v s) :
    let θ (s : Config L) := v s*softInverse g (e s-e (p s))
    ∀ s,((pairRows p θ*H*star (pairRows p θ)) s s).re=e s+hopShift g (v s) (e s-e (p s)) := by
  intro θ s
  rw [mul_star_pairRows,pairRows_mul,pairRows_mul]
  by_cases fixed : p s=s
  · have z : softInverse g 0=0 := by simp [softInverse]
    simp [fixed,θ,hopShift,z,diag]
  · have rev : (H (p s) s).re=v s := by
      rw [← amplitude s fixed]
      simpa only [Complex.star_def,Complex.conj_re] using congrArg Complex.re (hH.apply s (p s))
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,mul_zero,sub_zero,diag,amplitude s fixed,rev]
    refine Eq.trans ?_ (rotated_pair_diagonal g (v s) (e s) (e (p s)))
    dsimp only [θ]
    ring

theorem exists_pair_rotation {L : ℕ} (H : Op L) (hH : H.IsHermitian)
    (p : Config L → Config L) (hp : Function.Involutive p) (g : ℝ)
    (e v : Config L → ℝ) (diag : ∀ s,(H s s).re=e s)
    (amplitude : ∀ s,p s ≠ s → (H s (p s)).re=v s) (symm : ∀ s,v (p s)=v s) :
    ∃ U : unitaryGroup (Config L) ℂ,∀ s,(MBL.Imbrie.inEigenbasis U H s s).re =
      e s+hopShift g (v s) (e s-e (p s)) := by
  let θ (s : Config L) := v s*softInverse g (e s-e (p s))
  have odd (s : Config L) : θ (p s) = -θ s := by
    simp only [θ,symm s,hp s,show e (p s)-e s=-(e s-e (p s)) by ring,softInverse_neg,mul_neg]
  exact ⟨⟨_,pairRows_unitary p hp θ odd⟩,pair_rotation_diagonal H hH p g e v diag amplitude⟩

theorem physical_hop_amplitude_bound {L : ℕ} (J : ℝ) (s t : Config L) :
    |((Interaction.hopping J L).total s t).re| ≤ 6*|J| := by
  let V := Interaction.hopping J L
  by_cases eq : s=t
  · subst t
    simp [Interaction.total,Interaction.hopping,Matrix.sum_apply,cutBond_zero_diag]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp eq
  change |(V.total s t).re| ≤ _
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [Interaction.total,Matrix.sum_apply]
  refine (norm_sum_le ..).trans ?_
  have bound : V.Bounded 0 (6*|J|) := by simpa [V] using Interaction.hopping_bounded J L (le_refl (0:ℝ))
  refine (Finset.sum_le_sum fun k _ => ?_).trans (bound i)
  by_cases inside : i ∈ V.region k
  · simpa [inside,Interaction.weight] using entry_le_norm (V.term k) s t
  · have off := HeavyTail.apply_eq_zero_of_commute_z _ i (V.supported k i inside (pauli 2)).symm s t hi
    simp [inside,off]

/-- A single regularized rotation along a fixed pair of sites in the full
XXZ Hamiltonian. Its actual transformed diagonal has a uniform one-window
bound at every chain length, including for nonzero interaction and hopping. -/
theorem physical_pair_rotation_gap {L : ℕ} (J Δ : ℝ) {g : ℝ} (hg : 0 < g)
    (small : 72*|J| ≤ g) (o : ℕ) (k l : Fin L) :
    ∃ E : Disorder → Config L → ℝ,
      (∀ ω,∃ U : unitaryGroup (Config L) ℂ,∀ s,
        (MBL.Imbrie.inEigenbasis U (boxHam J Δ ω o L) s s).re=E ω s) ∧
      (∀ (ω : Disorder) (i : Fin L) (s : Config L) (x y : ℝ),
        let corr z := E (Function.update ω (o+i.val) z) s -
          bareEnergy Δ (Function.update ω (o+i.val) z) o L s
        |corr x-corr y| ≤ |x-y|/2) ∧
      (∀ (i : Fin L) (s t : Config L),s i ≠ t i → ∀ c ε : ℝ,
        law {ω | |E ω s-E ω t-c| ≤ ε} ≤ ENNReal.ofReal ε) := by
  let p (s : Config L) := s ∘ Equiv.swap k l
  have hp : Function.Involutive p := by intro s; funext j; simp [p]
  let V := Interaction.hopping J L
  let v (s : Config L) := (V.total s (p s)).re
  have herm : V.total.IsHermitian := by
    unfold Interaction.total IsHermitian
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => (cutBond_isHermitian J 0 j).eq
  have small_v (u : Config L) : 34*(v u/g)^2 ≤ 1/2 := by
    have vb : |v u| ≤ 6*|J| := physical_hop_amplitude_bound J u (p u)
    have ratio : |v u/g| ≤ 1/12 := by
      rw [abs_div,abs_of_pos hg,div_le_iff₀ hg]
      linarith
    have squared := pow_le_pow_left₀ (abs_nonneg _) ratio 2
    rw [sq_abs] at squared
    linarith
  refine ⟨pairEnergy Δ g o p v,?_,?_,?_⟩
  · intro ω
    have eq := boxHam_eq_zero_add_hopping (L := L) J Δ ω o
    change boxHam J Δ ω o L=boxHam 0 Δ ω o L+V.total at eq
    apply exists_pair_rotation _ (boxHam_isHermitian ..) p hp g (bareEnergy Δ ω o L) v
    · intro s
      simp [eq,V,Interaction.total,Interaction.hopping,Matrix.sum_apply,cutBond_zero_diag,bareEnergy]
    · intro s ne
      simp [eq,boxHam_zero_diagonal,diagonal_apply_ne _ (Ne.symm ne),v]
    · intro s
      dsimp only [v]
      rw [hp s]
      simpa only [Complex.star_def,Complex.conj_re] using congrArg Complex.re (herm.apply s (p s))
  · intro ω i s x y
    exact (pairEnergy_field_bound Δ hg o p v ω i s x y).trans
      ((mul_le_mul_of_nonneg_right (small_v s) (abs_nonneg _)).trans_eq (by ring))
  · intro i s t flip c ε
    exact law_pairEnergy_gap Δ hg o p v small_v i flip c ε

end BoundedMBL
