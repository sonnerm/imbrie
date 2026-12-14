import imbrie.ext.bounded_rg.SpectatorProfile
import imbrie.ext.bounded_rg.RepeatedPivot

/-! A pair rotation for a prescribed flip mask. It exactly eliminates a real
hopping above a fixed gap resolution. At a degeneracy the first flipped
site fixes the orientation; no comparison with other masks is involved. -/

open MBL MBL.Imbrie MBL.LightCone Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedRG.Jacobi
open BoundedMBL
variable {L : ℕ}

def realEntries (H : Op L) := ∀ s t, (H s t).im=0

structure Mask (L : ℕ) where
  bits : Config L
  anchor : Fin L
  flipped : bits anchor=1

namespace Mask

def swap (m : Mask L) (s : Config L) := s+m.bits

theorem inv (m : Mask L) : Function.Involutive m.swap := by
  intro s
  funext i
  change s i+m.bits i+m.bits i=s i
  generalize s i=a; generalize m.bits i=b
  fin_cases a <;> fin_cases b <;> decide

theorem moved (m : Mask L) (s : Config L) : m.swap s ≠ s := by
  intro eq
  have h := congrFun eq m.anchor
  change s m.anchor + m.bits m.anchor = s m.anchor at h
  simp [m.flipped] at h

end Mask

/-- Signed denominator, equal to the actual gap above resolution g. -/
def signedGap (g d : ℝ) (bit : Fin 2) :=
  if 0 < d then max g d else if d < 0 then -(max g (-d)) else if bit=0 then g else -g

private theorem signed_neg (g d : ℝ) (bit : Fin 2) :
    signedGap g (-d) (bit+1) = -signedGap g d bit := by
  rcases lt_trichotomy d 0 with h|h|h
  · simp [signedGap,h,not_lt.mpr h.le]
  · subst d; fin_cases bit <;> norm_num [signedGap]
  · simp [signedGap,h,not_lt.mpr h.le]

theorem signed_far {g d : ℝ} (hg : 0<g) (far : g ≤ |d|) (bit : Fin 2) :
    signedGap g d bit=d := by
  rcases lt_trichotomy d 0 with h|h|h
  · rw [abs_of_neg h] at far
    simp [signedGap,h,not_lt.mpr h.le,max_eq_right far]
  · subst d; simp at far; linarith
  · rw [abs_of_pos h] at far
    simp [signedGap,h,max_eq_right far]

theorem signed_abs {g : ℝ} (hg : 0<g) (d : ℝ) (bit : Fin 2) :
    |signedGap g d bit|=max g |d| := by
  rcases lt_trichotomy d 0 with h|h|h
  · simp [signedGap,h,not_lt.mpr h.le,abs_of_neg h,abs_of_nonneg (hg.le.trans (le_max_left ..))]
  · subst d; simp [signedGap,hg.le]; split <;> simp [abs_of_pos hg]
  · simp [signedGap,h,abs_of_pos h,abs_of_nonneg (hg.le.trans (le_max_left ..))]

def planeAngle (g d v : ℝ) (bit : Fin 2) := Real.arctan (2*v/signedGap g d bit)/2

theorem planeAngle_bound_max {g : ℝ} (hg : 0<g) (d v : ℝ) (bit : Fin 2) :
    |planeAngle g d v bit| ≤ |v|/max g |d| := by
  rw [planeAngle,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (div_le_div_of_nonneg_right Real.abs_arctan_le_abs (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),signed_abs hg]
  exact le_of_eq (by ring)

theorem planeAngle_bound {g : ℝ} (hg : 0<g) (d v : ℝ) (bit : Fin 2) :
    |planeAngle g d v bit| ≤ |v|/g :=
  (planeAngle_bound_max hg ..).trans (div_le_div_of_nonneg_left (abs_nonneg v) hg (le_max_left ..))

private theorem plane_residual {g : ℝ} (hg : 0<g) (d v : ℝ) (bit : Fin 2) :
    let x := 2*planeAngle g d v bit
    let w := v*Real.cos x-d/2*Real.sin x
    (g ≤ |d| → w=0) ∧ 4*v^4 ≤ (g^2+4*v^2)*(v^2-w^2) := by
  intro x w
  let r := signedGap g d bit
  have rn : r≠0 := abs_pos.mp (by rw [show |r|=max g |d| from signed_abs hg ..]; exact hg.trans_le (le_max_left ..))
  have phi : x=Real.arctan (2*v/r) := by dsimp [x,planeAngle,r]; ring
  have expr : w=v*(1-d/r)/Real.sqrt (1+(2*v/r)^2) := by
    dsimp only [w]
    rw [phi,Real.cos_arctan,Real.sin_arctan]; ring
  have far (hd : g ≤ |d|) : w=0 := by
    have eq : r=d := signed_far hg hd bit
    rw [expr,← eq,div_self rn,sub_self,mul_zero,zero_div]
  refine ⟨far,?_⟩
  by_cases high : g ≤ |d|
  · rw [far high]; nlinarith [sq_nonneg (g*v)]
  have rg : |r|=g := (signed_abs hg ..).trans (max_eq_left (le_of_not_ge high))
  have rsq : r^2=g^2 := by rw [← rg,sq_abs]
  have sign : 0 ≤ d/r := by
    rcases lt_trichotomy d 0 with h|h|h
    · exact by rw [div_eq_mul_inv]; exact mul_nonneg_of_nonpos_of_nonpos h.le (inv_nonpos.mpr (by simp [r,signedGap,h,not_lt.mpr h.le,hg.le]))
    · simp [h]
    · exact div_nonneg h.le (by simp [r,signedGap,h,hg.le])
  have small : d/r ≤ 1 := (le_abs_self _).trans (by rw [abs_div,rg]; exact (div_le_one hg).mpr (le_of_not_ge high))
  have saving : (1-d/r)^2 ≤ 1 := by nlinarith [mul_nonneg sign (sub_nonneg.mpr small)]
  have pos : 0 < 1+(2*v/r)^2 := by positivity
  have sqw : w^2*(1+(2*v/r)^2)=v^2*(1-d/r)^2 := by
    rw [expr,div_pow,Real.sq_sqrt pos.le,div_mul_cancel₀ _ pos.ne',mul_pow]
  have algebra : (g^2+4*v^2)*w^2 = g^2*(v^2*(1-d/r)^2) := by
    rw [← sqw,← rsq]
    field_simp
    ring
  have bound := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left saving (sq_nonneg v)) (sq_nonneg g)
  nlinarith only [algebra,bound]

def generationAngle (m : Mask L) (g : ℝ) (H : Op L) (s : Config L) :=
  planeAngle g (pivotGap H s (m.swap s)) (H s (m.swap s)).re (s m.anchor)

theorem generationAngle_swap (m : Mask L) (g : ℝ) (H : Op L) (hh : H.IsHermitian) (s : Config L) :
    generationAngle m g H (m.swap s) = -generationAngle m g H s := by
  have re : (H (m.swap s) s).re=(H s (m.swap s)).re := by
    simpa only [Complex.star_def,Complex.conj_re] using congrArg Complex.re (hh.apply s (m.swap s))
  simp only [generationAngle,m.inv s,pivotGap,re,planeAngle,
    show (H (m.swap s) (m.swap s)).re-(H s s).re = -((H s s).re-(H (m.swap s) (m.swap s)).re) by ring,
    show m.swap s m.anchor=s m.anchor+1 by simp [Mask.swap,m.flipped],signed_neg,div_neg,Real.arctan_neg,neg_div]

def generationRotation (m : Mask L) (g : ℝ) (H : Op L) (hh : H.IsHermitian) :
    unitaryGroup (Config L) ℂ :=
  ⟨pairRows m.swap (generationAngle m g H),pairRows_unitary _ m.inv _ (generationAngle_swap m g H hh)⟩

theorem generation_paired (m : Mask L) (g : ℝ) (H : Op L) (hh : H.IsHermitian) :
    Paired m.bits (generationRotation m g H hh) := by
  intro s t far
  have ne := not_or.mp (mt (pairLabel_eq m.bits s t).mpr far)
  simp [generationRotation,pairRows,Mask.swap,ne.1,ne.2]

theorem generation_real (m : Mask L) (g : ℝ) (H : Op L) (hh : H.IsHermitian)
    (realH : realEntries H) : realEntries (inEigenbasis (generationRotation m g H hh) H) := by
  unfold realEntries at realH
  intro s t
  change ((pairRows m.swap (generationAngle m g H)*H*star (pairRows m.swap (generationAngle m g H))) s t).im=0
  simp only [mul_star_pairRows,pairRows_mul,Complex.add_im,Complex.mul_im,Complex.ofReal_im,
    realH,mul_zero,zero_mul,add_zero]

theorem pivot_formula (m : Mask L) (g : ℝ) (H : Op L) (hh : H.IsHermitian) (s : Config L) :
    let X := inEigenbasis (generationRotation m g H hh) H
    let x := 2*generationAngle m g H s
    (X s (m.swap s)).re=(H s (m.swap s)).re*Real.cos x-pivotGap H s (m.swap s)/2*Real.sin x := by
  let θ := generationAngle m g H
  have re : (H (m.swap s) s).re=(H s (m.swap s)).re := by
    simpa only [Complex.star_def,Complex.conj_re] using congrArg Complex.re (hh.apply s (m.swap s))
  change ((pairRows m.swap θ*H*star (pairRows m.swap θ)) s (m.swap s)).re=_
  simp only [mul_star_pairRows,pairRows_mul,θ,generationAngle_swap m g H hh,m.inv s,Complex.add_re,
    Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,mul_zero,sub_zero,
    Real.cos_neg,Real.sin_neg,Real.sin_two_mul,Real.cos_two_mul',pivotGap,re]
  ring

theorem generation_residual (m : Mask L) {g : ℝ} (hg : 0<g) (H : Op L) (hh : H.IsHermitian)
    (realH : realEntries H) (s : Config L) :
    let X := inEigenbasis (generationRotation m g H hh) H
    let v := (H s (m.swap s)).re
    (g ≤ |pivotGap H s (m.swap s)| → X s (m.swap s)=0) ∧
    4*v^4 ≤ (g^2+4*v^2)*(v^2-(X s (m.swap s)).re^2) := by
  intro X v
  have h := plane_residual hg (pivotGap H s (m.swap s)) v (s m.anchor)
  dsimp only at h
  dsimp only [v] at h
  rw [← show generationAngle m g H s=planeAngle g (pivotGap H s (m.swap s)) v (s m.anchor) from rfl,
    ← pivot_formula m g H hh s] at h
  exact ⟨fun far => Complex.ext (h.1 far) (generation_real m g H hh realH s (m.swap s)), h.2⟩

end BoundedRG.Jacobi
