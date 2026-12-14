import imbrie.InstalledCollarGenerator
import imbrie.ext.bounded_mbl.InteractionSeries
import imbrie.ext.bounded_mbl.NonresonantStep

/-! # A local inverse around a frozen near reference -/

noncomputable section

open MBL Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FullVolumeInverse

open InstalledCollarGenerator

variable {L : ℕ} {ι : Type} [Fintype ι]

def frozenEnergy (B : Region L) (near : Config L → ℝ) (s : Config L) : ℝ :=
  near (splice B s 0)

/-- Repeated inversion preserves the initial flip sector. -/
def inversePower (e : Config L → ℝ) (X : Op L) : ℕ → Op L
  | 0 => X
  | n+1 => swGenerator e (inversePower e X n)

theorem inversePower_apply (e : Config L → ℝ) (X : Op L) (n : ℕ) (s u : Config L) :
    inversePower e X n s u = (((e s-e u)⁻¹:ℝ):ℂ)^n * X s u := by
  induction n with
  | zero => simp [inversePower]
  | succ n ih => simp [inversePower,swGenerator,ih,pow_succ',mul_assoc]

theorem inversePower_flips {F : Region L} {X : Op L} (flips : FlipsIn F X)
    (e : Config L → ℝ) (n : ℕ) : FlipsIn F (inversePower e X n) := by
  intro s u off
  rw [inversePower_apply,flips s u off,mul_zero]

theorem inversePower_supported {B : Region L} {X : Op L} (support : MFI.SupportedOn B X)
    (near : Config L → ℝ) (n : ℕ) :
    MFI.SupportedOn B (inversePower (frozenEnergy B near) X n) := by
  induction n with
  | zero => exact support
  | succ n ih => exact swGenerator_frozen_support B near ih

theorem inversePower_bound {F : Region L} {X : Op L} (flips : FlipsIn F X)
    {e : Config L → ℝ} {g : ℝ} (hg : 0 < g) (sep : Separated e F g) (n : ℕ) :
    ‖inversePower e X n‖ ≤ (2/g)^n*‖X‖ := by
  induction n with
  | zero => simp [inversePower]
  | succ n ih =>
    change ‖swGenerator e (inversePower e X n)‖ ≤ _
    rw [pow_succ',mul_assoc]
    exact (generator_norm (inversePower_flips flips e n) hg sep).trans
      (mul_le_mul_of_nonneg_left ih (by positivity))

/-- At each degree all repeated near inverses stay on the original collar. -/
def seed (B : Region L) (near : Config L → ℝ) (X : Op L) (support : MFI.SupportedOn B X) (n : ℕ) :
    Interaction L PUnit :=
  ⟨fun _ => B, fun _ => inversePower (frozenEnergy B near) X n,
    fun _ => inversePower_supported support near n⟩

/-- The (n)-th term of the inverse about the near diagonal. A label is
an ordered word of (n) far interactions and the near inverse on the original source. -/
def degree (far : Interaction L ι) (B : Region L) (near : Config L → ℝ)
    (X : Op L) (support : MFI.SupportedOn B X) (n : ℕ) :
    Interaction L (Interaction.Word ι PUnit n) :=
  (far.nested (seed B near X support (n+1)) n).scaled ((-1:ℝ)^n)

theorem nested_diagonal_apply (far : Interaction L ι) (diag : far.RealDiagonal)
    {κ : Type} [Fintype κ] (V : Interaction L κ) (n : ℕ) (s u : Config L) :
    (far.nested V n).total s u = ((far.energy s - far.energy u : ℝ):ℂ)^n * V.total s u := by
  induction n with
  | zero =>
    change V.total s u = _ * V.total s u
    simp
  | succ n ih =>
    change (far.bracket (far.nested V n)).total s u = _
    rw [Interaction.total_bracket,diag.total_eq]
    simp only [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,ih,Complex.ofReal_sub]
    ring

theorem degree_total_apply (far : Interaction L ι) (diag : far.RealDiagonal)
    (B : Region L) (near : Config L → ℝ) (X : Op L) (support : MFI.SupportedOn B X)
    (n : ℕ) (s u : Config L) :
    (degree far B near X support n).total s u =
      (-((far.energy s-far.energy u:ℝ):ℂ)*(((frozenEnergy B near s-frozenEnergy B near u)⁻¹:ℝ):ℂ))^n *
        ((((frozenEnergy B near s-frozenEnergy B near u)⁻¹:ℝ):ℂ)*X s u) := by
  have seedTotal : (seed B near X support (n+1)).total = inversePower (frozenEnergy B near) X (n+1) := by
    simp [seed,Interaction.total]
  rw [degree,Interaction.scaled_total,Matrix.smul_apply,smul_eq_mul,nested_diagonal_apply far diag,
    seedTotal,inversePower_apply]
  simp only [Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one,pow_succ,mul_pow]
  ring

private def entryMap (s u : Config L) : Op L →+ ℂ where
  toFun A := A s u
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Once the support series converges, the geometric identity identifies
its sum with the exact inverse of the full diagonal on every live transition. -/
theorem total_eq_of_hasSum (far : Interaction L ι) (diag : far.RealDiagonal)
    {F B : Region L} (near : Config L → ℝ) {X : Op L}
    (support : MFI.SupportedOn B X) (flips : FlipsIn F X)
    {g : ℝ} (hg : 0 < g) (sep : Separated (frozenEnergy B near) F g)
    (farSmall : ∀ s u, (∀ i ∉ F, s i = u i) → |far.energy s - far.energy u| < g)
    {Z : Op L} (series : HasSum (fun n => (degree far B near X support n).total) Z) :
    Z = swGenerator (fun s => frozenEnergy B near s + far.energy s) X := by
  ext s u
  let e := frozenEnergy B near
  have cont : Continuous (entryMap s u) := by
    change Continuous (fun A : Op L => A s u)
    exact continuous_apply_apply s u
  have entry : HasSum (fun n => (degree far B near X support n).total s u) (Z s u) :=
    series.map (entryMap s u) cont
  have entryFormula (n : ℕ) := degree_total_apply far diag B near X support n s u
  by_cases st : s = u
  · subst u
    have zeroSeries : HasSum (fun _ : ℕ => (0:ℂ)) (Z s s) := entry.congr_fun fun n => by
      simpa using (entryFormula n).symm
    rw [zeroSeries.unique hasSum_zero]
    simp [swGenerator]
  by_cases same : ∀ i ∉ F, s i = u i
  · let a := e s-e u
    let b := far.energy s-far.energy u
    have big : g ≤ |a| := sep s u st same
    have small : |b| < g := farSmall s u same
    have an : a ≠ 0 := abs_pos.mp (hg.trans_le big)
    have sumNe : a+b ≠ 0 := by
      intro h
      have eq : b = -a := by linarith only [h]
      rw [eq,abs_neg] at small
      exact (small.not_ge big)
    let z : ℂ := -(b:ℂ)*(a⁻¹:ℝ)
    have ratio : ‖z‖ < 1 := by
      dsimp [z]
      rw [norm_mul,norm_neg,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_inv,mul_inv_lt_iff₀ (hg.trans_le big)]
      simpa only [one_mul] using small.trans_le big
    have geo := (hasSum_geometric_of_norm_lt_one ratio).mul_right (((a⁻¹:ℝ):ℂ)*X s u)
    have exactEntry : Z s u = (1-z)⁻¹*(((a⁻¹:ℝ):ℂ)*X s u) :=
      (entry.congr_fun fun n => (entryFormula n).symm).unique geo
    rw [exactEntry]
    simp only [swGenerator,Matrix.of_apply]
    rw [show (e s+far.energy s)-(e u+far.energy u) = a+b by dsimp [a,b]; ring]
    have ca : (a:ℂ) ≠ 0 := by exact_mod_cast an
    have cab : (a:ℂ)+(b:ℂ) ≠ 0 := by exact_mod_cast sumNe
    have den : (1:ℂ)-z = ((a:ℂ)+(b:ℂ))/(a:ℂ) := by
      dsimp [z]
      push_cast
      field_simp
      ring
    rw [den]
    push_cast
    field_simp
  · push Not at same
    obtain ⟨i,hi,ne⟩ := same
    have zero : X s u = 0 := flips s u ⟨i,hi,ne⟩
    have zeroSeries : HasSum (fun _ : ℕ => (0:ℂ)) (Z s u) := entry.congr_fun fun n => by
      simpa [zero] using (entryFormula n).symm
    rw [zeroSeries.unique hasSum_zero]
    simp [swGenerator,zero]

/-- Canonical finite bank, available also on the rejected branch. Its
coefficients combine exactly the words having the same declared support. -/
def bank (far : Interaction L ι) (B : Region L) (near : Config L → ℝ)
    (X : Op L) (support : MFI.SupportedOn B X) : Interaction L (Region L) where
  region := id
  term S := ∑' n, (degree far B near X support n).piece S
  supported S i outside P := by
    let a := fun n => (degree far B near X support n).piece S
    change Commute (siteOp i P) (∑' n, a n)
    by_cases summable : Summable a
    · apply (summable.hasSum.mul_left (siteOp i P)).unique
      apply (summable.hasSum.mul_right (siteOp i P)).congr_fun
      intro n
      exact ((degree far B near X support n).bySupport.supported S i outside P).eq
    · rw [tsum_eq_zero_of_not_summable summable]
      exact Commute.zero_right _

end ImbrieModel.Multiscale.FullVolumeInverse
