import imbrie.ClearGeneratorField
import imbrie.ScaleSeed

/-! # Longitudinal response of the actual masked first generator -/

noncomputable section
open MBL Matrix BoundedMBL MeasureTheory
open BoundedMBL.Multiscale
open scoped Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.FirstField

variable {L : ℕ}
private abbrev Sample := ImbrieModel.Disorder

def generator (γ ε : ℝ) (o : ℤ) (ω : Sample) : Interaction L (Fin L) where
  region j := ball j 1
  term j := if j ∈ regularSites L o ε ω then swGenerator (bareEnergy ω o) (flipTerm γ ω o j) else 0
  supported j := by
    split_ifs
    · exact FirstRotation.generator_supported γ ω o j
    · exact fun _ _ _ => Commute.zero_right _

def accepted (γ ε : ℝ) (o : ℤ) (ω : Sample) : Interaction L (Fin L) :=
  (bareFlips γ ω o L).select (· ∈ regularSites L o ε ω)

private theorem address_ne (o : ℤ) {j i : Fin L} (ne : j ≠ i) :
    o+(j.val:ℤ) ≠ o+(i.val:ℤ) := fun eq => ne (Fin.ext (by exact_mod_cast add_left_cancel eq))

theorem mask_eq (ε : ℝ) (o : ℤ) (ω : Sample) (i : Fin L) (x y : ℝ)
    (hx : ¬SiteResonant ε (vary ω (o+(i.val:ℤ)) x) (o+(i.val:ℤ)))
    (hy : ¬SiteResonant ε (vary ω (o+(i.val:ℤ)) y) (o+(i.val:ℤ))) :
    regularSites L o ε (vary ω (o+(i.val:ℤ)) x) = regularSites L o ε (vary ω (o+(i.val:ℤ)) y) := by
  classical
  ext j
  simp only [regularSites,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases e : j = i
  · subst j; exact iff_of_true hx hy
  · simp only [SiteResonant,field,vary,Function.update_of_ne (address_ne o e)]

theorem flips_eq (γ : ℝ) (o : ℤ) (ω : Sample) (i : Fin L) (x y : ℝ) :
    bareFlips γ (vary ω (o+(i.val:ℤ)) x) o L = bareFlips γ (vary ω (o+(i.val:ℤ)) y) o L := rfl

theorem accepted_eq (γ ε : ℝ) (o : ℤ) (ω : Sample) (i : Fin L) (x y : ℝ)
    (hx : ¬SiteResonant ε (vary ω (o+(i.val:ℤ)) x) (o+(i.val:ℤ)))
    (hy : ¬SiteResonant ε (vary ω (o+(i.val:ℤ)) y) (o+(i.val:ℤ))) :
    accepted γ ε o (vary ω (o+(i.val:ℤ)) x) (L:=L) =
      accepted γ ε o (vary ω (o+(i.val:ℤ)) y) := by
  unfold accepted
  rw [mask_eq ε o ω i x y hx hy,flips_eq γ o ω i x y]

/-- The physical linear term selected at every regular spin is exactly
cancelled against the bare energy, for arbitrary transverse amplitudes. -/
theorem generator_cancel (γ ε : ℝ) (o : ℤ) (ω : Sample) (he : 0 < ε) :
    (generator γ ε o ω).total * bareDiagonal ω o L - bareDiagonal ω o L * (generator γ ε o ω).total =
      -(accepted γ ε o ω).total := by
  classical
  rw [Interaction.total,Interaction.total,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases reg : j ∈ regularSites L o ε ω
  · let c := γ * transverse ω (o + (j.val:ℤ))
    have pass : FirstRotation.Pass (bareEnergy ω o) c j (|c|/ε) := by
      intro s
      calc
        _ = (|c|/ε)*ε := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (gap_le_of_not_siteResonant (Finset.mem_filter.mp reg).2 s) (by positivity)
    have cancel := (FirstRotation.spin_generator (bareEnergy ω o) c j (by positivity) pass).2.2
    simpa only [generator,accepted,Interaction.select,bareFlips,reg,ite_true,flipTerm,bareDiagonal,c] using cancel
  · simp [generator,accepted,Interaction.select,reg]

private theorem raw_entry (γ : ℝ) (o : ℤ) (ω : Sample) (j : Fin L) (s u : Config L) :
    swGenerator (bareEnergy ω o) (flipTerm γ ω o j) s u =
      if u = flip s j then (((bareEnergy ω o s-bareEnergy ω o (flip s j))⁻¹:ℝ):ℂ) *
        ((γ*transverse ω (o+(j.val:ℤ)):ℝ):ℂ) else 0 := by
  rw [swGenerator,Matrix.of_apply,flipTerm,FirstRotation.transverse_entry]
  change _ * (if u=flip s j then _ else _) = _
  by_cases eq : u=flip s j <;> simp [eq]

private theorem raw_other (γ : ℝ) (o : ℤ) (ω : Sample) {i j : Fin L} (ne : j ≠ i) (x y : ℝ) :
    let f := vary ω (o+(i.val:ℤ))
    swGenerator (bareEnergy (f x) o) (flipTerm γ (f x) o j) =
      swGenerator (bareEnergy (f y) o) (flipTerm γ (f y) o j) := by
  intro f
  ext s u
  simp only [raw_entry,bareEnergy_flip_sub,field,bond,transverse,f,vary,Function.update_of_ne (address_ne o ne)]

/-- The one changing spin has one destination in every row. Two powers of
the cutoff arise from the difference of the two inverse bare denominators. -/
theorem raw_secant (γ ε : ℝ) (o : ℤ) (ω : Sample) (i : Fin L) (x y : ℝ) (he : 0 < ε)
    (amp : |transverse ω (o+(i.val:ℤ))| ≤ 1)
    (hx : ¬SiteResonant ε (vary ω (o+(i.val:ℤ)) x) (o+(i.val:ℤ)))
    (hy : ¬SiteResonant ε (vary ω (o+(i.val:ℤ)) y) (o+(i.val:ℤ))) :
    let f := vary ω (o+(i.val:ℤ))
    ‖swGenerator (bareEnergy (f x) o) (flipTerm γ (f x) o i) -
      swGenerator (bareEnergy (f y) o) (flipTerm γ (f y) o i)‖ ≤ (2*|γ|/ε^2)*|x-y| := by
  classical
  intro f
  let menu (s : Config L) : Finset (Config L) := {flip s i}
  let V := flipTerm γ ω o i
  have entry (s u : Config L) : V s u =
      if u=flip s i then ((γ*transverse ω (o+(i.val:ℤ)):ℝ):ℂ) else 0 :=
    FirstRotation.transverse_entry _ _ _ _
  have pass := pass_of_not_siteResonant γ he hy amp
  have price := swGenerator_sparse_secant (bareEnergy (f x) o) (bareEnergy (f y) o) V V
    (flipTerm_isHermitian ..) (flipTerm_isHermitian ..) menu 1 (by simp [menu])
    (fun s u away => by
      have ne : u ≠ flip s i := by simpa [menu] using away
      simp only [entry,ite_eq_right ne,and_self])
    (g:=ε) (ρ:=|γ|/ε) (a:=0) (b:=2) (Δ:=|x-y|) he (by positivity) le_rfl (by norm_num) (abs_nonneg _)
    (fun s u mem => by
      obtain rfl : u = flip s i := Finset.mem_singleton.mp mem
      exact gap_le_of_not_siteResonant hx s)
    (fun s u mem => by
      obtain rfl : u = flip s i := Finset.mem_singleton.mp mem
      rw [entry,ite_eq_left rfl,Complex.norm_real,Real.norm_eq_abs]
      exact pass s)
    (fun _ _ _ => by simp)
    (fun s u mem => by
      obtain rfl : u = flip s i := Finset.mem_singleton.mp mem
      rw [bareEnergy_flip_sub,bareEnergy_flip_sub]
      simp only [f,vary,field,bond,Function.update_self]
      rw [show 2*spinSign (s i)*(x+_+_) - 2*spinSign (s i)*(y+_+_) =
          2*spinSign (s i)*(x-y) by ring,abs_mul,abs_mul]
      have sign : |spinSign (s i)| = 1 := by generalize s i = z; fin_cases z <;> norm_num [spinSign]
      rw [sign,mul_one,abs_of_pos (by norm_num : (0:ℝ)<2)])
  refine price.trans_eq ?_
  push_cast
  field_simp
  ring

/-- The grouped response mass changes on just the radius-one support of the
resampled spin, even if different labels share that window near a boundary. -/
theorem generator_response (γ ε μ : ℝ) (o : ℤ) (ω : Sample) (i : Fin L) (x y : ℝ)
    (he : 0 < ε) (hμ : 0 ≤ μ) (amp : |transverse ω (o+(i.val:ℤ))| ≤ 1)
    (hx : ¬SiteResonant ε (vary ω (o+(i.val:ℤ)) x) (o+(i.val:ℤ)))
    (hy : ¬SiteResonant ε (vary ω (o+(i.val:ℤ)) y) (o+(i.val:ℤ))) :
    responseMass μ (generator γ ε o (vary ω (o+(i.val:ℤ)) x) (L:=L))
      (generator γ ε o (vary ω (o+(i.val:ℤ)) y)) ≤ Real.exp (3*μ)*(2*|γ|/ε^2)*|x-y| := by
  classical
  let f := vary ω (o+(i.val:ℤ))
  let A := generator γ ε o (f x) (L:=L)
  let B := generator γ ε o (f y) (L:=L)
  have eq := mask_eq ε o ω i x y hx hy
  have term (j : Fin L) (ne : j ≠ i) : A.term j = B.term j := by
    dsimp only [A,B,generator,f]
    rw [eq,raw_other γ o ω ne x y]
  have piece (S : Finset (Fin L)) : A.piece S - B.piece S =
      if ball i 1 = S then A.term i-B.term i else 0 := by
    rw [Interaction.piece,Interaction.piece,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · change (if ball i 1 = S then _ else _) - (if ball i 1 = S then _ else _) = _
      split_ifs <;> simp
    · intro j _ ne
      change (if ball j 1 = S then _ else _) - (if ball j 1 = S then _ else _) = _
      rw [term j ne,sub_self]
    · simp
  have ri (z : ℝ) (nz : ¬SiteResonant ε (f z) (o+(i.val:ℤ))) : i ∈ regularSites L o ε (f z) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩
  have localBound : ‖A.term i-B.term i‖ ≤ (2*|γ|/ε^2)*|x-y| := by
    simpa only [A,B,generator,ri x hx,ri y hy,ite_true] using raw_secant γ ε o ω i x y he amp hx hy
  change responseMass μ A B ≤ _
  unfold responseMass
  simp only [piece]
  rw [Finset.sum_eq_single (ball i 1)]
  · simp only [ite_true]
    rw [mul_assoc]
    apply mul_le_mul _ localBound (norm_nonneg _) (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    rw [mul_comm (3:ℝ)]
    apply mul_le_mul_of_nonneg_left _ hμ
    exact_mod_cast MFI.card_ball_le i 1
  · intro S _ ne
    simp [Ne.symm ne]
  · simp

/-- A clear longitudinal resampling changes only the generator at its own
center, where its operator-norm secant is controlled by the bare cutoff. -/
theorem generator_term_secant (γ ε : ℝ) (o : ℤ) (ω : Sample) (i j : Fin L) (x y : ℝ)
    (he : 0 < ε) (amp : |transverse ω (o+(i.val:ℤ))| ≤ 1)
    (hx : ¬SiteResonant ε (vary ω (o+(i.val:ℤ)) x) (o+(i.val:ℤ)))
    (hy : ¬SiteResonant ε (vary ω (o+(i.val:ℤ)) y) (o+(i.val:ℤ))) :
    let X := vary ω (o+(i.val:ℤ)) x
    let Y := vary ω (o+(i.val:ℤ)) y
    let A := generator (L := L) γ ε o X
    let B := generator (L := L) γ ε o Y
    (j ≠ i → A.term j = B.term j) ∧
      ‖A.term j - B.term j‖ ≤ (2*|γ|/ε^2)*|x-y| := by
  classical
  intro X Y A B
  have other (ne : j ≠ i) : A.term j = B.term j := by
    dsimp only [A, B, generator, X, Y]
    rw [mask_eq ε o ω i x y hx hy, raw_other γ o ω ne x y]
  refine ⟨other, ?_⟩
  by_cases eq : j = i
  · subst j
    have mx : i ∈ regularSites L o ε X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    have my : i ∈ regularSites L o ε Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
    simpa only [A, B, generator, mx, my, ite_true] using raw_secant γ ε o ω i x y he amp hx hy
  · rw [other eq, sub_self, norm_zero]
    positivity

end ImbrieModel.Multiscale.FirstField
