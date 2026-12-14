import imbrie.FirstLieField
import imbrie.FirstFrameMeasurable

/-! # Field response after the first singleton repairs

At two clear values of the varied longitudinal field, the repair list and
all matrices in its ordered product agree. The transported nonlinear Lie
correction then has the same operator secant as before the repair.
-/

noncomputable section
open MBL MBL.LightCone MBL.Imbrie Matrix MeasureTheory NormedSpace BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.FirstField
open ParallelRepair
variable {L : ℕ}

theorem nonresonant_of_clear {ε : ℝ} {ω : ImbrieModel.Disorder} {o : ℤ} {i : Fin L}
    (clear : Clear (firstCollarComponents ε o L ω) i) :
    ¬SiteResonant ε ω (o+(i.val:ℤ)) := by
  intro bad
  obtain ⟨I,mem,hit⟩ := firstCollarComponents_cover_resonant (i := i) bad
  exact clear I mem hit

/-- Varying a longitudinal field that passes at both endpoints fixes the
entire ordered product of the bare singleton gates. -/
theorem repairFrame_vary (γ ε : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (i : Fin L) (x y : ℝ)
    (hx : ¬SiteResonant ε (vary ω (o+(i.val:ℤ)) x) (o+(i.val:ℤ)))
    (hy : ¬SiteResonant ε (vary ω (o+(i.val:ℤ)) y) (o+(i.val:ℤ))) :
    repairFrame (L:=L) γ ε o (vary ω (o+(i.val:ℤ)) x) =
      repairFrame γ ε o (vary ω (o+(i.val:ℤ)) y) := by
  let n := o+(i.val:ℤ)
  let X := vary ω n x
  let Y := vary ω n y
  have mask : firstBad ε o L X = firstBad ε o L Y := congrArg (·ᶜ) (mask_eq ε o ω i x y hx hy)
  change ((isolated (firstBad ε o L X)).toList.map (bareGate γ o X)).prod =
    ((isolated (firstBad ε o L Y)).toList.map (bareGate γ o Y)).prod
  rw [← mask]
  apply congrArg List.prod
  apply List.map_congr_left
  intro j hj
  have bad := mem_firstBad.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).1
  have addr : o+(j.val:ℤ) ≠ n := by
    intro e
    apply hx
    change SiteResonant ε X n
    rw [← e]
    exact bad
  have data : BareSiteData X (o+(j.val:ℤ)) = BareSiteData Y (o+(j.val:ℤ)) := by
    simp only [X,Y,BareSiteData,field,transverse,bond,vary,Function.update_of_ne addr]
  unfold bareGate
  rw [data]

def repairedShift (γ ε : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (s : Config L) : ℝ :=
  (inEigenbasis (repairFrame γ ε o ω) (lie γ ε o ω L).total s s).re

def correctedEnergy (γ ε : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (s : Config L) : ℝ :=
  firstInstalledEnergy γ ε o ω s + repairedShift γ ε o ω s

/-- The diagonal of the transported remainder costs the full matrix secant
just once, independent of the number of isolated gates in the product. -/
theorem repairedShift_le (γ ε : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (i : Fin L) (x y : ℝ)
    (hx : ¬SiteResonant ε (vary ω (o+(i.val:ℤ)) x) (o+(i.val:ℤ)))
    (hy : ¬SiteResonant ε (vary ω (o+(i.val:ℤ)) y) (o+(i.val:ℤ))) (s : Config L) :
    let X := vary ω (o+(i.val:ℤ)) x
    let Y := vary ω (o+(i.val:ℤ)) y
    |repairedShift γ ε o X s-repairedShift γ ε o Y s| ≤ responseMass (1/512) (lie γ ε o X L) (lie γ ε o Y L) := by
  intro X Y
  let S := repairFrame (L:=L) γ ε o Y
  have same : repairFrame (L:=L) γ ε o X=S := repairFrame_vary γ ε o ω i x y hx hy
  let Q := (lie γ ε o X L).total-(lie γ ε o Y L).total
  have bound := (Complex.abs_re_le_norm (inEigenbasis S Q s s)).trans
    ((entry_le_norm (inEigenbasis S Q) s s).trans ((norm_inEigenbasis S Q).le.trans
      (responseMass_total (by norm_num : (0:ℝ)≤1/512) _ _)))
  simp only [Q,inEigenbasis_sub,Matrix.sub_apply,Complex.sub_re] at bound
  simpa only [repairedShift,same,S] using bound

/-- All pairs of spin labels share the first post-repair response, uniformly
in box, pivot, cutoff and transverse sample on its physical support. -/
theorem corrected_gap_secant :
    ∃ z₀ C : ℝ, 0<z₀ ∧ 0<C ∧ ∀ {γ ε : ℝ}, 0 < |γ| → 0<ε → ε≤1 → |γ|/ε≤z₀ →
    ∀ (ω : ImbrieModel.Disorder), (∀ j, |transverse ω j|≤1) → ∀ (o : ℤ) (L : ℕ)
      (i : Fin L) (x y : ℝ) (s u : Config L),
      let f := vary ω (o+(i.val:ℤ))
      let diff (q : ℝ) := (correctedEnergy γ ε o (f q) s-correctedEnergy γ ε o (f q) u) -
        (bareEnergy (f q) o s-bareEnergy (f q) o u)
      Clear (firstCollarComponents ε o L (f x)) i → Clear (firstCollarComponents ε o L (f y)) i →
      |diff x-diff y| ≤ C*(|γ|^2/ε^3)*|x-y| := by
  obtain ⟨z₀,J,hz,hJ,first⟩ := lie_response_of_bounded
  refine ⟨z₀,2*J,hz,by positivity,?_⟩
  intro γ ε hg he le small ω amp o L i x y s u f diff cx cy
  have hx := nonresonant_of_clear cx
  have hy := nonresonant_of_clear cy
  have lieBound := first hg he le small ω amp o L i x y hx hy
  have ss := abs_le.mp ((repairedShift_le γ ε o ω i x y hx hy s).trans lieBound)
  have uu := abs_le.mp ((repairedShift_le γ ε o ω i x y hx hy u).trans lieBound)
  have old := (firstInstalled_response γ ε o L (η:=0) le_rfl).correction_secant_all
    le_rfl ω s u i x y cx cy
  dsimp only at old
  rw [mul_zero, zero_mul] at old
  have zero := abs_nonpos_iff.mp old
  dsimp only [diff,correctedEnergy]
  dsimp only [f] at *
  exact abs_le.mpr ⟨by linarith [ss.1,uu.2], by linarith [ss.2,uu.1]⟩

/-- The composed frame separates the bare repaired blocks, the adjacent
rejected flips and the transported nonlinear remainder. -/
theorem physicalFrame_form_of_bulk (γ ε : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder)
    (bulk : inEigenbasis (bulkFrame γ ε o ω) (boxHam γ ω o L) =
      bareDiagonal ω o L + (∑ j ∈ firstBad ε o L ω, flipTerm γ ω o j) + (lie γ ε o ω L).total) :
    let B := firstBad ε o L ω
    inEigenbasis (physicalFrame γ ε o ω) (boxHam γ ω o L) =
      bareInstalled γ o ω (isolated B) + (∑ j ∈ B \ isolated B, flipTerm γ ω o j)
        + inEigenbasis (repairFrame γ ε o ω) (lie γ ε o ω L).total := by
  intro B
  let S := repairFrame (L:=L) γ ε o ω
  let W := bulkFrame (L:=L) γ ε o ω
  have eq : inEigenbasis (physicalFrame γ ε o ω) (boxHam γ ω o L) =
      inEigenbasis S (inEigenbasis W (boxHam γ ω o L)) := by
    simp [physicalFrame,S,W,inEigenbasis,mul_assoc]
  rw [eq,bulk]
  have lin (Y Z : Op L) : inEigenbasis S (Y+Z) = inEigenbasis S Y+inEigenbasis S Z := by
    simp [inEigenbasis,mul_add,add_mul]
  rw [lin]
  exact congrArg (fun Z : Op L => Z + inEigenbasis S (lie γ ε o ω L).total) (bareFamily_form γ o ω B).2

theorem physicalFrame_form (γ t : ℝ) (ht : 1000≤t) (size : |γ|=Real.exp (-t))
    (o : ℤ) (L : ℕ) (ω : ImbrieModel.Disorder) (amp : ∀ j, |transverse ω j|≤1) :
    let ε := Real.exp (-t/20)
    let B := firstBad ε o L ω
    inEigenbasis (physicalFrame γ ε o ω) (boxHam γ ω o L) =
      bareInstalled γ o ω (isolated B) + (∑ j ∈ B \ isolated B, flipTerm γ ω o j)
        + inEigenbasis (repairFrame γ ε o ω) (lie γ ε o ω L).total := by
  intro ε
  apply physicalFrame_form_of_bulk
  simpa only [bulkFrame, ClearSweep.frame, inEigenbasis, star_exp, generator_skew, firstBad, ε]
    using bulk_form γ t ht size o L ω amp

/-- The residual transverse flips have zero diagonal in the repaired frame. -/
theorem physicalEnergy_eq_corrected_of_bulk (γ ε : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder)
    (bulk : inEigenbasis (bulkFrame γ ε o ω) (boxHam γ ω o L) =
      bareDiagonal ω o L + (∑ j ∈ firstBad ε o L ω, flipTerm γ ω o j) + (lie γ ε o ω L).total)
    (s : Config L) : physicalEnergy γ ε o ω s = correctedEnergy γ ε o ω s := by
  let B := firstBad ε o L ω
  let F := ∑ j ∈ B \ isolated B, flipTerm γ ω o j
  have eq := physicalFrame_form_of_bulk γ ε o ω bulk
  have no : F s s=0 := by
    rw [show F s s = ∑ j ∈ B \ isolated B, flipTerm γ ω o j s s by simp [F,Matrix.sum_apply]]
    apply Finset.sum_eq_zero
    intro j _
    change ((γ*transverse ω (o+(j.val:ℤ)):ℝ):ℂ) • (siteOp j (pauli 0) s s)=0
    have zero : siteOp j (pauli 0) s s = 0 := by
      simp [siteOp]
      generalize s j = b; fin_cases b <;> rfl
    rw [zero,smul_zero]
  unfold physicalEnergy
  rw [eq]
  change ((bareInstalled γ o ω (isolated B)+F+inEigenbasis (repairFrame γ ε o ω) (lie γ ε o ω L).total) s s).re = _
  simp only [Matrix.add_apply,no,add_zero,Complex.add_re]
  rfl

theorem physicalEnergy_eq_corrected (γ t : ℝ) (ht : 1000≤t) (size : |γ|=Real.exp (-t))
    (o : ℤ) (ω : ImbrieModel.Disorder) (amp : ∀ j, |transverse ω j|≤1) (s : Config L) :
    physicalEnergy γ (Real.exp (-t/20)) o ω s = correctedEnergy γ (Real.exp (-t/20)) o ω s := by
  apply physicalEnergy_eq_corrected_of_bulk
  simpa only [bulkFrame, ClearSweep.frame, inEigenbasis, star_exp, generator_skew, firstBad]
    using bulk_form γ t ht size o L ω amp

/-- On the support of the transverse law these are the actual diagonal
entries of the first physical frame, at both field endpoints. -/
theorem physical_gap_secant :
    ∃ z₀ C : ℝ, 0<z₀ ∧ 0<C ∧ ∀ (γ t : ℝ), 1000≤t → |γ|=Real.exp (-t) →
    let ε := Real.exp (-t/20)
    |γ|/ε≤z₀ → ∀ (ω : ImbrieModel.Disorder), (∀ j, |transverse ω j|≤1) → ∀ (o : ℤ) (L : ℕ)
      (i : Fin L) (x y : ℝ) (s u : Config L),
      let f := vary ω (o+(i.val:ℤ))
      let diff (q : ℝ) := (physicalEnergy γ ε o (f q) s-physicalEnergy γ ε o (f q) u) -
        (bareEnergy (f q) o s-bareEnergy (f q) o u)
      Clear (firstCollarComponents ε o L (f x)) i → Clear (firstCollarComponents ε o L (f y)) i →
      |diff x-diff y| ≤ C*(|γ|^2/ε^3)*|x-y| := by
  obtain ⟨z₀,C,h₀,hC,price⟩ := corrected_gap_secant
  refine ⟨z₀,C,h₀,hC,?_⟩
  intro γ t ht size ε small ω amp o L i x y s u f diff cx cy
  have positive : 0 < |γ| := size ▸ Real.exp_pos _
  have one : ε≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have eq (w : ℝ) (q : Config L) : physicalEnergy γ ε o (f w) q = correctedEnergy γ ε o (f w) q :=
    physicalEnergy_eq_corrected γ t ht size o (f w) amp q
  dsimp only [diff]
  simp only [eq]
  exact price positive (Real.exp_pos _) one small ω amp o L i x y s u cx cy

end ImbrieModel.Multiscale.FirstField
