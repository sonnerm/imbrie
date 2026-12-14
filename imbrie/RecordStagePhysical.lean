import imbrie.RecordStageLocality

noncomputable section
open MBL Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.RecordStage.Principal
variable {L : ℕ}

private def diff (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | j+1 => f (j+1)-f j

private theorem telescopes (f : ℕ → ℝ) (n : ℕ) :
    ((List.range (n+1)).map (diff f)).sum = f n := by
  induction n with
  | zero => simp [diff]
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih]; simp [diff]

private theorem sum_at (p : Principal L) (ω : Disorder) (locality : p.BankLocal ω)
    (s t : Config L) (l r : ℕ) :
    ((p.keys l r).map (p.multiplier ω s t l r)).sum =
      diff (fun j => diff (fun i => p.f ω (p.energyGap ω s t i j)) l) r := by
  rw [p.retained_sum ω locality,p.key_sum]
  cases l <;> cases r <;> simp [diff]; ring

theorem multiplier_sum (p : Principal L) (ω : Disorder) (locality : p.BankLocal ω) (s t : Config L) :
    (p.roster.map fun ⟨l,r,k⟩ => p.multiplier ω s t l r k).sum =
      p.f ω (p.energyGap ω s t p.leftDist p.rightDist) := by
  simp only [roster,List.map_flatMap,List.map_map,Function.comp_def]
  simp only [List.flatMap_def,List.sum_flatten,List.map_map,Function.comp_def,p.sum_at ω locality,telescopes]

private def entry (s t : Config L) : Op L →+ ℂ where
  toFun M := M s t
  map_zero' := rfl
  map_add' _ _ := rfl

def rawSum (p : Principal L) (ω : Disorder) := (p.roster.map fun ⟨l,r,k⟩ => p.raw l r k ω).sum

theorem raw_sum_entry (p : Principal L) (ω : Disorder) (locality : p.BankLocal ω) (s t : Config L) :
    p.rawSum ω s t = (p.f ω (p.energyGap ω s t p.leftDist p.rightDist) : ℂ) * p.O.expr ω s t := by
  let coeff : ℝ →+ ℂ := (AddMonoidHom.mulRight (p.O.expr ω s t)).comp Complex.ofRealHom.toAddMonoidHom
  change entry s t (p.rawSum ω) = coeff _
  rw [rawSum,← p.multiplier_sum ω locality,map_list_sum,map_list_sum]
  simp only [List.map_map,Function.comp_def]; rfl

def paired : Op L →+ Op L where
  toFun := skewPart
  map_zero' := by simp [skewPart]
  map_add' A B := by simp [skewPart,sub_eq_add_neg,smul_add]; abel

theorem paired_sum (p : Principal L) (ω : Disorder) :
    (p.roster.map fun ⟨l,r,k⟩ => (p.triad l r k).expr ω).sum = paired (p.rawSum ω) := by
  rw [rawSum,map_list_sum,List.map_map]; rfl

theorem crowded_sum (p : Principal L) (ω : Disorder) (hc : p.crowded = true) :
    p.A ω = paired (p.rawSum ω) := by
  rw [← paired_sum]
  simp [A,generators,capped,hc,List.map_map,Function.comp_def]

/-- Bare buffers and disjoint bank atoms can be checked on the numerator's
nonzero entries; no assertion about the denominators of zero entries is needed. -/
def CorrectGap (p : Principal L) (ω : Disorder) :=
  ∀ s t, p.O.expr ω s t ≠ 0 → p.energyGap ω s t p.leftDist p.rightDist =
    ((p.reference ω) s s).re - ((p.reference ω) t t).re

theorem uncapped_inverse (p : Principal L) (ω : Disorder) (h : p.BankLocal ω) (hg : p.CorrectGap ω) :
    p.rawSum ω = p.whole ω := by
  ext s t
  rw [raw_sum_entry _ _ h]
  by_cases hz : p.O.expr ω s t = 0
  · simp [whole,Birth.Construction.diagonalInverse,hz]
  · rw [hg s t hz]; rfl

theorem crowded_inverse (p : Principal L) (ω : Disorder) (hc : p.crowded = true)
    (h : p.BankLocal ω) (hg : p.CorrectGap ω) (herm : (p.O.expr ω).IsHermitian) :
    p.A ω = p.whole ω := by
  rw [crowded_sum _ _ hc,uncapped_inverse _ _ h hg]
  have skew : star (p.whole ω) = -p.whole ω := by
    ext s t
    have eq := congrFun (congrFun herm.eq s) t
    change starRingEnd ℂ ((p.O.expr ω) t s) = _ at eq
    let e (s : Config L) := ((p.reference ω) s s).re
    change starRingEnd ℂ ((p.χ.fδ (p.δ ω) (e t-e s) : ℂ)*(p.O.expr ω t s)) =
      -((p.χ.fδ (p.δ ω) (e s-e t) : ℂ)*(p.O.expr ω s t))
    rw [map_mul,Complex.conj_ofReal,eq]
    have odd (v : ℝ) : p.χ.fδ (p.δ ω) (-v) = -p.χ.fδ (p.δ ω) v := by
      simp only [Birth.Stage.Cutoff.fδ,neg_div,p.χ.even,div_neg]
    rw [show e t-e s = -(e s-e t) by ring,odd,Complex.ofReal_neg,neg_mul]
  change (2:ℂ)⁻¹ • (p.whole ω-star (p.whole ω)) = _
  rw [skew,sub_neg_eq_add,← two_smul ℂ,smul_smul]
  norm_num

theorem crowded_residual (p : Principal L) (ω : Disorder) (hc : p.crowded = true)
    (h : p.BankLocal ω) (hg : p.CorrectGap ω) (herm : (p.O.expr ω).IsHermitian) :
    p.R ω = p.low ω := by rw [R,crowded_inverse p ω hc h hg herm]; rfl

/-- Entrywise meaning of the low-frequency test in the ordinary frozen reference. -/
theorem low_entry (p : Principal L) (ω : Disorder) (e : Config L → ℝ)
    (diag : p.reference ω = diagonal fun s => (e s : ℂ)) (s t : Config L) :
    p.low ω s t = ((1-p.χ.χ ((e s-e t)/p.δ ω) : ℝ) : ℂ)*p.O.expr ω s t := by
  simp only [low,whole,diag,Birth.Construction.diagonalInverse,Matrix.diagonal_apply_eq,
    Complex.ofReal_re,BoundedMBL.Interaction.ad_apply,Matrix.add_apply,Matrix.sub_apply,
    Matrix.mul_diagonal,Matrix.diagonal_mul]
  change p.O.expr ω s t + (((p.χ.fδ (p.δ ω) (e s-e t) : ℂ)*p.O.expr ω s t)*(e t : ℂ) -
    (e s : ℂ)*((p.χ.fδ (p.δ ω) (e s-e t) : ℂ)*p.O.expr ω s t)) = _
  by_cases eq : e s = e t
  · simp [eq,Birth.Stage.Cutoff.fδ,p.χ.zero 0 (by norm_num)]
  · have nz : (e s : ℂ)-(e t : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr eq
    unfold Birth.Stage.Cutoff.fδ
    push_cast
    field_simp
    ring

end ImbrieModel.RecordStage.Principal
