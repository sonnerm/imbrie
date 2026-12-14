import imbrie.FullVolumeGenerator
import imbrie.FullVolumeInverseReads
import imbrie.FullVolumeResponseSeries
import imbrie.FullVolumeResponseGlobal

/-! # Clear-field response of the actual full-volume generator -/

noncomputable section
open MBL Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FullVolume

open FiniteOrder FrozenEpoch Interaction FullVolumeInverse InstalledCollarGenerator
open FullVolumeResponse ClearDiagonalField

variable {L : ℕ}

theorem farBank_regions (D D' : Interaction L (Region L)) (idx : D.region = id)
    (idx' : D'.region = id) (r : ℕ) (F : Region L) :
    (farBank D r F).region = (farBank D' r F).region := idx.trans idx'.symm

private theorem gain_mem {F : Region L} (r : ℕ) : F ⊆ pad r F :=
  fun i hi => Finset.mem_biUnion.mpr ⟨i,hi,by simp [ball]⟩

private theorem source_flips (V : Interaction L (Region L)) (idx : V.region = id) (F : Region L) :
    FlipsIn F (V.term F) := by
  intro s u ⟨i,hi,ne⟩
  have sp := V.supported F
  rw [idx] at sp
  exact HeavyTail.apply_eq_zero_of_commute_z _ i ((sp i hi (pauli 2)).symm) s u ne

private theorem bank_piece_term (D : Interaction L (Region L)) (B : Region L) (e : Config L → ℝ)
    (V : Op L) (s : MFI.SupportedOn B V) (F : Region L) :
    (bank D B e V s).piece F = (bank D B e V s).term F := by
  rw [Interaction.piece,Finset.sum_eq_single F]
  · simp [bank]
  · intro T _ ne
    simp [bank,ne]
  · simp

set_option maxHeartbeats 1300000 in
/-- The exact joined generator has an operator-norm secant on clear fibers.
The far-diagonal response is an absolute weighted mass, while the near
response bounds a diagonal drift after freezing spectators. -/
theorem inverseBank_response {o : ℤ} {paid : Disorder → Hulls L}
    (e near : Disorder → Config L → ℝ) (old : Disorder → Region L)
    (D X : Disorder → Interaction L (Region L))
    (idD : ∀ ω, (D ω).region = id) (idX : ∀ ω, (X ω).region = id)
    (d r W R : ℕ) {μ g a m s η ξ : ℝ} (μ0 : 0 ≤ μ) (hg : 0 < g) (a0 : 0 < a)
    (m0 : 0 ≤ m) (η0 : 0 ≤ η) (ξ0 : 0 ≤ ξ)
    (small : 2*a*(18/g) ≤ 1/2) :
    let S := fun ω => accepted (e ω) (2*g) d (old ω) ((X ω).short W).offPart
    let G := fun ω => inverseBank (e ω) (near ω) (2*g) d r W (old ω) (D ω) (X ω) (idX ω)
    MeasurableBank G → BankResponse o paid S μ s →
    (∀ ω i, Clear (paid ω) i → (S ω).Bounded μ m) →
    (∀ ω i, Clear (paid ω) i → ∀ F u, (S ω).term F u u = 0) →
    (∀ (ω : Disorder) (i : Fin L) (x y : ℝ),
      let f := vary ω (o+(i.val:ℤ))
      Clear (paid (f x)) i → Clear (paid (f y)) i → ∀ F : Region L,
      (S (f x)).term F ≠ 0 ∨ (S (f y)).term F ≠ 0 →
      F.Nonempty ∧ (∀ v ∈ F, ∀ w ∈ F, Finset.Icc v w ⊆ F) ∧
      Separated (frozenEnergy (pad r F) (near (f x))) F g ∧
      Separated (frozenEnergy (pad r F) (near (f y))) F g ∧
      weightedMass (farBank (D (f x)) r F) μ ≤ a ∧ weightedMass (farBank (D (f y)) r F) μ ≤ a ∧
      (∃ b : Config L → ℝ,
        (∀ u, |b u| ≤ if Disjoint (ball i R) F then 0 else η*|x-y|) ∧
        ∀ u v, u ≠ v → (∀ j ∉ F, u j=v j) →
          (frozenEnergy (pad r F) (near (f x)) u-frozenEnergy (pad r F) (near (f x)) v)-
          (frozenEnergy (pad r F) (near (f y)) u-frozenEnergy (pad r F) (near (f y)) v) = b u-b v) ∧
      weightedMass ((farBank (D (f x)) r F).difference (farBank (D (f y)) r F)
        (farBank_regions _ _ (idD _) (idD _) r F)) μ ≤
          (if Disjoint (ball i R) F then 0 else ξ*|x-y|)) →
    BankResponse o paid G μ
      ((2*Real.exp (2*μ*r)*(18/g))*(s+(4*(18/g)*(η+ξ))*((2*(R:ℝ)+1)*m))) := by
  intro S G meas resp mass off ready
  let M := 18/g
  let C := 2*Real.exp (2*μ*r)*M
  let δ := 4*M*(η+ξ)
  have idS (ω : Disorder) : (S ω).region = id := idX ω
  apply joined_bankResponse G S (fun _ => rfl) idS meas R
    (show 0 ≤ C by positivity) (show 0 ≤ δ by positivity) m0 resp mass
  intro ω i x y f hx hy F
  let X₁ := (S (f x)).term F
  let X₂ := (S (f y)).term F
  let B := pad r F
  let A₁ := farBank (D (f x)) r F
  let A₂ := farBank (D (f y)) r F
  let n₁ := near (f x)
  let n₂ := near (f y)
  have xs (z : ℝ) : MFI.SupportedOn B ((S (f z)).term F) :=
    ((S (f z)).supported F).mono (by rw [idS]; exact gain_mem r)
  let V := bank A₁ B n₁ X₁ (xs x)
  let U := bank A₂ B n₂ X₂ (xs y)
  change (∑ T : Region L, Real.exp (μ*T.card)*‖V.term T-U.term T‖) ≤ _
  by_cases live : X₁ ≠ 0 ∨ X₂ ≠ 0
  swap
  · push Not at live
    have h1 (T : Region L) : V.term T = 0 :=
      bank_term_eq_zero_of_source A₁ B n₁ (xs x) live.1 T
    have h2 (T : Region L) : U.term T = 0 :=
      bank_term_eq_zero_of_source A₂ B n₂ (xs y) live.2 T
    have zero : ∑ T : Region L, Real.exp (μ*T.card)*‖V.term T-U.term T‖ = 0 := by
      simp only [h1,h2,sub_self,norm_zero,mul_zero,Finset.sum_const_zero]
    rw [zero]
    have nonneg : 0 ≤ (if Disjoint (ball i R) F then 0 else (S (f y)).weight μ F) := by
      split_ifs
      · exact le_rfl
      · exact Interaction.weight_nonneg _ _ _
    positivity
  obtain ⟨ne,Fint,eFloor,fFloor,a₁,a₂,⟨b,bd,bGap⟩,far⟩ := ready ω i x y hx hy F live
  have nonempty : B.Nonempty := ne.mono (gain_mem r)
  have rg : A₁.region = A₂.region := farBank_regions _ _ (idD _) (idD _) r F
  let p (u v : Config L) := u ≠ v ∧ ∀ j ∉ F, u j=v j
  have enable {z : ℝ} (cl : Clear (paid (f z)) i) (u v : Config L)
      (nz : (S (f z)).term F u v ≠ 0) : p u v := by
    constructor
    · intro eq
      subst v
      exact nz (off (f z) i cl F u)
    · intro j out
      by_contra eq
      exact nz (source_flips (S (f z)) (idS _) F u v ⟨j,out,eq⟩)
  have small' (A : Interaction L (Region L)) (bdA : weightedMass A μ ≤ a) :
      2*(2/g)*weightedMass A μ < 1 := by
    have cmp : 2*(2/g)*weightedMass A μ ≤ 2*a*M := by
      calc
        _ ≤ 2*(2/g)*a := mul_le_mul_of_nonneg_left bdA (by positivity)
        _ = (2*a)*(2/g) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 18) hg.le) (by positivity)
    exact cmp.trans_lt (small.trans_lt (by norm_num))
  have sum₁ := (bank_hasSum A₁ nonempty n₁ (xs x)
    (source_flips _ (idS _) F) μ0 hg eFloor (small' A₁ a₁)).2.2
  have sum₂ := (bank_hasSum A₂ nonempty n₂ (xs y)
    (source_flips _ (idS _) F) μ0 hg fFloor (small' A₂ a₂)).2.2
  let en := if Disjoint (ball i R) F then (0:ℝ) else η*|x-y|
  let fa := if Disjoint (ball i R) F then (0:ℝ) else ξ*|x-y|
  have en0 : 0 ≤ en := by dsimp only [en]; split_ifs <;> positivity
  have fa0 : 0 ≤ fa := by dsimp only [fa]; split_ifs <;> positivity
  have far' : weightedMass (A₁.difference A₂ rg) μ ≤ (fa/a)*a := by
    rw [div_mul_cancel₀ _ a0.ne']
    exact far
  have core := bank_response A₁ A₂ B n₁ n₂ X₁ X₂ (xs x) (xs y) rg (p := p)
    μ0 a0.le (div_nonneg fa0 a0.le) en0 hg a₁ a₂ far'
    (fun u v h => eFloor u v h.1 h.2) (fun u v h => fFloor u v h.1 h.2)
    b bd (fun u v h => bGap u v h.1 h.2) (enable hx) (enable hy)
    (fun T => (sum₁ T).summable) (fun T => (sum₂ T).summable) small
  have rsp : (∑ T : Region L, Real.exp (μ*T.card)*‖V.term T-U.term T‖) ≤
      Real.exp (μ*B.card)*M*(2*‖X₁-X₂‖+8*M*(en+fa)*‖X₂‖) := by
    have price : 8*M*en+4*(fa/a)*(2*a*M) = 8*M*(en+fa) := by field_simp; ring
    have eq : responseMass μ V U = ∑ T : Region L, Real.exp (μ*T.card)*‖V.term T-U.term T‖ := by
      simp only [responseMass,V,U,bank_piece_term]
    rw [← eq,← price]
    exact core
  have card : (B.card:ℝ) ≤ F.card+2*(r:ℝ) := by exact_mod_cast pad_card Fint r
  have expCard : Real.exp (μ*B.card) ≤ Real.exp (2*μ*r)*Real.exp (μ*F.card) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left card μ0]
  refine rsp.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right expCard (show 0 ≤ M by positivity))
    (show 0 ≤ 2*‖X₁-X₂‖+8*M*(en+fa)*‖X₂‖ by positivity)).trans_eq ?_)
  dsimp only [en,fa,C,δ]
  by_cases h : Disjoint (ball i R) F <;>
    simp only [h,ite_true,ite_false,Interaction.weight,idS,id_eq] <;> ring

end ImbrieModel.Multiscale.FullVolume
