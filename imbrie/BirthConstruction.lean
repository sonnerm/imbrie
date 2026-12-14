import imbrie.BirthStage

/-! The first inverse on a mixed two-site box. -/
noncomputable section
open MBL Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Birth.Construction
open ImbrieModel.Birth.Geometry ImbrieModel.Birth.Records ImbrieModel.Birth.Stage

def mixed : Disorder :=
  (fun x => if x = 0 then 1/8 else if x = 1 then 1 else 0,
   fun x => if x = 0 then 1/8 else if x = 1 then 1/32 else 0,
   fun _ => 0)

def num : Numerics := ⟨(1/2 : ℝ)^(4 : ℝ), 1/4, 1/4, 1/4, 1/8, 1/8, 2, 1, 1⟩
abbrev γ : ℝ := 1/256

theorem admissible : num.Admissible γ := by
  constructor <;> norm_num [num, Real.rpow_ofNat, γ]

theorem prefixFactor : num.ε ^ num.κpre = 1/2 := by
  change ((1/2 : ℝ)^(4 : ℝ))^(1/4 : ℝ) = _
  rw [← Real.rpow_mul (by positivity)]
  norm_num

abbrev start := initial γ 0 2 (hardMask num.τ0 mixed) mixed
abbrev principal : Sel Constants.witness.sched (.pre 1) start :=
  ⟨⟨0, by norm_num [hardMask, num, mixed, transverse]⟩, by change 1 ≤ 1 ∧ 1 < 1 + 1; decide⟩

theorem mixedMask : hardMask num.τ0 mixed 0 = true ∧ hardMask num.τ0 mixed 1 = false := by
  norm_num [hardMask, num, mixed, transverse]

abbrev Data := StageData Constants.witness.sched (.pre 1) start

theorem boxContains (χ : Cutoff) (d : Data) (v : d.Valid χ num γ) :
    (d.ibox principal).Mem 1 := by
  have h₀ := v.base_ctx principal _ (Or.inl rfl)
  have h₁ := (v.ibox principal).2.1
  have hr : (d.W principal).supp.ival = ⟨0, 1⟩ := rfl
  rw [hr, Ival.le_def] at h₀
  rw [Ival.le_def] at h₁
  obtain ⟨lo, hi⟩ := h₀
  obtain ⟨lo', hi'⟩ := h₁
  change _ ≤ 0 at lo
  change (1 : ℤ) ≤ _ at hi
  exact ⟨by omega, by omega⟩

theorem boxRadius (Q : Ival) (h : Q.Mem 1) : 1 ≤ radius Q mixed := by
  have hm : (1 : ℤ) ∈ Q.sites := Finset.mem_Icc.mpr h
  have hs := Finset.single_le_sum (f := fun x => field mixed x ^ 2 + transverse mixed x ^ 2)
    (fun x _ => by positivity) hm
  have he : field mixed 1 ^ 2 + transverse mixed 1 ^ 2 = 1 + (1/32)^2 := by norm_num [field, transverse, mixed]
  rw [he] at hs
  unfold radius
  apply Real.le_sqrt_of_sq_le
  have hbond : 0 ≤ ∑ k ∈ Finset.Icc (Q.lo-1) Q.hi, bond mixed k^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change 1^2 ≤ (∑ x ∈ Q.sites, (field mixed x ^ 2 + transverse mixed x ^ 2)) + _
  linarith

def primitiveδ := radius (Ival.point 0) mixed * num.ε ^ num.κpre

theorem primitive_range : 0 < primitiveδ ∧ primitiveδ ≤ 1/8 := by
  rw [primitiveδ, prefixFactor]
  have h : radius (Ival.point 0) mixed = Real.sqrt (1/32) := by
    norm_num [radius, Ival.point, Ival.sites, Ival.hi, field, mixed, transverse, bond]
  rw [h]
  have hp : 0 < Real.sqrt (1/32 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs := Real.sq_sqrt (show 0 ≤ (1/32 : ℝ) by norm_num)
  constructor <;> nlinarith

theorem filters (χ : Cutoff) (d : Data) (v : d.Valid χ num γ) :
    χ.fδ (d.δ num principal mixed) (1/4) = 0 ∧ χ.fδ primitiveδ (1/4) = 4 := by
  have hb := boxRadius _ (boxContains χ d v)
  have hd : 1/2 ≤ d.δ num principal mixed := by
    change 1/2 ≤ radius _ _ * num.ε ^ num.κpre
    rw [prefixFactor]
    linarith
  have hp := primitive_range
  constructor
  · rw [Cutoff.fδ, χ.zero, zero_div]
    rw [abs_of_nonneg (div_nonneg (by norm_num) (by linarith)), div_le_iff₀ (by linarith)]
    linarith
  · rw [Cutoff.fδ, χ.one]
    · norm_num
    · rw [abs_of_nonneg (div_nonneg (by norm_num) hp.1.le), le_div_iff₀ hp.1]
      linarith

abbrev up : Config 2 := ![0,0]
abbrev down : Config 2 := ![1,0]
def row : Op 2 := Matrix.single up down 1

theorem bare_row :
    bareDiagonal mixed 0 2 * row - row * bareDiagonal mixed 0 2 = ((1/4 : ℝ) : ℂ) • row := by
  ext s t
  simp only [bareDiagonal, diagonal_mul, mul_diagonal, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : up = s ∧ down = t
  · obtain ⟨rfl,rfl⟩ := h
    norm_num [row, Matrix.single, bareEnergy, Fin.sum_univ_two, mixed, field, bond, spinSign]
  · simp [row, Matrix.single, h]

/-- No admissible stage data implement the primitive-interval inverse even on this one row. -/
theorem firstInverseMismatch (χ : Cutoff) (d : Data) (v : d.Valid χ num γ) :
    ¬ IsInverse χ (bareDiagonal mixed 0 2) primitiveδ (d.inv principal mixed) := by
  intro hp
  have hf := filters χ d v
  have old := v.inv principal mixed row (1/4)
  have he : (Mode.pre 1).invRef start.ref mixed = bareDiagonal mixed 0 2 := bare_total 0 mixed
  rw [he] at old
  have eq := (old bare_row).symm.trans (hp row (1/4) bare_row)
  rw [hf.1, hf.2] at eq
  have z := congrFun (congrFun eq up) down
  norm_num [row, Matrix.single] at z

/-- Entrywise construction, including zero denominators and repeated energies. -/
def diagonalInverse {L : ℕ} (χ : Cutoff) (δ : ℝ) (e : Config L → ℝ) : Op L →ₗ[ℂ] Op L where
  toFun X := of fun s t => (χ.fδ δ (e s - e t) : ℂ) * X s t
  map_add' X Y := by ext s t; simp [mul_add]
  map_smul' z X := by ext s t; simp [mul_left_comm]

theorem diagonalInverse_valid {L : ℕ} (χ : Cutoff) (δ : ℝ) (e : Config L → ℝ) :
    IsInverse χ (diagonal fun s => (e s : ℂ)) δ (diagonalInverse χ δ e) := by
  intro X lam he
  ext s t
  change (χ.fδ δ (e s - e t) : ℂ) * X s t = (χ.fδ δ lam : ℂ) * X s t
  by_cases h : X s t = 0
  · simp [h]
  have entry := congrFun (congrFun he s) t
  simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul] at entry
  have ht : ((e s : ℂ) - e t) * X s t = (lam : ℂ) * X s t := by
    rw [sub_mul, mul_comm (e t : ℂ)]
    exact entry
  have eq := mul_right_cancel₀ h ht
  have er : e s - e t = lam := by exact_mod_cast eq
  rw [er]

theorem inverse_unique {L : ℕ} (χ : Cutoff) (δ : ℝ) (e : Config L → ℝ)
    (F : Op L →ₗ[ℂ] Op L) (hF : IsInverse χ (diagonal fun s => (e s : ℂ)) δ F) :
    F = diagonalInverse χ δ e := by
  apply LinearMap.ext
  intro X
  rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have he : diagonal (fun s => (e s : ℂ)) * Matrix.single i j (X i j) -
      Matrix.single i j (X i j) * diagonal (fun s => (e s : ℂ)) =
      ((e i - e j : ℝ) : ℂ) • Matrix.single i j (X i j) := by
    ext s t
    simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = s ∧ j = t
    · obtain ⟨rfl,rfl⟩ := hij
      push_cast
      ring
    · simp [Matrix.single, hij]
  exact (hF _ _ he).trans ((diagonalInverse_valid χ δ e) _ _ he).symm

theorem physicalEntry (χ : Cutoff) (d : Data) (v : d.Valid χ num γ) :
    (d.rawInv principal mixed) up down = 0 ∧
    (diagonalInverse χ primitiveδ (bareEnergy mixed 0) (flipTerm γ mixed 0 (0 : Fin 2))) up down =
      1/512 := by
  have he : (Mode.pre 1).invRef start.ref mixed = bareDiagonal mixed 0 2 := bare_total 0 mixed
  have hi := v.inv principal mixed
  rw [he] at hi
  have eq := inverse_unique χ _ _ _ hi
  have gap : @bareEnergy mixed 0 2 up - bareEnergy mixed 0 down = 1/4 := by
    norm_num [bareEnergy, Fin.sum_univ_two, mixed, field, bond, spinSign]
  have hf := filters χ d v
  constructor
  · rw [StageData.rawInv, eq]
    change (χ.fδ _ _ : ℂ) * _ = _
    rw [gap, hf.1]
    simp
  · change (χ.fδ _ _ : ℂ) * _ = _
    rw [gap, hf.2]
    norm_num [flipTerm, transverse, mixed, γ, siteOp, pauli, up, down, Fin.forall_fin_two]

def whole : Ival := ⟨0,1⟩

def data (χ : Cutoff) : Data where
  res := fun _ => Resolution.standard 2
  inv := fun _ ω => diagonalInverse χ (radius whole ω * num.ε ^ num.κpre) (bareEnergy ω 0)
  shells := fun i => {
    ι := Unit
    left := fun _ => none
    right := fun _ => none
    raw := fun _ ω => diagonalInverse χ (radius whole ω * num.ε ^ num.κpre) (bareEnergy ω 0)
      (((start.regular.get i.1).expr ω) - (Resolution.standard 2).T ((start.regular.get i.1).expr ω)) }
  base := fun _ => whole
  ibox := fun _ => whole

private theorem bare_support_box (y : start.ref.atoms.ι) :
    (start.ref.atoms.get y).supp.ival ≤ whole ∧ (start.ref.atoms.get y).box ≤ whole := by
  rcases y with (i | k) | e
  · change Fin 2 at i
    fin_cases i <;> constructor <;> exact ⟨by decide, by decide⟩
  · change Fin 3 at k
    fin_cases k <;> constructor <;> exact ⟨by decide, by decide⟩
  · exact e.elim

theorem data_valid (χ : Cutoff) : (data χ).Valid χ num γ := by
  constructor
  · exact Resolution.standard_compatible num 0
  · intro i ω
    have he : (Mode.pre 1).invRef start.ref ω = bareDiagonal ω 0 2 := bare_total 0 ω
    rw [he]
    exact diagonalInverse_valid _ _ _
  · intro i ω
    change (∑ _ : Unit, _) = _
    rw [Fintype.sum_unique]
    rfl
  · rintro i t x (h | h) <;> contradiction
  · exact fun _ _ _ => ⟨rfl,rfl⟩
  · rintro ⟨⟨i,hi⟩,hw⟩ I (rfl | ⟨x,_⟩)
    · change Fin 2 at i
      change footprint 0 2 i ≤ whole
      fin_cases i <;> exact ⟨by decide, by decide⟩
    · exact x.elim
  · exact fun _ _ _ y _ => (bare_support_box y).1
  · intro i I h b hb
    exact (List.not_mem_nil hb).elim
  · rintro ⟨⟨i,hi⟩,hw⟩
    refine ⟨?_, Ival.le_rfl' _, fun y _ => (bare_support_box y).2, fun b hb => (List.not_mem_nil hb).elim⟩
    change Fin 2 at i
    change Ival.point (0 + (i.val : ℤ)) ≤ whole
    fin_cases i <;> exact ⟨by decide, by decide⟩
  · intro ω
    let : Finite (Sel Constants.witness.sched (.pre 1) start) :=
      inferInstanceAs (Finite {i : {i : Fin 2 // hardMask num.τ0 mixed (0 + (i.val : ℤ)) = true} // _})
    exact Summable.of_finite

/-- Every paired prefix shell is skew at every disorder value. -/
theorem prefixSkew {L j : ℕ} {s : State L} {S : Schedule} (d : StageData S (.pre j) s)
    (n : Numerics) (γ : ℝ) (ω : Disorder) : star (d.A n γ ω) = -d.A n γ ω := by
  rw [StageData.A, tsum_star, ← tsum_neg]
  apply tsum_congr
  intro i
  rw [StageData.gen, star_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro t _
  change star ((1 / 2 : ℂ) • ((d.shells i).raw t ω - star ((d.shells i).raw t ω))) = _
  change _ = -((1 / 2 : ℂ) • ((d.shells i).raw t ω - star ((d.shells i).raw t ω)))
  rw [star_smul, star_sub, star_star, ← smul_neg, neg_sub]
  norm_num

/-- The encoded prefix relation has a successor whenever the stage data are valid. -/
theorem prefixSuccessor {L j : ℕ} {s : State L} (kit : Kit) (c : Constants) (n : Numerics)
    (γ : ℝ) (ω₀ : Disorder) (d : StageData c.sched (.pre j) s) (v : d.Valid kit.χ n γ) :
    ∃ s', PrefixStep kit c n γ ω₀ j s s' := by
  let u (ω : Disorder) : unitaryGroup (Config L) ℂ := ⟨NormedSpace.exp (d.A n γ ω), by
    let G := d.A n γ ω
    change NormedSpace.exp G ∈ unitary (Op L)
    rw [Unitary.mem_iff, NormedSpace.star_exp, prefixSkew,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl G).neg_left,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl G).neg_right, neg_add_cancel, add_neg_cancel,
      NormedSpace.exp_zero, and_self_iff]⟩
  exact ⟨{s with U := fun ω => u ω * s.U ω, ref := d.newRef, regular := d.newRegular n γ,
                  pending := d.newPending n γ ω₀, clock := (Mode.pre j).clock .promote},
    d, v, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mixedFirstStep : ∃ s', PrefixStep Kit.witness Constants.witness num γ mixed 1 start s' :=
  prefixSuccessor _ _ _ _ _ _ (data_valid Kit.witness.χ)

theorem prefixSeed_exact {L : ℕ} (c : Constants) (s s' : State L) (seeds : Finset Ival)
    (γ : ℝ) (o : ℤ) (h : PrefixSeed c s seeds s') (hx : s.Exact γ o) : s'.Exact γ o := by
  rw [h.2.2]
  exact hx

end ImbrieModel.Birth.Construction
