import imbrie.ext.bounded_mbl.OrbitalDiagonal

/-! # Long off-diagonal transitions of the interaction in an orbital frame -/

open MBL Matrix Anderson MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.FreeRotation

variable {L : ℕ}

/-- Keep the part of an operator that flips the orbital occupation at x. -/
def flipPart (x : Fin L) (A : Op L) : Op L :=
  (2:ℂ)⁻¹ • (A-siteOp x (pauli 2)*A*siteOp x (pauli 2))

theorem flipPart_apply (x : Fin L) (A : Op L) (s t : Config L) :
    flipPart x A s t = if s x=t x then 0 else A s t := by
  simp only [flipPart,siteOp_pauli_two,mul_diagonal,diagonal_mul,Matrix.smul_apply,
    Matrix.sub_apply,smul_eq_mul]
  generalize s x=u, t x=v
  fin_cases u <;> fin_cases v <;> norm_num [zsign] <;> ring

private theorem flipPart_commute (x y : Fin L) (A : Op L) :
    flipPart x (flipPart y A)=flipPart y (flipPart x A) := by
  ext s t
  by_cases h : s x=t x <;> by_cases k : s y=t y <;> simp [flipPart_apply,h,k]

theorem norm_flipPart_comm (x : Fin L) (A : Op L) :
    ‖flipPart x A‖ ≤ (1/2:ℝ)*‖comm (siteOp x (pauli 2)) A‖ := by
  let Z := siteOp x (pauli 2)
  have eq : A-Z*A*Z = Z*(comm Z A) := by
    rw [Anderson.comm,mul_sub,← mul_assoc,MFI.siteOp_mul_siteOp,MFI.pauli_two_sq,MFI.siteOp_one,one_mul,mul_assoc]
  rw [flipPart,eq,norm_smul]
  simp only [norm_inv,Complex.norm_ofNat,one_div]
  gcongr
  exact (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_siteOp_pauli_le x 2))

theorem norm_flipPart (x : Fin L) (A : Op L) : ‖flipPart x A‖ ≤ ‖A‖ := by
  let Z := siteOp x (pauli 2)
  have hz : ‖Z‖ ≤ 1 := norm_siteOp_pauli_le x 2
  have prod := (norm_mul_le (Z*A) Z).trans (mul_le_of_le_one_right (norm_nonneg _) hz)
  have first := (norm_mul_le Z A).trans (mul_le_of_le_one_left (norm_nonneg _) hz)
  rw [flipPart,norm_smul,norm_inv,Complex.norm_ofNat]
  linarith only [norm_sub_le A (Z*A*Z),prod,first]

theorem norm_orbitalZ (f : Fin L → ℝ) (unit : ∑ i, (f i)^2=1) : ‖orbitalZ f‖ ≤ 1 := by
  have modeNorm (a : Fin 3) (ha : a≠2) : ‖mode a f‖ ≤ 1 := by simpa [unit] using norm_mode_le a ha f
  rw [orbitalZ,norm_smul,norm_neg,Complex.norm_I,one_mul]
  exact (norm_mul_le ..).trans (mul_le_one_of (modeNorm 0 (by decide)) (norm_nonneg _) (modeNorm 1 (by decide)))

private theorem bond_spread (f g : Fin L → ℝ) (hf : ∑ i,(f i)^2=1) (hg : ∑ i,(g i)^2=1) (x : Fin L) :
    ‖flipPart x (orbitalZ f*orbitalZ g)‖ ≤ 2*(siteSpread f x+siteSpread g x) := by
  let Z := siteOp x (pauli 2)
  have rev (A : Op L) : ‖comm Z A‖ = ‖comm A Z‖ := norm_sub_rev ..
  have one (v : Fin L → ℝ) (hv : ∑ i,(v i)^2=1) : ‖comm (orbitalZ v) Z‖ ≤ 4*siteSpread v x := by
    rw [← rev]
    exact onsite_error v hv x
  have prod := norm_comm_mul_le Z (norm_orbitalZ f hf) (norm_orbitalZ g hg)
  have cost := norm_flipPart_comm x (orbitalZ f*orbitalZ g)
  change ‖flipPart x _‖ ≤ _*‖comm Z _‖ at cost
  rw [rev] at cost
  linarith only [cost,prod,one f hf,one g hg]

theorem bond_flip (f g : Fin L → ℝ) (hf : ∑ i,(f i)^2=1) (hg : ∑ i,(g i)^2=1) (x : Fin L) :
    ‖flipPart x (orbitalZ f*orbitalZ g)‖ ≤ 2*(|f x|+|g x|) := by
  have spread (v : Fin L → ℝ) : siteSpread v x ≤ |v x| := by
    unfold siteSpread
    apply mul_le_of_le_one_right (abs_nonneg _)
    exact (Real.sqrt_le_one.mpr (by nlinarith only [sq_nonneg (v x)]))
  linarith only [bond_spread f g hf hg x,spread f,spread g]

theorem flipPart_sum {ι : Type*} [Fintype ι] (x : Fin L) (c : ℂ) (A : ι → Op L) :
    flipPart x (∑ i,c • A i) = ∑ i,c • flipPart x (A i) := by
  ext s t
  by_cases h : s x=t x <;> simp [flipPart_apply,Matrix.sum_apply,Matrix.smul_apply,h]

theorem rotated_ising {n : ℕ} (J Δ : ℝ) (ω : Disorder)
    (U : unitaryGroup (Config (n+1)) ℂ) (V : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (rot : Rotation (U:Op (n+1)) V) :
    inEigenbasis U (BoundedMBL.hamiltonian J Δ (n+1) ω)-inEigenbasis U (BoundedMBL.hamiltonian J 0 (n+1) ω) =
      ∑ e : Fin n, (Δ:ℂ) • (orbitalZ (V.col e.castSucc)*orbitalZ (V.col e.succ)) := by
  rw [rotated_xxz rot,rotated_xxz rot]
  simp only [Complex.ofReal_zero,zero_smul,dite_eq_ite,ite_self,Finset.sum_const_zero,add_zero,
    add_sub_cancel_left]
  rw [Fin.sum_univ_castSucc]
  simp [Fin.val_castSucc,Fin.val_last]
  rfl

/-- Uniform operator norm on the entire part of the rotated physical
interaction that flips both specified occupations. Each tail is the absolute
row mass of an orbital outside radius r about its label. -/
theorem interaction_two_flip_tail {n : ℕ} (J Δ : ℝ) (ω : Disorder)
    (U : unitaryGroup (Config (n+1)) ℂ) (V : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (rot : Rotation (U:Op (n+1)) V) (unit : ∀ i, ∑ k,(V k i)^2=1)
    (x y : Fin (n+1)) (r : ℕ) (far : 2*r+1 < Nat.dist x.val y.val) :
    let D := inEigenbasis U (BoundedMBL.hamiltonian J Δ (n+1) ω) -
      inEigenbasis U (BoundedMBL.hamiltonian J 0 (n+1) ω)
    ‖flipPart x (flipPart y D)‖ ≤
      4*|Δ| * ((∑ k ∈ outside x r, |V x k|)+(∑ k ∈ outside y r, |V y k|)) := by
  intro D
  let A (e : Fin n) := orbitalZ (V.col e.castSucc)*orbitalZ (V.col e.succ)
  have eq : D=∑ e : Fin n, (Δ:ℂ) • A e := rotated_ising J Δ ω U V rot
  let tail (z k : Fin (n+1)) := if k ∈ outside z r then |V z k| else 0
  let F (k : Fin (n+1)) := tail x k+tail y k
  have nn (z k : Fin (n+1)) : 0 ≤ tail z k := by dsimp [tail]; split <;> positivity
  have choose (z : Fin (n+1)) (e : Fin n) (p : e.castSucc ∈ outside z r) (q : e.succ ∈ outside z r) :
      ‖flipPart z (A e)‖ ≤ 2*(tail z e.castSucc + tail z e.succ) := by
    simp only [tail,ite_eq_left p,ite_eq_left q]
    exact bond_flip (V.col e.castSucc) (V.col e.succ) (unit e.castSucc) (unit e.succ) z
  have both (e : Fin n) : ‖flipPart x (flipPart y (A e))‖ ≤ 2*(F e.castSucc+F e.succ) := by
    by_cases h : e.castSucc ∈ outside x r ∧ e.succ ∈ outside x r
    · rw [flipPart_commute]
      have cost := (norm_flipPart y _).trans (choose x e h.1 h.2)
      dsimp only [F]; linarith only [cost,nn y e.castSucc,nn y e.succ]
    · have dist (k : Fin (n+1)) (a : Fin (n+1)) : a ∈ outside k r ↔ r<Nat.dist k.val a.val := by simp [outside]
      simp only [dist,not_and_or,not_lt] at h
      have adj : Nat.dist e.castSucc.val e.succ.val ≤ 1 := by simp [Nat.dist]
      have separated (p q : Fin (n+1)) (near : Nat.dist x.val p.val ≤ r) (pq : Nat.dist p.val q.val ≤ 1) :
          q ∈ outside y r := by
        rw [dist,Nat.dist_comm y.val]
        have := Nat.dist.triangle_inequality x.val p.val q.val
        have := Nat.dist.triangle_inequality x.val q.val y.val
        omega
      have hy : e.castSucc ∈ outside y r ∧ e.succ ∈ outside y r := by
        rcases h with h|h
        · exact ⟨separated _ _ h (by simp),separated _ _ h adj⟩
        · exact ⟨separated _ _ h (by simpa only [Nat.dist_comm] using adj),separated _ _ h (by simp)⟩
      have cost := (norm_flipPart x _).trans (choose y e hy.1 hy.2)
      dsimp only [F]; linarith only [cost,nn x e.castSucc,nn x e.succ]
  have count (p : Fin n ↪ Fin (n+1)) : ∑ e, F (p e) ≤ ∑ k, F k := by
    rw [← Finset.sum_map]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => add_nonneg (nn x k) (nn y k))
  have sumF : ∑ k, F k = (∑ k ∈ outside x r, |V x k|)+(∑ k ∈ outside y r, |V y k|) := by
    simp [F,tail,Finset.sum_add_distrib,Finset.sum_ite_mem]
  rw [eq,flipPart_sum,flipPart_sum]
  calc
    _ ≤ ∑ e : Fin n, |Δ| * (2*(F e.castSucc+F e.succ)) := by
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun e _ => ?_)
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (both e) (abs_nonneg _)
    _ ≤ |Δ| * (2*((∑ k,F k)+(∑ k,F k))) := by
      rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib]
      gcongr
      · exact count Fin.castSuccEmb
      · exact count (Fin.succEmb n)
    _ = _ := by rw [sumF]; ring

/-- All entries flipping one occupation are controlled together, including
hops between neighboring orbitals. -/
theorem single_flip_spread {n : ℕ} (J Δ : ℝ) (ω : Disorder)
    (U : unitaryGroup (Config (n+1)) ℂ) (V : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (rot : Rotation (U:Op (n+1)) V) (unit : ∀ i, ∑ k,(V k i)^2=1)
    (diag : (inEigenbasis U (BoundedMBL.hamiltonian J 0 (n+1) ω)).IsDiag) (x : Fin (n+1)) :
    ‖flipPart x (inEigenbasis U (BoundedMBL.hamiltonian J Δ (n+1) ω))‖ ≤
      4*|Δ| * ∑ k,siteSpread (V.col k) x := by
  let H := inEigenbasis U (BoundedMBL.hamiltonian J Δ (n+1) ω)
  let D := inEigenbasis U (BoundedMBL.hamiltonian J 0 (n+1) ω)
  have same : flipPart x H=flipPart x (H-D) := by
    ext s t
    by_cases h : s x=t x
    · simp [flipPart_apply,h]
    · simp [flipPart_apply,h,show D s t=0 from diag (fun e => h (congrFun e x))]
  let f (k : Fin (n+1)) := siteSpread (V.col k) x
  have side (p : Fin n ↪ Fin (n+1)) : ∑ e,f (p e) ≤ ∑ k,f k := by
    rw [← Finset.sum_map]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => by dsimp [f,siteSpread]; positivity)
  change ‖flipPart x H‖ ≤ _
  rw [same,show H-D=_ from rotated_ising J Δ ω U V rot,flipPart_sum]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ e : Fin n, |Δ| * (2*(f e.castSucc+f e.succ)) := Finset.sum_le_sum fun e _ => by
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (bond_spread _ _ (unit _) (unit _) x) (abs_nonneg _)
    _ ≤ |Δ| * (2*((∑ k,f k)+∑ k,f k)) := by
      rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib]
      gcongr
      · exact side Fin.castSuccEmb
      · exact side (Fin.succEmb n)
    _ = _ := by dsimp only [f]; ring

end BoundedMBL.FreeRotation
