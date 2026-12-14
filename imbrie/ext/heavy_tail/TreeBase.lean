import imbrie.ext.heavy_tail.Interval
import imbrie.ext.heavy_tail.CtrlDiag
import imbrie.ext.heavy_tail.Near
import imbrie.ext.weak_link.Perturbation

/-!
# Recursive diagonalization: definitions and elementary steps
-/

open MBL Matrix MeasureTheory

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace HeavyTail

variable [Site]

open WeakLink (Disorder law field bondVar ensembleCutLevel blockOp blockOp_siteOp
  blockOp_commute exists_embedding_eq Bounded)

/-- The sites of an interval at which the transverse part of the bond operator is off. -/
def Fz (ω : Disorder) (o n : ℕ) (fl fr : Bool) (N k : ℕ) : Prop :=
  (k = 0 ∧ fl = true) ∨ (k + 1 = n ∧ fr = true) ∨ frz N (bondVar ω (o + k))

theorem Bd_of_Fz {ω : Disorder} {o n : ℕ} {fl fr : Bool} {N k : ℕ} (h : Fz ω o n fl fr N k) :
    Bd ω o n fl fr N k = 0 := by
  unfold Bd
  unfold Fz at h
  simp only [h, ↓reduceIte]

theorem Bd_of_not_Fz {ω : Disorder} {o n : ℕ} {fl fr : Bool} {N k : ℕ}
    (h : ¬ Fz ω o n fl fr N k) : Bd ω o n fl fr N k = cb (bondVar ω (o + k)) := by
  unfold Bd
  unfold Fz at h
  simp only [h, ↓reduceIte]

theorem hamI_commute_z {ω : Disorder} {o n : ℕ} {fl fr : Bool} {N : ℕ} (k : Fin n)
    (h : Fz ω o n fl fr N k.val) : Commute (hamI ω o n fl fr N) (siteOp k (pauli 2)) :=
  (chain_commute_z n _ _ _ k (Bd_of_Fz h)).add_left
    (Site.background.interval_commute _ _ _ _ _ _ k h)

/-- Every interval of width above `r` through `x` (and of width at most `N`) is good. -/
def ClearFor (bad : ℕ → ℕ → Set Disorder) (ω : Disorder) (N x r : ℕ) : Prop :=
  ∀ n ≤ N, ∀ o ≤ x, x < o + n → r < n → ω ∉ bad o n

abbrev clearAbove (ω : Disorder) (N x r : ℕ) := ClearFor fail ω N x r

/-- `A` commutes with every single-site operator outside the ball of radius `r` at `x`. -/
def supported {n : ℕ} (x : Fin n) (r : ℕ) (A : Op n) : Prop :=
  ∀ y ∉ ball x r, ∀ Q : Matrix (Fin 2) (Fin 2) ℂ, Commute A (siteOp y Q)

/-- The error budget at radius `r` in an interval of width `n`. -/
def err (r n : ℕ) : ℝ := (1 / 2 : ℝ) ^ r - (1 / 2 : ℝ) ^ max r n

omit [Site] in
theorem err_nonneg (r n : ℕ) : 0 ≤ err r n :=
  sub_nonneg.mpr (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left r n))

omit [Site] in
theorem err_le_one (r n : ℕ) : err r n ≤ 1 := by
  unfold err
  have h1 : (1 / 2 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (0 : ℝ) ≤ (1 / 2) ^ max r n := by positivity
  linarith

omit [Site] in
theorem err_mono (r : ℕ) {m n : ℕ} (h : m ≤ n) : err r m ≤ err r n := by
  unfold err
  have : (1 / 2 : ℝ) ^ max r n ≤ (1 / 2 : ℝ) ^ max r m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (max_le_max le_rfl h)
  linarith

omit [Site] in
theorem err_of_le {r n : ℕ} (h : n ≤ r) : err r n = 0 := by
  unfold err
  rw [max_eq_left h, sub_self]

open Classical in
/-- The weight of a site in the error budget: end sites `1`, interior sites `3`. -/
def wt {n : ℕ} (x : Fin n) : ℝ := if x.val = 0 ∨ x.val + 1 = n then 1 else 3

omit [Site] in
theorem one_le_wt {n : ℕ} (x : Fin n) : 1 ≤ wt x := by
  unfold wt
  split_ifs <;> norm_num

omit [Site] in
theorem wt_le_three {n : ℕ} (x : Fin n) : wt x ≤ 3 := by
  unfold wt
  split_ifs <;> norm_num

/-- The dressed operator at `x` is approximated within `B` by an operator supported in the
ball of radius `r`. -/
def approxWithin {n : ℕ} (U : Matrix.unitaryGroup (Config n) ℂ) (x : Fin n) (a : Fin 3)
    (r : ℕ) (B : ℝ) : Prop :=
  ∃ A : Op n, supported x r A ∧ ‖lbit U x a - A‖ ≤ B

/-- The properties of the recursively chosen diagonalizer, with error budget `e`. -/
def IntervalBasis (bad : ℕ → ℕ → Set Disorder) (ω : Disorder) (o n : ℕ) (H : Op n) (mark : ℕ → Prop) (e : ℕ → ℝ)
    (U : Matrix.unitaryGroup (Config n) ℂ) : Prop :=
  (∃ d : Config n → ℂ, (U : Op n) * H * star (U : Op n) = Matrix.diagonal d) ∧
  (∀ k : Fin n, mark k.val → Commute (U : Op n) (siteOp k (pauli 2))) ∧
  ∀ (x : Fin n) (a : Fin 3) (r : ℕ), ClearFor bad ω n (o + x.val) r →
    approxWithin U x a r (wt x * e r)

abbrev GoodEFor (bad : ℕ → ℕ → Set Disorder) (ω : Disorder) (o n : ℕ) (fl fr : Bool) (N : ℕ) :=
  IntervalBasis bad ω o n (hamI ω o n fl fr N) (Fz ω o n fl fr N)

abbrev GoodE := GoodEFor fail

/-- The properties of the recursively chosen diagonalizer. -/
def Good (ω : Disorder) (o n : ℕ) (fl fr : Bool) (N : ℕ)
    (U : Matrix.unitaryGroup (Config n) ℂ) : Prop :=
  GoodE ω o n fl fr N (fun r => err r n) U

omit [Site] in
theorem wide_approx {n : ℕ} (U : Matrix.unitaryGroup (Config n) ℂ) (x : Fin n) (a : Fin 3)
    (r : ℕ) (B : ℝ) (hB : 0 ≤ B) (h : n ≤ r) : approxWithin U x a r B := by
  refine ⟨lbit U x a, fun y hy => ?_, by simpa using hB⟩
  exact (hy (by simp [ball]; constructor <;> omega)).elim

/-! ### Block embeddings -/

variable {n : ℕ} (c : Composition n)

omit [Site] in
theorem star_blockOp (i : Fin c.length) (A : Op (c.blocksFun i)) :
    star (blockOp c i A) = blockOp c i (star A) := by
  unfold blockOp
  rw [WeakLink.star_tensor]
  congr 1
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [Function.update_of_ne h]

/-- The embedding of a block as a star homomorphism. -/
def blockHom (i : Fin c.length) : Op (c.blocksFun i) →⋆ₙₐ[ℂ] Op n where
  toFun := blockOp c i
  map_zero' := WeakLink.blockOp_zero c i
  map_add' := WeakLink.blockOp_add c i
  map_mul' := WeakLink.blockOp_mul c i
  map_smul' := WeakLink.blockOp_smul c i
  map_star' := fun A => (star_blockOp c i A).symm ▸ rfl

omit [Site] in
theorem norm_blockOp_le (i : Fin c.length) (A : Op (c.blocksFun i)) : ‖blockOp c i A‖ ≤ ‖A‖ :=
  NonUnitalStarAlgHom.norm_apply_le (blockHom c i) A

omit [Site] in
theorem blockOp_sub (i : Fin c.length) (A B : Op (c.blocksFun i)) :
    blockOp c i (A - B) = blockOp c i A - blockOp c i B :=
  map_sub (blockHom c i) A B

omit [Site] in
theorem blockOp_commute_of (i : Fin c.length) {A B : Op (c.blocksFun i)} (h : Commute A B) :
    Commute (blockOp c i A) (blockOp c i B) := by
  change blockOp c i A * blockOp c i B = blockOp c i B * blockOp c i A
  rw [← WeakLink.blockOp_mul, ← WeakLink.blockOp_mul, h.eq]

omit [Site] in
theorem supported_block (i : Fin c.length) (x : Fin (c.blocksFun i)) (r : ℕ)
    (A : Op (c.blocksFun i)) (hA : supported x r A) :
    supported (c.embedding i x) r (blockOp c i A) := by
  intro y hy Q
  obtain ⟨j, k, rfl⟩ := exists_embedding_eq c y
  rw [← blockOp_siteOp]
  by_cases hij : i = j
  · subst j
    apply blockOp_commute_of c i (hA k ?_ Q)
    simpa [ball, Composition.coe_embedding, Nat.add_assoc] using hy
  · exact blockOp_commute c hij _ _

/-- A unitary on a block, as a unitary of the chain. -/
def blockUnit (i : Fin c.length) (u : Matrix.unitaryGroup (Config (c.blocksFun i)) ℂ) :
    Matrix.unitaryGroup (Config n) ℂ :=
  ⟨blockOp c i (u : Op _), by
    have h : (u : Op (c.blocksFun i)) * star (u : Op (c.blocksFun i)) = 1 :=
      Unitary.coe_mul_star_self u
    rw [Matrix.mem_unitaryGroup_iff, star_blockOp, ← WeakLink.blockOp_mul, h,
      WeakLink.blockOp_one]⟩

omit [Site] in
theorem blockUnit_coe (i : Fin c.length) (u : Matrix.unitaryGroup (Config (c.blocksFun i)) ℂ) :
    (blockUnit c i u : Op n) = blockOp c i (u : Op _) := rfl

omit [Site] in
theorem lbit_blockUnit (i : Fin c.length) (u : Matrix.unitaryGroup (Config (c.blocksFun i)) ℂ)
    (x : Fin (c.blocksFun i)) (a : Fin 3) :
    lbit (blockUnit c i u) (c.embedding i x) a = blockOp c i (lbit u x a) := by
  unfold lbit
  rw [blockUnit_coe, star_blockOp, ← blockOp_siteOp, ← WeakLink.blockOp_mul,
    ← WeakLink.blockOp_mul]

/-! ### An interval that is not good -/

omit [Site] in
/-- Any interval has an exact diagonalizer that commutes with `σ^z` at its frozen sites. -/
theorem exists_marked_diag {n : ℕ} (H : Op n) (hh : H.IsHermitian) (mark : ℕ → Prop)
    (hm : ∀ k : Fin n, mark k.val → Commute H (siteOp k (pauli 2))) :
    ∃ U : Matrix.unitaryGroup (Config n) ℂ,
      (∃ d : Config n → ℂ,
        (U : Op n) * H * star (U : Op n) = Matrix.diagonal d) ∧
      ∀ k : Fin n, mark k.val → Commute (U : Op n) (siteOp k (pauli 2)) := by
  classical
  let f : Config n → Config n := fun s k => if mark k.val then s k else 0
  have hne (s t : Config n) (h : f s ≠ f t) : ∃ k : Fin n, mark k.val ∧ s k ≠ t k := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    by_cases hz : mark k.val
    · exact ⟨k, hz, by simpa [f, hz] using hk⟩
    · simp [f, hz] at hk
  obtain ⟨U, hd, hU⟩ := exists_ctrl_diag H hh f
    (fun s t h => by
      obtain ⟨k, hz, hk⟩ := hne s t h
      exact apply_eq_zero_of_commute_z _ k (hm k hz) s t hk)
  refine ⟨U, hd, fun k hz => commute_z_of_apply _ k fun s t hst => hU s t ?_⟩
  intro h
  have := congrFun h k
  simp only [f, hz, ↓reduceIte] at this
  exact hst this

/-- Any interval has an exact diagonalizer that commutes with `σ^z` at its frozen sites. -/
theorem exists_frozen_diag (ω : Disorder) (o n : ℕ) (fl fr : Bool) (N : ℕ) :
    ∃ U : Matrix.unitaryGroup (Config n) ℂ,
      (∃ d : Config n → ℂ,
        (U : Op n) * hamI ω o n fl fr N * star (U : Op n) = Matrix.diagonal d) ∧
      ∀ k : Fin n, Fz ω o n fl fr N k.val → Commute (U : Op n) (siteOp k (pauli 2)) :=
  exists_marked_diag _ (hamI_isHermitian ..) _ (fun k hk => hamI_commute_z k hk)

end HeavyTail
