import imbrie.I1YCntStage
import imbrie.I1ZRoster
import imbrie.I1YRoster

/-! # I1YCntRun · the count along the prefix: `TM ≤ D̃^p` (stage Y-3, part 4)

Round `i1c`, worker Z2. Log `I1Y_log.md` §3.

* Every term of the paper's roster is short and has a nonnegative weight (`yRun_shrt`,
  `yPrun_shrt`); the generators of stage `j` have degree `j` (`gens_ok`).
* **`stage_bound`**: if the state weighs `≤ D^q` at every grade `q` and site, then after stage `j`
  it weighs `≤ D^p · Σ_{m ≤ (p−1)/j} (4(2p+1))^m/m!` (the depth-`m` words have grade `≥ m j + 1`).
* **`run_bound`**: with stage factors `Λ_j` such that `Σ_{m ≤ (p−1)/j} (4(2p+1))^m/m! ≤ Λ_j^p`
  for every `p` (`NumOK`), the roster after `k` stages weighs `≤ (Λ_1 ⋯ Λ_k)^p` at every grade `p`
  and site (`D_0 = 1`: one letter, hard or soft, per site). -/

set_option autoImplicit false

noncomputable section
open scoped Classical ENNReal

namespace I1YCnt

open ImbrieModel I1ZRoster I1YRoster
open Birth.Geometry (Ival)

variable {L : ℕ}

/-! ## Every term is short -/

theorem shrt_scale {c : ℚ} {x : RT L} (h : Shrt x) : Shrt (rScale c x) := h

theorem shrt_yDiag {x : RT L} (h : Shrt x) : Shrt (yDiag x) := h

theorem shrt_yOff {x : RT L} (h : Shrt x) : Shrt (yOff x) := h

theorem layer_shrt {gs : List (RT L)} (hg : ∀ g ∈ gs, Shrt g) {xs : List (RT L)}
    (hx : ∀ x ∈ xs, Shrt x) (m : ℕ) : ∀ y ∈ rLayer gs xs m, Shrt y := by
  induction m with
  | zero => exact hx
  | succ m ih =>
    intro y hy
    obtain ⟨g, hgm, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨y', hy', hy⟩ := List.mem_flatMap.mp hy
    split at hy
    · rename_i hJ
      obtain rfl := List.mem_singleton.mp hy
      exact shrt_bracket (hg g hgm) (ih y' hy') hJ
    · simp at hy

theorem correction_shrt {gs off ord : List (RT L)} (hg : ∀ g ∈ gs, Shrt g)
    (ho : ∀ x ∈ off, Shrt x) (hr : ∀ x ∈ ord, Shrt x) (k : ℕ) :
    ∀ y ∈ rCorrection gs off ord k, Shrt y := by
  intro y hy
  rcases List.mem_append.mp hy with h | h
  · obtain ⟨y', hy', rfl⟩ := List.mem_map.mp h
    exact shrt_scale (layer_shrt hg ho _ y' hy')
  · obtain ⟨y', hy', rfl⟩ := List.mem_map.mp h
    exact shrt_scale (layer_shrt hg hr _ y' hy')

/-- Every word of a roster tail is short. -/
def TShrt : RTail L → Prop
  | .zero => True
  | .series w => ∀ k, ∀ x ∈ w k, Shrt x
  | .rotate gs t => (∀ g ∈ gs, Shrt g) ∧ TShrt t
  | .add t u => TShrt t ∧ TShrt u

/-- Every record and tail word of a roster state is short. -/
def SShrt (s : RState L) : Prop :=
  (∀ x ∈ s.diagonal, Shrt x) ∧ (∀ x ∈ s.regular, Shrt x) ∧ TShrt s.tail

theorem rTailFam_shrt {t : RTail L} (ht : TShrt t) : ∀ i, Shrt ((rTailFam t).term i) := by
  induction t with
  | zero => exact fun e => e.elim
  | series w => exact fun x => ht x.1 _ (List.get_mem _ _)
  | rotate gs t ih =>
    rintro ⟨i, m, k⟩
    exact shrt_scale (layer_shrt ht.1 (fun x hx => by
      rw [List.mem_singleton] at hx; rw [hx]; exact ih ht.2 i) m _ (List.get_mem _ _))
  | add t u iht ihu =>
    rintro (i | i)
    · exact iht ht.1 i
    · exact ihu ht.2 i

theorem leaves_shrt : ∀ x ∈ rLeaves L, Shrt x := by
  intro x hx
  unfold rLeaves at hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  show (Ival.point i.val).len ≤ 1
  simp [Ival.point, Ival.len]

theorem yRun_shrt (N : ℕ) (mask : ℤ → Bool) (o : ℤ) (k : ℕ) : SShrt (yRun N mask o L k) := by
  induction k with
  | zero =>
    refine ⟨fun x hx => by simp [yRun, rInitial] at hx, fun x hx => ?_, trivial⟩
    exact leaves_shrt x (List.mem_filter.mp hx).1
  | succ k ih =>
    obtain ⟨hd, hr, ht⟩ := ih
    have hc : ∀ x ∈ (yRun N mask o L k).regular.filter (rSelect (k + 1)), Shrt x :=
      fun x hx => hr x (List.mem_filter.mp hx).1
    have hn : ∀ x ∈ (yRun N mask o L k).regular.filter (fun x => !rSelect (k + 1) x), Shrt x :=
      fun x hx => hr x (List.mem_filter.mp hx).1
    have hdiag : ∀ x ∈ ((yRun N mask o L k).regular.filter (rSelect (k + 1))).map yDiag, Shrt x := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact shrt_yDiag (hc y hy)
    have hoff : ∀ x ∈ ((yRun N mask o L k).regular.filter (rSelect (k + 1))).map yOff, Shrt x := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact shrt_yOff (hc y hy)
    have hds : ∀ x ∈ (yRun N mask o L k).diagonal ++
        ((yRun N mask o L k).regular.filter (rSelect (k + 1))).map yDiag, Shrt x := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact hd x h
      · exact hdiag x h
    have hord : ∀ x ∈ ((yRun N mask o L k).diagonal ++
        ((yRun N mask o L k).regular.filter (rSelect (k + 1))).map yDiag) ++
        (yRun N mask o L k).regular.filter (fun x => !rSelect (k + 1) x), Shrt x := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact hds x h
      · exact hn x h
    refine ⟨hds, ?_, ⟨hoff, ht⟩, fun m => correction_shrt hoff hoff hord _⟩
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hn x h
    · obtain ⟨m, -, hm⟩ := List.mem_flatMap.mp h
      exact correction_shrt hoff hoff hord m x hm

theorem yPrun_shrt (N : ℕ) (mask : ℤ → Bool) (o : ℤ) (k : ℕ) :
    ∀ q ∈ yPrun N mask o L k, Shrt q.seed ∧ ∀ i, Shrt (q.fam.term i) := by
  induction k with
  | zero =>
    intro q hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    have h1 := leaves_shrt x (List.mem_filter.mp hx).1
    refine ⟨h1, ?_⟩
    rintro ⟨i, hi⟩
    have : i = 0 := by simpa [RFam.ofList] using hi
    subst this
    exact h1
  | succ k ih =>
    intro q hq
    have hr := (yRun_shrt N mask o k (L := L)).2.1
    have hg : ∀ g ∈ yGens (k + 1) (yRun N mask o L k), Shrt g := by
      intro g hg
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hg
      exact shrt_yOff (hr y (List.mem_filter.mp hy).1)
    rcases List.mem_append.mp hq with h | h
    · obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp h
      refine ⟨(ih q0 hq0).1, ?_⟩
      rintro ⟨i, m, j⟩
      exact shrt_scale (layer_shrt hg (fun x hx => by
        rw [List.mem_singleton] at hx; rw [hx]; exact (ih q0 hq0).2 i) m _ (List.get_mem _ _))
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have h1 : Shrt (yOff y) := shrt_yOff (hr y (List.mem_filter.mp hy).1)
      refine ⟨h1, ?_⟩
      rintro ⟨m, j⟩
      exact shrt_scale (layer_shrt hg (fun x hx => by
        rw [List.mem_singleton] at hx; rw [hx]; exact h1) m _ (List.get_mem _ _))

/-! ## The generators and the seeds of a stage of the run -/

section RunStage
variable (N : ℕ) (mask : ℤ → Bool) (o : ℤ) (k : ℕ)

theorem gens_ok : GenOK (k + 1) (yGens (k + 1) (yRun N mask o L k)) := by
  intro g hg
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hg
  obtain ⟨hy1, hy2⟩ := List.mem_filter.mp hy
  refine ⟨?_, shrt_yOff ((yRun_shrt N mask o k).2.1 y hy1), ?_⟩
  · show y.deg = k + 1
    simpa [rSelect] using hy2
  · exact mul_nonneg (oFlag_nonneg y) ((yRun_nonneg N mask o k).2.1 y hy1)

theorem seed_shrt :
    ∀ i, Shrt ((seedFam (k + 1) (yRun N mask o L k) (yPrun N mask o L k)).term i) := by
  obtain ⟨hd, hr, ht⟩ := yRun_shrt (L := L) N mask o k
  have hc : ∀ x ∈ chs (k + 1) (yRun N mask o L k), Shrt x := fun x hx => hr x (List.mem_filter.mp hx).1
  rintro (i | i | i | i)
  · show Shrt ((((chs (k + 1) (yRun N mask o L k)).map yOff).get i))
    obtain ⟨y, hy, he⟩ := List.mem_map.mp (List.get_mem _ i)
    rw [← he]; exact shrt_yOff (hc y hy)
  · show Shrt ((ords (k + 1) (yRun N mask o L k)).get i)
    have hm := List.get_mem (ords (k + 1) (yRun N mask o L k)) i
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h | h
      · exact hd _ h
      · obtain ⟨y, hy, he⟩ := List.mem_map.mp h
        rw [← he]; exact shrt_yDiag (hc y hy)
    · exact hr _ (List.mem_filter.mp h).1
  · exact rTailFam_shrt ht i
  · obtain ⟨r, i⟩ := i
    exact (yPrun_shrt N mask o k _ (List.get_mem _ r)).2 i

theorem lm_gens_le (p : ℕ) (z : ℤ) :
    lm (yGens (k + 1) (yRun N mask o L k)) p z ≤
      TM (yRun N mask o L k) (yPrun N mask o L k) p z := by
  unfold TM
  have h1 : lm (yGens (k + 1) (yRun N mask o L k)) p z ≤ lm (yRun N mask o L k).regular p z := by
    unfold yGens
    rw [← lm_partition (yRun N mask o L k).regular (rSelect (k + 1)) p z,
      ← lm_split ((yRun N mask o L k).regular.filter (rSelect (k + 1))) p z]
    exact le_add_right (le_add_right le_rfl)
  calc _ ≤ lm (yRun N mask o L k).regular p z := h1
    _ ≤ lm (yRun N mask o L k).diagonal p z + lm (yRun N mask o L k).regular p z := le_add_self
    _ ≤ _ := le_add_right (le_add_right le_rfl)

end RunStage

/-! ## One stage of the run, as a bound -/

theorem rate_eq (p : ℕ) : (4 * (2 * (p : ℝ≥0∞) + 1)) = ENNReal.ofReal (4 * (2 * (p : ℝ) + 1)) := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by norm_num),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
  simp

/-- **One stage**: from `TM ≤ D^q` to `TM' ≤ D^p Σ_{m ≤ (p−1)/j} (4(2p+1))^m/m!`. -/
theorem stage_bound (N : ℕ) (mask : ℤ → Bool) (o : ℤ) (k : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ q z, TM (yRun N mask o L k) (yPrun N mask o L k) q z ≤ ENNReal.ofReal (D ^ q))
    (p : ℕ) (z : ℤ) :
    TM (yRun N mask o L (k + 1)) (yPrun N mask o L (k + 1)) p z ≤
      ENNReal.ofReal (D ^ p * ∑ m ∈ Finset.range ((p - 1) / (k + 1) + 1),
        (4 * (2 * (p : ℝ) + 1)) ^ m / (m.factorial : ℝ)) := by
  set M := (p - 1) / (k + 1) with hM
  have hTM : TM (yRun N mask o L (k + 1)) (yPrun N mask o L (k + 1)) p z =
      ∑' m, cf m * fm (lay (yGens (k + 1) (yRun N mask o L k))
        (seedFam (k + 1) (yRun N mask o L k) (yPrun N mask o L k)) m) p z :=
    TM_stage N (k + 1) _ _ p z
  rw [hTM]
  have hok := gens_ok (L := L) N mask o k
  have hS := seed_shrt (L := L) N mask o k
  have hlow : ∀ m ∉ Finset.range (M + 1), cf m * fm (lay (yGens (k + 1) (yRun N mask o L k))
      (seedFam (k + 1) (yRun N mask o L k) (yPrun N mask o L k)) m) p z = 0 := by
    intro m hm
    have hm' : M + 1 ≤ m := by simpa using hm
    have hp : p ≤ m * (k + 1) := by
      have h1 : (p - 1) / (k + 1) < m := by omega
      have h2 : p - 1 < m * (k + 1) := (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mp h1
      omega
    rw [fm_lay_low hok hS hp z, mul_zero]
  rw [tsum_eq_sum hlow]
  have hG : ∀ z', lm (yGens (k + 1) (yRun N mask o L k)) (k + 1) z' ≤ ENNReal.ofReal (D ^ (k + 1)) :=
    fun z' => (lm_gens_le N mask o k (k + 1) z').trans (h (k + 1) z')
  have hX : ∀ q z', fm (seedFam (k + 1) (yRun N mask o L k) (yPrun N mask o L k)) q z' ≤
      ENNReal.ofReal (D ^ q) := fun q z' => by rw [fm_seed]; exact h q z'
  have hlay := lay_le hok hS hG hX
  have hterm : ∀ m ∈ Finset.range (M + 1), cf m * fm (lay (yGens (k + 1) (yRun N mask o L k))
      (seedFam (k + 1) (yRun N mask o L k) (yPrun N mask o L k)) m) p z ≤
      ENNReal.ofReal (D ^ p * ((4 * (2 * (p : ℝ) + 1)) ^ m / (m.factorial : ℝ))) := by
    intro m hm
    have hm' : m * (k + 1) ≤ p := by
      have h1 : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have h2 : M * (k + 1) ≤ p - 1 := Nat.div_mul_le_self _ _
      have h3 : m * (k + 1) ≤ M * (k + 1) := Nat.mul_le_mul_right _ h1
      omega
    refine (mul_le_mul_right (hlay m p z) _).trans (le_of_eq ?_)
    rw [rate_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    unfold cf
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpow : D ^ ((k + 1) * m) * D ^ (p - m * (k + 1)) = D ^ p := by
      rw [← pow_add]; congr 1; rw [Nat.mul_comm (k + 1) m]; omega
    push_cast
    rw [mul_pow, ← pow_mul, ← hpow]
    field_simp
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => by positivity), Finset.mul_sum]

/-! ## The run -/

/-- **A stage factor**: `Σ_{m ≤ (p−1)/j} (4(2p+1))^m/m! ≤ Λ^p` for every grade `p`. -/
def NumOK (j : ℕ) (Λ : ℝ) : Prop :=
  1 ≤ Λ ∧ ∀ p : ℕ, ∑ m ∈ Finset.range ((p - 1) / j + 1),
    (4 * (2 * (p : ℝ) + 1)) ^ m / (m.factorial : ℝ) ≤ Λ ^ p

/-- The product of the stage factors of the first `k` stages. -/
def Dt (Λ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => Dt Λ k * Λ (k + 1)

theorem Dt_one_le (Λ : ℕ → ℝ) (hΛ : ∀ j, 1 ≤ j → 1 ≤ Λ j) (k : ℕ) : 1 ≤ Dt Λ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    show 1 ≤ Dt Λ k * Λ (k + 1)
    nlinarith [hΛ (k + 1) (by omega)]

theorem lm_leaves_le (p : ℕ) (z : ℤ) : lm (rLeaves L) p z ≤ 1 := by
  unfold lm rLeaves
  rw [List.map_ofFn, List.sum_ofFn]
  have h : ∀ i : Fin L, wz p z (rLeaf i) ≤ if (i.val : ℤ) = z then 1 else 0 := by
    intro i
    unfold wz rLeaf
    split_ifs with h1 h2 h2
    · simp
    · exfalso; apply h2
      obtain ⟨-, a, b⟩ := h1
      simp only [Ival.point, Ival.hi] at a b
      omega
    · exact zero_le
    · exact zero_le
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.univ.filter fun i : Fin L => (i.val : ℤ) = z).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    exact Fin.ext (by omega)
  exact_mod_cast this

theorem TM_zero_le (N : ℕ) (mask : ℤ → Bool) (o : ℤ) (p : ℕ) (z : ℤ) :
    TM (yRun N mask o L 0) (yPrun N mask o L 0) p z ≤ 1 := by
  unfold TM
  have hp : fm (pendFam (yPrun N mask o L 0)) p z =
      lm ((rLeaves L).filter fun x => !mask (o + x.visit.lo)) p z := by
    rw [fm_pendFam]
    show ((((rLeaves L).filter fun x => !mask (o + x.visit.lo)).map
      fun x => (⟨0, x, RFam.ofList [x]⟩ : ROrig L)).map fun q => fm q.fam p z).sum = _
    rw [List.map_map]
    unfold lm
    congr 1
    apply List.map_congr_left
    intro x _
    show fm (RFam.ofList [x]) p z = wz p z x
    rw [fm_ofList, lm_single]
  rw [hp]
  have h0 : lm (yRun N mask o L 0).diagonal p z = 0 := rfl
  have h1 : fm (rTailFam (yRun N mask o L 0).tail) p z = 0 := by
    unfold fm; exact ENNReal.tsum_eq_zero.mpr (fun e => e.elim)
  rw [h0, h1, zero_add, add_zero]
  show lm ((rLeaves L).filter fun x => mask (o + x.visit.lo)) p z +
    lm ((rLeaves L).filter fun x => !mask (o + x.visit.lo)) p z ≤ 1
  rw [lm_partition]
  exact lm_leaves_le p z

/-- **The count along the prefix**: after `k` stages the paper's roster weighs at most
`(Λ_1 ⋯ Λ_k)^p` at every grade `p` and site, for stage factors with `NumOK`. -/
theorem run_bound (N : ℕ) (mask : ℤ → Bool) (o : ℤ) {Λ : ℕ → ℝ}
    (hΛ : ∀ j, 1 ≤ j → NumOK j (Λ j)) (k : ℕ) :
    ∀ p z, TM (yRun N mask o L k) (yPrun N mask o L k) p z ≤ ENNReal.ofReal (Dt Λ k ^ p) := by
  induction k with
  | zero =>
    intro p z
    refine (TM_zero_le N mask o p z).trans ?_
    show (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 ^ p)
    simp
  | succ k ih =>
    intro p z
    have hD := Dt_one_le Λ (fun j hj => (hΛ j hj).1) k
    refine (stage_bound N mask o k (by linarith) ih p z).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hnum := (hΛ (k + 1) (by omega)).2 p
    show _ ≤ (Dt Λ k * Λ (k + 1)) ^ p
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hnum (pow_nonneg (by linarith) _)

end I1YCnt
