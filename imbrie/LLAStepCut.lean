import imbrie.LLAStepEmbed

/-! # The cut identity: averaging the box Hamiltonian onto a subinterval

Proof of `CutIdentity`.  The diagonal part is handled at the level of energy functions: the
average over the outside spins of every term that touches an outside site vanishes (it is odd
under flipping that spin), and the remaining terms are the terms of the small box; the bond
at an artificial cut is the one that is lost, and it is restored by the added frozen bond.
The transverse part is handled with `embed_siteOp` and `localize_eq_of_supported`.
-/

open MBL MFI

noncomputable section

namespace ImbrieModel.LLAStep

open ImbrieModel.FrozenSector (Interval)

namespace Cut

variable {L n : ℕ}

/-! ### Localization and embedding of diagonal operators -/

theorem localize_diagonal (S : Finset (Fin L)) (f : Config L → ℂ) :
    localize S (Matrix.diagonal f)
      = Matrix.diagonal (fun s => (2 : ℂ)⁻¹ ^ L * ∑ w, f (splice S s w)) := by
  ext s t
  by_cases hst : s = t
  · subst hst
    simp [localize]
  · rw [Matrix.diagonal_apply_ne _ hst]
    simp only [localize, Matrix.of_apply]
    split_ifs with h
    · have h0 : ∀ w, Matrix.diagonal f (splice S s w) (splice S t w) = 0 := by
        intro w
        apply Matrix.diagonal_apply_ne
        intro e
        apply hst
        funext j
        by_cases hj : j ∈ S
        · have := congrFun e j
          simpa [splice, hj] using this
        · exact h j hj
      simp [h0]
    · rfl

theorem embed_diagonal (I : Interval L n) (g : Config n → ℂ) :
    embed I (Matrix.diagonal g) = Matrix.diagonal (fun s => g (fun i => s (I.site i))) := by
  ext s t
  by_cases hst : s = t
  · subst hst
    simp [embed]
  · rw [Matrix.diagonal_apply_ne _ hst]
    simp only [embed, Matrix.of_apply]
    split_ifs with h
    · apply Matrix.diagonal_apply_ne
      intro e
      apply hst
      have h1 := fill_of_out I h
      have h2 := fill_of_out I (out_refl I s)
      rw [← e] at h1
      rw [← h1, h2]
    · rfl

/-! ### Averaging a traceless one-site operator outside the set -/

theorem trace_siteOp_pauli_zero (a : Fin L) : (siteOp a (pauli 0)).trace = 0 := by
  have h0 : ∀ b : Fin 2, pauli 0 b b = 0 := by
    intro b
    fin_cases b <;> simp [pauli]
  apply Finset.sum_eq_zero
  intro s _
  simp [Matrix.diag_apply, siteOp, h0]

theorem localize_siteOp_zero {S : Finset (Fin L)} {a : Fin L} (ha : a ∉ S) :
    localize S (siteOp a (pauli 0)) = 0 := by
  have hs : SupportedOn Sᶜ (siteOp a (pauli 0)) :=
    ImbrieModel.IntervalAverage.supportedOn_siteOp (Finset.mem_compl.2 ha) _
  rw [ImbrieModel.IntervalAverage.localize_eq_scalar hs, ImbrieModel.IntervalAverage.normTrace,
    trace_siteOp_pauli_zero]
  simp

/-! ### Flipping one spin -/

/-- Flip the bit at site `a`. -/
def gflip (a : Fin L) (u : Config L) : Config L := Function.update u a (1 - u a)

theorem gflip_gflip (a : Fin L) (u : Config L) : gflip a (gflip a u) = u := by
  funext k
  by_cases hk : k = a
  · subst hk
    simp [gflip]
  · simp [gflip, hk]

theorem spinSign_gflip (a : Fin L) (u : Config L) (j : Fin L) :
    spinSign (gflip a u j) = if j = a then - spinSign (u j) else spinSign (u j) := by
  by_cases hj : j = a
  · subst hj
    have h : ∀ b : Fin 2, spinSign (1 - b) = - spinSign b := by
      intro b
      fin_cases b <;> simp [spinSign]
    simp [gflip, h]
  · simp [gflip, hj]

theorem splice_gflip {S : Finset (Fin L)} {a : Fin L} (ha : a ∉ S) (s w : Config L) :
    splice S s (gflip a w) = gflip a (splice S s w) := by
  funext k
  by_cases hk : k = a
  · subst hk
    simp [splice, gflip, ha]
  · simp [splice, gflip, hk]

/-- The average over the outside spins of a function that is odd under flipping an outside spin
vanishes. -/
theorem sum_odd {S : Finset (Fin L)} {a : Fin L} (ha : a ∉ S) (s : Config L)
    (F : Config L → ℝ) (hF : ∀ u, F (gflip a u) = - F u) : ∑ w, F (splice S s w) = 0 := by
  let e : Config L ≃ Config L := Function.Involutive.toPerm (gflip a) (gflip_gflip a)
  have h := Equiv.sum_comp e (fun w => F (splice S s w))
  have h2 : ∑ w, F (splice S s (e w)) = - ∑ w, F (splice S s w) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    change F (splice S s (gflip a w)) = _
    rw [splice_gflip ha, hF]
  rw [h2] at h
  linarith

theorem card_sum (c : ℝ) : ∑ _w : Config L, c = 2 ^ L * c := by
  simp [Config]

/-! ### Index forms of the end spins -/

theorem leftSpin_index (s : Config L) (k : Fin (L+1)) :
    leftSpin s k = if h : 0 < k.val then spinSign (s ⟨k.val-1, by have := k.isLt; omega⟩) else 1 := by
  refine Fin.cases ?_ (fun i => ?_) k
  · simp [leftSpin]
  · simp [leftSpin]

theorem rightSpin_index (s : Config L) (k : Fin (L+1)) :
    rightSpin s k = if h : k.val < L then spinSign (s ⟨k.val, h⟩) else 1 := by
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp [rightSpin]
  · simp [rightSpin]

theorem leftSpin_gflip (a : Fin L) (u : Config L) (k : Fin (L+1)) :
    leftSpin (gflip a u) k = if a.val + 1 = k.val then - leftSpin u k else leftSpin u k := by
  rw [leftSpin_index, leftSpin_index]
  by_cases h : 0 < k.val
  · simp only [h, dite_true, spinSign_gflip]
    by_cases hk : a.val + 1 = k.val
    · have : (⟨k.val - 1, by have := k.isLt; omega⟩ : Fin L) = a := Fin.ext (by simp; omega)
      simp [hk, this]
    · have : (⟨k.val - 1, by have := k.isLt; omega⟩ : Fin L) ≠ a := fun e => hk (by
        have := congrArg Fin.val e
        simp at this
        omega)
      simp [hk, this]
  · have hk : ¬ a.val + 1 = k.val := by omega
    simp [h, hk]

theorem rightSpin_gflip (a : Fin L) (u : Config L) (k : Fin (L+1)) :
    rightSpin (gflip a u) k = if a.val = k.val then - rightSpin u k else rightSpin u k := by
  rw [rightSpin_index, rightSpin_index]
  by_cases h : k.val < L
  · simp only [h, dite_true, spinSign_gflip]
    by_cases hk : a.val = k.val
    · have : (⟨k.val, h⟩ : Fin L) = a := Fin.ext (by simp; omega)
      simp [hk, this]
    · have : (⟨k.val, h⟩ : Fin L) ≠ a := fun e => hk (by
        have := congrArg Fin.val e
        simp at this
        omega)
      simp [hk, this]
  · have hk : ¬ a.val = k.val := by have := a.isLt; omega
    simp [h, hk]

theorem bond_odd (ω : Disorder) (o : ℤ) (k : Fin (L+1)) (a : Fin L)
    (h : a.val + 1 = k.val ∨ a.val = k.val) (u : Config L) :
    bond ω (o + (k.val : ℤ) - 1) * leftSpin (gflip a u) k * rightSpin (gflip a u) k
      = - (bond ω (o + (k.val : ℤ) - 1) * leftSpin u k * rightSpin u k) := by
  rw [leftSpin_gflip, rightSpin_gflip]
  split_ifs <;> first | omega | ring

/-! ### The energy of the box, averaged over the outside spins -/

theorem field_part (I : Interval L n) (ω : Disorder) (o : ℤ) (s : Config L) :
    ∑ w, ∑ i : Fin L, field ω (o + (i.val : ℤ)) * spinSign (splice (sites I) s w i)
      = 2 ^ L * ∑ i : Fin n, field ω (o + (I.start : ℤ) + (i.val : ℤ)) * spinSign (s (I.site i)) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  symm
  refine Fintype.sum_of_injective I.site (fun i j h => site_injective I h) _ _ ?_ ?_
  · intro i hi
    have hn : i ∉ sites I := by
      intro hm
      apply hi
      rw [mem_sites] at hm
      exact ⟨⟨i.val - I.start, by omega⟩, Fin.ext (by simp [Interval.site]; omega)⟩
    exact sum_odd (a := i) hn s (fun u => field ω (o + (i.val : ℤ)) * spinSign (u i))
      (by intro u; simp [spinSign_gflip])
  · intro i
    have hm := site_mem_sites I i
    have h1 : ∀ w : Config L, spinSign (splice (sites I) s w (I.site i)) = spinSign (s (I.site i)) := by
      intro w
      simp [splice, hm]
    simp only [h1]
    rw [card_sum]
    have h2 : o + (I.start : ℤ) + (i.val : ℤ) = o + ((I.site i).val : ℤ) := by
      simp [Interval.site]
      ring
    rw [h2]

/-- One bond term of the bare energy. -/
def Tb (ω : Disorder) (o : ℤ) {m : ℕ} (u : Config m) (k : Fin (m+1)) : ℝ :=
  bond ω (o + (k.val : ℤ) - 1) * leftSpin u k * rightSpin u k

/-- The bond of the big box that is bond `k` of the subinterval. -/
def shiftK (I : Interval L n) (k : Fin (n+1)) : Fin (L+1) :=
  ⟨I.start + k.val, by have := I.fits; omega⟩

theorem Tb_splice_const (ω : Disorder) (o : ℤ) (s : Config L) (S : Finset (Fin L)) (k : Fin (L+1))
    (hl : ∀ j : Fin L, j.val + 1 = k.val → j ∈ S) (hr : ∀ j : Fin L, j.val = k.val → j ∈ S)
    (w : Config L) : Tb ω o (splice S s w) k = Tb ω o s k := by
  have hL : leftSpin (splice S s w) k = leftSpin s k := by
    rw [leftSpin_index, leftSpin_index]
    by_cases h : 0 < k.val
    · have hm := hl ⟨k.val - 1, by have := k.isLt; omega⟩ (by simp; omega)
      simp [h, splice, hm]
    · simp [h]
  have hR : rightSpin (splice S s w) k = rightSpin s k := by
    rw [rightSpin_index, rightSpin_index]
    by_cases h : k.val < L
    · have hm := hr ⟨k.val, h⟩ rfl
      simp [h, splice, hm]
    · simp [h]
  unfold Tb
  rw [hL, hR]

theorem Tb_sum_zero (ω : Disorder) (o : ℤ) (s : Config L) {S : Finset (Fin L)} (k : Fin (L+1))
    (a : Fin L) (ha : a ∉ S) (h : a.val + 1 = k.val ∨ a.val = k.val) :
    ∑ w, Tb ω o (splice S s w) k = 0 :=
  sum_odd ha s (fun u => Tb ω o u k) (fun u => bond_odd ω o k a h u)

theorem left_small (I : Interval L n) (s : Config L) (k : Fin (n+1))
    (h : k.val ≠ 0 ∨ I.start = 0) :
    leftSpin s (shiftK I k) = leftSpin (fun i => s (I.site i)) k := by
  rw [leftSpin_index, leftSpin_index]
  by_cases hk : 0 < k.val
  · have hp : 0 < (shiftK I k).val := by
      show 0 < I.start + k.val
      omega
    simp only [hk, hp, dite_true]
    refine congrArg spinSign (congrArg s (Fin.ext ?_))
    simp [shiftK, Interval.site]
    omega
  · have hp : ¬ 0 < (shiftK I k).val := by
      show ¬ 0 < I.start + k.val
      omega
    simp [hk, hp]

theorem right_small (I : Interval L n) (s : Config L) (k : Fin (n+1))
    (h : k.val ≠ n ∨ ¬ I.start + n < L) :
    rightSpin s (shiftK I k) = rightSpin (fun i => s (I.site i)) k := by
  rw [rightSpin_index, rightSpin_index]
  by_cases hk : k.val < n
  · have hp : (shiftK I k).val < L := by
      show I.start + k.val < L
      have := I.fits
      omega
    simp only [hk, hp, dite_true]
    refine congrArg spinSign (congrArg s (Fin.ext ?_))
    simp [shiftK, Interval.site]
  · have hp : ¬ (shiftK I k).val < L := by
      show ¬ I.start + k.val < L
      omega
    simp [hk, hp]

theorem Tb_small_first (hn : 0 < n) (ω : Disorder) (o : ℤ) (v : Config n) :
    Tb ω o v ⟨0, by omega⟩ = bond ω (o - 1) * spinSign (v ⟨0, hn⟩) := by
  unfold Tb
  rw [leftSpin_index, rightSpin_index]
  simp [hn]

theorem Tb_small_last (hn : 0 < n) (ω : Disorder) (o : ℤ) (v : Config n) :
    Tb ω o v ⟨n, by omega⟩ = bond ω (o + (n : ℤ) - 1) * spinSign (v ⟨n - 1, by omega⟩) := by
  unfold Tb
  rw [leftSpin_index, rightSpin_index]
  simp [hn]

theorem Tb_big_small (I : Interval L n) (ω : Disorder) (o : ℤ) (s : Config L) (k : Fin (n+1))
    (h1 : k.val ≠ 0 ∨ I.start = 0) (h2 : k.val ≠ n ∨ ¬ I.start + n < L) :
    Tb ω o s (shiftK I k) = Tb ω (o + (I.start : ℤ)) (fun i => s (I.site i)) k := by
  unfold Tb
  rw [left_small I s k h1, right_small I s k h2]
  have : o + ((shiftK I k).val : ℤ) - 1 = o + (I.start : ℤ) + (k.val : ℤ) - 1 := by
    simp [shiftK]
    ring
  rw [this]

theorem ite_of {P : Prop} [Decidable P] (h : P) (x : ℝ) : (if P then x else 0) = x := by
  simp [h]

theorem ite_of_not {P : Prop} [Decidable P] (h : ¬ P) (x : ℝ) : (if P then x else 0) = 0 := by
  simp [h]

theorem bond_part (I : Interval L n) (hn : 0 < n) (ω : Disorder) (o : ℤ) (s : Config L) :
    ∑ w, ∑ k : Fin (L+1), Tb ω o (splice (sites I) s w) k
      = 2 ^ L * ((∑ k : Fin (n+1), Tb ω (o + (I.start : ℤ)) (fun i => s (I.site i)) k)
        - (if 0 < I.start then bond ω (o + (I.start : ℤ) - 1) * spinSign (s (I.site ⟨0, hn⟩))
            else 0)
        - (if I.start + n < L then
            bond ω (o + (I.start : ℤ) + (n : ℤ) - 1) * spinSign (s (I.site ⟨n - 1, by omega⟩))
            else 0)) := by
  rw [Finset.sum_comm]
  set v : Config n := fun i => s (I.site i) with hv
  have hcL : ∑ k : Fin (n+1), (if k.val = 0 ∧ 0 < I.start then
        Tb ω (o + (I.start : ℤ)) v k else 0)
      = if 0 < I.start then bond ω (o + (I.start : ℤ) - 1) * spinSign (s (I.site ⟨0, hn⟩))
          else 0 := by
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (n+1))]
    · rw [Tb_small_first hn]
      simp [hv]
    · intro b _ hb
      have : b.val ≠ 0 := fun e => hb (Fin.ext e)
      simp [this]
    · simp
  have hcR : ∑ k : Fin (n+1), (if k.val = n ∧ I.start + n < L then
        Tb ω (o + (I.start : ℤ)) v k else 0)
      = if I.start + n < L then
          bond ω (o + (I.start : ℤ) + (n : ℤ) - 1) * spinSign (s (I.site ⟨n - 1, by omega⟩))
          else 0 := by
    rw [Finset.sum_eq_single (⟨n, by omega⟩ : Fin (n+1))]
    · rw [Tb_small_last hn]
      simp [hv]
    · intro b _ hb
      have : b.val ≠ n := fun e => hb (Fin.ext e)
      simp [this]
    · simp
  rw [← hcL, ← hcR, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  symm
  refine Fintype.sum_of_injective (shiftK I) ?_ _ _ ?_ ?_
  · intro i j h
    exact Fin.ext (by
      have := congrArg Fin.val h
      simp [shiftK] at this
      exact this)
  · intro k hk
    by_cases h1 : k.val < I.start
    · have hL : k.val < L := by have := I.fits; omega
      refine Tb_sum_zero ω o s k ⟨k.val, hL⟩ ?_ (Or.inr rfl)
      rw [mem_sites]
      simp
      omega
    · by_cases h2 : I.start + n < k.val
      · have hL : k.val - 1 < L := by have := k.isLt; omega
        refine Tb_sum_zero ω o s k ⟨k.val - 1, hL⟩ ?_ (Or.inl (by simp; omega))
        rw [mem_sites]
        simp
        omega
      · exact absurd ⟨⟨k.val - I.start, by omega⟩, Fin.ext (by simp [shiftK]; omega)⟩ hk
  · intro k
    by_cases c1 : k.val = 0 ∧ 0 < I.start
    · have hn' : ¬ (k.val = n ∧ I.start + n < L) := by omega
      have hL : I.start - 1 < L := by have := I.fits; omega
      have h0 := Tb_sum_zero ω o s (S := sites I) (shiftK I k) ⟨I.start - 1, hL⟩
        (by rw [mem_sites]; simp; omega) (Or.inl (by simp [shiftK]; omega))
      rw [h0, ite_of c1, ite_of_not hn']
      ring
    · by_cases c2 : k.val = n ∧ I.start + n < L
      · have hn' : ¬ (k.val = 0 ∧ 0 < I.start) := c1
        have hL : I.start + n < L := c2.2
        have h0 := Tb_sum_zero ω o s (S := sites I) (shiftK I k) ⟨I.start + n, hL⟩
          (by rw [mem_sites]; simp) (Or.inr (by simp [shiftK]; omega))
        rw [h0, ite_of c2, ite_of_not hn']
        ring
      · have e1 : k.val ≠ 0 ∨ I.start = 0 := by omega
        have e2 : k.val ≠ n ∨ ¬ I.start + n < L := by omega
        have hconst : ∀ w, Tb ω o (splice (sites I) s w) (shiftK I k)
            = Tb ω (o + (I.start : ℤ)) v k := by
          intro w
          rw [Tb_splice_const ω o s (sites I) (shiftK I k) ?_ ?_ w, Tb_big_small I ω o s k e1 e2]
          · intro j hj
            rw [mem_sites]
            simp [shiftK] at hj
            have := I.fits
            omega
          · intro j hj
            rw [mem_sites]
            simp [shiftK] at hj
            have := I.fits
            omega
        simp only [hconst, card_sum]
        rw [ite_of_not c1, ite_of_not c2]
        ring

/-- The frozen bond at the left cut, as a function of the configuration. -/
def cutL (I : Interval L n) (hn : 0 < n) (ω : Disorder) (o : ℤ) (s : Config L) : ℝ :=
  if 0 < I.start then bond ω (o + (I.start : ℤ) - 1) * spinSign (s (I.site ⟨0, hn⟩)) else 0

/-- The frozen bond at the right cut, as a function of the configuration. -/
def cutR (I : Interval L n) (hn : 0 < n) (ω : Disorder) (o : ℤ) (s : Config L) : ℝ :=
  if I.start + n < L then
    bond ω (o + (I.start : ℤ) + (n : ℤ) - 1) * spinSign (s (I.site ⟨n - 1, by omega⟩))
  else 0

theorem energy_sum (I : Interval L n) (hn : 0 < n) (ω : Disorder) (o : ℤ) (s : Config L) :
    ∑ w, bareEnergy ω o (splice (sites I) s w)
      = 2 ^ L * (bareEnergy ω (o + (I.start : ℤ)) (fun i => s (I.site i))
          - cutL I hn ω o s - cutR I hn ω o s) := by
  have e : ∀ {m : ℕ} (ω : Disorder) (o : ℤ) (u : Config m), bareEnergy ω o u
      = (∑ i : Fin m, field ω (o + (i.val : ℤ)) * spinSign (u i)) + ∑ k : Fin (m+1), Tb ω o u k :=
    fun _ _ _ => rfl
  simp only [e]
  rw [Finset.sum_add_distrib, field_part, bond_part I hn]
  unfold cutL cutR
  ring

theorem zsign_eq (b : Fin 2) : Anderson.zsign b = ((spinSign b : ℝ) : ℂ) := by
  fin_cases b <;> simp [Anderson.zsign, spinSign]

theorem real_smul_siteOp_two (c : ℝ) (a : Fin L) :
    ((c : ℝ) : ℂ) • siteOp a (pauli 2)
      = Matrix.diagonal (fun s : Config L => ((c * spinSign (s a) : ℝ) : ℂ)) := by
  rw [Anderson.siteOp_pauli_two, ← Matrix.diagonal_smul]
  congr 1
  funext s
  simp [zsign_eq]

theorem cut_diagonal_left (I : Interval L n) (hn : 0 < n) (ω : Disorder) (o : ℤ) :
    (if 0 < I.start then
        ((bond ω (o + (I.start : ℤ) - 1) : ℝ) : ℂ) • siteOp (I.site ⟨0, hn⟩) (pauli 2)
      else 0)
      = Matrix.diagonal (fun s : Config L => ((cutL I hn ω o s : ℝ) : ℂ)) := by
  unfold cutL
  split_ifs
  · rw [real_smul_siteOp_two]
  · simp

theorem cut_diagonal_right (I : Interval L n) (hn : 0 < n) (ω : Disorder) (o : ℤ) :
    (if I.start + n < L then
        ((bond ω (o + (I.start : ℤ) + (n : ℤ) - 1) : ℝ) : ℂ)
          • siteOp (I.site ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) (pauli 2)
      else 0)
      = Matrix.diagonal (fun s : Config L => ((cutR I hn ω o s : ℝ) : ℂ)) := by
  unfold cutR
  split_ifs
  · rw [real_smul_siteOp_two]
  · simp

theorem diagonal_part (I : Interval L n) (hn : 0 < n) (ω : Disorder) (o : ℤ) :
    localize (sites I) (bareDiagonal ω o L)
      + (if 0 < I.start then
          ((bond ω (o + (I.start : ℤ) - 1) : ℝ) : ℂ) • siteOp (I.site ⟨0, hn⟩) (pauli 2)
        else 0)
      + (if I.start + n < L then
          ((bond ω (o + (I.start : ℤ) + (n : ℤ) - 1) : ℝ) : ℂ)
            • siteOp (I.site ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) (pauli 2)
        else 0)
      = embed I (bareDiagonal ω (o + (I.start : ℤ)) n) := by
  rw [cut_diagonal_left I hn, cut_diagonal_right I hn]
  unfold bareDiagonal
  rw [localize_diagonal, embed_diagonal, Matrix.diagonal_add, Matrix.diagonal_add]
  congr 1
  funext s
  have h := congrArg (fun x : ℝ => (x : ℂ)) (energy_sum I hn ω o s)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
    Complex.ofReal_ofNat] at h
  have h2 : (2 : ℂ)⁻¹ ^ L * 2 ^ L = 1 := by
    rw [← mul_pow]
    simp
  linear_combination (2 : ℂ)⁻¹ ^ L * h
    + ((bareEnergy ω (o + (I.start : ℤ)) (fun i => s (I.site i)) : ℝ) - (cutL I hn ω o s : ℝ)
        - (cutR I hn ω o s : ℝ) : ℂ) * h2

/-! ### The transverse part -/

theorem localize_sum (S : Finset (Fin L)) {ι : Type*} (t : Finset ι) (f : ι → Op L) :
    localize S (∑ i ∈ t, f i) = ∑ i ∈ t, localize S (f i) :=
  map_sum (AddMonoidHom.mk' (localize S) (ImbrieModel.IntervalAverage.localize_add S)) f t

theorem flip_part (I : Interval L n) (γ : ℝ) (ω : Disorder) (o : ℤ) :
    localize (sites I) (∑ i : Fin L, flipTerm γ ω o i)
      = embed I (∑ i : Fin n, flipTerm γ ω (o + (I.start : ℤ)) i) := by
  rw [localize_sum]
  have hemb : embed I (∑ i : Fin n, flipTerm γ ω (o + (I.start : ℤ)) i)
      = ∑ i : Fin n, embed I (flipTerm γ ω (o + (I.start : ℤ)) i) :=
    map_sum (embedHom I) _ _
  rw [hemb]
  symm
  refine Fintype.sum_of_injective I.site (fun i j h => site_injective I h) _ _ ?_ ?_
  · intro j hj
    have hn : j ∉ sites I := by
      intro hm
      apply hj
      rw [mem_sites] at hm
      exact ⟨⟨j.val - I.start, by omega⟩, Fin.ext (by simp [Interval.site]; omega)⟩
    unfold flipTerm
    rw [ImbrieModel.IntervalAverage.localize_smul, localize_siteOp_zero hn, smul_zero]
  · intro i
    have hm := site_mem_sites I i
    unfold flipTerm
    rw [ImbrieModel.IntervalAverage.localize_smul,
      ImbrieModel.IntervalAverage.localize_eq_of_supported
        (ImbrieModel.IntervalAverage.supportedOn_siteOp hm _),
      embed_smul, embed_siteOp]
    have h2 : o + (I.start : ℤ) + (i.val : ℤ) = o + ((I.site i).val : ℤ) := by
      simp [Interval.site]
      ring
    rw [h2]

end Cut

theorem cutIdentity : CutIdentity := by
  intro L n I hn γ ω o
  have hd := Cut.diagonal_part I hn ω o
  have hf := Cut.flip_part I γ ω o
  unfold boxHam
  rw [ImbrieModel.IntervalAverage.localize_add, embed_add, ← hf, ← hd]
  abel

end ImbrieModel.LLAStep
