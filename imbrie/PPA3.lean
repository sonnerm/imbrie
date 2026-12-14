import imbrie.PPA3Packing
import imbrie.PPA5Constants

/-!
# PPA3: (U′) and (U) (`rule_spec.md` 3.a.3)

Throughout, `a_k = par.a (k+1)` and the register is the one *before* `Strong_k` (`WFReg par k`:
tags `≤ a_{k-1} = par.a k`).  "A set of `d` consecutive cells" is a union of cells `I` with
`qcount R.cells I = d`, its physical length is `I.len`.
-/

namespace PP.A3

open PP

/-- Summand of `qcountZ` for a stored cell inside `I` (or not meeting it). -/
lemma summand_eq (cells : List Iv) (I : Iv) (hI : UnionOfCells cells I) :
    (cells.map (fun c => if 0 < min c.hi I.hi - max c.lo I.lo + 1 then
        min c.hi I.hi - max c.lo I.lo else 0)).sum =
      (cells.map (fun c => if c.Sub I then c.hi - c.lo else 0)).sum := by
  congr 1
  apply List.map_congr_left
  intro c hc
  by_cases hs : c.Sub I
  · have h12 := hs
    obtain ⟨h1, h2⟩ := hs
    have := c.le
    simp only [h12, ↓reduceIte]
    split_ifs <;> omega
  · have hm : ¬ c.Meets I := fun h => hs (hI c hc h)
    unfold Iv.Meets at hm
    have hn : ¬ 0 < min c.hi I.hi - max c.lo I.lo + 1 := by omega
    simp only [hs, hn, ↓reduceIte]

/-- Length versus cell count: `|I| ≤ #cells + Σ_{stored cells in I} (|c| − 1)`. -/
lemma len_le_qcount_add (cells : List Iv) (I : Iv) (hI : UnionOfCells cells I) :
    (I.len : ℝ) ≤ (qcount cells I : ℝ) +
      (((cells.map (fun c => if c.Sub I then c.hi - c.lo else 0)).sum : ℤ) : ℝ) := by
  have h := summand_eq cells I hI
  have hlen : ((I.len : ℕ) : ℤ) = I.hi - I.lo + 1 := by
    have := I.le
    unfold Iv.len
    exact Int.toNat_of_nonneg (by omega)
  have hq : ((I.len : ℕ) : ℤ) ≤ (qcount cells I : ℤ) +
      (cells.map (fun c => if c.Sub I then c.hi - c.lo else 0)).sum := by
    unfold qcount qcountZ
    rw [h]
    have := Int.self_le_toNat
      (((I.hi - I.lo + 1).toNat : ℤ) -
        (cells.map (fun c => if c.Sub I then c.hi - c.lo else 0)).sum)
    have h2 : (((I.hi - I.lo + 1).toNat : ℕ) : ℤ) = I.hi - I.lo + 1 := by
      have := I.le
      exact Int.toNat_of_nonneg (by omega)
    omega
  exact_mod_cast hq

lemma cells_nodup (R : Reg) (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c')) :
    R.cells.Nodup := by
  refine hd.imp_of_mem ?_
  intro a b _ _ h hab
  subst hab
  exact h ⟨a.le, a.le⟩

lemma cores_nodup (par : RegParams) (R : Reg) (hk1 : R.K1 par) : R.cores.Nodup := by
  have hA := PP.A5Constants.A_pos par
  refine hk1.imp_of_mem ?_
  intro a b _ _ h hab
  subst hab
  have h0 : (a.iv.gap a.iv : ℝ) = 0 := by
    unfold Iv.gap
    have := a.iv.le
    have : max a.iv.lo a.iv.lo - min a.iv.hi a.iv.hi - 1 = a.iv.lo - a.iv.hi - 1 := by simp
    rw [this]
    have : max 0 (a.iv.lo - a.iv.hi - 1) = 0 := by omega
    rw [this]; simp
  have : 0 ≤ par.A * ((min a.tag a.tag : ℕ) : ℝ) ^ par.p := by positivity
  linarith

/-- The cores whose guard is a stored cell inside `I`. -/
noncomputable def guardedCores (R : Reg) (I : Iv) : List Core :=
  R.cores.filter (fun P => decide (P.guard ∈ R.cells ∧ P.guard.Sub I))

lemma guardedCores_sublist (R : Reg) (I : Iv) : (guardedCores R I).Sublist R.cores :=
  List.filter_sublist

lemma guardedCores_sub (R : Reg) (I : Iv) (hK3 : ∀ P ∈ R.cores, P.iv.Sub P.guard) :
    ∀ P ∈ guardedCores R I, P.iv.Sub I := by
  intro P hP
  unfold guardedCores at hP
  rw [List.mem_filter] at hP
  obtain ⟨h1, h2⟩ := hP
  simp only [decide_eq_true_eq] at h2
  have := hK3 P h1
  have := h2.2
  unfold Iv.Sub at *
  omega

/-- The key counting bound: `|I| ≤ d + G Σ tags of the cores guarded inside I`. -/
lemma len_le_count_add_tags (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R)
    (I : Iv) (hI : UnionOfCells R.cells I) :
    (I.len : ℝ) ≤ (qcount R.cells I : ℝ) +
      par.G * (((guardedCores R I).map Core.tag).sum : ℕ) := by
  refine (len_le_qcount_add R.cells I hI).trans ?_
  gcongr 1
  have hnd := cells_nodup R hWF.cells_disjoint
  have hcnd := cores_nodup par R hWF.k1
  have hG := PP.A5Constants.G_pos par
  -- sum over the list as a finset sum
  have hsum : ((((R.cells.map (fun c => if c.Sub I then c.hi - c.lo else 0)).sum : ℤ)) : ℝ) =
      ∑ c ∈ R.cells.toFinset.filter (fun c => c.Sub I), ((c.hi - c.lo : ℤ) : ℝ) := by
    rw [← List.sum_toFinset _ hnd]
    rw [Finset.sum_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro c _
    split_ifs <;> simp
  rw [hsum]
  have : Nonempty Core := ⟨⟨I, 0, I⟩⟩
  have hex : ∀ c : Iv, c ∈ R.cells → ∃ P ∈ R.cores, P.guard = c := by
    intro c hc
    obtain ⟨P, hP, h, _⟩ := hWF.k2.2 c hc
    exact ⟨P, hP, h⟩
  choose! φ hφ using hex
  have hlt : ∀ c ∈ R.cells.toFinset.filter (fun c => c.Sub I),
      ((c.hi - c.lo : ℤ) : ℝ) ≤ par.G * ((φ c).tag : ℝ) := by
    intro c hc
    rw [Finset.mem_filter, List.mem_toFinset] at hc
    obtain ⟨hP, hg⟩ := hφ c hc.1
    have h3 := (hWF.k3 (φ c) hP).2
    rw [hg] at h3
    have : (c.len : ℝ) = ((c.hi - c.lo : ℤ) : ℝ) + 1 := by
      have := c.le
      have e : ((c.len : ℕ) : ℤ) = c.hi - c.lo + 1 := by
        unfold Iv.len; exact Int.toNat_of_nonneg (by omega)
      have e2 : (((c.len : ℕ) : ℤ) : ℝ) = ((c.hi - c.lo + 1 : ℤ) : ℝ) := by rw [e]
      push_cast at e2 ⊢
      linarith
    linarith
  calc ∑ c ∈ R.cells.toFinset.filter (fun c => c.Sub I), ((c.hi - c.lo : ℤ) : ℝ)
      ≤ ∑ c ∈ R.cells.toFinset.filter (fun c => c.Sub I), par.G * ((φ c).tag : ℝ) :=
        Finset.sum_le_sum hlt
    _ = par.G * ∑ c ∈ R.cells.toFinset.filter (fun c => c.Sub I), ((φ c).tag : ℝ) := by
        rw [Finset.mul_sum]
    _ = par.G * ∑ P ∈ (R.cells.toFinset.filter (fun c => c.Sub I)).image φ, (P.tag : ℝ) := by
        congr 1
        rw [Finset.sum_image]
        intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at hx hy
        rw [← (hφ x hx.1).2, ← (hφ y hy.1).2, hxy]
    _ ≤ par.G * ∑ P ∈ (guardedCores R I).toFinset, (P.tag : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ hG.le
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro P hP
          rw [Finset.mem_image] at hP
          obtain ⟨c, hc, rfl⟩ := hP
          rw [Finset.mem_filter, List.mem_toFinset] at hc
          obtain ⟨h1, h2⟩ := hφ c hc.1
          rw [List.mem_toFinset]
          unfold guardedCores
          rw [List.mem_filter]
          refine ⟨h1, ?_⟩
          simp only [decide_eq_true_eq]
          rw [h2]; exact ⟨hc.1, hc.2⟩
        · intros; positivity
    _ = par.G * (((guardedCores R I).map Core.tag).sum : ℕ) := by
        congr 1
        have hn : (guardedCores R I).Nodup := (guardedCores_sublist R I).nodup hcnd
        rw [List.sum_toFinset _ hn]
        push_cast
        rw [List.map_map]
        rfl

/-- A tag bound: the fold `max` of tags of `guardedCores` is `≤ a_{k}` (`par.a k`). -/
lemma foldr_tag_le (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R) (I : Iv) :
    (((guardedCores R I).map Core.tag).foldr max 0) ≤ par.a k := by
  have key : ∀ l : List Core, (∀ P ∈ l, P.tag ≤ par.a k) →
      (l.map Core.tag).foldr max 0 ≤ par.a k := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact max_le (h x (by simp)) (ih (fun P hP => h P (by simp [hP])))
  apply key
  intro P hP
  exact hWF.k5 P ((guardedCores_sublist R I).subset hP)

/-- The master inequality: `R (1 − t) ≤ d + G a_{k+1}/q_-` with `t = (1 − 1/q_-)/4`-ish,
stated as `R ≤ d + G a/q_- + ((1 − 1/q_-)/4) R`. -/
lemma master (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R)
    (I : Iv) (hI : UnionOfCells R.cells I) :
    (I.len : ℝ) ≤ (qcount R.cells I : ℝ) + par.G * par.a (k + 1) / par.qm +
      (1 - 1 / par.qm) / 4 * I.len := by
  have h1 := len_le_count_add_tags par k R hWF I hI
  have hpack := PP.A3Packing.packing par k R hWF.k1 hWF.tag_sched I (guardedCores R I)
    (guardedCores_sublist R I) (guardedCores_sub R I (fun P hP => (hWF.k3 P hP).1))
  have hmax := foldr_tag_le par k R hWF I
  have hmax' : (((((guardedCores R I).map Core.tag).foldr max 0 : ℕ)) : ℝ) ≤ par.a k := by
    exact_mod_cast hmax
  have hlo := par.lo_ratio k
  have hG := PP.A5Constants.G_pos par
  have hA := PP.A5Constants.A_pos par
  have hqm := PP.A5Constants.qm_pos par
  have hak : (par.a k : ℝ) ≤ par.a (k + 1) / par.qm := by
    rw [le_div_iff₀ hqm]; linarith
  have hAc := par.A_cond
  have hlen : (0 : ℝ) ≤ I.len := Nat.cast_nonneg _
  have e1 : par.G * (Cp par.p * I.len / par.A) = par.G * Cp par.p / par.A * I.len := by ring
  have h2 : par.G * Cp par.p / par.A * I.len ≤ (1 - 1 / par.qm) / 4 * I.len :=
    mul_le_mul_of_nonneg_right hAc hlen
  have h3 : par.G * (((((guardedCores R I).map Core.tag).sum : ℕ)) : ℝ) ≤
      par.G * (par.a (k + 1) / par.qm + Cp par.p * I.len / par.A) := by
    gcongr
    linarith
  have e2 : par.G * (par.a (k + 1) / par.qm) = par.G * par.a (k + 1) / par.qm := by ring
  rw [mul_add, e1, e2] at h3
  linarith

end PP.A3

namespace PP

/-- **A3 (U′)** (`3.a.3`, [rev: JR2 F4e]): before `Strong_k`, a set of `d ≤ C_0 a_k` consecutive
cells has physical length `≤ G a_k`. -/
theorem A3_Uprime (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R)
    (I : Iv) (hI : UnionOfCells R.cells I)
    (hd : (qcount R.cells I : ℝ) ≤ par.C0 * par.a (k + 1)) :
    (I.len : ℝ) ≤ par.G * par.a (k + 1) := by
  have hm := PP.A3.master par k R hWF I hI
  have hqm := PP.A5Constants.qm_pos par
  have hu := PP.A5Constants.one_sub_inv_qm_pos par
  have hC0 := PP.A5Constants.C0_pos par
  have hGe := par.G_ge
  rw [div_le_iff₀ hu] at hGe
  have ha : (0 : ℝ) < par.a (k + 1) := by exact_mod_cast par.a_pos (k + 1)
  have e : par.G * par.a (k + 1) / par.qm = par.G * (1 / par.qm) * par.a (k + 1) := by ring
  set u := 1 - 1 / par.qm with hu'
  have hq : 1 / par.qm = 1 - u := by rw [hu']; ring
  rw [e, hq] at hm
  have h1 : par.C0 * par.a (k + 1) ≤ 3 / 4 * (par.G * u) * par.a (k + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) ha.le
  by_contra hcon
  push Not at hcon
  have hu1 : u < 1 := by
    have : 0 < 1 / par.qm := by positivity
    linarith
  have hu4 : 0 < 1 - u / 4 := by linarith
  have hGa : par.G * (1 - u) * par.a (k + 1) + par.C0 * par.a (k + 1) ≤
      par.G * par.a (k + 1) * (1 - u / 4) := by
    have hring : par.G * (1 - u) * par.a (k + 1) + 3 / 4 * (par.G * u) * par.a (k + 1) =
        par.G * par.a (k + 1) * (1 - u / 4) := by ring
    linarith
  have hlt : par.G * par.a (k + 1) * (1 - u / 4) < I.len * (1 - u / 4) :=
    mul_lt_mul_of_pos_right hcon hu4
  have hring2 : (I.len : ℝ) - u / 4 * I.len = I.len * (1 - u / 4) := by ring
  linarith

/-- **A3 (U)** (`3.a.3`): before `Strong_k`, a set of `d` consecutive cells has physical length
`≤ (4/3)(d + G a_k / q_-)`. -/
theorem A3_U (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R)
    (I : Iv) (hI : UnionOfCells R.cells I) :
    (I.len : ℝ) ≤ 4 / 3 * ((qcount R.cells I : ℝ) + par.G * par.a (k + 1) / par.qm) := by
  have hm := PP.A3.master par k R hWF I hI
  have hlen : (0 : ℝ) ≤ I.len := Nat.cast_nonneg _
  have h14 : (1 - 1 / par.qm) / 4 * I.len ≤ 1 / 4 * I.len := by
    have : 0 < 1 / par.qm := by have := PP.A5Constants.qm_pos par; positivity
    exact mul_le_mul_of_nonneg_right (by linarith) hlen
  linarith

end PP
