import imbrie.ext.heavy_tail.Split
import imbrie.ext.heavy_tail.Numerics

/-!
# Bounded site and bond interactions in the field frame

Real coefficients in the Pauli basis describe every Hermitian one- and two-spin
interaction. Identity contributions of bonds can be collected into the site terms.
A word is retained on an interval if it fits in the interval and every frozen
spin in its support is preserved. The shared right endpoint belongs to the
interval on its right for purposes of assigning site terms.
-/

open MBL Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section

namespace HeavyTail

/-- A missing first factor is identity. A missing second factor denotes a site term. -/
def factor {n : ℕ} (i : Fin n) : Option (Fin 3) → Op n
  | none => 1
  | some a => siteOp i (pauli a)

def wordOp {n : ℕ} (k : ℕ) (w : Word) : Op n :=
  if h : k < n then
    match w.2 with
    | none => factor ⟨k,h⟩ w.1
    | some b => if h' : k + 1 < n then factor ⟨k,h⟩ w.1 * siteOp ⟨k+1,h'⟩ (pauli b) else 0
  else 0

def flips (a : Option (Fin 3)) : Prop := ∃ b, a = some b ∧ b ≠ 2

instance (a : Option (Fin 3)) : Decidable (flips a) := by unfold flips; infer_instance

namespace Background

def term (D : Background) (l : ℕ → ℝ) (o n : ℕ) (k : ℕ) (w : Word) : Op n :=
  (D.coeff l (o+k) w : ℂ) • wordOp k w

/-- Endpoint flags and the scale specify the sites whose spin must be preserved. -/
def frozen (l : ℕ → ℝ) (o n : ℕ) (fl fr : Bool) (N k : ℕ) : Prop :=
  (k = 0 ∧ fl = true) ∨ (k + 1 = n ∧ fr = true) ∨ frz N (l (o+k))

/-- On the null event of a zero heavy coordinate the transverse words stay off
at every scale, since the pin is zero there. -/
def keep (l : ℕ → ℝ) (o n : ℕ) (fl fr : Bool) (N k : ℕ) (w : Word) : Prop :=
  (w.2 = none → ¬ (k+1 = n ∧ fr = true)) ∧
  (flips w.1 → ¬ frozen l o n fl fr N k ∧ l (o+k) ≠ 0) ∧
  (flips w.2 → ¬ frozen l o n fl fr N (k+1) ∧ l (o+(k+1)) ≠ 0)

open Classical in
def interval (D : Background) (l : ℕ → ℝ) (o n : ℕ) (fl fr : Bool) (N : ℕ) : Op n :=
  ∑ k ∈ Finset.range n, ∑ w : Word, if keep l o n fl fr N k w then D.term l o n k w else 0

theorem norm_factor_le {n : ℕ} (i : Fin n) (a) : ‖factor i a‖ ≤ 1 := by
  cases a with
  | none => simp [factor]
  | some a => exact Anderson.norm_siteOp_pauli_le i a

theorem norm_word_le {n : ℕ} (k : ℕ) (w : Word) : ‖wordOp (n := n) k w‖ ≤ 1 := by
  unfold wordOp
  split
  · cases w.2 with
    | none => exact norm_factor_le _ _
    | some b =>
      split_ifs
      · exact (norm_mul_le _ _).trans ((mul_le_mul (norm_factor_le _ _)
          (Anderson.norm_siteOp_pauli_le _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      · simp
  · simp

theorem norm_term_le (D : Background) (l : ℕ → ℝ) (o n k : ℕ) (w : Word) :
    ‖D.term l o n k w‖ ≤ |D.coeff l (o+k) w| := by
  rw [term, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (norm_word_le _ _)

theorem norm_interval_le (D : Background) (l : ℕ → ℝ) (o n : ℕ) (fl fr : Bool) (N : ℕ) :
    ‖D.interval l o n fl fr N‖ ≤ n * D.bound := by
  classical
  unfold interval
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans_eq
    (show ∑ _k ∈ Finset.range n, D.bound = n * D.bound by simp))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun w _ => ?_).trans (D.bounded l (o+k)))
  split_ifs
  · exact norm_term_le ..
  · simp

theorem factor_commute {n : ℕ} (i j : Fin n) (a : Option (Fin 3))
    (h : i = j → ¬ flips a) : Commute (factor i a) (siteOp j (pauli 2)) := by
  cases a with
  | none => exact Commute.one_left _
  | some a =>
    by_cases hij : i = j
    · have ha : a = 2 := by by_contra hn; exact h hij ⟨_, rfl, hn⟩
      subst hij; subst ha; exact Commute.refl _
    · exact Anderson.siteOp_commute hij _ _

theorem word_commute (n k : ℕ) (w : Word) (j : Fin n)
    (h₁ : k = j.val → ¬ flips w.1) (h₂ : k+1 = j.val → ¬ flips w.2) :
    Commute (wordOp k w) (siteOp j (pauli 2)) := by
  unfold wordOp
  split
  · cases e : w.2 with
    | none => exact factor_commute _ _ _ fun h => h₁ (congrArg Fin.val h)
    | some b =>
      split_ifs
      · exact Commute.mul_left (factor_commute _ _ _ fun h => h₁ (congrArg Fin.val h))
          (factor_commute _ _ (some b) fun h => e ▸ h₂ (congrArg Fin.val h))
      · exact Commute.zero_left _
  · exact Commute.zero_left _

theorem term_commute (D : Background) (l : ℕ → ℝ) (o n k : ℕ) (w : Word) (j : Fin n)
    (h₁ : k = j.val → ¬ flips w.1) (h₂ : k+1 = j.val → ¬ flips w.2) :
    Commute (D.term l o n k w) (siteOp j (pauli 2)) :=
  (word_commute n k w j h₁ h₂).smul_left _

theorem interval_commute (D : Background) (l : ℕ → ℝ) (o n : ℕ) (fl fr : Bool) (N : ℕ)
    (j : Fin n) (hf : frozen l o n fl fr N j.val) :
    Commute (D.interval l o n fl fr N) (siteOp j (pauli 2)) := by
  classical
  unfold interval
  refine Commute.sum_left _ _ _ fun k _ => Commute.sum_left _ _ _ fun w _ => ?_
  split_ifs with h
  · exact D.term_commute l o n k w j (fun e f => (h.2.1 f).1 (e ▸ hf))
      (fun e f => (h.2.2 f).1 (e ▸ hf))
  · exact Commute.zero_left _

theorem star_factor {n : ℕ} (i : Fin n) (a : Option (Fin 3)) : star (factor i a) = factor i a := by
  cases a <;> simp [factor, Anderson.star_siteOp, Anderson.star_pauli]

theorem star_word (n k : ℕ) (w : Word) : star (wordOp (n := n) k w) = wordOp k w := by
  unfold wordOp
  split
  · cases w.2 with
    | none => exact star_factor _ _
    | some b =>
      split_ifs with hb
      · rw [star_mul, star_factor, Anderson.star_siteOp, Anderson.star_pauli]
        cases w.1 with
        | none => simp [factor]
        | some a => exact Anderson.siteOp_commute (fun h => by
            have := congrArg Fin.val h; simp at this) _ _
      · exact star_zero _
  · exact star_zero _

theorem term_hermitian (D : Background) (l : ℕ → ℝ) (o n k : ℕ) (w : Word) :
    (D.term l o n k w).IsHermitian := by
  change star _ = _
  unfold term
  rw [star_smul, Complex.star_def, Complex.conj_ofReal]
  rw [star_word]

theorem interval_hermitian (D : Background) (l : ℕ → ℝ) (o n : ℕ) (fl fr : Bool) (N : ℕ) :
    (D.interval l o n fl fr N).IsHermitian := by
  classical
  unfold interval Matrix.IsHermitian
  simp only [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · exact (D.term_hermitian l o n k w).eq
  · exact Matrix.isHermitian_zero


theorem block_factor {n : ℕ} (c : Composition n) (i : Fin c.length) (k : Fin (c.blocksFun i))
    (a : Option (Fin 3)) :
    WeakLink.blockOp c i (factor k a) = factor (c.embedding i k) a := by
  cases a with
  | none => exact WeakLink.blockOp_one c i
  | some a => exact WeakLink.blockOp_siteOp c i k _

theorem block_word {n : ℕ} (c : Composition n) (i : Fin c.length) (w : Word) (k : ℕ)
    (hk : k < c.blocksFun i) (hb : w.2 ≠ none → k+1 < c.blocksFun i) :
    WeakLink.blockOp c i (wordOp k w) = wordOp (c.sizeUpTo i + k) w := by
  have h₀ := (c.embedding i ⟨k,hk⟩).isLt
  rw [Composition.coe_embedding] at h₀
  simp only [wordOp, hk, h₀, ↓reduceDIte]
  cases e : w.2 with
  | none =>
    rw [block_factor]
    rfl
  | some b =>
    have h := hb (by simp [e])
    have h₁ := (c.embedding i ⟨k+1,h⟩).isLt
    rw [Composition.coe_embedding] at h₁
    simp only [h, show c.sizeUpTo i + k + 1 < n by omega, ↓reduceDIte]
    rw [WeakLink.blockOp_mul, block_factor, WeakLink.blockOp_siteOp]
    rfl

open Classical in
private def selected (D : Background) (l : ℕ → ℝ) (o n : ℕ) (fl fr : Bool) (N k : ℕ)
    (w : Word) : Op n := if keep l o n fl fr N k w then D.term l o n k w else 0

private theorem selected_embed {n : ℕ} (D : Background) (l : ℕ → ℝ) (o : ℕ)
    (c : Composition n) (i : Fin c.length) (fl fr fl' fr' : Bool) (N k : ℕ) (w : Word)
    (hk : k < c.blocksFun i) (hb : w.2 ≠ none → k+1 < c.blocksFun i)
    (hkeep : keep l (o+c.sizeUpTo i) (c.blocksFun i) fl' fr' N k w ↔
      keep l o n fl fr N (c.sizeUpTo i+k) w) :
    WeakLink.blockOp c i (D.selected l (o+c.sizeUpTo i) (c.blocksFun i) fl' fr' N k w) =
      D.selected l o n fl fr N (c.sizeUpTo i+k) w := by
  classical
  unfold selected
  by_cases h : keep l o n fl fr N (c.sizeUpTo i+k) w
  · simp only [hkeep.mpr h, h, ↓reduceIte, term, WeakLink.blockOp_smul, block_word c i w k hk hb,
      Nat.add_assoc]
  · simp only [h, (not_congr hkeep).mpr h, ↓reduceIte, WeakLink.blockOp_zero]

/-- Each bond lies in exactly one child. The right child owns the shared site term. -/
theorem interval_split (D : Background) (l : ℕ → ℝ) (o n c : ℕ) (fl fr : Bool) (N : ℕ)
    (_hc : 0 < c) (hcn : c+1 < n) (hf : frz N (l (o+c)))
    (C : Composition n) (i : Fin C.length) (h0 : C.sizeUpTo i = 0) (hw : C.blocksFun i = c+1)
    (E : Composition n) (j : Fin E.length) (he : E.sizeUpTo j = c) (hv : E.blocksFun j = n-c) :
    D.interval l o n fl fr N =
      WeakLink.blockOp C i (D.interval l o (C.blocksFun i) fl true N) +
      WeakLink.blockOp E j (D.interval l (o+c) (E.blocksFun j) true fr N) := by
  classical
  have leftF (k : ℕ) (hk : k ≤ c) :
      frozen l o (C.blocksFun i) fl true N k ↔ frozen l o n fl fr N k := by
    unfold frozen
    by_cases h : k = c
    · subst k; simp [hf]
    · simp [hw, h, show k+1 ≠ n by omega]
  have rightF (k : ℕ) :
      frozen l (o+c) (E.blocksFun j) true fr N k ↔ frozen l o n fl fr N (c+k) := by
    unfold frozen
    by_cases h : k = 0
    · subst k; simp [hf]
    · simp [h, hv, Nat.add_assoc,
        show k+1 = n-c ↔ c+k+1 = n by omega]
  have lastL (w : Word) : D.selected l o (C.blocksFun i) fl true N c w = 0 := by
    unfold selected
    split_ifs with h
    · have hne := fun e => h.1 e ⟨hw.symm,rfl⟩
      cases e : w.2 with
      | none => exact (hne e).elim
      | some b => simp [term, wordOp, e, hw]
    · rfl
  have left (k : ℕ) (hk : k < c) (w : Word) :
      WeakLink.blockOp C i (D.selected l o (C.blocksFun i) fl true N k w) =
        D.selected l o n fl fr N k w := by
    simpa only [h0, zero_add, add_zero] using
      D.selected_embed l o C i fl fr fl true N k w (by omega) (fun _ => by omega) (by
        simp only [h0, add_zero, zero_add, keep, leftF k (by omega), leftF (k+1) (by omega),
          show k+1 ≠ C.blocksFun i by omega, show k+1 ≠ n by omega, false_and])
  have right (k : ℕ) (hk : k < n-c) (w : Word) :
      WeakLink.blockOp E j (D.selected l (o+c) (E.blocksFun j) true fr N k w) =
        D.selected l o n fl fr N (c+k) w := by
    by_cases hend : k+1 = n-c ∧ w.2 ≠ none
    · obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp hend.2
      simp [selected, term, wordOp, hb, hv, show ¬ k+1 < n-c by omega,
        show ¬ c+k+1 < n by omega, WeakLink.blockOp_zero]
    · simpa only [he] using D.selected_embed l o E j fl fr true fr N k w (by omega)
        (fun h => by have hn : k+1 ≠ n-c := fun e => hend ⟨e,h⟩; omega) (by
          simp only [he, keep, rightF, Nat.add_assoc, show k+1 = E.blocksFun j ↔ c+k+1 = n by omega])
  change (∑ k ∈ Finset.range n, ∑ w, D.selected l o n fl fr N k w) = _
  change _ = WeakLink.blockOp C i (∑ k ∈ Finset.range _, ∑ w, D.selected l o _ fl true N k w) +
    WeakLink.blockOp E j (∑ k ∈ Finset.range _, ∑ w, D.selected l (o+c) _ true fr N k w)
  simp only [WeakLink.blockOp_sum]
  rw [show Finset.range n = Finset.range (c+(n-c)) by congr 1; omega, Finset.sum_range_add,
    show Finset.range (C.blocksFun i) = Finset.range (c+1) by rw [hw], Finset.sum_range_succ,
    show Finset.range (E.blocksFun j) = Finset.range (n-c) by rw [hv]]
  simp only [lastL, WeakLink.blockOp_zero, Finset.sum_const_zero, add_zero]
  congr 1
  · exact Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun w _ =>
      (left k (Finset.mem_range.mp hk) w).symm
  · exact Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun w _ =>
      (right k (Finset.mem_range.mp hk) w).symm

private theorem measurableSet_keep (o n : ℕ) (fl fr : Bool) (N k : ℕ) (w : Word) :
    MeasurableSet {l | keep l o n fl fr N k w} := by
  classical
  have hfr (k : ℕ) : MeasurableSet {l : ℕ → ℝ | frz N (l (o+k))} := by
    change MeasurableSet ((fun l : ℕ → ℝ => l (o+k)) ⁻¹' {x : ℝ | frz N x})
    exact measurableSet_preimage (measurable_pi_apply _) (measurableSet_frz N)
  have hf (k : ℕ) : MeasurableSet {l : ℕ → ℝ | frozen l o n fl fr N k} :=
    (MeasurableSet.const _).union ((MeasurableSet.const _).union
      (hfr k))
  unfold keep
  apply MeasurableSet.inter (MeasurableSet.const _)
  apply MeasurableSet.inter
  all_goals
    apply MeasurableSet.imp (MeasurableSet.const _)
    exact (hf _).compl.inter ((measurable_pi_apply _) (measurableSet_singleton 0)).compl

theorem measurable_interval_family {Ω : Type*} [MeasurableSpace Ω] (D : Ω → Background)
    (l : Ω → ℕ → ℝ) (hl : Measurable l)
    (hD : ∀ i w, Measurable fun x => (D x).coeff (l x) i w)
    (o n : ℕ) (fl fr : Bool) (N : ℕ) (s t : Config n) :
    Measurable fun x => (D x).interval (l x) o n fl fr N s t := by
  classical
  unfold interval
  simp only [Matrix.sum_apply]
  refine Finset.measurable_fun_sum _ fun k _ => Finset.measurable_fun_sum _ fun w _ => ?_
  have ev (l : ℕ → ℝ) (D : Background) : (if keep l o n fl fr N k w then D.term l o n k w else 0) s t =
      if keep l o n fl fr N k w then (D.coeff l (o+k) w : ℂ) * wordOp k w s t else 0 := by
    split_ifs <;> rfl
  simp only [ev]
  have hm : MeasurableSet (l ⁻¹' {v | keep v o n fl fr N k w}) := hl (measurableSet_keep ..)
  exact Measurable.ite hm
    ((Complex.measurable_ofReal.comp (hD (o+k) w)).mul_const _) measurable_const

theorem measurable_interval (D : Background) (o n : ℕ) (fl fr : Bool) (N : ℕ) (s t : Config n) :
    Measurable fun l => D.interval l o n fl fr N s t :=
  measurable_interval_family (fun _ => D) id measurable_id D.measurable_coeff o n fl fr N s t

end Background
end HeavyTail
