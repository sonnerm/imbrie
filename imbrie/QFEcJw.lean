import imbrie.QFEcR6
import imbrie.QFEcSz

/-! # QFEcJw · the words of the completed pass are under their majorants (`QFEcR6.J6WordStmt`)

Worker `ec6-jw`, log `QF_EC_ec6-jw.md`.  Statement proved: `QFEcJw.j6Word : QFEcR6.J6WordStmt`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QFEcJw

open MBL Matrix ImbrieModel PX PX.PW PX.RS I1ZDefs I1RLDefs I1QNat I1QWord I1OpStep I1OpRun I1WRun QUNear QUNv
  QPRun QPT1Def QPT1Price QPRLT1 QPRLK QPDRA QPDRA2 QUO2aRun QUO2a QUP4Mat QRS4C QULocNF I1RPPass

variable {L : ℕ}

/-- Nested commutators on a list. -/
theorem foldl_comm_le {α : Type} (f : α → Op L) (ts : List α) (F₀ : Op L) :
    ‖ts.foldl (fun Y t => PX.comm (f t) Y) F₀‖ ≤
      2 ^ ts.length * (ts.map (fun t => ‖f t‖)).prod * ‖F₀‖ := by
  induction ts generalizing F₀ with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons, List.length_cons, List.map_cons, List.prod_cons]
    refine (ih _).trans ?_
    have h := QPBXW1.norm_comm_le' (f t) F₀
    have hp : 0 ≤ 2 ^ ts.length * (ts.map (fun t => ‖f t‖)).prod := by
      have : 0 ≤ (ts.map (fun t => ‖f t‖)).prod :=
        List.prod_nonneg (by intro x hx; obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx; exact norm_nonneg _)
      positivity
    calc 2 ^ ts.length * (ts.map (fun t => ‖f t‖)).prod * ‖PX.comm (f t) F₀‖
        ≤ 2 ^ ts.length * (ts.map (fun t => ‖f t‖)).prod * (2 * ‖f t‖ * ‖F₀‖) :=
          mul_le_mul_of_nonneg_left h hp
      _ = 2 ^ (ts.length + 1) * (‖f t‖ * (ts.map (fun t => ‖f t‖)).prod) * ‖F₀‖ := by ring

/-- The Fin form. -/
theorem foldl_comm_ofFn_le {α : Type} (f : α → Op L) {m : ℕ} (ws : Fin m → α) (F₀ : Op L) :
    ‖(List.ofFn ws).foldl (fun Y t => PX.comm (f t) Y) F₀‖ ≤
      2 ^ m * (∏ i, ‖f (ws i)‖) * ‖F₀‖ := by
  have h := foldl_comm_le f (List.ofFn ws) F₀
  have e : ((List.ofFn ws).map (fun t => ‖f t‖)).prod = ∏ i, ‖f (ws i)‖ := by
    rw [List.map_ofFn, List.prod_ofFn]
    rfl
  rw [e, List.length_ofFn] at h
  exact h

/-- Pure real core: coefficient, letters and seed. -/
theorem core_real {m : ℕ} (Γ c sw N : ℝ) (hΓ : 0 ≤ Γ) (hN0 : 0 ≤ N) (hc : |c| ≤ 1 / (m.factorial : ℝ))
    (tw : Fin m → ℝ) (tg : Fin m → ℕ) (sg : ℕ) (hN : N ≤ |sw| * Γ ^ sg) :
    |c| * (2 ^ m * (∏ i, (|tw i| * Γ ^ tg i)) * N) ≤
      |(2 ^ m / (m.factorial : ℝ)) * sw * ∏ i, tw i| * Γ ^ (sg + ∑ i, tg i) := by
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hprod : (∏ i, (|tw i| * Γ ^ tg i)) = (∏ i, |tw i|) * Γ ^ (∑ i, tg i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hP0 : 0 ≤ ∏ i, (|tw i| * Γ ^ tg i) :=
    Finset.prod_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (pow_nonneg hΓ _))
  have hA0 : 0 ≤ ∏ i, |tw i| := Finset.prod_nonneg (fun i _ => abs_nonneg _)
  have hrhs : |(2 ^ m / (m.factorial : ℝ)) * sw * ∏ i, tw i| * Γ ^ (sg + ∑ i, tg i)
      = (2 ^ m / (m.factorial : ℝ)) * (|sw| * Γ ^ sg) * ((∏ i, |tw i|) * Γ ^ (∑ i, tg i)) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ m / (m.factorial : ℝ)),
      Finset.abs_prod, pow_add]
    ring
  rw [hrhs, ← hprod]
  have h2 : (0:ℝ) ≤ 2 ^ m := by positivity
  have hmid : 2 ^ m * (∏ i, (|tw i| * Γ ^ tg i)) * N ≤
      2 ^ m * (∏ i, (|tw i| * Γ ^ tg i)) * (|sw| * Γ ^ sg) :=
    mul_le_mul_of_nonneg_left hN (mul_nonneg h2 hP0)
  have hR : 0 ≤ 2 ^ m * (∏ i, (|tw i| * Γ ^ tg i)) * (|sw| * Γ ^ sg) := by
    have : 0 ≤ |sw| * Γ ^ sg := mul_nonneg (abs_nonneg _) (pow_nonneg hΓ _)
    positivity
  calc |c| * (2 ^ m * (∏ i, (|tw i| * Γ ^ tg i)) * N)
      ≤ (1 / (m.factorial : ℝ)) * (2 ^ m * (∏ i, (|tw i| * Γ ^ tg i)) * (|sw| * Γ ^ sg)) :=
        mul_le_mul hc hmid (mul_nonneg (mul_nonneg h2 hP0) hN0) (by positivity)
      _ = _ := by ring


/-- The coefficient bounds. -/
theorem coef_off_le (m : ℕ) : |(m : ℝ) / ((m + 1).factorial : ℝ)| ≤ 1 / (m.factorial : ℝ) := by
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rw [abs_of_nonneg (by positivity), Nat.factorial_succ]
  push_cast
  rw [div_le_div_iff₀ (by positivity) hf]
  have : (0:ℝ) ≤ m.factorial := hf.le
  nlinarith [hf]

theorem coef_res_le (m : ℕ) : |(1 : ℝ) / ((m + 1).factorial : ℝ)| ≤ 1 / (m.factorial : ℝ) := by
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rw [abs_of_nonneg (by positivity), Nat.factorial_succ]
  push_cast
  rw [div_le_div_iff₀ (by positivity) hf]
  nlinarith [hf, (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

theorem coef_le (m : ℕ) : |(1 : ℝ) / (m.factorial : ℝ)| ≤ 1 / (m.factorial : ℝ) := by
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rw [abs_of_nonneg (by positivity)]

/-- Generic word bound: smul of a nest. -/
theorem smul_nest_le {α : Type} (f : α → Op L) {m : ℕ} (ws : Fin m → α) (F₀ : Op L) (c : ℝ)
    (Γ sw : ℝ) (hΓ : 0 ≤ Γ) (hc : |c| ≤ 1 / (m.factorial : ℝ))
    (tw : Fin m → ℝ) (tg : Fin m → ℕ) (sg : ℕ)
    (hf : ∀ i, ‖f (ws i)‖ ≤ |tw i| * Γ ^ tg i) (hF : ‖F₀‖ ≤ |sw| * Γ ^ sg) :
    ‖((c : ℝ) : ℂ) • (List.ofFn ws).foldl (fun Y t => PX.comm (f t) Y) F₀‖ ≤
      |(2 ^ m / (m.factorial : ℝ)) * sw * ∏ i, tw i| * Γ ^ (sg + ∑ i, tg i) := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans ?_ (core_real Γ c sw ‖F₀‖ hΓ (norm_nonneg _) hc tw tg sg hF)
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (foldl_comm_ofFn_le f ws F₀).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hf i)

theorem j6Word : QFEcR6.J6WordStmt := by
  intro L P Y π Γ hΓ hord hpend hgd hA
  constructor
  · rintro ⟨m, ⟨⟨s, ws⟩, hm⟩⟩
    -- seed bound
    have hseed : ‖osOpN P Y.st (lF P Y) π s‖ ≤
        |oswN P Y.st (lF P Y) s| * Γ ^ (Y.st.ord.entry s.1.1).grade := by
      obtain ⟨⟨i, k⟩, hv⟩ := s
      cases k with
      | unsel => simpa [osOpN, oswN] using hord i
      | diag => simpa [osOpN, oswN] using (hgd i).trans (hord i)
      | off =>
        simp only [osOpN, oswN, I1WPass.goff]
        have h1 := norm_sub_le (Y.st.ord.entry i).op (π.gd i)
        have h2 := hgd i
        have h3 := hord i
        have : 0 ≤ Γ ^ (Y.st.ord.entry i).grade := pow_nonneg hΓ _
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        nlinarith
      | res => exact absurd hv (by simp [OValid])
      | long => exact absurd hv (by simp [OValid])
    have hc : |ocoefN P Y.st (lF P Y) s m| ≤ 1 / (m.factorial : ℝ) := by
      obtain ⟨⟨i, k⟩, hv⟩ := s
      cases k <;> simp only [ocoefN]
      · exact coef_le m
      · exact coef_le m
      · exact coef_off_le m
      · exact coef_res_le m
      · exact coef_le m
    exact smul_nest_le (fun t : AccN P Y.st (lF P Y) => I1WPass.Ahat P Y.st π t.1.1 t.1.2) ws _ _ Γ _ hΓ hc
      (fun i => twN P Y.st (lF P Y) (ws i)) (fun i => tgN P Y.st (lF P Y) (ws i)) _
      (fun i => hA (ws i)) hseed
  · rintro ⟨m, ⟨⟨q, ws⟩, hm⟩⟩
    have hc := coef_le m
    exact smul_nest_le (fun t : AccN P Y.st (lF P Y) => I1WPass.Ahat P Y.st π t.1.1 t.1.2) ws _ _ Γ _ hΓ hc
      (fun i => twN P Y.st (lF P Y) (ws i)) (fun i => tgN P Y.st (lF P Y) (ws i)) _
      (fun i => hA (ws i)) (hpend q)

/-- **Composition (stretch).** At a state where every accepted shell's record is not crowded and every
`tM` is nonnegative, the `Ahat` hypothesis of `j6Word` holds at `Γ := P.Γ` by `QFEcSz.maj_of_cap`. -/
theorem j6Word_of_noncrowded {L : ℕ} (P : Params) (Y : GState L) (π : I1WPass.Prim Y.st)
    (hΓ : 0 ≤ P.Γ)
    (hnc : ∀ x : AccN P Y.st (lF P Y), ¬ Weak.Crowded P Y.st x.1.1)
    (hM : ∀ x : AccN P Y.st (lF P Y), 0 ≤ Weak.tM P Y.st x.1.1 x.1.2) :
    (∀ i, ‖(Y.st.ord.entry i).op‖ ≤ |(Y.st.ord.entry i).weight| * P.Γ ^ (Y.st.ord.entry i).grade) →
    (∀ q, ‖(Y.st.pend.entry q).op‖ ≤ |(Y.st.pend.entry q).weight| * P.Γ ^ (Y.st.pend.entry q).grade) →
    (∀ i, ‖π.gd i‖ ≤ ‖(Y.st.ord.entry i).op‖) →
    (∀ v : OWordN P Y.st (lF P Y),
      ‖oOpN P Y.st (lF P Y) π (.inr v)‖ ≤
        |oWeightN P Y.st (lF P Y) (.inr v)| * P.Γ ^ oGradeN P Y.st (lF P Y) (.inr v)) ∧
    (∀ w : QWordN P Y.st (lF P Y),
      ‖pOpN P Y.st (lF P Y) π (.inl (.inr (.inr w)))‖ ≤
        |pWeightN P Y.st (lF P Y) (.inl (.inr (.inr w)))| *
          P.Γ ^ pGradeN P Y.st (lF P Y) (.inl (.inr (.inr w)))) :=
  fun h1 h2 h3 => j6Word P Y π P.Γ hΓ h1 h2 h3
    (fun x => QFEcSz.maj_of_cap π x (hnc x) (hM x) hΓ)

end QFEcJw
