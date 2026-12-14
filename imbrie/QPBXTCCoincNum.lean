import imbrie.QPBXTCCoincRun
import imbrie.QPBXMEx
import imbrie.QPBXTCLinkF3

/-! # QPBXTCCoincNum · the note inequality of a pass, by grade and by weight (C5 residuals)

Round QA (2026-12-08), log `QP_TCCOINC_log.md`.

`PassNC P Y` (`QPBXTCCoincRun`) asks that the creation note of a new word `w` differ from the note
`ordNote Y g` of each colleague `g` (and of an `off` seed). Two notes that are equal have equal
grade and weight. At a state with the run invariants (`WellFormed`, `GHist`, `J10G`):

* **Grade** (`grade_ne_sel`, `grade_ne_noncrowded`, `grade_gt_seed`). A colleague `g` is selected:
  `a_k ≤ n_g < a_{k+1}`; the word's grade is `n_s + Σ_t p_t ≥ n_s + P_g`, `P_g ≥ a′_k`. If the seed
  is selected (`diag`, `off`, `R_g`, long, (ZN)), `n_s ≥ a_k` and (Sch) `a_{k+1} ≤ a_k + a′_k` give
  `grade > n_g`. If `g` is not crowded, `P_g = n_g` and `grade > n_g`. An `off` seed has `n_s <`
  grade. So only an **unselected** seed (ordinary word) or a **pending** seed (`q`-word) with a
  **crowded** colleague can have equal grades.
* **Weight** (`weight_core`, `weight_lt`). If the grades are equal, `E := n_g − P_g = n_s + Σ_{C ∈ t} p_C
  + Σ_{t' ≠ t} p_{t'} ≥ 1`, and with `α ≤ D^p` for the seed, every record and every connector (J10,
  `posReg`), `δ_aux^{n−P} D^{n} ≤ D^{P}`:
  `α_w = c_m α_s Π α_t ≤ 2 α_g (K_sh D δ_aux)^E < α_g` as soon as `2 K_sh D δ_aux < 1`.
  At `F3` this holds at every clock: `D_{k−1} δ_aux ≤ θ ≤ 1/(1024 K_sh K_e C_ph³)` (`twoKDδ_F3`).
* **The residual** (`QOrig`): a `q`-word whose seed `q` is an **origin record** (`n_q = n_o`, e.g.
  `R_{g'}` of an earlier pass), a crowded colleague with equal grade and equal sites. Its weight
  `α_q` is bounded only by the residual register, `C_res (1+p)^5 D^p` (J10, (J10′) `resReg`), and the
  extra factor `C_res (1+n_q)^5` is not absorbed by `2 K_sh D δ_aux` (at `n_q = 1`:
  `64 C_res K_sh D δ_aux`; estimating `C_res ≈ CresOf ≈ 24 K_sh K_e C_ph³` and `D δ_aux` up to
  `θ = θ_0(K)` this is `≈ 1.5 K_sh > 1`, estimate not checked in Lean). It stays a
  hypothesis: an exact equation `α_g = c_m α_q Π α_t` between products of the fixed constants.

Headline: `passNC_of`, and at `F3`: `passNCStmt_F3`, `spine_F3`, `coinc_F3`, `treeLink_F3O`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset
open ImbrieModel PX PX.PW QPBXM QPBXTCLink

namespace QPBXTCCoinc

variable {L : ℕ}

/-! ## 1. Real inequalities -/

/-- `2^m/m! ≤ 2`. -/
theorem two_pow_div_fact_le (m : ℕ) : (2 : ℝ) ^ m / m.factorial ≤ 2 := by
  have h : ∀ m : ℕ, (2 : ℝ) ^ m ≤ 2 * m.factorial := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · norm_num
      · have h1 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ m := by exact_mod_cast hm
          push_cast; linarith
        have h2 : (0 : ℝ) ≤ m.factorial := Nat.cast_nonneg _
        have h3 : (2 : ℝ) * m.factorial ≤ ((m + 1 : ℕ) : ℝ) * m.factorial :=
          mul_le_mul_of_nonneg_right h1 h2
        linarith
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rw [div_le_iff₀ hf]
  exact h m

/-- **The weight comparison, abstractly.** `c α_s (A B) < α_g` when `A ≤ K δ^E α_g D^{sp}` (the
shell of `g`), `B ≤ (K D)^S` (the other shells), `α_s ≤ D^{n_s}`, `E = n_s + sp + S`, `n_s ≥ 1`,
`c ≤ 2` and `2 K D δ < 1`. -/
theorem weight_core {c αs αg K D δ A B : ℝ} {ns sp S E : ℕ}
    (hc : c ≤ 2) (hαs0 : 0 ≤ αs) (hαs : αs ≤ D ^ ns) (hns : 1 ≤ ns)
    (hαg : 0 < αg) (hK : 1 ≤ K) (hD : 1 ≤ D) (hδ : 0 ≤ δ) (hx : 2 * (K * D * δ) < 1)
    (hA0 : 0 ≤ A) (hA : A ≤ K * δ ^ E * αg * D ^ sp) (hB0 : 0 ≤ B) (hB : B ≤ (K * D) ^ S)
    (hE : E = ns + sp + S) : c * αs * (A * B) < αg := by
  have hD0 : 0 ≤ D := by linarith
  have hKD : D ≤ K * D := le_mul_of_one_le_left hD0 hK
  have hx0 : 0 ≤ K * D * δ := by positivity
  have h1 : K * D ^ ns ≤ (K * D) ^ ns := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hK (by omega)) (by positivity)
  have h2 : D ^ sp ≤ (K * D) ^ sp := pow_le_pow_left₀ hD0 hKD sp
  have hE1 : E ≠ 0 := by omega
  have h3 : (K * D * δ) ^ E ≤ K * D * δ := pow_le_of_le_one hx0 (by linarith) hE1
  calc c * αs * (A * B) ≤ 2 * D ^ ns * ((K * δ ^ E * αg * D ^ sp) * (K * D) ^ S) := by
        gcongr
    _ = 2 * αg * δ ^ E * ((K * D ^ ns) * D ^ sp * (K * D) ^ S) := by ring
    _ ≤ 2 * αg * δ ^ E * ((K * D) ^ ns * (K * D) ^ sp * (K * D) ^ S) := by gcongr
    _ = 2 * αg * (K * D * δ) ^ E := by
        rw [hE, ← pow_add, ← pow_add, mul_pow (K * D) δ]; ring
    _ ≤ 2 * αg * (K * D * δ) := by gcongr
    _ < αg := by
      rw [mul_comm (2 : ℝ) αg, mul_assoc]
      exact (mul_lt_mul_of_pos_left hx hαg).trans_eq (mul_one αg)

/-! ## 2. Bounds at a state -/

section State
variable (P : Params) {ω : Disorder} {o : ℤ} {X : State L}

/-- A colleague of a word is selected. -/
theorem sel_of_acc (x : Weak.AccIx P X) : x.1.1 ∈ Weak.sel P X := by
  obtain ⟨⟨i, t⟩, hx⟩ := x
  obtain ⟨i', hi', ht⟩ := Finset.mem_biUnion.1 hx
  obtain ⟨t', -, he⟩ := Finset.mem_image.1 ht
  cases he
  exact WeakA.mem_short_sel P hi'

theorem grade_of_acc (x : Weak.AccIx P X) :
    P.a X.k ≤ (X.ord.entry x.1.1).grade ∧ (X.ord.entry x.1.1).grade < P.b X.k :=
  WeakA.mem_selSet_of_mem_sel P (sel_of_acc P x)

theorem reset_le_tGrade (i : X.ord.idx) (t : ShellIx X.aIdx) :
    Weak.reset P X i ≤ Weak.tGrade P X i t := Nat.le_add_right _ _

theorem one_le_tGrade (hP : P.Valid) (x : Weak.AccIx P X) : 1 ≤ Weak.tGrade P X x.1.1 x.1.2 :=
  (hP.one_le_ashell X.k).trans
    ((Weak.ashell_le_reset' P X hP (grade_of_acc P x).1).trans (reset_le_tGrade P _ _))

theorem tGrade_le_sum {m : ℕ} (ws : Fin m → Weak.AccIx P X) (k : Fin m) :
    Weak.tGrade P X (ws k).1.1 (ws k).1.2 ≤ ∑ i, Weak.tGrade P X (ws i).1.1 (ws i).1.2 :=
  Finset.single_le_sum (f := fun i => Weak.tGrade P X (ws i).1.1 (ws i).1.2)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)

/-- **Grade, selected seed**: `n_s ≥ a_k` makes the word's grade exceed every colleague's. -/
theorem grade_ne_sel (hP : P.Valid) {ns : ℕ} (hs : P.a X.k ≤ ns) {m : ℕ}
    (ws : Fin m → Weak.AccIx P X) (k : Fin m) :
    ns + ∑ i, Weak.tGrade P X (ws i).1.1 (ws i).1.2 ≠ (X.ord.entry (ws k).1.1).grade := by
  have hg := grade_of_acc P (ws k)
  have h1 := Weak.ashell_le_reset' P X hP hg.1
  have h2 := reset_le_tGrade P (ws k).1.1 (ws k).1.2
  have h3 := tGrade_le_sum P ws k
  have h4 := hP.a_step X.k
  have h5 : P.b X.k = P.a (X.k + 1) := rfl
  omega

/-- **Grade, noncrowded colleague**: `P_g = n_g`, so the word's grade exceeds `n_g`. -/
theorem grade_ne_noncrowded {ns : ℕ} (hs : 1 ≤ ns) {m : ℕ} (ws : Fin m → Weak.AccIx P X)
    (k : Fin m) (hc : ¬ Weak.Crowded P X (ws k).1.1) :
    ns + ∑ i, Weak.tGrade P X (ws i).1.1 (ws i).1.2 ≠ (X.ord.entry (ws k).1.1).grade := by
  have h1 := Weak.reset_of_not_crowded P X hc
  have h2 := reset_le_tGrade P (ws k).1.1 (ws k).1.2
  have h3 := tGrade_le_sum P ws k
  omega

/-- **Grade, the seed itself**: a word's grade exceeds its seed's. -/
theorem grade_gt_seed (hP : P.Valid) (ns : ℕ) {m : ℕ} (hm : 1 ≤ m) (ws : Fin m → Weak.AccIx P X) :
    ns < ns + ∑ i, Weak.tGrade P X (ws i).1.1 (ws i).1.2 := by
  have h1 := one_le_tGrade P hP (ws ⟨0, hm⟩)
  have h2 := tGrade_le_sum P ws ⟨0, hm⟩
  omega

/-- Every atom weighs at most `D^p` (J10 for `N⁺` and the positive register `posReg`). -/
theorem atom_weight_le (hX : WellFormed P ω o X) (hH : GHist P ω o X) (a : X.aIdx) :
    0 ≤ (X.atom a).weight ∧ (X.atom a).weight ≤ P.Dprev X.k ^ (X.atom a).grade := by
  have h0 := (WeakA.atom_weight_pos ω o hX.j0 a).le
  refine ⟨h0, ?_⟩
  rcases hk : (X.atom a).kind with src | ⟨p, x, α, I0⟩ | ⟨K, ρ⟩
  · simp [Atom.weight, Atom.grade, hk]
  · have hw : (X.atom a).weight = α := by simp [Atom.weight, hk]
    have hg : (X.atom a).grade = p := by simp [Atom.grade, hk]
    rw [hg]
    have hmem : a ∈ univ.filter (fun j => ∃ α I0, (X.atom j).kind = .pos p x α I0) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, α, I0, hk⟩
    have hs := Finset.single_le_sum (f := fun j => (X.atom j).weight)
      (fun j _ => (WeakA.atom_weight_pos ω o hX.j0 j).le) hmem
    exact hs.trans ((hist_posReg_inline P ω o hX.j0 hH x p).trans (hX.j10.Npos x p))
  · simp [Atom.weight, Atom.grade, hk]

/-- An ordinary record weighs at most `D^p` (J10) and more than `0` (J0). -/
theorem ord_weight_le (hX : WellFormed P ω o X) (i : X.ord.idx) :
    0 < (X.ord.entry i).weight ∧ (X.ord.entry i).weight ≤ P.Dprev X.k ^ (X.ord.entry i).grade := by
  refine ⟨(hX.j0.ord i).2.2, ?_⟩
  have h := hX.j10.ord (X.ord.entry i).anchor (X.ord.entry i).grade {i} (by simp)
  simpa using h

/-- Connectors: `Π α_C ≤ D^{Σ p_C}`. -/
theorem conns_prod_le (hX : WellFormed P ω o X) (hH : GHist P ω o X) :
    ∀ l : List X.aIdx, 0 ≤ (l.map fun j => (X.atom j).weight).prod ∧
      (l.map fun j => (X.atom j).weight).prod ≤
        P.Dprev X.k ^ (l.map fun j => (X.atom j).grade).sum
  | [] => by simp
  | a :: l => by
    obtain ⟨h0, h1⟩ := atom_weight_le P hX hH a
    obtain ⟨h2, h3⟩ := conns_prod_le hX hH l
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    exact ⟨mul_nonneg h0 h2, mul_le_mul h1 h3 h2 (h0.trans h1)⟩

theorem tWeight_nonneg (hP : P.Valid) (hX : WellFormed P ω o X) (hH : GHist P ω o X)
    (i : X.ord.idx) (t : ShellIx X.aIdx) : 0 ≤ Weak.tWeight P X i t := by
  have h1 := (ord_weight_le P hX i).1
  have h2 := (conns_prod_le P hX hH t.conns).1
  have h3 := hP.δaux_pos
  have h4 := hP.Ksh
  unfold Weak.tWeight
  exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg h3.le _)) h1.le) h2

/-- The shell of `g` at the comparison: `α_t ≤ K_sh δ^{n−P} α_g D^{Σ p_C}`. -/
theorem tWeight_le_own (hP : P.Valid) (hX : WellFormed P ω o X) (hH : GHist P ω o X)
    (i : X.ord.idx) (t : ShellIx X.aIdx) :
    Weak.tWeight P X i t ≤ P.Ksh * P.δaux ^ ((X.ord.entry i).grade - Weak.reset P X i) *
      (X.ord.entry i).weight * P.Dprev X.k ^ (t.conns.map fun j => (X.atom j).grade).sum := by
  have := (ord_weight_le P hX i).1
  have hp := conns_prod_le P hX hH t.conns
  have := hP.δaux_pos
  have := hP.Ksh
  unfold Weak.tWeight
  gcongr
  exact hp.2

/-- **Every shell of an accepted colleague**: `α_t ≤ (K_sh D)^{p_t}` (with `D δ_aux ≤ 1`). -/
theorem tWeight_le (hP : P.Valid) (hX : WellFormed P ω o X) (hH : GHist P ω o X)
    (hD : 1 ≤ P.Dprev X.k) (hDδ : P.Dprev X.k * P.δaux ≤ 1) (x : Weak.AccIx P X) :
    Weak.tWeight P X x.1.1 x.1.2 ≤ (P.Ksh * P.Dprev X.k) ^ Weak.tGrade P X x.1.1 x.1.2 := by
  set D := P.Dprev X.k
  set n := (X.ord.entry x.1.1).grade
  set R := Weak.reset P X x.1.1
  set sp := (x.1.2.conns.map fun j => (X.atom j).grade).sum
  have hR : R ≤ n := Weak.reset_le_grade P X hP (grade_of_acc P x).1
  have hT : Weak.tGrade P X x.1.1 x.1.2 = R + sp := rfl
  have hα := (ord_weight_le P hX x.1.1).2
  have hδ := hP.δaux_pos
  have hK := hP.Ksh
  have hD0 : 0 ≤ D := by linarith
  have h1 := tWeight_le_own P hP hX hH x.1.1 x.1.2
  have h2 : P.δaux ^ (n - R) * (X.ord.entry x.1.1).weight ≤ D ^ R := by
    calc P.δaux ^ (n - R) * (X.ord.entry x.1.1).weight ≤ P.δaux ^ (n - R) * D ^ n := by gcongr
      _ = (D * P.δaux) ^ (n - R) * D ^ R := by
        rw [mul_pow, mul_comm (D ^ (n - R)), mul_assoc, ← pow_add, Nat.sub_add_cancel hR]
      _ ≤ 1 * D ^ R := by
        gcongr
        exact pow_le_one₀ (by positivity) hDδ
      _ = D ^ R := one_mul _
  have h3 : 1 ≤ R + sp := by
    have := one_le_tGrade P hP x
    rw [hT] at this; exact this
  calc Weak.tWeight P X x.1.1 x.1.2
      ≤ P.Ksh * (P.δaux ^ (n - R) * (X.ord.entry x.1.1).weight) * D ^ sp := by
        refine h1.trans (le_of_eq ?_); ring
    _ ≤ P.Ksh * D ^ R * D ^ sp := by gcongr
    _ = P.Ksh * D ^ (R + sp) := by rw [mul_assoc, ← pow_add]
    _ ≤ P.Ksh ^ (R + sp) * D ^ (R + sp) := by
        gcongr
        exact le_self_pow₀ hK (by omega)
    _ = (P.Ksh * D) ^ Weak.tGrade P X x.1.1 x.1.2 := by rw [hT, mul_pow]

/-- **Weight**: a word whose grade equals that of its colleague `g = ws k` weighs less than `g`. -/
theorem weight_lt (hP : P.Valid) (hX : WellFormed P ω o X) (hH : GHist P ω o X)
    (hC : 0 ≤ P.Cinvt) (hx : 2 * (P.Ksh * P.Dprev X.k * P.δaux) < 1)
    {m : ℕ} (ws : Fin m → Weak.AccIx P X) (k : Fin m) {c αs : ℝ} {ns : ℕ}
    (hc : c ≤ 2) (hαs0 : 0 ≤ αs) (hαs : αs ≤ P.Dprev X.k ^ ns) (hns : 1 ≤ ns)
    (hG : ns + ∑ i, Weak.tGrade P X (ws i).1.1 (ws i).1.2 = (X.ord.entry (ws k).1.1).grade) :
    c * αs * ∏ i, Weak.tWeight P X (ws i).1.1 (ws i).1.2 < (X.ord.entry (ws k).1.1).weight := by
  set D := P.Dprev X.k
  have hD : 1 ≤ D := J10Pass.one_le_Dprev P hP hC X.k
  have hK := hP.Ksh
  have hδ := hP.δaux_pos
  have hDδ : D * P.δaux ≤ 1 := by
    have h1 : D * P.δaux ≤ P.Ksh * D * P.δaux := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hD) hδ.le) hK
    linarith
  set g := (ws k).1.1
  set R := Weak.reset P X g
  set sp := ((ws k).1.2.conns.map fun j => (X.atom j).grade).sum
  set S := ∑ i ∈ univ.erase k, Weak.tGrade P X (ws i).1.1 (ws i).1.2
  have hsum : ∑ i, Weak.tGrade P X (ws i).1.1 (ws i).1.2 = (R + sp) + S :=
    (Finset.add_sum_erase _ (fun i => Weak.tGrade P X (ws i).1.1 (ws i).1.2)
      (Finset.mem_univ k)).symm
  rw [← Finset.mul_prod_erase _ (fun i => Weak.tWeight P X (ws i).1.1 (ws i).1.2)
    (Finset.mem_univ k)]
  refine weight_core (E := (X.ord.entry g).grade - R) (sp := sp) (S := S) hc hαs0 hαs hns
    (ord_weight_le P hX g).1 hK hD hδ.le hx (tWeight_nonneg P hP hX hH _ _)
    (tWeight_le_own P hP hX hH _ _)
    (Finset.prod_nonneg fun i _ => tWeight_nonneg P hP hX hH _ _) ?_ (by omega)
  calc ∏ i ∈ univ.erase k, Weak.tWeight P X (ws i).1.1 (ws i).1.2
      ≤ ∏ i ∈ univ.erase k, (P.Ksh * D) ^ Weak.tGrade P X (ws i).1.1 (ws i).1.2 :=
        Finset.prod_le_prod₀ (fun i _ => tWeight_nonneg P hP hX hH _ _)
          (fun i _ => tWeight_le P hP hX hH hD hDδ (ws i))
    _ = (P.Ksh * D) ^ S := Finset.prod_pow_eq_pow_sum _ _ _

end State

/-! ## 3. The pass -/

section Pass
variable (P : Params) {ω : Disorder} {o : ℤ} (Y : GState L)

/-- **The residual of a pass**: a `q`-word seeded by an origin record (`n_q ≥ n_o`, i.e. not a
pending word), with a crowded colleague of the same grade and the same sites, has a weight
different from that colleague's. -/
def QOrig : Prop :=
  ∀ (w : QWord P Y.st) (k : Fin w.1),
    ¬ (Y.ori w.seed).n < (Y.st.pend.entry w.seed).grade →
    Weak.Crowded P Y.st (w.shells k).1.1 →
    w.grade = (Y.st.ord.entry (w.shells k).1.1).grade →
    Y.st.part.phys w.ext = Y.st.part.phys (Y.st.ord.entry (w.shells k).1.1).book →
    w.weight ≠ (Y.st.ord.entry (w.shells k).1.1).weight

variable {P Y}

/-- **`PassNC` at a state with the run invariants**, up to the residual `QOrig`. -/
theorem passNC_of (hP : P.Valid) (hX : WellFormed P ω o Y.st) (hH : GHist P ω o Y.st)
    (hJ : J10G P Y) (hC : 0 ≤ P.Cinvt) (hx : 2 * (P.Ksh * P.Dprev Y.st.k * P.δaux) < 1)
    (hQ : QOrig P Y) : PassNC P Y := by
  have hpos : ∀ n, P.a Y.st.k ≤ n → 1 ≤ n := fun n hn =>
    le_trans (le_trans hP.one_le_a0 (hP.a_mono.monotone (Nat.zero_le _))) hn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- ordinary words
    intro w k h
    have hg : Weak.wGrade P Y.st w.1 = (Y.st.ord.entry (w.1.2.1.2 k).1.1).grade :=
      congrArg Note.grade h
    have hw : Weak.wWeight P Y.st w.1 = (Y.st.ord.entry (w.1.2.1.2 k).1.1).weight :=
      congrArg Note.weight h
    have hv := w.1.2.1.1.2
    rcases hκ : w.1.2.1.1.1.2 with _ | _ | _ | _ | _
    · -- unselected seed: the weight
      have hsw : Weak.sWeight P Y.st w.1.2.1.1 = (Y.st.ord.entry w.1.2.1.1.1.1).weight := by
        simp only [Weak.sWeight, hκ]
      have hw' : (2 ^ w.1.1 / w.1.1.factorial : ℝ) * (Y.st.ord.entry w.1.2.1.1.1.1).weight *
          ∏ i, Weak.tWeight P Y.st (w.1.2.1.2 i).1.1 (w.1.2.1.2 i).1.2 =
            (Y.st.ord.entry (w.1.2.1.2 k).1.1).weight := by
        rw [← hsw]; exact hw
      refine absurd hw' (ne_of_lt ?_)
      exact weight_lt P hP hX hH hC hx w.1.2.1.2 k (two_pow_div_fact_le _)
        (ord_weight_le P hX _).1.le (ord_weight_le P hX _).2 (hX.j0.ord _).2.1 hg
    all_goals
      have hs : w.1.2.1.1.1.1 ∈ Weak.sel P Y.st := by
        simp only [Weak.ValidSeed, hκ] at hv
        first
          | exact WeakA.mem_short_sel P hv
          | exact WeakA.mem_short_sel P hv.1
          | exact (Finset.mem_filter.1 hv.1).1
      exact grade_ne_sel P hP (WeakA.mem_selSet_of_mem_sel P hs).1 w.1.2.1.2 k hg
  · -- the `off` seed
    intro w _ h
    have hg : Weak.wGrade P Y.st w.1 = (Y.st.ord.entry w.1.2.1.1.1.1).grade :=
      congrArg Note.grade h
    have hlt := grade_gt_seed P hP (Y.st.ord.entry w.1.2.1.1.1.1).grade w.1.2.2.1 w.1.2.1.2
    exact absurd hg (ne_of_gt hlt)
  · -- `R`-words: the seed is selected
    intro w k h
    have hg : Weak.wGrade P Y.st w.1 = (Y.st.ord.entry (w.1.2.1.2 k).1.1).grade :=
      congrArg Note.grade h
    have hs := rword_sel P Y.st w
    exact grade_ne_sel P hP (WeakA.mem_selSet_of_mem_sel P hs).1 w.1.2.1.2 k hg
  · -- `q`-words
    intro w k h
    have hg : w.grade = (Y.st.ord.entry (w.shells k).1.1).grade := congrArg Note.grade h
    have hw : w.weight = (Y.st.ord.entry (w.shells k).1.1).weight := congrArg Note.weight h
    have hsites : Y.st.part.phys w.ext = Y.st.part.phys (Y.st.ord.entry (w.shells k).1.1).book :=
      congrArg Note.sites h
    have hq := hX.j0.pend w.seed
    by_cases hc : Weak.Crowded P Y.st (w.shells k).1.1
    · by_cases ho : (Y.ori w.seed).n < (Y.st.pend.entry w.seed).grade
      · -- a pending word: J10G
        have hα : (Y.st.pend.entry w.seed).weight ≤ P.Dprev Y.st.k ^ (Y.st.pend.entry w.seed).grade := by
          have := hJ.ordw (Y.st.pend.entry w.seed).anchor (Y.st.pend.entry w.seed).grade ∅
            {w.seed} (by simp) (by simpa using ho)
          simpa using this
        refine absurd hw (ne_of_lt ?_)
        exact weight_lt P hP hX hH hC hx w.shells k (two_pow_div_fact_le _) hq.2.2.1.le hα
          hq.2.1 hg
      · exact hQ w k ho hc hg hsites hw
    · exact grade_ne_noncrowded P hq.2.1 w.shells k hc hg
  · -- (ZN) words: the seed is selected
    intro z k h
    have hg : z.grade = (Y.st.ord.entry (z.shells k).1.1).grade := congrArg Note.grade h
    exact grade_ne_sel P hP (WeakA.mem_selSet_of_mem_sel P z.seed_sel).1 z.shells k hg

end Pass

/-! ## 4. At `F3` -/

section F3
variable {Pd : DisorderLaw} {q : QXFinal3.Par}

/-- **`2 K_sh D_{k−1} δ_aux < 1` at `F3`, every clock**: `D δ_aux ≤ θ ≤ θ_0(K) = 1/(1024 K_sh K_e C_ph³)`. -/
theorem twoKDδ_F3 {γ : ℝ} (hγ : (QXFinal3.F3 Pd q).InRange γ) (ω : Disorder) (k : ℕ) :
    2 * (((QXFinal3.F3 Pd q).Pr γ ω).Ksh * ((QXFinal3.F3 Pd q).Pr γ ω).Dprev k *
      ((QXFinal3.F3 Pd q).Pr γ ω).δaux) < 1 := by
  have h := QXFinal.legal_X Pd.densityBound hγ
  have hC : 0 ≤ ((QXFinal3.F3 Pd q).P γ).Cinvt := h.compat.cinvt_nonneg
  have hkc : ((QXFinal3.F3 Pd q).P γ).kc ≠ ⊤ := QPConstEx.PT_kc_ne_top _
  have hD := Params.Dprev_mul_δaux_le h.valid h.small_θ hC hkc k
  have hK : ((QXFinal3.F3 Pd q).P γ).Ksh = PX.SL.KshS := h.compat.2.2.1.symm
  have hθ : QPConstEx.θT ≤ Count.theta0 QPConstEx.KbT := min_le_right _ _
  have hKs := PX.SL.KshS_pos
  have hθ0 : Count.theta0 QPConstEx.KbT = 1 / (1024 * PX.SL.KshS * 27 * 183 ^ 3) :=
    rfl
  have hDp : ∀ k', ((QXFinal3.F3 Pd q).Pr γ ω).Dprev k' = ((QXFinal3.F3 Pd q).P γ).Dprev k' := by
    intro k'
    induction k' with
    | zero => rfl
    | succ k' ih => rw [Params.Dprev, Params.Dprev, ih]; rfl
  have hKp : ((QXFinal3.F3 Pd q).Pr γ ω).Ksh = ((QXFinal3.F3 Pd q).P γ).Ksh := rfl
  have hδp : ((QXFinal3.F3 Pd q).Pr γ ω).δaux = ((QXFinal3.F3 Pd q).P γ).δaux := rfl
  rw [hDp k, hKp, hδp, hK, mul_assoc]
  have h1 : PX.SL.KshS * (((QXFinal3.F3 Pd q).P γ).Dprev k * ((QXFinal3.F3 Pd q).P γ).δaux) ≤
      PX.SL.KshS * (1 / (1024 * PX.SL.KshS * 27 * 183 ^ 3)) :=
    mul_le_mul_of_nonneg_left (hD.trans (hθ.trans hθ0.le)) hKs.le
  have h2 : PX.SL.KshS * (1 / (1024 * PX.SL.KshS * 27 * 183 ^ 3)) =
      1 / (1024 * 27 * 183 ^ 3) := by
    field_simp
  rw [h2] at h1
  have h3 : (2 : ℝ) * (1 / (1024 * 27 * 183 ^ 3)) < 1 := by norm_num
  linarith

/-- **The residual at `F3`**: `QOrig` at every pass of the canonical run on the unit box. -/
def QOrigStmt (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder), AJGood.UnitBox ω → ∀ j,
    QOrig ((QXFinal3.F3 Pd q).Pr γ ω) ((QXFinal3.F3 Pd q).runAt γ ω L j).1

/-- **`PassNC` at every pass of the canonical run at `F3`**, from the residual. -/
theorem passNCStmt_F3 {γ : ℝ} (hγ : (QXFinal3.F3 Pd q).InRange γ) (hQ : QOrigStmt (Pd := Pd) (q := q) γ) :
    PassNCStmt (QXFinal3.F3 Pd q) γ := by
  intro L ω hω j
  have h := QXFinal.legal_X Pd.densityBound hγ
  have hI := QPFacts.run_inv h hω L j
  have hP : ((QXFinal3.F3 Pd q).Pr γ ω).Valid := SH.withRq_valid _ h.valid
  have hC : 0 ≤ ((QXFinal3.F3 Pd q).Pr γ ω).Cinvt := h.compat.cinvt_nonneg
  exact passNC_of hP hI.1.wf hI.1.hist hI.1.j10g hC (twoKDδ_F3 hγ ω _) (hQ L ω hω j)

/-- **`SpineStmt` at `F3`** (every `q`, every `γ` in range), from the residual `QOrigStmt`. -/
theorem spine_F3 {γ : ℝ} (hγ : (QXFinal3.F3 Pd q).InRange γ) (hQ : QOrigStmt (Pd := Pd) (q := q) γ) :
    SpineStmt (QXFinal3.F3 Pd q) γ :=
  spine_of_passNC (passNCStmt_F3 hγ hQ)

/-- **`CoincStmt` at `F3`** (every `q`, every `θ`, every `γ` in range), from the residual. -/
theorem coinc_F3 {γ : ℝ} (hγ : (QXFinal3.F3 Pd q).InRange γ) (hQ : QOrigStmt (Pd := Pd) (q := q) γ)
    (θ : ℝ) : CoincStmt (QXFinal3.F3 Pd q) γ θ :=
  coinc_of_passNC (passNCStmt_F3 hγ hQ) θ

/-- **TREE-LINK at `F3`, the occurrence-matched cut, `θ = 2/3`**, from the residual alone. -/
theorem treeLink_F3O {γ : ℝ} (hγ : (QXFinal3.F3 Pd q).InRange γ)
    (hQ : QOrigStmt (Pd := Pd) (q := q) γ) : TreeLinkStmtCO (QXFinal3.F3 Pd q) γ (2 / 3) :=
  treeLink_F3O_of γ hγ (spine_F3 hγ hQ) (coinc_F3 hγ hQ _)

end F3

end QPBXTCCoinc

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPBXTCCoinc
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {Pd : DisorderLaw} {q : QXFinal3.Par}

set_option linter.unusedSectionVars false in
theorem twoKDδ_F3g {γ : ℝ} (hγ : (QXFinal3.F3g Crec Pd q).InRange γ) (ω : Disorder) (k : ℕ) :
    2 * (((QXFinal3.F3g Crec Pd q).Pr γ ω).Ksh * ((QXFinal3.F3g Crec Pd q).Pr γ ω).Dprev k *
      ((QXFinal3.F3g Crec Pd q).Pr γ ω).δaux) < 1 := by
  have h := QXFinal.legal_X Pd.densityBound hγ
  have hC : 0 ≤ ((QXFinal3.F3g Crec Pd q).P γ).Cinvt := h.compat.cinvt_nonneg
  have hkc : ((QXFinal3.F3g Crec Pd q).P γ).kc ≠ ⊤ := QPConstEx.PT_kc_ne_top _
  have hD := Params.Dprev_mul_δaux_le h.valid h.small_θ hC hkc k
  have hK : ((QXFinal3.F3g Crec Pd q).P γ).Ksh = PX.SL.KshS := h.compat.2.2.1.symm
  have hθ : QPConstEx.θT ≤ Count.theta0 QPConstEx.KbT := min_le_right _ _
  have hKs := PX.SL.KshS_pos
  have hθ0 : Count.theta0 QPConstEx.KbT = 1 / (1024 * PX.SL.KshS * 27 * 183 ^ 3) :=
    rfl
  have hDp : ∀ k', ((QXFinal3.F3g Crec Pd q).Pr γ ω).Dprev k' = ((QXFinal3.F3g Crec Pd q).P γ).Dprev k' := by
    intro k'
    induction k' with
    | zero => rfl
    | succ k' ih => rw [Params.Dprev, Params.Dprev, ih]; rfl
  have hKp : ((QXFinal3.F3g Crec Pd q).Pr γ ω).Ksh = ((QXFinal3.F3g Crec Pd q).P γ).Ksh := rfl
  have hδp : ((QXFinal3.F3g Crec Pd q).Pr γ ω).δaux = ((QXFinal3.F3g Crec Pd q).P γ).δaux := rfl
  rw [hDp k, hKp, hδp, hK, mul_assoc]
  have h1 : PX.SL.KshS * (((QXFinal3.F3g Crec Pd q).P γ).Dprev k * ((QXFinal3.F3g Crec Pd q).P γ).δaux) ≤
      PX.SL.KshS * (1 / (1024 * PX.SL.KshS * 27 * 183 ^ 3)) :=
    mul_le_mul_of_nonneg_left (hD.trans (hθ.trans hθ0.le)) hKs.le
  have h2 : PX.SL.KshS * (1 / (1024 * PX.SL.KshS * 27 * 183 ^ 3)) =
      1 / (1024 * 27 * 183 ^ 3) := by
    field_simp
  rw [h2] at h1
  have h3 : (2 : ℝ) * (1 / (1024 * 27 * 183 ^ 3)) < 1 := by norm_num
  linarith

end QPBXTCCoinc
namespace QPBXTCCoinc
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
variable {Pd : DisorderLaw} {q : QXFinal3.Par}

def QOrigStmtg (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder), AJGood.UnitBox ω → ∀ j,
    QOrig ((QXFinal3.F3g Crec Pd q).Pr γ ω) ((QXFinal3.F3g Crec Pd q).runAt γ ω L j).1

end QPBXTCCoinc
namespace QPBXTCCoinc
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {Pd : DisorderLaw} {q : QXFinal3.Par}

theorem passNCStmt_F3g {γ : ℝ} (hγ : (QXFinal3.F3g Crec Pd q).InRange γ) (hQ : QOrigStmtg Crec (Pd := Pd) (q := q) γ) :
    PassNCStmt (QXFinal3.F3g Crec Pd q) γ := by
  intro L ω hω j
  have h := QXFinal.legal_X Pd.densityBound hγ
  have hI := QPFacts.run_inv h hω L j
  have hP : ((QXFinal3.F3g Crec Pd q).Pr γ ω).Valid := SH.withRq_valid _ h.valid
  have hC : 0 ≤ ((QXFinal3.F3g Crec Pd q).Pr γ ω).Cinvt := h.compat.cinvt_nonneg
  exact passNC_of hP hI.1.wf hI.1.hist hI.1.j10g hC (twoKDδ_F3g hγ ω _) (hQ L ω hω j)

theorem spine_F3g {γ : ℝ} (hγ : (QXFinal3.F3g Crec Pd q).InRange γ) (hQ : QOrigStmtg Crec (Pd := Pd) (q := q) γ) :
    SpineStmt (QXFinal3.F3g Crec Pd q) γ :=
  spine_of_passNC (passNCStmt_F3g hγ hQ)

theorem coinc_F3g {γ : ℝ} (hγ : (QXFinal3.F3g Crec Pd q).InRange γ) (hQ : QOrigStmtg Crec (Pd := Pd) (q := q) γ)
    (θ : ℝ) : CoincStmt (QXFinal3.F3g Crec Pd q) γ θ :=
  coinc_of_passNC (passNCStmt_F3g hγ hQ) θ

theorem treeLink_F3Og {γ : ℝ} (hγ : (QXFinal3.F3g Crec Pd q).InRange γ)
    (hQ : QOrigStmtg Crec (Pd := Pd) (q := q) γ) : TreeLinkStmtCO (QXFinal3.F3g Crec Pd q) γ (2 / 3) :=
  treeLink_F3O_ofg γ hγ (spine_F3g hγ hQ) (coinc_F3g hγ hQ _)

end QPBXTCCoinc
