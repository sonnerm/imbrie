import imbrie.QUBxTreeRun
import imbrie.QUBxTree

/-! # QUBxSize · the actual tree of a principal has at most `C n` vertices

Round QA against upstream (2026-12-07), package **QUBx**. Log: `imbrie/QU_Bx_log.md` §3.

**Paper statement.** CP2-T (6.3) (`V_enc ≤ C_v N`: at most `N` leaves and at most `C_coll N` colleague
packages, from the same-scale antichains §5.1 and the colleague floor §5); BX 22 ("colleagues in the
tree: at most `C_coll n`", HERE from S11 there). In upstream's cost model this is the tree part of
`QXFinal2.CountRest.flow_ops` (`#compile τ.flow ≤ c_O n`, CP2-T (6.3)).

**Proved here** (Mathlib arithmetic on `QUBxTree.AT`, no hypothesis beyond the clauses):
* `gens_le`: a coefficient tree with (a) chronology below `b`, (b) the floor `g ≥ 1` and the shape of
  the grammar has at most `T_b · mass` colleagues, `T_b = Σ_{ℓ < b} 1/g ℓ` (the tax-free form of T2A's
  `pk_le`: a word of clock `c` has at most `mass/g c` colleagues, and by chronology its seed and
  colleagues only contain words of clocks `< c`);
* `words_le_gens` (every word has a colleague), `leaves_le_mass` (leaves have mass `≥ 1`),
  `nconn_le` (at most two connectors per colleague);
* `size_le`: `leaves + words + colleagues + connector slots ≤ (1 + 4 T_b) · mass`;
* **`size_runTrees`**: on upstream's canonical run (`FC.LegalRunHyp`, unit box), the actual tree of
  every ordinary record `i` of the state after `j` steps (a principal when `i` is selected) has at most
  `(1 + 4 T) · grade(i)` such vertices, `T = Σ_{ℓ ≤ j} 1/a′_ℓ`.

`T` is uniform in `j` when the floors grow geometrically (`a′_ℓ ≥ β′ a_ℓ`;
`a_ℓ ≥ a_0 q_-^ℓ`): this is CONST's input, not used here. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QUBxTree QUBxTreeRun

namespace QUBxTree.AT

/-- The number of colleagues at the top of a colleague list. -/
def top : AT → ℕ
  | gcons _ _ _ _ _ r => top r + 1
  | _ => 0

/-- The number of leaves. -/
def leaves : AT → ℕ
  | leaf .. => 1
  | word _ _ _ _ s g => s.leaves + g.leaves
  | gnil => 0
  | gcons _ _ _ p c r => p.leaves + c.leaves + r.leaves
  | cnil => 0
  | ccons y r => y.leaves + r.leaves
  | split _ y => y.leaves

/-- The number of connector slots. -/
def nconn : AT → ℕ
  | leaf .. => 0
  | word _ _ _ _ s g => s.nconn + g.nconn
  | gnil => 0
  | gcons _ _ _ p c r => p.nconn + c.nconn + r.nconn
  | cnil => 0
  | ccons y r => y.nconn + r.nconn + 1
  | split _ y => y.nconn

end QUBxTree.AT

namespace QUBxSize

open AT

/-- `T_b = Σ_{ℓ < b} 1/g ℓ` (CP2-T's `T_all`, `C_coll = T/β′` there). -/
def Tsum (g : ℕ → ℕ) (b : ℕ) : ℝ := ∑ ℓ ∈ Finset.range b, 1 / (g ℓ : ℝ)

theorem Tsum_nonneg (g : ℕ → ℕ) (b : ℕ) : 0 ≤ Tsum g b :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem Tsum_succ (g : ℕ → ℕ) (c : ℕ) : Tsum g (c + 1) = Tsum g c + 1 / (g c : ℝ) := by
  simp [Tsum, Finset.sum_range_succ]

theorem Tsum_mono (g : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : Tsum g a ≤ Tsum g b :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h) fun _ _ _ => by positivity

/-- **Colleagues `≤ T_b · mass`** (with the companion statements for colleague and connector
lists): chronology below `b`, the floor `g ≥ 1`, the shape of the grammar. -/
theorem gens_le {g : ℕ → ℕ} (hg : ∀ ℓ, 1 ≤ g ℓ) (t : AT) :
    (∀ b c, Chron b t → Fl g c t → Sh .coef t → (t.gens : ℝ) ≤ Tsum g b * t.mass) ∧
    (∀ c, Chron c t → Fl g c t → Sh .gens t →
      (t.gens : ℝ) ≤ t.top + Tsum g c * t.mass ∧ (t.top : ℝ) * g c ≤ t.mass) ∧
    (∀ k b c, Chron b t → Fl g c t → Sh (.conns k) t → (t.gens : ℝ) ≤ Tsum g b * t.mass) := by
  induction t with
  | leaf k m c iv =>
    refine ⟨fun b _ _ _ _ => ?_, fun _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩
    simp only [AT.gens, AT.mass, Nat.cast_zero]
    exact mul_nonneg (Tsum_nonneg g b) (Nat.cast_nonneg _)
  | word c' sk iv x s gs ihs ihg =>
    refine ⟨fun b c hb hf hs => ?_, fun _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩
    obtain ⟨hcb, hcs, hcg⟩ := hb
    obtain ⟨hfs, hfg⟩ := hf
    obtain ⟨hss, hsg, -⟩ := hs
    have h1 := ihs.1 c' c' hcs hfs hss
    obtain ⟨h2, h3⟩ := ihg.2.1 c' hcg hfg hsg
    have hgpos : (0 : ℝ) < g c' := by exact_mod_cast hg c'
    have htop : (gs.top : ℝ) ≤ 1 / (g c' : ℝ) * gs.mass := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hgpos]; exact h3
    have hT : Tsum g (c' + 1) ≤ Tsum g b := Tsum_mono g hcb
    rw [Tsum_succ] at hT
    have hms : (0 : ℝ) ≤ s.mass := Nat.cast_nonneg _
    have hmg : (0 : ℝ) ≤ gs.mass := Nat.cast_nonneg _
    have hTn := Tsum_nonneg g c'
    have hinv : (0 : ℝ) ≤ 1 / (g c' : ℝ) := by positivity
    simp only [AT.gens, AT.mass, Nat.cast_add]
    calc (s.gens : ℝ) + gs.gens ≤ Tsum g c' * s.mass + (gs.top + Tsum g c' * gs.mass) := by
          linarith
      _ ≤ (Tsum g c' + 1 / (g c' : ℝ)) * (s.mass + gs.mass) := by linarith [mul_nonneg hinv hms]
      _ ≤ Tsum g b * (s.mass + gs.mass) := by
          exact mul_le_mul_of_nonneg_right hT (by positivity)
  | gnil =>
    refine ⟨fun _ _ _ _ h => h.elim, fun c _ _ _ => ?_, fun _ _ _ _ _ _ => ?_⟩
    · simp [AT.gens, AT.mass, AT.top]
    · simp [AT.gens, AT.mass]
  | gcons d iv x p cs r ihp ihc ihr =>
    refine ⟨fun _ _ _ _ h => h.elim, fun c hc hf hs => ?_, fun _ _ _ _ _ h => ?_⟩
    · obtain ⟨hcp, hcc, hcr⟩ := hc
      obtain ⟨hfl, hfp, hfc, hfr⟩ := hf
      obtain ⟨hsp, hsc, hsr⟩ := hs
      have h1 := ihp.1 c c hcp hfp hsp
      have h2 := ihc.2.2 2 c c hcc hfc hsc
      obtain ⟨h3, h4⟩ := ihr.2.1 c hcr hfr hsr
      have hfl' : (g c : ℝ) ≤ p.mass + cs.mass := by exact_mod_cast hfl
      simp only [AT.gens, AT.mass, AT.top, Nat.cast_add, Nat.cast_one]
      constructor
      · linarith
      · linarith
    · cases h
  | cnil =>
    refine ⟨fun _ _ _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ b _ _ _ _ => ?_⟩
    simp [AT.gens, AT.mass]
  | ccons y r ihy ihr =>
    refine ⟨fun _ _ _ _ h => h.elim, fun _ _ _ h => h.elim, fun k b c hb hf hs => ?_⟩
    cases k with
    | zero => exact hs.elim
    | succ k =>
      obtain ⟨hby, hbr⟩ := hb
      obtain ⟨hfy, hfr⟩ := hf
      obtain ⟨hsy, hsr⟩ := hs
      have h1 := ihy.1 b c hby hfy hsy
      have h2 := ihr.2.2 k b c hbr hfr hsr
      simp only [AT.gens, AT.mass, Nat.cast_add]
      linarith
  | split bb y ihy =>
    refine ⟨fun b c hb hf hs => ?_, fun _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩
    simpa [AT.gens, AT.mass] using ihy.1 b c hb hf hs

/-- Every word has a colleague: `words ≤ colleagues` (with `words + top ≤ colleagues` on lists). -/
theorem words_le_gens (t : AT) :
    (Sh .coef t → t.words ≤ t.gens) ∧ (Sh .gens t → t.words + t.top ≤ t.gens) ∧
    (∀ k, Sh (.conns k) t → t.words ≤ t.gens) := by
  induction t with
  | leaf => exact ⟨fun _ => by simp [AT.words, AT.gens], fun h => h.elim, fun _ h => h.elim⟩
  | word c sk iv x s gs ihs ihg =>
    refine ⟨fun h => ?_, fun h => h.elim, fun _ h => h.elim⟩
    obtain ⟨hs, hg, hne⟩ := h
    have h1 := ihs.1 hs
    have h2 := ihg.2.1 hg
    have h3 : 1 ≤ gs.top := by
      cases gs with
      | gcons => simp [AT.top]
      | gnil => exact absurd rfl hne
      | leaf => exact hg.elim
      | word => exact hg.elim
      | cnil => exact hg.elim
      | ccons => exact hg.elim
      | split => exact hg.elim
    simp only [AT.words, AT.gens]; omega
  | gnil => exact ⟨fun h => h.elim, fun _ => by simp [AT.words, AT.gens, AT.top], fun _ _ => by
      simp [AT.words, AT.gens]⟩
  | gcons d iv x p cs r ihp ihc ihr =>
    refine ⟨fun h => h.elim, fun h => ?_, fun _ h => by cases h⟩
    obtain ⟨hp, hc, hr⟩ := h
    have := ihp.1 hp; have := ihc.2.2 2 hc; have := ihr.2.1 hr
    simp only [AT.words, AT.gens, AT.top]; omega
  | cnil => exact ⟨fun h => h.elim, fun h => h.elim, fun _ _ => by simp [AT.words, AT.gens]⟩
  | ccons y r ihy ihr =>
    refine ⟨fun h => h.elim, fun h => h.elim, fun k h => ?_⟩
    cases k with
    | zero => exact h.elim
    | succ k =>
      obtain ⟨hy, hr⟩ := h
      have := ihy.1 hy; have := ihr.2.2 k hr
      simp only [AT.words, AT.gens]; omega
  | split bb y ihy =>
    exact ⟨fun h => by simpa [AT.words, AT.gens] using ihy.1 h, fun h => h.elim, fun _ h => h.elim⟩

/-- Leaves have mass `≥ 1`: `leaves ≤ mass`. -/
theorem leaves_le_mass (t : AT) :
    (Sh .coef t → t.leaves ≤ t.mass) ∧ (Sh .gens t → t.leaves ≤ t.mass) ∧
    (∀ k, Sh (.conns k) t → t.leaves ≤ t.mass) := by
  induction t with
  | leaf k m c iv =>
    refine ⟨fun h => ?_, fun h => h.elim, fun _ h => h.elim⟩
    have hm : 1 ≤ m := h
    simpa [AT.leaves, AT.mass] using hm
  | word c sk iv x s gs ihs ihg =>
    refine ⟨fun h => ?_, fun h => h.elim, fun _ h => h.elim⟩
    have := ihs.1 h.1; have := ihg.2.1 h.2.1
    simp only [AT.leaves, AT.mass]; omega
  | gnil => exact ⟨fun h => h.elim, fun _ => by simp [AT.leaves, AT.mass], fun _ _ => by
      simp [AT.leaves, AT.mass]⟩
  | gcons d iv x p cs r ihp ihc ihr =>
    refine ⟨fun h => h.elim, fun h => ?_, fun _ h => by cases h⟩
    have := ihp.1 h.1; have := ihc.2.2 2 h.2.1; have := ihr.2.1 h.2.2
    simp only [AT.leaves, AT.mass]; omega
  | cnil => exact ⟨fun h => h.elim, fun h => h.elim, fun _ _ => by simp [AT.leaves, AT.mass]⟩
  | ccons y r ihy ihr =>
    refine ⟨fun h => h.elim, fun h => h.elim, fun k h => ?_⟩
    cases k with
    | zero => exact h.elim
    | succ k =>
      have := ihy.1 h.1; have := ihr.2.2 k h.2
      simp only [AT.leaves, AT.mass]; omega
  | split bb y ihy =>
    exact ⟨fun h => by simpa [AT.leaves, AT.mass] using ihy.1 h, fun h => h.elim, fun _ h => h.elim⟩

/-- At most two connectors per colleague: `connector slots ≤ 2 · colleagues`. -/
theorem nconn_le (t : AT) :
    (Sh .coef t → t.nconn ≤ 2 * t.gens) ∧ (Sh .gens t → t.nconn ≤ 2 * t.gens) ∧
    (∀ k, Sh (.conns k) t → t.nconn ≤ 2 * t.gens + k) := by
  induction t with
  | leaf => exact ⟨fun _ => by simp [AT.nconn], fun h => h.elim, fun _ h => h.elim⟩
  | word c sk iv x s gs ihs ihg =>
    refine ⟨fun h => ?_, fun h => h.elim, fun _ h => h.elim⟩
    have := ihs.1 h.1; have := ihg.2.1 h.2.1
    simp only [AT.nconn, AT.gens]; omega
  | gnil => exact ⟨fun h => h.elim, fun _ => by simp [AT.nconn], fun _ _ => by simp [AT.nconn]⟩
  | gcons d iv x p cs r ihp ihc ihr =>
    refine ⟨fun h => h.elim, fun h => ?_, fun _ h => by cases h⟩
    have := ihp.1 h.1; have := ihc.2.2 2 h.2.1; have := ihr.2.1 h.2.2
    simp only [AT.nconn, AT.gens]; omega
  | cnil => exact ⟨fun h => h.elim, fun h => h.elim, fun _ _ => by simp [AT.nconn]⟩
  | ccons y r ihy ihr =>
    refine ⟨fun h => h.elim, fun h => h.elim, fun k h => ?_⟩
    cases k with
    | zero => exact h.elim
    | succ k =>
      have := ihy.1 h.1; have := ihr.2.2 k h.2
      simp only [AT.nconn, AT.gens]; omega
  | split bb y ihy =>
    exact ⟨fun h => by simpa [AT.nconn, AT.gens] using ihy.1 h, fun h => h.elim, fun _ h => h.elim⟩

/-- **The size of a well-formed actual tree**: leaves, words, colleagues and connector slots number
at most `(1 + 4 T_b) · mass`. -/
theorem size_le {g : ℕ → ℕ} (hg : ∀ ℓ, 1 ≤ g ℓ) {t : AT} {b c : ℕ} (hb : Chron b t)
    (hf : Fl g c t) (hs : Sh .coef t) :
    ((t.leaves + t.words + t.gens + t.nconn : ℕ) : ℝ) ≤ (1 + 4 * Tsum g b) * t.mass := by
  have h1 := (gens_le hg t).1 b c hb hf hs
  have h2 := (words_le_gens t).1 hs
  have h3 := (leaves_le_mass t).1 hs
  have h4 := (nconn_le t).1 hs
  have h2' : (t.words : ℝ) ≤ t.gens := by exact_mod_cast h2
  have h3' : (t.leaves : ℝ) ≤ t.mass := by exact_mod_cast h3
  have h4' : (t.nconn : ℝ) ≤ 2 * t.gens := by exact_mod_cast h4
  push_cast
  linarith

/-! ## On upstream's canonical run -/

section Canon
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- **The actual tree of every record of the canonical run has linear size** (CP2-T (6.3), BX 22):
for the state after `j` steps and every ordinary record `i` (a principal at clock `j + 1` when it is
selected), leaves + words + colleagues + connector slots `≤ (1 + 4 T) · grade(i)`,
`T = Σ_{ℓ ≤ j} 1/a′_ℓ`; and colleagues `≤ T · grade(i)`. Hypotheses: `FC.LegalRunHyp`, unit box. -/
theorem size_runTrees (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) (i : (F.runAt γ ω L j).1.st.ord.idx) :
    (((runTrees F γ ω L j).ord i).gens : ℝ) ≤
        Tsum (F.Pr γ ω).ashell (j + 1) * ((F.runAt γ ω L j).1.st.ord.entry i).grade ∧
      ((((runTrees F γ ω L j).ord i).leaves + ((runTrees F γ ω L j).ord i).words +
          ((runTrees F γ ω L j).ord i).gens + ((runTrees F γ ω L j).ord i).nconn : ℕ) : ℝ) ≤
        (1 + 4 * Tsum (F.Pr γ ω).ashell (j + 1)) * ((F.runAt γ ω L j).1.st.ord.entry i).grade := by
  have hG := good_runTrees h hω L j
  have hg : ∀ ℓ, 1 ≤ (F.Pr γ ω).ashell ℓ := fun ℓ => (SH.withRq_valid F.bp h.valid).one_le_ashell ℓ
  rw [← hG.mord i]
  exact ⟨(gens_le hg _).1 (j + 1) 0 (hG.cord i) (hG.ford i 0) (hG.sord i),
    size_le hg (hG.cord i) (hG.ford i 0) (hG.sord i)⟩

end Canon

end QUBxSize
