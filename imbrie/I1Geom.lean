import imbrie.PPA2b
import imbrie.PPA4c
import imbrie.PPInstance
import imbrie.FHDefs

/-!
# I1Geom: the geometry of an admissible pair, (G1)–(G3) of `i1_structure.md` 4.1

Source: `imbrie/formal_run.md` Definitions 2.1, 2.3, 2.4 and its tier L1 ("what to freeze in Lean");
`imbrie/i1_structure.md` 4.1, (G1)–(G3), the geometric inputs of Lemma C (W11) and of W10. LEAN-abs:
the register is the one of the Lean step (`PP.Reg`, `PP.Reg.commitOne`, `PP.Reg.cand`, intervals of `ℤ`),
the history is abstract.

* A history is a list of birth records `(k, C, B, S)`; the **formal register** `fReg par H k` at the start
  of clock `k` commits the records of clocks `< k` with `PP.Reg.commitOne` (cells and cores; it has no
  waiting object and no origin).
* `AdmRec par H β` is Definition 2.4 for the record `β`, relative to the formal register of its clock,
  without (A3) (the mask, which plays no role here) and with (A2) reduced to what is used: `S` is a union
  of cells of that register (it contains `B`, hence every cell meeting `B`). (A1) is `cand = ok B` with no
  waiting object, i.e. the closure loop from the collar with closure steps only and the span test passed.
* Proved here from (A1), (A2′), (A4), (A5) alone, for every admissible history (actual or not):
  the formal register satisfies the register clauses (K1), (K2), (K3), (K5), the tag schedule and disjoint
  stored cells at every clock (`fwf`); (G1) cores pairwise disjoint, `B` a union of units, guards of one
  clock disjoint; (G2) a core whose frozen guard meets `B` lies in `B` (A2b for `Adm`); (G3) (i) two
  current guards are disjoint or the older one lies in the younger guard off its quantum interval;
  (G3) (ii) a core whose guard a later quantum interval meets is absorbed, and while a core is current
  the cores inside its guard do not change.

Added with the proofs (no frozen statement changed; the import of `imbrie.PPInstance` supplies a
`RegParams` for `exists_adm_single`):
* the route: `Inv` (the clock-free clauses (K1), (K2), (K3), disjoint cells, "the guard of a current
  core lies in a stored cell"), `inv_commit` (one `commitOne` keeps `Inv`, given (A1), (A2′), (A4), (A5)
  for the committed record), `inv_prefix` (every prefix of an admissible history, so also the registers
  in the middle of a clock), `core_back` (persistence of a current core backwards in the clock),
  `fReg_zero`;
* further statements: `wfReg` (the formal register is a `PP.WFReg`, so every theorem of `PPA*` applies
  to it), hence `formal_U` ((U) of `rule_spec.md` 3.a.3 for every admissible history);
  `guard_in_cell` ((G1) in the form `i1_bounds.md` cites: `S_P` lies in one cell);
  `inside_guard` ((G3) (ii), closure under controls); `control_scale`
  (a control `P` of `Q` has `A t_P^p < G t_Q`);
* non-vacuity: `adm_single` (for EVERY `RegParams` the history of one birth at clock `0` is
  admissible), `cand_collar`, `preimage_ends` (evaluation of (A1)); histories with two births (one
  clock; successive clocks with absorption; nested guards) are in `I1GeomAux.lean`.

**Against the maintainer's formal run `FH*`** (rebase R1, `I1FH_rebase_log.md`). The records ARE
upstream's (`BirthRec := PX.FH.BirthRec`), and the formal register `fReg` is upstream's `PX.FH.fReg` with
the tag schedule `FPar.ofReg par` on `(cells, cores)` (`fReg_eq_FH`, `fReg_eq_toReg`); it is kept as a
`PP.Reg` because the theorems of `PPA*` (through `wfReg`) and the higher layers read it as one. `Adm`
stays the round's: it is WEAKER than `PX.FH.Adm` (no oracle, no (A3), the records of one clock in any
list order), and `I1HistAdm.adm_of_FH` / `FH_of_adm` translate between the two. So the (K1)–(K5) part
(`Inv`, `inv_*`, `fwf`, `wfReg`) is a variant of upstream's `adm_fk`, not a duplicate: its hypothesis
does not fix the order of a clock, so `adm_fk` does not apply to it, and its conclusion is PP's real
form of (K1), (K3), (K5), `TagSched` that `PPA*` read. Upstream has no counterpart of (U), (U′),
(G1)–(G3) or the non-vacuity results here.

What is between this file and the paper statements. `Adm` here is weaker than Definition 2.4 (no (A3);
(A2) only as `B ⊆ S`, `S` a union of cells; the records of one clock in any order), so every statement
holds for the pairs of Definition 2.4, GIVEN that `Guard_k(B)` is a union of cells containing `B`
(`formal_run.md` Lemma 2.2, G5 of the rule; not in Lean). Sites are `ℤ`; nothing here speaks of `Λ`,
of operators, of the roster, of (G4), of Lemma N. Statements are about the registers at the start of a
clock; `inv_prefix` covers the registers in the middle of a clock.

Edits other files need (not made: this round writes new files only).
* `i1_structure.md` 4.1 (l. 276–329): (G1) = `cores_disjoint`, `unionOfUnits`, `AdmRec.guard`/`BS`,
  `guards_disjoint`, `guard_in_cell`; (G2) = `core_of_guard_meets`; (G3) (i) = `guards_nested`;
  (G3) (ii) = `inside_guard`. Its l. 326–328 ("for an
  abstract admissible pair they are paper, FR 2.3, no reader"): (K1), (K2), (K3), (K5), the tag
  schedule, disjoint cells, (U) are now Lean for the abstract pair (`fwf`, `wfReg`, `formal_U`);
  Lemma N and (G4) are not.
* `formal_run.md` 2.3, "Derived from (A1)–(A5)" (l. 203–218): the same pointers; "guards of one clock
  are disjoint ((A4), (A5), `A a_0^{p−1} > 2G+2`)" is proved from `A > 2G + 2`, `p > 1`, `a_k ≥ 1`.
* `state_of_proof.md` §7 item 1 and `PP_log.md`: the register part of (I1) (geometry of `Adm`) is Lean.
* `numerics` (nested cores): by `control_scale` a core inside the guard of a younger core has
  `A t_P^p < G t_Q`; since `A > 32 G / (1 − 1/q_-)` (`A_cond`, `C_p > 8`), guards of births at
  successive clocks are never nested unless `q_+ > 32`. A run that is to exercise the second
  alternative of (G3) (i) needs clocks with `a_{k'} > (A/G) a_k^p`.
-/

set_option autoImplicit false

namespace I1Geom

open PP

/-- A birth record `(k, C, B, S)` (`formal_run.md` Definition 2.1): **upstream's** `PX.FH.BirthRec`
(rebase R1: the round's records are the maintainer's, field for field; `DecidableEq` is his). -/
abbrev BirthRec := PX.FH.BirthRec

/-- The register at clock `0`: no stored cell (every site of `ℤ` is a singleton cell), no core. -/
def reg0 : Reg := ⟨[], [], [], []⟩

/-- Commit one record (`formal_run.md` Definition 2.3: `commitOne` on cells and cores). -/
noncomputable def commitRec (par : RegParams) (R : Reg) (β : BirthRec) : Reg :=
  R.commitOne (par.cfg β.k) β.C β.B β.S

/-- The formal register at the start of clock `k`: the records of clocks `< k`, in list order. -/
noncomputable def fReg (par : RegParams) (H : List BirthRec) (k : ℕ) : Reg :=
  (H.filter (fun β => decide (β.k < k))).foldl (commitRec par) reg0

/-- Definition 2.4 for one record, without (A3), with (A2) reduced to "a union of cells". -/
structure AdmRec (par : RegParams) (H : List BirthRec) (β : BirthRec) : Prop where
  /-- `C ⊆ B ⊆ S` (Definition 2.1). -/
  CB : β.C.Sub β.B
  BS : β.B.Sub β.S
  /-- (A1): `C` cuts no core. -/
  noCut : (fReg par H β.k).NoCut β.C
  /-- (A1): `B = Clos_k(C)`, at most `D_0 a_k` cells (no waiting object: closure steps only). -/
  clos : (fReg par H β.k).cand (par.cfg β.k) β.C = .ok β.B
  /-- (A2′): `S` is a union of cells of the register of clock `k`. -/
  guard : UnionOfCells (fReg par H β.k).cells β.S
  /-- (A4): two records of one clock are at gap `> A a_k^p`. -/
  apart : ∀ β' ∈ H, β' ≠ β → β'.k = β.k → (par.cfg β.k).sep (par.cfg β.k).a < β.B.gap β'.B
  /-- (A5): `|S| ≤ G a_k`. -/
  len : (β.S.len : ℝ) ≤ par.G * (par.cfg β.k).a

/-- An admissible history: clocks nondecreasing along the list, no repeated record, every record
admissible. -/
def Adm (par : RegParams) (H : List BirthRec) : Prop :=
  H.Pairwise (fun β β' => β.k ≤ β'.k) ∧ H.Nodup ∧ ∀ β ∈ H, AdmRec par H β

/-- The clauses of `WFReg` that concern cells and cores. -/
structure FWF (par : RegParams) (k : ℕ) (R : Reg) : Prop where
  k1 : R.K1 par
  k2 : R.K2
  k3 : R.K3 par
  k5 : R.K5 par k
  tag_sched : R.TagSched par k
  cells_disjoint : R.cells.Pairwise (fun c c' => ¬ c.Meets c')

/-! ## Auxiliary: one commit, and the fold of commits -/

/-- The core that a record creates: `(B, a_k, S)`. -/
noncomputable def coreOf (par : RegParams) (β : BirthRec) : Core := ⟨β.B, (par.cfg β.k).a, β.S⟩

theorem commitRec_cores (par : RegParams) (R : Reg) (β : BirthRec) :
    (commitRec par R β).cores =
      R.cores.filter (fun P => !decide (P.iv.Sub β.B)) ++ [coreOf par β] := rfl

theorem commitRec_cells (par : RegParams) (R : Reg) (β : BirthRec) :
    (commitRec par R β).cells = R.cells.filter (fun d => !decide (d.Sub β.S)) ++ [β.S] := rfl

theorem fold_waiting (par : RegParams) : ∀ (t : List BirthRec) (R : Reg), R.waiting = [] →
    (t.foldl (commitRec par) R).waiting = [] := by
  intro t
  induction t with
  | nil => intro R h; exact h
  | cons x t ih =>
    intro R h
    rw [List.foldl_cons]
    refine ih _ ?_
    show R.waiting.filter (fun w => decide (w.iv ≠ x.C)) = []
    rw [h]
    rfl

theorem fold_origins (par : RegParams) : ∀ (t : List BirthRec) (R : Reg), R.origins = [] →
    (t.foldl (commitRec par) R).origins = [] := by
  intro t
  induction t with
  | nil => intro R h; exact h
  | cons x t ih =>
    intro R h
    rw [List.foldl_cons]
    refine ih _ ?_
    show R.origins.map (fun o => if o.iv.Sub x.C then { o with live := false } else o) = []
    rw [h]
    rfl

/-- Where a core of a fold of commits comes from: it was there and no committed quantum interval
contains it, or it is the core of a committed record. -/
theorem mem_fold_cores (par : RegParams) : ∀ (t : List BirthRec) (R : Reg) (P : Core),
    P ∈ (t.foldl (commitRec par) R).cores →
      (P ∈ R.cores ∧ ∀ β ∈ t, ¬ P.iv.Sub β.B) ∨ ∃ β ∈ t, P = coreOf par β := by
  intro t
  induction t with
  | nil => intro R P h; exact Or.inl ⟨h, fun β hβ => absurd hβ List.not_mem_nil⟩
  | cons x t ih =>
    intro R P h
    rw [List.foldl_cons] at h
    rcases ih _ P h with ⟨h1, h2⟩ | ⟨β, hβ, hP⟩
    · rw [commitRec_cores, List.mem_append, List.mem_filter, List.mem_singleton] at h1
      rcases h1 with ⟨h3, h4⟩ | h3
      · left
        refine ⟨h3, ?_⟩
        intro β hβ
        rcases List.mem_cons.mp hβ with hβ | hβ
        · rw [hβ]
          simpa using h4
        · exact h2 β hβ
      · exact Or.inr ⟨x, List.mem_cons_self, h3⟩
    · exact Or.inr ⟨β, List.mem_cons_of_mem _ hβ, hP⟩

/-- Where a stored cell of a fold of commits comes from. -/
theorem mem_fold_cells (par : RegParams) : ∀ (t : List BirthRec) (R : Reg) (c : Iv),
    c ∈ (t.foldl (commitRec par) R).cells → c ∈ R.cells ∨ ∃ β ∈ t, c = β.S := by
  intro t
  induction t with
  | nil => intro R c h; exact Or.inl h
  | cons x t ih =>
    intro R c h
    rw [List.foldl_cons] at h
    rcases ih _ c h with h1 | ⟨β, hβ, hc⟩
    · rw [commitRec_cells, List.mem_append, List.mem_filter, List.mem_singleton] at h1
      rcases h1 with ⟨h3, _⟩ | h3
      · exact Or.inl h3
      · exact Or.inr ⟨x, List.mem_cons_self, h3⟩
    · exact Or.inr ⟨β, List.mem_cons_of_mem _ hβ, hc⟩

/-! ## Auxiliary: histories sorted by clock -/

/-- In a history sorted by clock, the records of clocks `< k'` are those of clocks `< k` followed
by those of clocks in `[k, k')`. -/
theorem filter_lt_split : ∀ (H : List BirthRec), H.Pairwise (fun β β' => β.k ≤ β'.k) →
    ∀ k k' : ℕ, k ≤ k' →
    H.filter (fun β => decide (β.k < k')) =
      H.filter (fun β => decide (β.k < k)) ++
        H.filter (fun β => decide (k ≤ β.k ∧ β.k < k')) := by
  intro H
  induction H with
  | nil => intro _ k k' _; rfl
  | cons x xs ih =>
    intro hs k k' hkk
    rw [List.pairwise_cons] at hs
    have ih' := ih hs.2 k k' hkk
    by_cases h1 : x.k < k
    · have e1 : (x :: xs).filter (fun β => decide (β.k < k')) =
          x :: xs.filter (fun β => decide (β.k < k')) :=
        List.filter_cons_of_pos (decide_eq_true (lt_of_lt_of_le h1 hkk))
      have e2 : (x :: xs).filter (fun β => decide (β.k < k)) =
          x :: xs.filter (fun β => decide (β.k < k)) :=
        List.filter_cons_of_pos (decide_eq_true h1)
      have e3 : (x :: xs).filter (fun β => decide (k ≤ β.k ∧ β.k < k')) =
          xs.filter (fun β => decide (k ≤ β.k ∧ β.k < k')) :=
        List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; omega)
      rw [e1, e2, e3, ih']
      rfl
    · by_cases h2 : x.k < k'
      · have hnil : xs.filter (fun β => decide (β.k < k)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          have := hs.1 y hy
          simp only [decide_eq_true_eq]
          omega
        have e1 : (x :: xs).filter (fun β => decide (β.k < k')) =
            x :: xs.filter (fun β => decide (β.k < k')) :=
          List.filter_cons_of_pos (decide_eq_true h2)
        have e2 : (x :: xs).filter (fun β => decide (β.k < k)) =
            xs.filter (fun β => decide (β.k < k)) :=
          List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; exact h1)
        have e3 : (x :: xs).filter (fun β => decide (k ≤ β.k ∧ β.k < k')) =
            x :: xs.filter (fun β => decide (k ≤ β.k ∧ β.k < k')) :=
          List.filter_cons_of_pos (decide_eq_true ⟨by omega, h2⟩)
        rw [e1, e2, e3, ih', hnil]
        rfl
      · have e1 : (x :: xs).filter (fun β => decide (β.k < k')) =
            xs.filter (fun β => decide (β.k < k')) :=
          List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; exact h2)
        have e2 : (x :: xs).filter (fun β => decide (β.k < k)) =
            xs.filter (fun β => decide (β.k < k)) :=
          List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; exact h1)
        have e3 : (x :: xs).filter (fun β => decide (k ≤ β.k ∧ β.k < k')) =
            xs.filter (fun β => decide (k ≤ β.k ∧ β.k < k')) :=
          List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; omega)
        rw [e1, e2, e3, ih']

/-- In a history sorted by clock, the records of clocks `< k` form a prefix. -/
theorem filter_prefix : ∀ (H : List BirthRec), H.Pairwise (fun β β' => β.k ≤ β'.k) →
    ∀ k : ℕ, H.filter (fun β => decide (β.k < k)) <+: H := by
  intro H
  induction H with
  | nil => intro _ k; exact List.nil_prefix
  | cons x xs ih =>
    intro hs k
    rw [List.pairwise_cons] at hs
    by_cases h1 : x.k < k
    · have e1 : (x :: xs).filter (fun β => decide (β.k < k)) =
          x :: xs.filter (fun β => decide (β.k < k)) :=
        List.filter_cons_of_pos (decide_eq_true h1)
      rw [e1, List.prefix_cons_inj]
      exact ih hs.2 k
    · have e1 : (x :: xs).filter (fun β => decide (β.k < k)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        simp only [decide_eq_true_eq]
        rcases List.mem_cons.mp hy with hy | hy
        · rw [hy]; exact h1
        · have := hs.1 y hy
          omega
      rw [e1]
      exact List.nil_prefix

/-- The formal register of a later clock is the fold of the records in between over the formal
register of an earlier clock. -/
theorem fReg_split {par : RegParams} {H : List BirthRec}
    (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) {k k' : ℕ} (hkk : k ≤ k') :
    fReg par H k' =
      (H.filter (fun β => decide (k ≤ β.k ∧ β.k < k'))).foldl (commitRec par) (fReg par H k) := by
  unfold fReg
  rw [filter_lt_split H hs k k' hkk, List.foldl_append]

/-- A core of the formal register of clock `k` is the core of a record of a clock `< k`. -/
theorem mem_fReg_cores {par : RegParams} {H : List BirthRec} {k : ℕ} {P : Core}
    (h : P ∈ (fReg par H k).cores) : ∃ β ∈ H, β.k < k ∧ P = coreOf par β := by
  rcases mem_fold_cores par _ reg0 P h with ⟨h1, _⟩ | ⟨β, hβ, hP⟩
  · exact absurd h1 List.not_mem_nil
  · rw [List.mem_filter] at hβ
    exact ⟨β, hβ.1, by simpa using hβ.2, hP⟩

theorem a_strictMono (par : RegParams) : StrictMono par.a :=
  strictMono_nat_of_lt_succ (A4d.a_lt_succ' par)

/-- The tag of a core of the formal register of clock `k` is a scale `par.a j`, `1 ≤ j ≤ k`. -/
theorem tag_fReg {par : RegParams} {H : List BirthRec} {k : ℕ} {P : Core}
    (h : P ∈ (fReg par H k).cores) : ∃ j, 1 ≤ j ∧ j ≤ k ∧ P.tag = par.a j := by
  obtain ⟨β, _, hk, hP⟩ := mem_fReg_cores h
  rw [hP]
  exact ⟨β.k + 1, by omega, by omega, rfl⟩

/-- **Persistence.** A core current at clock `k₂` whose tag is a scale of a clock before `k₁ ≤ k₂` was
current at clock `k₁`, and no record of a clock in `[k₁, k₂)` has a quantum interval containing it. -/
theorem core_back {par : RegParams} {H : List BirthRec}
    (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) {P : Core}
    (hP : P ∈ (fReg par H k₂).cores) {j : ℕ} (hj : j ≤ k₁) (htag : P.tag = par.a j) :
    P ∈ (fReg par H k₁).cores ∧ ∀ β ∈ H, k₁ ≤ β.k → β.k < k₂ → ¬ P.iv.Sub β.B := by
  rw [fReg_split hs h12] at hP
  rcases mem_fold_cores par _ _ P hP with ⟨h1, h2⟩ | ⟨β, hβ, hPβ⟩
  · refine ⟨h1, fun β hβ hk1 hk2 => h2 β ?_⟩
    rw [List.mem_filter]
    exact ⟨hβ, decide_eq_true ⟨hk1, hk2⟩⟩
  · exfalso
    rw [List.mem_filter] at hβ
    have hk : k₁ ≤ β.k ∧ β.k < k₂ := by simpa using hβ.2
    rw [hPβ] at htag
    have h3 : par.a (β.k + 1) = par.a j := htag
    have := (a_strictMono par).injective h3
    omega

/-! ## Auxiliary: interval arithmetic -/

theorem meets_of_sub_of_meets {I J K : Iv} (h1 : I.Sub J) (h2 : I.Meets K) : J.Meets K := by
  unfold Iv.Sub at h1
  unfold Iv.Meets at h2 ⊢
  omega

/-- `B ⊆ S` and `|S| ≤ g`: `S` lies in the box `B ± g`. -/
theorem box_of_len {B S : Iv} {g : ℝ} (hBS : B.Sub S) (hlen : (S.len : ℝ) ≤ g) :
    (B.lo : ℝ) - g ≤ S.lo ∧ (S.hi : ℝ) ≤ B.hi + g := by
  have h1 := A4d.len_cast S
  have h2 : (S.lo : ℝ) ≤ B.lo := by exact_mod_cast hBS.1
  have h3 : (B.hi : ℝ) ≤ S.hi := by exact_mod_cast hBS.2
  have h4 : (B.lo : ℝ) ≤ B.hi := by exact_mod_cast B.le
  constructor <;> linarith

/-- `2 G a_k ≤ ⌊A a_k^p⌋ + 1` (from `A > 2G + 2`, `p > 1`, `a_k ≥ 1`). -/
theorem two_G_le_sep (par : RegParams) (k : ℕ) :
    2 * (par.G * ((par.cfg k).a : ℝ)) ≤ ((par.cfg k).sep (par.cfg k).a : ℝ) + 1 := by
  have ha1 : 1 ≤ par.a (k + 1) := par.a_pos (k + 1)
  have hb := A4d.sep_big par k (par.a (k + 1)) ha1
  have ha1' : (1 : ℝ) ≤ par.a (k + 1) := by exact_mod_cast ha1
  have : (par.cfg k).a = par.a (k + 1) := rfl
  rw [this]
  linarith [hb.1, hb.2]

/-- (A4) and (A5): two quantum intervals at gap `> A a_k^p` with guards of length `≤ G a_k` have
disjoint guards. -/
theorem guards_apart_of {par : RegParams} {k : ℕ} {B B' S S' : Iv}
    (hBS : B.Sub S) (hBS' : B'.Sub S')
    (hlen : (S.len : ℝ) ≤ par.G * (par.cfg k).a) (hlen' : (S'.len : ℝ) ≤ par.G * (par.cfg k).a)
    (hgap : (par.cfg k).sep (par.cfg k).a < B.gap B') : ¬ S.Meets S' :=
  A4d.guards_apart B B' S S' (par.G * (par.cfg k).a) ((par.cfg k).sep (par.cfg k).a)
    (box_of_len hBS hlen) (box_of_len hBS' hlen') (by omega) (two_G_le_sep par k)

/-! ## Auxiliary: the invariant of the formal register -/

/-- The clock-free clauses kept along the commits: (K1), (K2), (K3), disjoint stored cells, and
"the frozen guard of a current core lies in a stored cell" (cells only coarsen). -/
structure Inv (par : RegParams) (R : Reg) : Prop where
  k1 : R.K1 par
  k2 : R.K2
  k3 : R.K3 par
  cells_disjoint : R.cells.Pairwise (fun c c' => ¬ c.Meets c')
  gc : ∀ P ∈ R.cores, ∃ c ∈ R.cells, P.guard.Sub c

theorem inv_reg0 (par : RegParams) : Inv par reg0 :=
  ⟨List.Pairwise.nil,
    ⟨fun _ hP => absurd hP List.not_mem_nil, fun _ hc => absurd hc List.not_mem_nil⟩,
    fun _ hP => absurd hP List.not_mem_nil, List.Pairwise.nil,
    fun _ hP => absurd hP List.not_mem_nil⟩

/-- **One commit keeps the invariant.** `Rk` is the register of the start of the clock (where the
closure and the guard of the record were computed), `Rm` the register after the earlier records of
the same clock: a core or a cell of `Rm` is one of `Rk`, or belongs to a record of the same clock,
which is far ((A4)) and whose guard is disjoint from `S`. -/
theorem inv_commit (par : RegParams) (k : ℕ) (Rk Rm : Reg) (C B S : Iv)
    (hI : Inv par Rm)
    (hcore : ∀ P ∈ Rm.cores, P ∈ Rk.cores ∨
      (P.tag = (par.cfg k).a ∧ (par.cfg k).sep (par.cfg k).a < B.gap P.iv ∧ ¬ S.Meets P.guard))
    (hcell : ∀ c ∈ Rm.cells, c ∈ Rk.cells ∨ ¬ S.Meets c)
    (htag : ∀ P ∈ Rm.cores, 1 ≤ P.tag ∧ P.tag ≤ (par.cfg k).a)
    (hBS : B.Sub S)
    (hfar : ∀ P ∈ Rk.cores, ¬ P.iv.Sub B → (par.cfg k).sep P.tag < B.gap P.iv)
    (hguard : UnionOfCells Rk.cells S)
    (hlen : (S.len : ℝ) ≤ par.G * (par.cfg k).a) :
    Inv par (Rm.commitOne (par.cfg k) C B S) := by
  have hU : ∀ c ∈ Rm.cells, c.Meets S → c.Sub S := by
    intro c hc hm
    rcases hcell c hc with h | h
    · exact hguard c h hm
    · exact absurd (A2.meets_symm hm) h
  have hmemC : ∀ Q : Core, Q ∈ (Rm.commitOne (par.cfg k) C B S).cores ↔
      (Q ∈ Rm.cores ∧ ¬ Q.iv.Sub B) ∨ Q = ⟨B, (par.cfg k).a, S⟩ := by
    intro Q
    show Q ∈ Rm.cores.filter (fun P => !decide (P.iv.Sub B)) ++ [⟨B, (par.cfg k).a, S⟩] ↔ _
    simp only [List.mem_append, List.mem_filter, List.mem_singleton, Bool.not_eq_true',
      decide_eq_false_iff_not]
  have hmemD : ∀ d : Iv, d ∈ (Rm.commitOne (par.cfg k) C B S).cells ↔
      (d ∈ Rm.cells ∧ ¬ d.Sub S) ∨ d = S := by
    intro d
    show d ∈ Rm.cells.filter (fun d => !decide (d.Sub S)) ++ [S] ↔ _
    simp only [List.mem_append, List.mem_filter, List.mem_singleton, Bool.not_eq_true',
      decide_eq_false_iff_not]
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · -- (K1): old against old; old against new by the closure or (A4)
    show ((Rm.cores.filter (fun P => !decide (P.iv.Sub B))) ++
      [(⟨B, (par.cfg k).a, S⟩ : Core)]).Pairwise _
    rw [List.pairwise_append]
    refine ⟨List.Pairwise.sublist List.filter_sublist hI.k1, List.pairwise_singleton _ _, ?_⟩
    intro X hX Y hY
    rw [List.mem_singleton] at hY
    rw [hY]
    rw [List.mem_filter] at hX
    have hns : ¬ X.iv.Sub B := by simpa using hX.2
    show par.A * ((min X.tag (par.cfg k).a : ℕ) : ℝ) ^ par.p < ((X.iv.gap B : ℕ) : ℝ)
    rw [A4a.gap_comm X.iv B]
    rcases hcore X hX.1 with h | ⟨h1, h2, _⟩
    · exact A4c.k1_of_sep par k X.tag (par.cfg k).a _ (hfar X h hns)
    · rw [h1]
      exact A4c.k1_of_sep par k (par.cfg k).a (par.cfg k).a _ h2
  · -- (K2), first half: every core lies in a stored cell
    intro P hP
    rw [hmemC] at hP
    rcases hP with ⟨hP, _⟩ | hP
    · obtain ⟨d, hd, hsub⟩ := hI.k2.1 P hP
      by_cases hdS : d.Sub S
      · exact ⟨S, (hmemD S).2 (Or.inr rfl), A2.sub_trans hsub hdS⟩
      · exact ⟨d, (hmemD d).2 (Or.inl ⟨hd, hdS⟩), hsub⟩
    · rw [hP]
      exact ⟨S, (hmemD S).2 (Or.inr rfl), hBS⟩
  · -- (K2), second half: every stored cell is the guard of exactly one core, of largest tag
    intro c hc
    rw [hmemD] at hc
    rcases hc with ⟨hc, hnS⟩ | hcS
    · obtain ⟨P0, hP0, hg0, hmax, huniq⟩ := hI.k2.2 c hc
      have hP0sub : P0.iv.Sub c := by rw [← hg0]; exact (hI.k3 P0 hP0).1
      have hsurv : ¬ P0.iv.Sub B := fun hs =>
        hnS (hU c hc (A4d.meets_of_common hP0sub (A2.sub_trans hs hBS)))
      refine ⟨P0, (hmemC P0).2 (Or.inl ⟨hP0, hsurv⟩), hg0, ?_, ?_⟩
      · intro Q hQ hQs
        rw [hmemC] at hQ
        rcases hQ with ⟨hQ, _⟩ | hQ
        · exact hmax Q hQ hQs
        · rw [hQ] at hQs
          exact absurd (hU c hc (A4d.meets_of_common hQs hBS)) hnS
      · intro Q hQ hQg
        rw [hmemC] at hQ
        rcases hQ with ⟨hQ, _⟩ | hQ
        · exact huniq Q hQ hQg
        · rw [hQ] at hQg
          have hSc : S = c := hQg
          exact absurd (by rw [← hSc]; exact ⟨le_rfl, le_rfl⟩) hnS
    · rw [hcS]
      refine ⟨⟨B, (par.cfg k).a, S⟩, (hmemC _).2 (Or.inr rfl), rfl, ?_, ?_⟩
      · intro Q hQ _
        rw [hmemC] at hQ
        rcases hQ with ⟨hQ, _⟩ | hQ
        · exact (htag Q hQ).2
        · rw [hQ]
      · intro Q hQ hQg
        rw [hmemC] at hQ
        rcases hQ with ⟨hQ, hQns⟩ | hQ
        · exfalso
          rcases hcore Q hQ with h | ⟨_, _, h⟩
          · obtain ⟨hK1, hK2⟩ := hI.k3 Q hQ
            rw [hQg] at hK1 hK2
            have ht := (htag Q hQ).1
            have hlt := hfar Q h hQns
            have hgl : B.gap Q.iv ≤ S.len := A4d.gap_le_len hBS hK1
            have hlt' : (((par.cfg k).sep Q.tag : ℕ) : ℝ) + 1 ≤ (B.gap Q.iv : ℝ) := by
              exact_mod_cast hlt
            have hgl' : (B.gap Q.iv : ℝ) ≤ S.len := by exact_mod_cast hgl
            have hb := A4d.sep_big par k Q.tag ht
            have ht' : (1 : ℝ) ≤ Q.tag := by exact_mod_cast ht
            have hG := A5Constants.G_pos par
            have hGt : 0 ≤ par.G * (Q.tag : ℝ) := mul_nonneg hG.le (by linarith)
            linarith [hb.1, hb.2]
          · exact h (by rw [hQg]; exact A4d.meets_refl S)
        · exact hQ
  · -- (K3)
    intro P hP
    rw [hmemC] at hP
    rcases hP with ⟨hP, _⟩ | hP
    · exact hI.k3 P hP
    · rw [hP]
      exact ⟨hBS, hlen⟩
  · -- disjoint stored cells
    show (Rm.cells.filter (fun d => !decide (d.Sub S)) ++ [S]).Pairwise _
    rw [List.pairwise_append]
    refine ⟨List.Pairwise.sublist List.filter_sublist hI.cells_disjoint,
      List.pairwise_singleton _ _, ?_⟩
    intro d hd S' hS' hm
    rw [List.mem_singleton] at hS'
    rw [hS'] at hm
    rw [List.mem_filter] at hd
    exact (by simpa using hd.2 : ¬ d.Sub S) (hU d hd.1 hm)
  · -- the guard of a core lies in a stored cell
    intro P hP
    rw [hmemC] at hP
    rcases hP with ⟨hP, _⟩ | hP
    · obtain ⟨d, hd, hsub⟩ := hI.gc P hP
      by_cases hdS : d.Sub S
      · exact ⟨S, (hmemD S).2 (Or.inr rfl), A2.sub_trans hsub hdS⟩
      · exact ⟨d, (hmemD d).2 (Or.inl ⟨hd, hdS⟩), hsub⟩
    · rw [hP]
      exact ⟨S, (hmemD S).2 (Or.inr rfl), ⟨le_rfl, le_rfl⟩⟩

/-- For a record `β` at the end of a prefix `l ++ [β]` of a sorted history without repetition: the
register after `l` is the formal register of the clock of `β` followed by the earlier records of
that clock. -/
theorem prefix_data {par : RegParams} {H : List BirthRec}
    (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (hn : H.Nodup) {l : List BirthRec} {β : BirthRec}
    (h : l ++ [β] <+: H) :
    ∃ t : List BirthRec,
      l.foldl (commitRec par) reg0 = t.foldl (commitRec par) (fReg par H β.k) ∧
      ∀ β' ∈ t, β' ∈ H ∧ β' ≠ β ∧ β'.k = β.k := by
  obtain ⟨suf, rfl⟩ := h
  have e : l ++ [β] ++ suf = l ++ β :: suf := by simp
  rw [e] at hs hn ⊢
  rw [List.pairwise_append] at hs
  obtain ⟨hl, hr, hlr⟩ := hs
  rw [List.pairwise_cons] at hr
  have hge : ∀ x ∈ l, x.k ≤ β.k := fun x hx => hlr x hx β List.mem_cons_self
  refine ⟨l.filter (fun x => decide (β.k ≤ x.k ∧ x.k < β.k + 1)), ?_, ?_⟩
  · have e1 : (l ++ β :: suf).filter (fun x => decide (x.k < β.k)) =
        l.filter (fun x => decide (x.k < β.k)) := by
      rw [List.filter_append]
      have : (β :: suf).filter (fun x => decide (x.k < β.k)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        simp only [decide_eq_true_eq, not_lt]
        rcases List.mem_cons.mp hy with hy | hy
        · rw [hy]
        · exact hr.1 y hy
      rw [this, List.append_nil]
    have e2 : l.filter (fun x => decide (x.k < β.k + 1)) = l := by
      rw [List.filter_eq_self]
      intro x hx
      have := hge x hx
      simp only [decide_eq_true_eq]
      omega
    have e3 := filter_lt_split l hl β.k (β.k + 1) (Nat.le_succ _)
    rw [e2] at e3
    unfold fReg
    rw [e1, ← List.foldl_append, ← e3]
  · intro β' hβ'
    rw [List.mem_filter] at hβ'
    obtain ⟨h1, h2⟩ := hβ'
    simp only [decide_eq_true_eq] at h2
    refine ⟨List.mem_append_left _ h1, ?_, by omega⟩
    intro hne
    rw [List.nodup_append] at hn
    exact hn.2.2 β' h1 β List.mem_cons_self hne

/-- The invariant holds after every prefix of an admissible history. -/
theorem inv_prefix {par : RegParams} {H : List BirthRec} (hH : Adm par H) :
    ∀ l : List BirthRec, l <+: H → Inv par (l.foldl (commitRec par) reg0) := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _; exact inv_reg0 par
  | append_singleton l β ih =>
    intro h
    have hl : l <+: H := (List.prefix_append l [β]).trans h
    have hβ : β ∈ H := h.subset (by simp)
    obtain ⟨t, ht, htm⟩ := prefix_data (par := par) hH.1 hH.2.1 h
    have hA := hH.2.2 β hβ
    have hI := ih hl
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ht] at hI ⊢
    have hsame : ∀ β' ∈ t, (par.cfg β.k).sep (par.cfg β.k).a < β.B.gap β'.B ∧
        ¬ β.S.Meets β'.S := by
      intro β' hβ'
      obtain ⟨h1, h2, h3⟩ := htm β' hβ'
      have hA' := hH.2.2 β' h1
      have hl' : (β'.S.len : ℝ) ≤ par.G * (par.cfg β.k).a := by rw [← h3]; exact hA'.len
      exact ⟨hA.apart β' h1 h2 h3, guards_apart_of hA.BS hA'.BS hA.len hl' (hA.apart β' h1 h2 h3)⟩
    refine inv_commit par β.k (fReg par H β.k) _ β.C β.B β.S hI ?_ ?_ ?_ hA.BS ?_ hA.guard hA.len
    · intro P hP
      rcases mem_fold_cores par t _ P hP with ⟨h1, _⟩ | ⟨β', hβ', hPβ⟩
      · exact Or.inl h1
      · right
        rw [hPβ]
        refine ⟨?_, (hsame β' hβ').1, (hsame β' hβ').2⟩
        show (par.cfg β'.k).a = (par.cfg β.k).a
        rw [(htm β' hβ').2.2]
    · intro c hc
      rcases mem_fold_cells par t _ c hc with h1 | ⟨β', hβ', hcβ⟩
      · exact Or.inl h1
      · right
        rw [hcβ]
        exact (hsame β' hβ').2
    · intro P hP
      rcases mem_fold_cores par t _ P hP with ⟨h1, _⟩ | ⟨β', hβ', hPβ⟩
      · obtain ⟨j, _, hj2, hj⟩ := tag_fReg h1
        rw [hj]
        exact ⟨par.a_pos j, (a_strictMono par).monotone (show j ≤ β.k + 1 by omega)⟩
      · rw [hPβ]
        show 1 ≤ (par.cfg β'.k).a ∧ (par.cfg β'.k).a ≤ (par.cfg β.k).a
        rw [(htm β' hβ').2.2]
        exact ⟨par.a_pos _, le_rfl⟩
    · exact (A4c.cand_far _ _ β.C β.B hA.clos).2

/-- The invariant holds for the formal register of every clock. -/
theorem inv_fReg {par : RegParams} {H : List BirthRec} (hH : Adm par H) (k : ℕ) :
    Inv par (fReg par H k) :=
  inv_prefix hH _ (filter_prefix H hH.1 k)

/-! ## The statements -/

theorem fReg_waiting (par : RegParams) (H : List BirthRec) (k : ℕ) :
    (fReg par H k).waiting = [] :=
  fold_waiting par _ reg0 rfl

theorem fReg_origins (par : RegParams) (H : List BirthRec) (k : ℕ) :
    (fReg par H k).origins = [] :=
  fold_origins par _ reg0 rfl

/-- **The formal register is upstream's** (rebase R1): on `(cells, cores)` it is `PX.FH.fReg` with the
tag schedule `FPar.ofReg par` (`a k = par.a (k+1)`); the other two fields are empty (`fReg_waiting`,
`fReg_origins`), so `fReg par H k = (PX.FH.fReg (FPar.ofReg par).a H k).toReg` (`fReg_eq_toReg`). -/
theorem fReg_eq_FH (par : RegParams) (H : List BirthRec) (k : ℕ) :
    PX.FH.Reg.cc (fReg par H k) = PX.FH.fReg (PX.FH.FPar.ofReg par).a H k := by
  unfold fReg PX.FH.fReg PX.FH.fRegFrom PX.FH.applyRecs PX.FH.Hist.before
  have key : ∀ (l : List BirthRec) (R : Reg),
      PX.FH.Reg.cc (l.foldl (commitRec par) R) =
        l.foldl (fun x r => PX.FH.commitCC ((PX.FH.FPar.ofReg par).a r.k) x r.B r.S)
          (PX.FH.Reg.cc R) := by
    intro l
    induction l with
    | nil => intro R; rfl
    | cons r l ih =>
      intro R
      rw [List.foldl_cons, List.foldl_cons, ih]
      rfl
  exact key _ reg0

/-- The same as an equality of registers. -/
theorem fReg_eq_toReg (par : RegParams) (H : List BirthRec) (k : ℕ) :
    fReg par H k = (PX.FH.fReg (PX.FH.FPar.ofReg par).a H k).toReg := by
  rw [← fReg_eq_FH]
  have hw := fReg_waiting par H k
  have ho := fReg_origins par H k
  cases hR : fReg par H k with
  | mk w co ce og =>
    rw [hR] at hw ho
    simp only at hw ho
    subst hw ho
    rfl

/-- The formal Theorem K: the formal register of an admissible history is well formed at every
clock. -/
theorem fwf {par : RegParams} {H : List BirthRec} (hH : Adm par H) (k : ℕ) :
    FWF par k (fReg par H k) := by
  have hI := inv_fReg hH k
  refine ⟨hI.k1, hI.k2, hI.k3, ?_, ?_, hI.cells_disjoint⟩
  · intro P hP
    obtain ⟨j, _, hj2, hj⟩ := tag_fReg hP
    rw [hj]
    exact (a_strictMono par).monotone hj2
  · intro P hP
    exact tag_fReg hP

/-- The formal register is a well-formed register of the step (`PP.WFReg`): the clauses about
waiting objects and origins hold because there are none. So every theorem of the register files
`PPA*` applies to it. -/
theorem wfReg {par : RegParams} {H : List BirthRec} (hH : Adm par H) (k : ℕ) :
    WFReg par k (fReg par H k) := by
  have h := fwf hH k
  have hw := fReg_waiting par H k
  have ho := fReg_origins par H k
  refine ⟨h.k1, h.k2, h.k3, ?_, h.k5, h.tag_sched, ?_, ?_, h.cells_disjoint, ?_⟩
  · intro w hw'
    rw [hw] at hw'
    exact absurd hw' List.not_mem_nil
  · intro w hw'
    rw [hw] at hw'
    exact absurd hw' List.not_mem_nil
  · rw [hw]
    exact List.Pairwise.nil
  · intro o ho'
    rw [ho] at ho'
    exact absurd ho' List.not_mem_nil

/-- (U) of `rule_spec.md` 3.a.3 for every admissible history (`PP.A3_U` through `wfReg`): in the
formal register of clock `k`, a union of cells has length `≤ (4/3)(#cells + G a_k / q_-)`. -/
theorem formal_U {par : RegParams} {H : List BirthRec} (hH : Adm par H) (k : ℕ) (I : Iv)
    (hI : UnionOfCells (fReg par H k).cells I) :
    (I.len : ℝ) ≤
      4 / 3 * ((qcount (fReg par H k).cells I : ℝ) + par.G * par.a (k + 1) / par.qm) :=
  A3_U par k _ (wfReg hH k) I hI

/-- (G1) Current cores are pairwise disjoint. -/
theorem cores_disjoint {par : RegParams} {H : List BirthRec} (hH : Adm par H) (k : ℕ) :
    (fReg par H k).cores.Pairwise (fun P Q => ¬ P.iv.Meets Q.iv) := by
  have hA := A2.A_nonneg par
  refine List.Pairwise.imp ?_ (fwf hH k).k1
  intro X Y hXY hm
  rw [A2.gap_eq_zero_of_meets hm] at hXY
  have : 0 ≤ par.A * ((min X.tag Y.tag : ℕ) : ℝ) ^ par.p :=
    mul_nonneg hA (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  simp only [Nat.cast_zero] at hXY
  linarith

/-- (G1) `B` is a union of units (current cores and free sites) of the register of its clock. -/
theorem unionOfUnits {par : RegParams} {H : List BirthRec} (hH : Adm par H) {β : BirthRec}
    (hβ : β ∈ H) : (fReg par H β.k).UnionOfUnits β.B := by
  have h := fwf hH β.k
  have hcore : ∀ P ∈ (fReg par H β.k).cores, (fReg par H β.k).NoCut P.iv :=
    fun P hP => A2_core_noCut par _ h.k1 P hP
  exact (A2_noCut_iff_unionOfUnits _ β.B).mp
    ((A2.cand_spec (par.cfg β.k) _ hcore h.k2 h.cells_disjoint β.C).1 β.B (hH.2.2 β hβ).clos)

/-- (G1) Two records of one clock have disjoint guards. -/
theorem guards_disjoint {par : RegParams} {H : List BirthRec} (hH : Adm par H) {β β' : BirthRec}
    (hβ : β ∈ H) (hβ' : β' ∈ H) (hne : β ≠ β') (hk : β.k = β'.k) : ¬ β.S.Meets β'.S := by
  have hA := hH.2.2 β hβ
  have hA' := hH.2.2 β' hβ'
  have hl' : (β'.S.len : ℝ) ≤ par.G * (par.cfg β.k).a := by rw [hk]; exact hA'.len
  exact guards_apart_of hA.BS hA'.BS hA.len hl' (hA.apart β' hβ' (Ne.symm hne) hk.symm)

/-- (G1), as `i1_bounds.md` uses it ("`S_P` lies in one cell"): the frozen guard of a current core
lies in a stored cell of the register (cells only coarsen). -/
theorem guard_in_cell {par : RegParams} {H : List BirthRec} (hH : Adm par H) (k : ℕ) :
    ∀ P ∈ (fReg par H k).cores, ∃ c ∈ (fReg par H k).cells, P.guard.Sub c :=
  (inv_fReg hH k).gc

/-- (G2) (A2b for `Adm`): a current core whose frozen guard meets `B` lies in `B`. -/
theorem core_of_guard_meets {par : RegParams} {H : List BirthRec} (hH : Adm par H) {β : BirthRec}
    (hβ : β ∈ H) : ∀ P ∈ (fReg par H β.k).cores, P.guard.Meets β.B → P.iv.Sub β.B :=
  A2b.core_of_guard_meets par β.k _ (wfReg hH β.k) β.C β.B (hH.2.2 β hβ).clos

/-- (G3) (i): two current guards are disjoint, or the core with the smaller tag is strictly older
and its guard lies in the other guard, off the other quantum interval. -/
theorem guards_nested {par : RegParams} {H : List BirthRec} (hH : Adm par H) (k : ℕ) :
    ∀ P ∈ (fReg par H k).cores, ∀ Q ∈ (fReg par H k).cores, P ≠ Q → P.tag ≤ Q.tag →
      ¬ P.guard.Meets Q.guard ∨ (P.tag < Q.tag ∧ P.guard.Sub Q.guard ∧ ¬ P.guard.Meets Q.iv) := by
  intro P hP Q hQ hne htag
  obtain ⟨βP, hβP, _, hPe⟩ := mem_fReg_cores hP
  obtain ⟨βQ, hβQ, hkQ, hQe⟩ := mem_fReg_cores hQ
  have hle : βP.k ≤ βQ.k := by
    rw [hPe, hQe] at htag
    have h1 : par.a (βP.k + 1) ≤ par.a (βQ.k + 1) := htag
    have := (a_strictMono par).le_iff_le.mp h1
    omega
  rcases Nat.eq_or_lt_of_le hle with heq | hlt
  · left
    rw [hPe, hQe]
    exact guards_disjoint hH hβP hβQ (fun e => hne (by rw [hPe, hQe, e])) heq
  · by_cases hm : P.guard.Meets Q.guard
    · right
      obtain ⟨hPk, hns⟩ := core_back hH.1 (Nat.le_of_lt hkQ) hP (j := βP.k + 1) (by omega)
        (by rw [hPe]; rfl)
      have hnsQ : ¬ P.iv.Sub βQ.B := hns βQ hβQ le_rfl hkQ
      refine ⟨?_, ?_, ?_⟩
      · rw [hPe, hQe]
        exact (a_strictMono par) (show βP.k + 1 < βQ.k + 1 by omega)
      · obtain ⟨c, hc, hsub⟩ := (inv_fReg hH βQ.k).gc P hPk
        rw [hQe] at hm ⊢
        exact A2.sub_trans hsub ((hH.2.2 βQ hβQ).guard c hc (meets_of_sub_of_meets hsub hm))
      · intro hm2
        rw [hQe] at hm2
        exact hnsQ (core_of_guard_meets hH hβQ P hPk hm2)
    · exact Or.inl hm

/-- (G3) (ii), closure under controls: a current core inside the guard of another current core is
strictly older, and its own guard lies in that guard, off the quantum interval. -/
theorem inside_guard {par : RegParams} {H : List BirthRec} (hH : Adm par H) (k : ℕ) {P Q : Core}
    (hP : P ∈ (fReg par H k).cores) (hQ : Q ∈ (fReg par H k).cores) (hne : P ≠ Q)
    (hsub : P.iv.Sub Q.guard) : P.tag < Q.tag ∧ P.guard.Sub Q.guard ∧ ¬ P.guard.Meets Q.iv := by
  have hmeet : P.guard.Meets Q.guard := A4d.meets_of_common ((fwf hH k).k3 P hP).1 hsub
  rcases le_total P.tag Q.tag with h | h
  · rcases guards_nested hH k P hP Q hQ hne h with h1 | h1
    · exact absurd hmeet h1
    · exact h1
  · rcases guards_nested hH k Q hQ P hP (Ne.symm hne) h with h1 | ⟨_, _, h3⟩
    · exact absurd (A2.meets_symm hmeet) h1
    · exact absurd (A2.meets_symm (A4d.sub_meets hsub)) h3

/-- A control is much older than its principal: a current core `P` inside the guard of another
current core `Q` has `A t_P^p < G t_Q` ((K1) for the pair, and `K_P, K_Q ⊆ S_Q`, `|S_Q| ≤ G t_Q`). -/
theorem control_scale {par : RegParams} {H : List BirthRec} (hH : Adm par H) (k : ℕ) {P Q : Core}
    (hP : P ∈ (fReg par H k).cores) (hQ : Q ∈ (fReg par H k).cores) (hne : P ≠ Q)
    (hsub : P.iv.Sub Q.guard) : par.A * (P.tag : ℝ) ^ par.p < par.G * Q.tag := by
  have h := fwf hH k
  obtain ⟨hlt, _, _⟩ := inside_guard hH k hP hQ hne hsub
  obtain ⟨hQs, hQl⟩ := h.k3 Q hQ
  have hgap : (P.iv.gap Q.iv : ℝ) ≤ Q.guard.len := by exact_mod_cast A4d.gap_le_len hsub hQs
  have hsymm : Std.Symm (fun X Y : Core =>
      par.A * ((min X.tag Y.tag : ℕ) : ℝ) ^ par.p < (X.iv.gap Y.iv : ℝ)) :=
    ⟨fun X Y hXY => by rw [min_comm, A4a.gap_comm]; exact hXY⟩
  have hk1 : (fReg par H k).cores.Pairwise (fun X Y : Core =>
      par.A * ((min X.tag Y.tag : ℕ) : ℝ) ^ par.p < (X.iv.gap Y.iv : ℝ)) := h.k1
  have h1 := hk1.forall hP hQ hne
  rw [Nat.min_eq_left hlt.le] at h1
  linarith

/-! ## Non-vacuity: evaluating the closure, and one birth -/

/-- With no waiting object, a `B` of at most `span` cells such that every core lies in `B` or is
farther from it than its separation is returned by the closure loop as it is (whatever the fuel). -/
theorem closureLoop_ok (c : StepCfg) (R : Reg) (B0 B : Iv) (f : ℕ) (ll lr : Option Core)
    (hspan : qcount R.cells B ≤ c.span)
    (hcl : ∀ P ∈ R.cores, P.iv.Sub B ∨ c.sep P.tag < B.gap P.iv) :
    R.closureLoop c [] B0 f B ll lr = .ok B := by
  have hno : ∀ P : Core, Reg.firstCore (R.cores.filter (fun P => !decide (P.iv.Sub B) &&
      decide (B.gap P.iv ≤ c.sep P.tag))) = some P → False := by
    intro P hP
    have h := A2.firstCore_mem hP
    rw [List.mem_filter] at h
    obtain ⟨h1, h2⟩ := h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at h2
    rcases hcl P h1 with h3 | h3
    · exact h2.1 h3
    · omega
  cases f
  all_goals
    unfold Reg.closureLoop
    split
    · rename_i u hu
      simp at hu
    · split
      · rename_i h
        exfalso
        omega
      · split
        · rename_i P hP
          exact (hno P hP).elim
        · split
          · rename_i u hu
            simp at hu
          · rfl

/-- (A1) evaluated: in a register without waiting object, if the collar of `C` has at most `span`
cells and every core lies in it or is farther from it than its separation, then `Clos(C)` is the
collar. -/
theorem cand_collar (c : StepCfg) (R : Reg) (C : Iv) (hw : R.waiting = [])
    (hspan : qcount R.cells (preimage R.cells C c.collar) ≤ c.span)
    (hcl : ∀ P ∈ R.cores, P.iv.Sub (preimage R.cells C c.collar) ∨
      c.sep P.tag < (preimage R.cells C c.collar).gap P.iv) :
    R.cand c C = .ok (preimage R.cells C c.collar) := by
  unfold Reg.cand
  dsimp only
  rw [hw]
  exact closureLoop_ok c R _ _ _ none none hspan hcl

/-- An interval meets at most as many cells as it has sites. -/
theorem qcount_le_len (cells : List Iv) (I : Iv) : qcount cells I ≤ I.len := by
  unfold qcount qcountZ Iv.len
  have hs : 0 ≤ (cells.map (fun c => if 0 < min c.hi I.hi - max c.lo I.lo + 1 then
      min c.hi I.hi - max c.lo I.lo else 0)).sum := by
    apply List.sum_nonneg
    intro y hy
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hy
    split_ifs <;> omega
  omega

theorem iterR_free (cells : List Iv) : ∀ (d : ℕ) (h : ℤ),
    (∀ c ∈ cells, h + d < c.lo ∨ c.hi ≤ h) → iterR cells d h = h + d := by
  intro d
  induction d with
  | zero => intro h _; simp [iterR]
  | succ d ih =>
    intro h hc
    have hstep : stepR cells h = h + 1 := by
      unfold stepR
      have hf : cells.find? (fun c => decide (c.lo ≤ h + 1 ∧ h + 1 ≤ c.hi)) = none := by
        rw [List.find?_eq_none]
        intro c hcm
        have := hc c hcm
        simp only [decide_eq_true_eq]
        omega
      rw [hf]
    show iterR cells d (stepR cells h) = _
    rw [hstep, ih (h + 1) (fun c hcm => by have := hc c hcm; omega)]
    omega

theorem iterL_free (cells : List Iv) : ∀ (d : ℕ) (l : ℤ),
    (∀ c ∈ cells, c.hi < l - d ∨ l ≤ c.lo) → iterL cells d l = l - d := by
  intro d
  induction d with
  | zero => intro l _; simp [iterL]
  | succ d ih =>
    intro l hc
    have hstep : stepL cells l = l - 1 := by
      unfold stepL
      have hf : cells.find? (fun c => decide (c.lo ≤ l - 1 ∧ l - 1 ≤ c.hi)) = none := by
        rw [List.find?_eq_none]
        intro c hcm
        have := hc c hcm
        simp only [decide_eq_true_eq]
        omega
      rw [hf]
    show iterL cells d (stepL cells l) = _
    rw [hstep, ih (l - 1) (fun c hcm => by have := hc c hcm; omega)]
    omega

/-- A union of cells is its own `snap`. -/
theorem snap_of_union {cells : List Iv} {I : Iv} (h : UnionOfCells cells I) :
    (snap cells I).lo = I.lo ∧ (snap cells I).hi = I.hi := by
  have hmem : ∀ c ∈ cells.filter (fun c => decide (c.Meets I)), c.Sub I := by
    intro c hc
    rw [List.mem_filter] at hc
    exact h c hc.1 (by simpa using hc.2)
  obtain ⟨_, L2⟩ := foldl_min_spec (cells.filter (fun c => decide (c.Meets I))) I.lo
  obtain ⟨_, H2⟩ := foldl_max_spec (cells.filter (fun c => decide (c.Meets I))) I.hi
  constructor
  · show (cells.filter (fun c => decide (c.Meets I))).foldl (fun m c => min m c.lo) I.lo = I.lo
    rcases L2 with h2 | ⟨c, hc, h2⟩
    · exact h2
    · have h3 := (hmem c hc).1
      have h4 := foldl_min_le (cells.filter (fun c => decide (c.Meets I))) I.lo
      omega
  · show (cells.filter (fun c => decide (c.Meets I))).foldl (fun m c => max m c.hi) I.hi = I.hi
    rcases H2 with h2 | ⟨c, hc, h2⟩
    · exact h2
    · have h3 := (hmem c hc).2
      have h4 := le_foldl_max (cells.filter (fun c => decide (c.Meets I))) I.hi
      omega

/-- The collar of radius `d` of a union of cells `I` with only free sites within `d` of it is
`[I.lo − d, I.hi + d]`. -/
theorem preimage_ends {cells : List Iv} {I : Iv} {d : ℕ} (hu : UnionOfCells cells I)
    (hL : ∀ c ∈ cells, c.hi < I.lo - d ∨ I.lo ≤ c.lo)
    (hR : ∀ c ∈ cells, I.hi + d < c.lo ∨ c.hi ≤ I.hi) :
    (preimage cells I d).lo = I.lo - d ∧ (preimage cells I d).hi = I.hi + d := by
  obtain ⟨h1, h2⟩ := snap_of_union hu
  constructor
  · show iterL cells d (snap cells I).lo = _
    rw [h1]
    exact iterL_free cells d I.lo hL
  · show iterR cells d (snap cells I).hi = _
    rw [h2]
    exact iterR_free cells d I.hi hR

/-- `2⌈K_0 a_k⌉ + 2 ≤ ⌊D_0 a_k⌋`: the collar of one site (`2⌈K_0 a_k⌉ + 1` sites) passes the span
test, with one cell to spare. -/
theorem collar_le_span (par : RegParams) (k : ℕ) :
    2 * (par.cfg k).collar + 2 ≤ (par.cfg k).span := by
  have ha : (1 : ℝ) ≤ par.a (k + 1) := by exact_mod_cast par.a_pos (k + 1)
  have hK := A5Constants.K0_pos par
  have hq := A5Constants.qp_pos par
  have hD := par.D0_gt
  have hc : ((par.cfg k).collar : ℝ) < par.K0 * par.a (k + 1) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hK.le (Nat.cast_nonneg _))
  have h1 : (1 + 2 * par.K0 + 2 * (par.qp + 3)) * (par.a (k + 1) : ℝ) ≤
      par.D0 * par.a (k + 1) := mul_le_mul_of_nonneg_right hD.le (by linarith)
  have h2 : 0 ≤ par.qp * (par.a (k + 1) : ℝ) := mul_nonneg hq.le (by linarith)
  show 2 * (par.cfg k).collar + 2 ≤ ⌊par.D0 * (par.a (k + 1) : ℝ)⌋₊
  apply Nat.le_floor
  push_cast
  linarith

theorem G_ge_D0_K0 (par : RegParams) : 2 * par.D0 ≤ par.G ∧ 4 * par.K0 + 14 ≤ par.G := by
  have hu := A5Constants.one_sub_inv_qm_pos par
  have hq := A5Constants.qp_pos par
  have hC := par.C0_eq
  have hC0 := A5Constants.C0_pos par
  have hD := par.D0_gt
  have hG := par.G_ge
  have hs : (sCells : ℝ) = 3 := by norm_num [sCells]
  rw [hs] at hC
  have hu1 : 1 - 1 / par.qm ≤ 1 := by
    have : 0 < 1 / par.qm := one_div_pos.mpr (A5Constants.qm_pos par)
    linarith
  have h2 : 2 * par.C0 ≤ 2 * par.C0 / (1 - 1 / par.qm) := by
    rw [le_div_iff₀ hu]
    have := mul_le_mul_of_nonneg_left hu1 (show (0 : ℝ) ≤ 2 * par.C0 by linarith)
    linarith
  constructor <;> linarith

theorem span_le_G (par : RegParams) (k : ℕ) :
    ((par.cfg k).span : ℝ) ≤ par.G * (par.cfg k).a := by
  have hD := A5Constants.D0_pos par
  have ha : (0 : ℝ) ≤ par.a (k + 1) := Nat.cast_nonneg _
  have h1 : ((par.cfg k).span : ℝ) ≤ par.D0 * par.a (k + 1) :=
    Nat.floor_le (mul_nonneg hD.le ha)
  have h2 : par.D0 * (par.a (k + 1) : ℝ) ≤ par.G * par.a (k + 1) :=
    mul_le_mul_of_nonneg_right (by linarith [(G_ge_D0_K0 par).1]) ha
  exact h1.trans h2

theorem fReg_zero (par : RegParams) (H : List BirthRec) : fReg par H 0 = reg0 := by
  unfold fReg
  have h : H.filter (fun β => decide (β.k < 0)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro β _
    simp
  rw [h]
  rfl

/-- The site `x` as an interval. -/
def pt (x : ℤ) : Iv := ⟨x, x, le_rfl⟩

/-- The collar of the site `x` at clock `0`, in the register without stored cell:
`[x − c, x + c]` with `c = ⌈K_0 a_0⌉`. -/
noncomputable def I₀ (par : RegParams) (x : ℤ) : Iv := preimage [] (pt x) (par.cfg 0).collar

/-- The record of a birth at clock `0` from the site `x` alone: `B = S =` the collar of `x`. -/
noncomputable def rec0 (par : RegParams) (x : ℤ) : BirthRec := ⟨0, pt x, I₀ par x, I₀ par x⟩

theorem I₀_ends (par : RegParams) (x : ℤ) :
    (I₀ par x).lo = x - (par.cfg 0).collar ∧ (I₀ par x).hi = x + (par.cfg 0).collar :=
  preimage_ends (cells := []) (I := pt x) (fun _ hc => absurd hc List.not_mem_nil)
    (fun _ hc => absurd hc List.not_mem_nil) (fun _ hc => absurd hc List.not_mem_nil)

/-- A record `rec0 par x` is admissible in any history in which the other records of clock `0`
are far from it ((A4)); the other clauses hold for every `RegParams`. -/
theorem admRec_rec0 (par : RegParams) (H : List BirthRec) (x : ℤ)
    (hap : ∀ β' ∈ H, β' ≠ rec0 par x → β'.k = 0 →
      (par.cfg 0).sep (par.cfg 0).a < (I₀ par x).gap β'.B) :
    AdmRec par H (rec0 par x) := by
  have e : fReg par H (rec0 par x).k = reg0 := fReg_zero par H
  obtain ⟨hlo, hhi⟩ := I₀_ends par x
  have hlen : (I₀ par x).len ≤ (par.cfg 0).span := by
    have := collar_le_span par 0
    unfold Iv.len
    rw [hlo, hhi]
    omega
  refine ⟨A5c.sub_collar reg0 List.Pairwise.nil (pt x) _, ⟨le_rfl, le_rfl⟩, ?_, ?_, ?_, hap, ?_⟩
  · rw [e]
    intro P hP
    exact absurd hP List.not_mem_nil
  · rw [e]
    exact cand_collar (par.cfg 0) reg0 (pt x) rfl ((qcount_le_len _ _).trans hlen)
      (fun P hP => absurd hP List.not_mem_nil)
  · rw [e]
    intro c hc
    exact absurd hc List.not_mem_nil
  · have h1 : ((I₀ par x).len : ℝ) ≤ (par.cfg 0).span := by exact_mod_cast hlen
    exact h1.trans (span_le_G par 0)

/-- For every `RegParams`, the history with the single record `rec0 par x` is admissible. -/
theorem adm_single (par : RegParams) (x : ℤ) : Adm par [rec0 par x] := by
  refine ⟨List.pairwise_singleton _ _, List.nodup_singleton _, ?_⟩
  intro β hβ
  rw [List.mem_singleton] at hβ
  rw [hβ]
  refine admRec_rec0 par _ x ?_
  intro β' hβ' hne
  rw [List.mem_singleton] at hβ'
  exact absurd hβ' hne

/-- Non-vacuity: for the parameters of `PPInstance` (`PP.Inst.par`, or any `RegParams`) a history with
one record is admissible. (Optional: prove it for some `par`; `PPInstance.lean` has one.) -/
theorem exists_adm_single : ∃ (par : RegParams) (β : BirthRec), Adm par [β] :=
  ⟨Inst.par, rec0 Inst.par 0, adm_single Inst.par 0⟩

end I1Geom
