import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code

/-! # QPRLT2 · package RL, target 2(b): Lemma RL for the Type II records (`rl_gate`, `rl_row`)

Round QA, package **RL**; log `QP_RL_log.md`. Targets: the fields `rl_gate` and `rl_row` of
`QPT2Code.RestHyp T X` (= those of `QPT2Cover.CoverHyp` at `recs := QPT2Code.recs X`), for the
frozen `recs` of T2C-SC.

**What a record fixes and what it does not.** By `QPT2Code.rec_parts`, every record of `recs X` has
the actual local history `locHist` (the run's history of its first `j` steps restricted to `Q`)
and the actual hard mask on `Q` (`LocData` below), for every `X`. Its pivots are
`locHist.filter τ.piv` and its kept rows come from `τ.flow`, both chosen by `X`. So the fields do
**not** hold for every `X`: a row of `τ.flow` may have `t_h > j`, or a window outside `Q`, where no
locality can hold. They hold under two explicit properties of `X`, for BX to supply:
* `RowsOK X`: every kept row has `t_h ≤ j` and its window `I_h` inside the principal's context
  `I_g = ctxG` (deep inside `Q = boxG`, which is `I_g` padded by the reach `h_{k} + 1`);
* `PivOK T X`: for every pivot `b`, the births of the record's history at `b`'s clock with the same
  `B` have their box `Q_β` inside `Q` (in particular `b` itself).

**What is proved.**
* `setGates_one`: the gate written at `B` by a clock's births is `1` if all those births with
  interval `B` have gate `1` (the fold of `I1WRun.setGates`).
* `rl_gate` (the field) from `PivOK` and the field `RLT2Hyp.tests_loc` (the local birth tests;
  `GapOK ⇒ χ_B = 1` is `I1WAgree.birthGate_one`, at `ϑ = 1` on `(−∞, 1/4]`).
* `rl_row` (the field) from `RowsOK` and the field `RLT2Hyp.row_loc` (root locality of values:
  the formal run at `ext Q ω` with the local data has the value of the formal run at the full data,
  horizon `j`), with T2C's Theorem-A corollary `QPT2RL.actRow_eq_fullRow`.

The two fields of `RLT2Hyp` are Lemma RL's values (iv) and gates for the class's formal run; they
do not mention `X`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open ImbrieModel PX PX.PW PX.RP QPRun QPT2Cat QPT2Cover QPT2Code

namespace QPRLT2

/-! ## The gate written by a clock's births -/

/-- **The fold of `setGates`**: if every birth with interval `B` has gate one, and either the old gate
at `B` is one or some birth has interval `B`, the new gate at `B` is one. -/
theorem foldl_gate_one {L : ℕ} (W : I1WRun.WPar) (ω : Disorder) (o : ℤ) (Z : GState L) (B : PP.Iv) :
    ∀ (bs : List (PP.Iv × PP.Iv × PP.Iv)) (gt : PP.Iv → ℝ × ℝ),
      (∀ q ∈ bs, q.2.1 = B → (I1WRun.birthGate W ω o Z q).1 = 1) →
      ((gt B).1 = 1 ∨ ∃ q ∈ bs, q.2.1 = B) →
      ((bs.foldl (fun g q => Function.update g q.2.1 (I1WRun.birthGate W ω o Z q)) gt) B).1 = 1
  | [], gt, _, h => by
    rcases h with h | ⟨q, hq, -⟩
    · exact h
    · exact absurd hq List.not_mem_nil
  | q :: bs, gt, hall, h => by
    rw [List.foldl_cons]
    refine foldl_gate_one W ω o Z B bs _ (fun q' hq' => hall q' (List.mem_cons_of_mem _ hq')) ?_
    by_cases hB : q.2.1 = B
    · left
      rw [← hB, Function.update_self]
      exact hall q List.mem_cons_self hB
    · rcases h with h | ⟨q', hq', hq'B⟩
      · left
        rw [Function.update_of_ne (Ne.symm hB)]
        exact h
      · rcases List.mem_cons.1 hq' with rfl | h'
        · exact absurd hq'B hB
        · exact Or.inr ⟨q', h', hq'B⟩

theorem setGates_one {L : ℕ} (W : I1WRun.WPar) (ω : Disorder) (o : ℤ) (Z : GState L)
    (gt : PP.Iv → ℝ × ℝ) (bs : List (PP.Iv × PP.Iv × PP.Iv)) (B : PP.Iv)
    (hall : ∀ q ∈ bs, q.2.1 = B → (I1WRun.birthGate W ω o Z q).1 = 1)
    (hex : ∃ q ∈ bs, q.2.1 = B) : ((I1WRun.setGates W ω o Z gt bs) B).1 = 1 :=
  foldl_gate_one W ω o Z B bs gt hall (Or.inr hex)

/-! ## The local data of a record, and the two properties of `X` -/

variable {T : T2Par} {F : RuleFam} {γ : ℝ}

/-- **The local data of a class at an actual step** (what `rec_parts` gives for every record):
history = the actual local history `locHist`, mask = the actual hard mask on `Q`. -/
def LocData (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (e : CD.Key) (c : T2Class) :
    Prop :=
  c.hist = locHist F γ L ω j e ∧
    c.mask = sitesOf (CD.lo e + 1) (maskBits (F.n γ).τ0 ω (CD.lo e + 1) (mQ e))

/-- **A kept row admissible for root locality** at the principal `i` of step `j`: `t_h ≤ j` and the
window `I_h` inside the principal's context `I_g` (`ctxG`). -/
def RowOK (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (r : KRow) : Prop :=
  r.t ≤ j ∧ (ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (St F γ ω L j) i).lo ≤ r.I.lo ∧
    r.I.hi ≤ (ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (St F γ ω L j) i).hi

/-- The box `Q_β` of a birth `q` at the clock `k` of the class's formal run at `ext Q ω` (read as
T1A's `BirthTestsIn` reads it, at the state after the completed pass); sample `ext S ω` (`S = QuC e`),
mask on `Q` (`Qu e`). -/
def locBox (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (S Q : Finset ℤ) (c : T2Class)
    (ω : Disorder) (k : ℕ) (q : PP.Iv × PP.Iv × PP.Iv) : Finset ℤ :=
  (I1WRun.boxS F.bp (wpar T F γ (ext S ω)).P 0 L
    (FC.wPassC T.fp (wpar T F γ (ext S ω)) (frun T F γ L Q c (ext S ω) k)).st.k q.2.2).sites

/-- **BX property 1, `RowsOK X`**: every kept row of every record of an actual capped shell is
admissible for root locality (`RowOK`). -/
def RowsOK (X : ActualBX F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs X L ω j i t,
      ∀ r ∈ (toClass p.2).rows, RowOK F γ L ω j i r

/-- **BX property 2, `PivOK T X`**: for every pivot `b` of every record of an actual capped shell,
the births of the record's history at `b`'s clock with interval `b.B` have their box inside `Q`. -/
def PivOK (T : T2Par) (X : ActualBX F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs X L ω j i t,
      ∀ b ∈ (toClass p.2).piv, ∀ q ∈ I1OpRun.birthsAt (toClass p.2).hist b.k, q.2.1 = b.B →
        locBox T F γ L (QuC (key F γ ω L j i)) (Qu (key F γ ω L j i)) (toClass p.2) ω b.k q ⊆ Qu (key F γ ω L j i)

/-! ## Lemma RL for the class's formal run (hypothesis structure) -/

/-- **Lemma RL, values (iv) and gates, for the formal run of a class with the actual local data**
(CP LC §§4.1, 7.4; CP2-T §4.2; CP2-B §10). Stated for an actual capped shell, the principal `i`
of step `j`, `e = key`, mask box `Q = Qu e`, sample `ext (QuC e) ω` (package QUC: the left exterior
block `−1` is kept at left-clipped keys), and any class with the actual local data (`LocData`). -/
structure RLT2Hyp (T : T2Par) (F : RuleFam) (γ : ℝ) : Prop where
  /-- **Root locality of values** (LC §7.4 (iv); CP2-T §4.2 "(4.1) is still the same scalar
  function"; `LRRun.rl_meta` is its metadata half): an admissible kept row has, in the formal run at
  `ext Q ω` with the local history and mask, the value it has in the formal run at the full data
  (`QPT2RL.fullRow`, horizon `j`). -/
  row_loc : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ r : KRow, RowOK F γ L ω j i r →
        rowVal T F γ L (Qu (key F γ ω L j i)) c r (ext (QuC (key F γ ω L j i)) ω) =
          QPT2RL.fullRow T F γ L ω j r
  /-- **The local birth tests** (LC §4.1; CP2-B §10 "the actual angular-domain/gap conditions for
  its pivots"): in the formal run at `ext Q ω` with the local data, every birth whose box lies in
  `Q` passes `GapOK` at the state after the completed pass of its clock (on the actual run every
  birth passes it: `QPT1Cover.gapOK_hA`). -/
  tests_loc : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k, ∀ q ∈ I1OpRun.birthsAt c.hist k,
        locBox T F γ L (QuC (key F γ ω L j i)) (Qu (key F γ ω L j i)) c ω k q ⊆ Qu (key F γ ω L j i) →
          I1WAgree.GapOK (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
            (ext (QuC (key F γ ω L j i)) ω) 0
            (FC.wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
              (frun T F γ L (Qu (key F γ ω L j i)) c (ext (QuC (key F γ ω L j i)) ω) k)) q

/-- Every record has the actual local data. -/
theorem locData_of_rec (X : ActualBX F γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    {p : List QPT2Cat.Op × MSt} (hp : p ∈ recs X L ω j i t) :
    LocData F γ L ω j (key F γ ω L j i) (toClass p.2) := by
  obtain ⟨-, -, -, hh, -, hm⟩ := rec_parts X hp
  exact ⟨hh, hm⟩

/-- A pivot of a record is a birth of its history. -/
theorem piv_mem_hist (X : ActualBX F γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    {p : List QPT2Cat.Op × MSt} (hp : p ∈ recs X L ω j i t) {b : PX.FH.BirthRec}
    (hb : b ∈ (toClass p.2).piv) : b ∈ (toClass p.2).hist := by
  obtain ⟨τ, _, _, hh, hpv, _⟩ := rec_parts X hp
  rw [hpv] at hb
  rw [hh]
  exact (List.mem_filter.1 hb).1

/-! ## The two fields -/

/-- **The field `rl_gate`** of `RestHyp T X`, from `PivOK T X`, the local birth tests and
`ϑ = 1` on `(−∞, 1/4]`. -/
theorem rl_gate (X : ActualBX F γ) (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (R : RLT2Hyp T F γ)
    (hX : PivOK T X) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs X L ω j i t,
        ∀ b ∈ (toClass p.2).piv,
          ((frun T F γ L (Qu (key F γ ω L j i)) (toClass p.2)
            (ext (QuC (key F γ ω L j i)) ω) (b.k + 1)).gt b.B).1 = 1 := by
  intro L ω j i t hf p hp b hb
  have hloc := locData_of_rec X hp
  have hbh := piv_mem_hist X hp hb
  apply setGates_one
  · intro q hq hqB
    exact I1WAgree.birthGate_one hϑ
      (R.tests_loc L ω j i t hf _ hloc b.k q hq (hX L ω j i t hf p hp b hb q hq hqB))
  · exact ⟨(b.C, b.B, b.S), I1TAdm.mem_birthsAt.2 ⟨b, hbh, rfl, rfl⟩, rfl⟩

/-- **The field `rl_row`** of `RestHyp T X`, from `RowsOK X`, root locality of values and Theorem A
on the run (`QPT2RL.actRow_eq_fullRow`: `LegalRunHyp`, `ϑ = 1` on `(−∞, 1/4]`, `τ_0 > 0`). -/
theorem rl_row {C θ0 β' : ℝ} {K : Count.Consts} (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (X : ActualBX F γ) (R : RLT2Hyp T F γ)
    (hX : RowsOK X) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs X L ω j i t,
        ∀ r ∈ (toClass p.2).rows,
          rowVal T F γ L (Qu (key F γ ω L j i)) (toClass p.2) r (ext (QuC (key F γ ω L j i)) ω) =
            QPT2RL.actRow F γ L ω r := by
  intro L ω j i t hf p hp r hr
  have hok := hX L ω j i t hf p hp r hr
  rw [R.row_loc L ω j i t hf _ (locData_of_rec X hp) r hok,
    QPT2RL.actRow_eq_fullRow (T := T) h hϑ hτ hf.1 r hok.1]

/-- **`RestHyp T X` with its two RL fields supplied here**: from the fields `cert` and `budget` of
the other packages, `RLT2Hyp`, and BX's `RowsOK X`, `PivOK T X`. -/
theorem restHyp {C θ0 β' : ℝ} {K : Count.Consts} (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (X : ActualBX F γ) (R : RLT2Hyp T F γ)
    (hR : RowsOK X) (hP : PivOK T X)
    (cert : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs X L ω j i t,
        filt T F γ L (key F γ ω L j i) (grade F γ ω L j i) (toClass p.2))
    (budget : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ENNReal.ofReal ‖Weak.A (F.Pr γ ω) (St F γ ω L j) i t‖ ≤
          ENNReal.ofReal (Weak.tM (F.Pr γ ω) (St F γ ω L j) i t *
              Real.exp ((kOf T F γ).C * grade F γ ω L j i) * (F.P γ).ε ^ grade F γ ω L j i) *
            ((recs X L ω j i t).map fun p => Zact T F γ L ω (grade F γ ω L j i) (toClass p.2)).foldr
              max 0) :
    RestHyp T X :=
  ⟨cert, rl_gate X hϑ R hP, rl_row h hϑ hτ X R hR, budget⟩

end QPRLT2
