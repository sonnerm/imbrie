import imbrie.QULnStep0
import imbrie.QULgJ0
import imbrie.QULcL0
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2RL
import imbrie.QPT2Cover
import imbrie.QPRLT2
import imbrie.I1RLDefs
import imbrie.QLRun
import imbrie.QXFinal3

/-! # QULnFin · Type II root locality asked at steps `j ≥ 1` only (`T2LocN`), and `t2_rl` at `F3` (worker QULn)

Round of 2026-12-07 20:00 (extra worker); log `QU_LN_log.md`.

QULg's finding R2 (`QULgJ0`): at a capped shell at STEP `0` (reach `0`, `Q` = the context padded by one
site) whose right end `x = hi e` is hard with `h_{x+1}(ω) ≠ 0`, `RowRest` at the window `[x − 1, x − 1]` and
clause (iv) at clock `0` exclude each other, for every box family; this refutes `QPLR.T2Loc`, QULb's
`T2LocR`/`T2LocGR`, QULg's `T2LocL`/`T2LocLR` — but only at such a shell. `QULnStep0.noCapFail_step0_F3`:
**at `F3` there is no capped shell at step `0`**, so R2's hypotheses never hold at `F3`.

Here the repaired, reduced residual of QULg (`QULg.T2LocLR`: class run with `GuardSepR` (QULb), full side
reduced to one margin, `RowRestR`, `TestRestR`) is restated with every clause asked at steps `j ≥ 1` only:

* `T2RunsN`, `RowRestN`, `TestRestN`, **`T2LocN`** (no clause at step `0`, so no step-0 shell can refute it);
* `T2RunsN.of_box0`: clause (iv) at clock `0` from the box condition `K 0 ⊆ Qu e` (QULc's `iv0_T2`), so a
  family inside `Q` at clock `0` needs (iv) only at clocks `k ≥ 1`;
* `T2LocN.of_LR` (every family), `T2LocN.toLR` (from "no capped shell at step 0"), **`t2LocN_iff_F3`**:
  at `F3`, `T2LocN ↔ QULg.T2LocLR`;
* **`t2_rl_N`** (the bridge for QUFinO: `InRange γ → T2LocN → RLT2Hyp` at `F3 P q`), **`t2_rl_F3N`** (the
  field `QXFinal3.Remaining3.t2_rl`);
* `not_rowLocIn_j0`: upstream's `QPRLV2Row.RowLocIn` (the single-box intermediate of `row_loc`) is itself
  false at a step-0 capped shell of R2's shape (any family where one exists; none at `F3`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RS PX.RP QPRun QPT2Cat QPT2RL QPT2Cover QPRLT2
open I1RLDefs QLRun

namespace QULn

variable {T : T2Par} {F : RuleFam} {γ : ℝ}

/-! ## 1. The restated residual -/

/-- **`QULg.T2RunsLR` asked at steps `j ≥ 1` only**: the class run's clocks with `GuardSepR` (`QULb.CRunCGR`),
one margin per clock on the full run (`closF`), RLV's (iv) and mid-pass relations between the two formal
runs, QUGSep's margin. -/
structure T2RunsN (T : T2Par) (F : RuleFam) (γ : ℝ)
    (K Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)) : Prop where
  cls : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c →
        QULb.CRunCGR T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
          (ext (QuC (key F γ ω L j i)) ω) 0
          (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
            (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
          c.hist (K L ω j (key F γ ω L j i) c) (Km L ω j (key F γ ω L j i) c) (j + 1)
  closF : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
        QLShell.AllClos (Km L ω j (key F γ ω L j i) c k) (K L ω j (key F γ ω L j i) c k)
          (fullRun T F γ L ω j k).Y
  iv : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k ≤ j + 1,
        LocEq (K L ω j (key F γ ω L j i) c k)
          (QPLR.fZ (wpar T F γ ω) (F.D L) (QULg.Y0F T F γ L ω) I1Geom.reg0 (QULg.HF F γ L ω j) k)
          (QPLR.fZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
            (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
              (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
            I1Geom.reg0 c.hist k)
  mid : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
        LocEq (Km L ω j (key F γ ω L j i) c k)
          (I1JPass.gpassF (wpar T F γ ω).P
            (QPLR.fZ (wpar T F γ ω) (F.D L) (QULg.Y0F T F γ L ω) I1Geom.reg0 (QULg.HF F γ L ω j) k))
          (I1JPass.gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
            (QPLR.fZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
              (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
                (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
              I1Geom.reg0 c.hist k))
  margin : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
        QUGSep.Margin (K L ω j (key F γ ω L j i) c (k + 1)) (Km L ω j (key F γ ω L j i) c k)
          (QUGSep.gk F.par k)

/-- **`QULg.RowRestR` asked at steps `j ≥ 1` only**: the class run's atoms supported on their supports, and
the closure of `K s` around the principal's context on both runs, at every clock `s ≤ j`. -/
structure RowRestN (T : T2Par) (F : RuleFam) (γ : ℝ)
    (K : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)) : Prop where
  asupC : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ s ≤ j,
        ∀ a, MFI.SupportedOn
          (aSupp (frun T F γ L (Qu (key F γ ω L j i)) c (ext (QuC (key F γ ω L j i)) ω) s).Y a)
          ((frun T F γ L (Qu (key F γ ω L j i)) c (ext (QuC (key F γ ω L j i)) ω) s).Y.st.atom a).op
  closF : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ s ≤ j,
        ∀ a, ¬ Disjoint (aSupp (fullRun T F γ L ω j s).Y a) (QULg.ctxSites F γ L ω j i) →
          aSupp (fullRun T F γ L ω j s).Y a ⊆ K L ω j (key F γ ω L j i) c s
  closC : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ s ≤ j,
        ∀ a, ¬ Disjoint
            (aSupp (frun T F γ L (Qu (key F γ ω L j i)) c (ext (QuC (key F γ ω L j i)) ω) s).Y a)
            (QULg.ctxSites F γ L ω j i) →
          aSupp (frun T F γ L (Qu (key F γ ω L j i)) c (ext (QuC (key F γ ω L j i)) ω) s).Y a ⊆
            K L ω j (key F γ ω L j i) c s

/-- **`QULg.TestRestR` asked at steps `j ≥ 1` only** (at step `0` it is empty anyway: the class births have
clock `< j`, `QULg.clock_lt`). -/
structure TestRestN (T : T2Par) (F : RuleFam) (γ : ℝ)
    (Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)) : Prop where
  meet : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k, ∀ q ∈ I1OpRun.birthsAt c.hist k,
        locBox T F γ L (QuC (key F γ ω L j i)) (Qu (key F γ ω L j i)) c ω k q ⊆ Qu (key F γ ω L j i) →
          (clip L q.2.1).Nonempty
  guard : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k, ∀ q ∈ I1OpRun.birthsAt c.hist k,
        locBox T F γ L (QuC (key F γ ω L j i)) (Qu (key F γ ω L j i)) c ω k q ⊆ Qu (key F γ ω L j i) →
          clip L q.2.2 ⊆ Km L ω j (key F γ ω L j i) c k

/-- **The restated Type II residual**: QULg's `T2LocLR` (class run with QULb's `GuardSepR`, full side
reduced, `RowRestR`, `TestRestR`) with every clause asked at steps `j ≥ 1` only. Non-vacuity: every field
is a statement about actual states at an actual capped shell of step `≥ 1`; `closF`, `closC`, `guard` fail
for empty boxes as soon as an atom meets the context or a class birth has its box in `Q`; `cls`, `iv`, `mid`
are statements on two different runs. -/
def T2LocN (T : T2Par) (F : RuleFam) (γ : ℝ) : Prop :=
  ∃ K Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L),
    T2RunsN T F γ K Km ∧ RowRestN T F γ K ∧ TestRestN T F γ Km

/-! ## 2. Clause (iv) at clock `0` from the box condition (QULc) -/

/-- An actual state with an ordinary record lives in a positive volume (`QULcL0.ord_empty_L0`). -/
theorem pos_L {L : ℕ} {ω : Disorder} {j : ℕ} (i : (St F γ ω L j).ord.idx) : 0 < L := by
  rcases Nat.eq_zero_or_pos L with rfl | h
  · exact (QULcL0.ord_empty_L0 _).elim i
  · exact h

/-- **`T2RunsN` with clause (iv) asked only at clocks `k ≥ 1`**, given the box condition `K 0 ⊆ Qu e`: the
clause at clock `0` is QULc's `iv0_T2` (start values; every class with the actual local data). -/
theorem T2RunsN.of_box0 {K Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)}
    (cls : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
        LocData F γ L ω j (key F γ ω L j i) c →
          QULb.CRunCGR T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
            (ext (QuC (key F γ ω L j i)) ω) 0
            (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
              (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
            c.hist (K L ω j (key F γ ω L j i) c) (Km L ω j (key F γ ω L j i) c) (j + 1))
    (closF : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
        LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
          QLShell.AllClos (Km L ω j (key F γ ω L j i) c k) (K L ω j (key F γ ω L j i) c k)
            (fullRun T F γ L ω j k).Y)
    (box0 : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
        LocData F γ L ω j (key F γ ω L j i) c →
          ∀ x ∈ K L ω j (key F γ ω L j i) c 0, ((x : ℕ) : ℤ) ∈ Qu (key F γ ω L j i))
    (iv1 : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
        LocData F γ L ω j (key F γ ω L j i) c → ∀ k, 1 ≤ k → k ≤ j + 1 →
          LocEq (K L ω j (key F γ ω L j i) c k)
            (QPLR.fZ (wpar T F γ ω) (F.D L) (QULg.Y0F T F γ L ω) I1Geom.reg0 (QULg.HF F γ L ω j) k)
            (QPLR.fZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
              (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
                (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
              I1Geom.reg0 c.hist k))
    (mid : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
        LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
          LocEq (Km L ω j (key F γ ω L j i) c k)
            (I1JPass.gpassF (wpar T F γ ω).P
              (QPLR.fZ (wpar T F γ ω) (F.D L) (QULg.Y0F T F γ L ω) I1Geom.reg0 (QULg.HF F γ L ω j) k))
            (I1JPass.gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
              (QPLR.fZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
                (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
                  (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
                I1Geom.reg0 c.hist k)))
    (margin : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
        LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
          QUGSep.Margin (K L ω j (key F γ ω L j i) c (k + 1)) (Km L ω j (key F γ ω L j i) c k)
            (QUGSep.gk F.par k)) :
    T2RunsN T F γ K Km := by
  refine ⟨cls, closF, fun L ω j i t hj hf c hc k hk => ?_, mid, margin⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · exact QULcH0.iv0_T2 hc (pos_L i) (box0 L ω j i t hj hf c hc)
  · exact iv1 L ω j i t hj hf c hc k hk1 hk

/-! ## 3. `T2LocN` against QULg's `T2LocLR` -/

/-- **QULg's `T2LocLR` gives `T2LocN`** (every family: the restated statement is weaker). -/
theorem T2LocN.of_LR (h : QULg.T2LocLR T F γ) : T2LocN T F γ := by
  obtain ⟨K, Km, hr, hw, ht⟩ := h
  exact ⟨K, Km,
    ⟨fun L ω j i t _ hf => hr.cls L ω j i t hf, fun L ω j i t _ hf => hr.closF L ω j i t hf,
      fun L ω j i t _ hf => hr.iv L ω j i t hf, fun L ω j i t _ hf => hr.mid L ω j i t hf,
      fun L ω j i t _ hf => hr.margin L ω j i t hf⟩,
    ⟨fun L ω j i t _ hf => hw.asupC L ω j i t hf, fun L ω j i t _ hf => hw.closF L ω j i t hf,
      fun L ω j i t _ hf => hw.closC L ω j i t hf⟩,
    ⟨fun L ω j i t _ hf => ht.meet L ω j i t hf, fun L ω j i t _ hf => ht.guard L ω j i t hf⟩⟩

/-- No capped shell at step `0` (the hypothesis under which `T2LocN` gives `T2LocLR`). -/
def NoCap0 (F : RuleFam) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (i : (St F γ ω L 0).ord.idx) (t : ShellIx (St F γ ω L 0).aIdx),
    ¬ CapFail F γ L ω 0 i t

theorem noCap0_F3 (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) :
    NoCap0 (QXFinal3.F3 P q) γ :=
  fun _ ω i t => noCapFail_step0_F3 P q γ ω i t

/-- A capped shell has step `j ≥ 1` when there is none at step `0`. -/
theorem one_le_of_noCap0 (h0 : NoCap0 F γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t) :
    1 ≤ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact absurd hf (h0 L ω i t)
  · exact hj

/-- **`T2LocN` gives QULg's `T2LocLR` when there is no capped shell at step `0`.** -/
theorem T2LocN.toLR (h0 : NoCap0 F γ) (h : T2LocN T F γ) : QULg.T2LocLR T F γ := by
  obtain ⟨K, Km, hr, hw, ht⟩ := h
  exact ⟨K, Km,
    ⟨fun L ω j i t hf => hr.cls L ω j i t (one_le_of_noCap0 h0 hf) hf,
      fun L ω j i t hf => hr.closF L ω j i t (one_le_of_noCap0 h0 hf) hf,
      fun L ω j i t hf => hr.iv L ω j i t (one_le_of_noCap0 h0 hf) hf,
      fun L ω j i t hf => hr.mid L ω j i t (one_le_of_noCap0 h0 hf) hf,
      fun L ω j i t hf => hr.margin L ω j i t (one_le_of_noCap0 h0 hf) hf⟩,
    ⟨fun L ω j i t hf => hw.asupC L ω j i t (one_le_of_noCap0 h0 hf) hf,
      fun L ω j i t hf => hw.closF L ω j i t (one_le_of_noCap0 h0 hf) hf,
      fun L ω j i t hf => hw.closC L ω j i t (one_le_of_noCap0 h0 hf) hf⟩,
    ⟨fun L ω j i t hf => ht.meet L ω j i t (one_le_of_noCap0 h0 hf) hf,
      fun L ω j i t hf => ht.guard L ω j i t (one_le_of_noCap0 h0 hf) hf⟩⟩

open QXFinal3 in
/-- **At `F3`, `T2LocN` and QULg's `T2LocLR` are equivalent** (no capped shell at step `0`). So R2 does not
refute `T2LocLR` at `F3` either; the restatement changes nothing there and removes step `0` everywhere. -/
theorem t2LocN_iff_F3 (P : DisorderLaw) (q : Par) (γ : ℝ) :
    T2LocN (T3 P q) (F3 P q) γ ↔ QULg.T2LocLR (T3 P q) (F3 P q) γ :=
  ⟨T2LocN.toLR (noCap0_F3 P q γ), T2LocN.of_LR⟩

/-! ## 4. The consumer `t2_rl` at `F3` -/

open QXFinal3 in
/-- **The bridge** (for QUFinO's `hT2`): on the range, `T2LocN` at `F3 P q` gives `RLT2Hyp`, the type of
`QXFinal3.Remaining3.t2_rl` at one coupling. Route: `T2LocN.toLR` (no capped shell at step 0), QULg's
`t2LocR_of_LR` (full side, `RowRest`, `TestRest`), QULb's `rowLocIn_ofR`, `birthLocT2_ofR` (`GuardSepR`),
upstream's `row_loc_of`, `tests_loc_F3`. -/
theorem t2_rl_N (P : DisorderLaw) (q : Par) :
    ∀ γ, (F3 P q).InRange γ → T2LocN (T3 P q) (F3 P q) γ → QPRLT2.RLT2Hyp (T3 P q) (F3 P q) γ := by
  intro γ hγ h
  obtain ⟨K, Km, hr, hw, ht⟩ := QULg.t2LocR_of_LR (QXFinal.legal_X _ hγ) (QPConstEx.T2of_ϑ_one _ _ _)
    (QPConstEx.τT_pos _) rfl (h.toLR (noCap0_F3 P q γ))
  exact ⟨QPRLV2Row.row_loc_of (QULb.rowLocIn_ofR hr hw),
    QPGLoc.tests_loc_F3 P q hγ (QULb.birthLocT2_ofR hr ht)⟩

open QXFinal3 in
/-- **The field `QXFinal3.Remaining3.t2_rl`** (and the argument `t2_rl` of `QUFin.qaStatement_of_rlFields`
at `q = QUConst.qStar`) from `T2LocN` on the range. -/
theorem t2_rl_F3N (P : DisorderLaw) (q : Par)
    (h : ∀ γ, (F3 P q).InRange γ → T2LocN (T3 P q) (F3 P q) γ) :
    ∀ γ, (F3 P q).InRange γ → QPRLT2.RLT2Hyp (T3 P q) (F3 P q) γ :=
  fun γ hγ => t2_rl_N P q γ hγ (h γ hγ)

/-! ## 5. R2 and upstream's single-box intermediate `RowLocIn` -/

/-- **`QPRLV2Row.RowLocIn` is false at a step-0 capped shell of R2's shape** (right end `x = hi e` of the key
hard at `ω`, `x − 1` the last site of the context, `x + 1 < L`, `h_{x+1}(ω) ≠ 0`, prefix depth `≥ 2`), for
every family where such a shell exists: its one box must close the window `[x − 1, x − 1]` over the full
start (so it contains `x + 1`, the booking of the positive atom at `x`) and carry `LocEq` between the two
starts (so the fields at `x + 1` agree), `QULg.j0_contra`. At `F3` no such shell exists (`noCap0_F3`). -/
theorem not_rowLocIn_j0 (hK : 2 ≤ PX.SB.K (F.P γ)) {L : ℕ} {ω : Disorder}
    {i : (St F γ ω L 0).ord.idx} {t : ShellIx (St F γ ω L 0).aIdx} (hf : CapFail F γ L ω 0 i t)
    (x : Fin L) (hxe : (x.val : ℤ) = CD.hi (key F γ ω L 0 i))
    (hxc : (x.val : ℤ) - 1 = (ctxG (F.Pr γ ω) (F.runAt γ ω L 0).2 (St F γ ω L 0) i).hi)
    (hx1 : 1 ≤ x.val) (hxL : x.val + 1 < L)
    (hhard : PX.SB.mask (F.n γ) ω (x.val : ℤ) = true) (hh : field ω ((x.val : ℤ) + 1) ≠ 0) :
    ¬ QPRLV2Row.RowLocIn T F γ := by
  intro hR
  set e := key F γ ω L 0 i with he
  have hc : LocData F γ L ω 0 e (QULg.actClass F γ L ω 0 e) := QULg.locData_actClass L ω 0 e
  have hrow : RowOK F γ L ω 0 i ⟨0, ⟨(x.val : ℤ) - 1, (x.val : ℤ) - 1, le_rfl⟩, ∅, ∅⟩ := by
    refine ⟨le_rfl, ?_, hxc.le⟩
    show (ctxG (F.Pr γ ω) (F.runAt γ ω L 0).2 (St F γ ω L 0) i).lo ≤ (x.val : ℤ) - 1
    rw [hxc]
    exact (ctxG (F.Pr γ ω) (F.runAt γ ω L 0).2 (St F γ ω L 0) i).le
  obtain ⟨K0, hloc, hW, -⟩ := hR L ω 0 i t hf _ hc _ hrow
  have hiv : LocEq K0 (QULg.Y0F T F γ L ω)
      (FC.fstartY (wpar T F γ (ext (QuC e) ω)).P (F.n γ) (maskFn (Qu e) (QULg.actClass F γ L ω 0 e))
        (ext (QuC e) ω) 0 L (F.plus L)) :=
    QPLR.locEq_trans (QPLR.locEq_strip K0 _)
      (QPLR.locEq_trans hloc (QPLR.locEq_strip K0 _).symm)
  exact QULg.j0_contra hK _ x hxe hx1 hxL hhard hh hW hiv

end QULn

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QULn
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem noCap0_F3g (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) :
    NoCap0 (QXFinal3.F3g Crec P q) γ :=
  fun _ ω i t => noCapFail_step0_F3g P q γ ω i t

end QULn
namespace QULn
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open QXFinal3 in

theorem t2_rl_Ng (P : DisorderLaw) (q : Par) :
    ∀ γ, (F3g Crec P q).InRange γ → T2LocN (T3g Crec P q) (F3g Crec P q) γ → QPRLT2.RLT2Hyp (T3g Crec P q) (F3g Crec P q) γ := by
  intro γ hγ h
  obtain ⟨K, Km, hr, hw, ht⟩ := QULg.t2LocR_of_LR (QXFinal.legal_X _ hγ) (QPConstEx.T2ofg_ϑ_one Crec _ _ _)
    (QPConstEx.τT_pos _) rfl (h.toLR (noCap0_F3g (Crec := Crec) P q γ))
  exact ⟨QPRLV2Row.row_loc_of (QULb.rowLocIn_ofR hr hw),
    QPGLoc.tests_loc_F3g P q hγ (QULb.birthLocT2_ofR hr ht)⟩

end QULn
