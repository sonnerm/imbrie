import imbrie.QPLRTwo
import imbrie.QPRLV2Row
import imbrie.QPGLocRun
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPRLT2

/-! # QPLRT2 · `t2_rl` from clause (iv) on the completed Type II runs (package LOCRUN)

Log: `QP_LOCRUN_log.md` §3.

Chain chosen for `t2_rl = ⟨row_loc, tests_loc⟩`:
* `row_loc` via RLV's `QPRLV2Row.row_loc_of : RowLocIn → row_loc`; `RowLocIn` from `TwoRuns.loc`
  (clause (iv) between `fullRun` and `frun` at `ext Q ω`) and the window closure `WinClos`;
* `tests_loc` via GLOC's `QPGLoc.tests_loc_F3 : BirthLocT2 → tests_loc`; `BirthLocT2` from
  `TwoRuns.birthLoc`. (QURL's `tests_loc_of` needs `LamT2`, equal spectra, which GLOC derives from
  `BirthLoc` anyway; GLOC's form is the one `TwoRuns` produces directly.) -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RS QPRun QPT2Cat QPT2Cover QPRLT2

namespace QPLR

variable {T : T2Par} {F : RuleFam} {γ : ℝ}

/-- **The two completed runs of a Type II class against their formal runs and each other** (clocks
`≤ j + 1`), at every capped shell with the class's local data: `fullRun … ω j` (history `rHY … j`) and
`frun … (ext Q ω)` (history `c.hist`), box families indexed by `(L, ω, j, key, class)`.
Non-vacuity: a statement about actual states of two different runs (different samples, masks,
histories, refusal windows `RT.withRq`); `TwoRuns`' fields can fail. -/
structure T2Runs (T : T2Par) (F : RuleFam) (γ : ℝ)
    (K Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)) : Prop where
  two : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c →
        TwoRuns T.fp (wpar T F γ ω) (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L) ω
          (ext (QuC (key F γ ω L j i)) ω) 0
          (FC.fstartY (wpar T F γ ω).P (F.n γ) (SB.mask (F.n γ) ω) ω 0 L (F.plus L))
          (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
            (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
          (FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j) c.hist
          (K L ω j (key F γ ω L j i) c) (Km L ω j (key F γ ω L j i) c) (j + 1)

/-- **The window margin of `row_loc`**: at an admissible kept row, the atoms of both completed
states at clock `t_h` meeting the window `I_h` lie in the box (and every atom is supported on its
support). Non-vacuity: fails for an empty box when an atom meets the window. -/
structure RowRest (T : T2Par) (F : RuleFam) (γ : ℝ)
    (K : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)) : Prop where
  win : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ r : KRow, RowOK F γ L ω j i r →
        QPRLV2Row.WinClos (K L ω j (key F γ ω L j i) c r.t) (QPRLV2Row.winSites L r.I)
            (QPT2RL.fullRun T F γ L ω j r.t).Y ∧
          QPRLV2Row.WinClos (K L ω j (key F γ ω L j i) c r.t) (QPRLV2Row.winSites L r.I)
            (frun T F γ L (Qu (key F γ ω L j i)) c (ext (QuC (key F γ ω L j i)) ω) r.t).Y

variable {K Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)}

/-- **RLV's `RowLocIn` from `T2Runs` and `RowRest`.** -/
theorem rowLocIn_of (h : T2Runs T F γ K Km) (R : RowRest T F γ K) : QPRLV2Row.RowLocIn T F γ := by
  intro L ω j i t hf c hc r hr
  exact ⟨K L ω j (key F γ ω L j i) c r.t,
    (h.two L ω j i t hf c hc).loc r.t (hr.1.trans (Nat.le_succ j)), (R.win L ω j i t hf c hc r hr).1,
    (R.win L ω j i t hf c hc r hr).2⟩

/-- **The margin of `tests_loc`**: every birth of the class's history whose local box lies in `Q`
has clock `≤ j` (the history is `rHY … j`), `B` meeting the volume and its guard inside `Km` at its
clock. Non-vacuity: fails for `Km = ∅`. -/
structure TestRest (T : T2Par) (F : RuleFam) (γ : ℝ)
    (Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)) : Prop where
  loc : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k, ∀ q ∈ I1OpRun.birthsAt c.hist k,
        locBox T F γ L (QuC (key F γ ω L j i)) (Qu (key F γ ω L j i)) c ω k q ⊆ Qu (key F γ ω L j i) →
          k ≤ j ∧ (clip L q.2.1).Nonempty ∧ clip L q.2.2 ⊆ Km L ω j (key F γ ω L j i) c k

/-- A birth of the class's history is a birth of the full history. -/
theorem trips_full {L : ℕ} {ω : Disorder} {j : ℕ} {e : CD.Key} {c : T2Class}
    (hc : LocData F γ L ω j e c) {k : ℕ} {q : PP.Iv × PP.Iv × PP.Iv}
    (hq : q ∈ I1OpRun.birthsAt c.hist k) :
    q ∈ (FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j).trips k := by
  obtain ⟨β, hβ, hk, rfl⟩ := I1TAdm.mem_birthsAt.1 hq
  rw [hc.1] at hβ
  exact I1TAdm.mem_birthsAt.2 ⟨β, (List.mem_filter.1 hβ).1, hk, rfl⟩

/-- **GLOC's `BirthLocT2` from `T2Runs` and `TestRest`.** -/
theorem birthLocT2_of (h : T2Runs T F γ K Km) (G : TestRest T F γ Km) : QPGLoc.BirthLocT2 T F γ := by
  refine ⟨fun L ω j i t hf c hc k q hq hbox => ?_⟩
  obtain ⟨hkj, hB, hS⟩ := G.loc L ω j i t hf c hc k q hq hbox
  exact (h.two L ω j i t hf c hc).birthLoc k (Nat.lt_succ_of_le hkj) (trips_full hc hq) hq hB hS

end QPLR
