import imbrie.FHDefs
import imbrie.PPInstance
import Mathlib.Tactic.IntervalCases

/-! # FH · non-vacuity of tier 1: histories with births, `fReg` and `Adm` evaluated

1. **The register identity on the A9 instance** (`PP.Inst`: `WFReg`, admissible oracles, a step
   with a span stop, a stop (c2), a raise and a birth): the `(cells, cores)` of the register after
   the step is the start's acted on by the births of the log (`a9_cc`, `decide +kernel`).
2. **A history of `numerics/ck_register.py`** (mode `hull`, seed 288: six births at clocks
   1, 2, 2, 2, 3, 5; dumped by `.lake/pwscratch/fh/gen.py`, which imports the script unchanged),
   at the script's constants (`p = 6/5`, `a_k = ⌈8 · 1.5^k⌉`, `K_0 = 29/4`, `D_0 = 26`, `G = 426`,
   `A = 165715`) and its guard oracle `S_B = (πB)^{(3 a_{k+1} + 1)}`: `Adm` holds (`ck_adm`) and
   `FK` holds for `fReg` at clock 6 (`ck_fk`). The mask clause is the constant `true` here (the
   script has no mask). The values of `sep` are certified to be `⌊A t^{6/5}⌋` at every tag
   (`ckSep_exact`).
3. **A nested history** (hand-made, same constants): a birth of clock 0 whose core is retired by a
   birth of clock 1 (`nest_adm`, `nest_retired`). The script's 300 runs contain no retirement
   (`absorbed_ok = 0` in `ck_register.txt`), so (K2) with a swallowed cell needs this one.
-/

set_option autoImplicit false

namespace PX.FH

open PP

/-! ## 1. The register identity on the A9 instance -/

private def a9_check : Reg × List Event → Bool
  | (R', log) =>
    let bs := birthsOf log
    decide (Reg.cc R' = bs.foldl (fun x b => commitCC Inst.cfg1.a x b.2.1 b.2.2) (Reg.cc Inst.R0)) &&
      !bs.isEmpty

private theorem a9_check_true : a9_check (strongRegLog Inst.cfg1 Inst.o0 Inst.R0) = true := by
  decide +kernel

/-- **The `(cells, cores)` identity on the A9 instance** (the step of `PP.Inst` has a birth). -/
theorem a9_cc :
    Reg.cc (strongRegLog Inst.cfg1 Inst.o0 Inst.R0).1 =
      (birthsOf (strongRegLog Inst.cfg1 Inst.o0 Inst.R0).2).foldl
        (fun x b => commitCC Inst.cfg1.a x b.2.1 b.2.2) (Reg.cc Inst.R0) := by
  have h := a9_check_true
  rcases hres : strongRegLog Inst.cfg1 Inst.o0 Inst.R0 with ⟨R', log⟩
  rw [hres] at h
  unfold a9_check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem a9_births_ne : birthsOf (strongRegLog Inst.cfg1 Inst.o0 Inst.R0).2 ≠ [] := by
  have h := a9_check_true
  rcases hres : strongRegLog Inst.cfg1 Inst.o0 Inst.R0 with ⟨R', log⟩
  rw [hres] at h
  unfold a9_check at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  exact h.2

/-! ## 2. A history of `ck_register.py` -/

/-- An interval from two integers. -/
def ivz (a b : ℤ) (h : a ≤ b := by decide +kernel) : Iv := ⟨a, b, h⟩

/-- `a_k = ⌈8 · 1.5^k⌉` for `k ≤ 11` (the script runs 11 clocks), constant after. -/
def ckTbl : List ℕ := [8, 12, 18, 27, 41, 61, 92, 137, 206, 308, 462, 692]

def ckA (k : ℕ) : ℕ := ckTbl.getD (min k 11) 0

/-- `⌊A t^{6/5}⌋` at the tags (certified by `ckSep_exact`), `0` elsewhere (never read). -/
def ckSep (t : ℕ) : ℕ :=
  match t with
  | 8 => 2009415 | 12 => 3268732 | 18 => 5317271 | 27 => 8649646 | 41 => 14279153
  | 61 => 23001577 | 92 => 37662332 | 137 => 60733247 | 206 => 99083761 | 308 => 160554573
  | 462 => 261175353 | 692 => 424120372 | _ => 0

/-- `⌈K_0 a_k⌉` with `K_0 = 29/4`, `⌊D_0 a_k⌋` with `D_0 = 26`. -/
def ckF : FPar where
  a := ckA
  sep := ckSep
  collar := fun k => (29 * ckA k + 3) / 4
  span := fun k => 26 * ckA k
  gl := fun t => 426 * t

theorem ckA_exact : ∀ k < 12, ckA k = (8 * 3 ^ k + 2 ^ k - 1) / 2 ^ k := by decide

theorem ckSep_exact : ∀ k < 12,
    ckSep (ckA k) ^ 5 ≤ 165715 ^ 5 * ckA k ^ 6 ∧ 165715 ^ 5 * ckA k ^ 6 < (ckSep (ckA k) + 1) ^ 5 := by
  decide +kernel

theorem ckA_mono : Monotone ckA := by
  intro i j h
  have hm : min i 11 ≤ min j 11 := min_le_min_right 11 h
  have key : ∀ i' < 12, ∀ j' < 12, i' ≤ j' → ckTbl.getD i' 0 ≤ ckTbl.getD j' 0 := by decide
  exact key _ (by omega) _ (by omega) hm

theorem ck_hsep : ∀ k, 2 * ckF.gl (ckF.a k) ≤ ckF.sep (ckF.a k) := by
  intro k
  have key : ∀ i < 12, 2 * (426 * ckTbl.getD i 0) ≤ ckSep (ckTbl.getD i 0) := by decide
  exact key _ (by omega)

/-- **The history of run 288** of `ck_register.py` (mode `hull`). -/
def ckH : Hist :=
  [⟨1, ivz (-122272403) (-122272400), ivz (-122272490) (-122272313), ivz (-122272545) (-122272258)⟩,
   ⟨2, ivz (48014467) (48014471), ivz (48014336) (48014602), ivz (48014254) (48014684)⟩,
   ⟨2, ivz (182393334) (182393350), ivz (182393203) (182393481), ivz (182393121) (182393563)⟩,
   ⟨2, ivz (187836391) (187836396), ivz (187836260) (187836527), ivz (187836178) (187836609)⟩,
   ⟨3, ivz (-24587960) (-24587937), ivz (-24588156) (-24587741), ivz (-24588280) (-24587617)⟩,
   ⟨5, ivz (-175728928) (-175728911), ivz (-175729371) (-175728468), ivz (-175729648) (-175728191)⟩]

/-- The script's guard oracle: `S_B = (πB)^{(⌈3 b⌉ + 1)}`, `b = a_{k+1}`, in the formal register. -/
def ckGuard (H : Hist) (k : ℕ) (B : Iv) : Iv := preimage (fReg ckF.a H k).cells B (3 * ckA (k + 1) + 1)

/-- **`fReg` of the script's history** after clock 5: the six guards and cores of the script's
final register (`gen.py` prints them). -/
theorem ck_fReg : fReg ckF.a ckH 6 =
    ⟨[ivz (-122272545) (-122272258), ivz (48014254) (48014684), ivz (182393121) (182393563),
      ivz (187836178) (187836609), ivz (-24588280) (-24587617), ivz (-175729648) (-175728191)],
     [⟨ivz (-122272490) (-122272313), 12, ivz (-122272545) (-122272258)⟩,
      ⟨ivz (48014336) (48014602), 18, ivz (48014254) (48014684)⟩,
      ⟨ivz (182393203) (182393481), 18, ivz (182393121) (182393563)⟩,
      ⟨ivz (187836260) (187836527), 18, ivz (187836178) (187836609)⟩,
      ⟨ivz (-24588156) (-24587741), 27, ivz (-24588280) (-24587617)⟩,
      ⟨ivz (-175729371) (-175728468), 61, ivz (-175729648) (-175728191)⟩]⟩ := by
  decide +kernel

theorem recOK_of (F : FPar) (guard : ℕ → Iv → Iv) (hard : ℕ → Iv → Bool) (x : CC) (r : BirthRec)
    (h1 : r.C.Sub r.B) (h2 : r.B.Sub r.S) (h3 : ∀ P ∈ x.cores, P.iv.Meets r.C → P.iv.Sub r.C)
    (h4 : Clos (F.cfg r.k) x r.C = some r.B) (h5 : qcount x.cells r.B ≤ F.span r.k)
    (h6 : r.S = guard r.k r.B) (h7 : UnionOfCells x.cells r.S) (h8 : (snap x.cells r.B).Sub r.S)
    (h9 : hard r.k r.S = true) (h10 : r.S.len ≤ F.gl (F.a r.k)) :
    RecOK F guard hard x r := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

private theorem iv_eq {I J : Iv} (hlo : I.lo = J.lo) (hhi : I.hi = J.hi) : I = J := by
  cases I; cases J; simp only [Iv.mk.injEq]; exact ⟨hlo, hhi⟩

private theorem iterR_of_far (cells : List Iv) (d : ℕ) (h : ℤ)
    (hfar : ∀ c ∈ cells, c.hi < h + 1 ∨ h + d < c.lo) : iterR cells d h = h + d := by
  induction d generalizing h with
  | zero => simp [iterR]
  | succ d ih =>
    have hstep : stepR cells h = h + 1 := by
      unfold stepR
      have hnone : cells.find? (fun c => decide (c.lo ≤ h + 1 ∧ h + 1 ≤ c.hi)) = none := by
        rw [List.find?_eq_none]
        intro c hc
        simp only [decide_eq_true_eq, not_and_or, not_le]
        rcases hfar c hc with h1 | h2
        · exact Or.inr h1
        · exact Or.inl (by omega)
      rw [hnone]
    rw [iterR, hstep, ih (h + 1) (fun c hc => by rcases hfar c hc with h1 | h2 <;> omega)]
    omega

private theorem iterL_of_far (cells : List Iv) (d : ℕ) (l : ℤ)
    (hfar : ∀ c ∈ cells, c.hi < l - d ∨ l - 1 < c.lo) : iterL cells d l = l - d := by
  induction d generalizing l with
  | zero => simp [iterL]
  | succ d ih =>
    have hstep : stepL cells l = l - 1 := by
      unfold stepL
      have hnone : cells.find? (fun c => decide (c.lo ≤ l - 1 ∧ l - 1 ≤ c.hi)) = none := by
        rw [List.find?_eq_none]
        intro c hc
        simp only [decide_eq_true_eq, not_and_or, not_le]
        rcases hfar c hc with h1 | h2
        · exact Or.inr (by omega)
        · exact Or.inl h2
      rw [hnone]
    rw [iterL, hstep, ih (l - 1) (fun c hc => by rcases hfar c hc with h1 | h2 <;> omega)]
    omega

private theorem snap_of_far (cells : List Iv) (I : Iv)
    (hfar : ∀ c ∈ cells, ¬ c.Meets I) : snap cells I = I := by
  have hfilt : cells.filter (fun c => decide (c.Meets I)) = [] :=
    List.filter_eq_nil_iff.2 fun c hc => by simp [hfar c hc]
  exact iv_eq (by simp [snap, snapLo, hfilt]) (by simp [snap, snapHi, hfilt])

private theorem preimage_of_far (cells : List Iv) (I : Iv) (d : ℕ)
    (hfar : ∀ c ∈ cells, c.hi < I.lo - d ∨ I.hi + d < c.lo) :
    preimage cells I d = ⟨I.lo - d, I.hi + d, by have := I.le; omega⟩ := by
  have hs : snap cells I = I := snap_of_far cells I fun c hc hm => by
    have := I.le; unfold Iv.Meets at hm; rcases hfar c hc with h1 | h2 <;> omega
  refine iv_eq ?_ ?_
  · change iterL cells d (snap cells I).lo = I.lo - d
    rw [hs]
    exact iterL_of_far cells d I.lo fun c hc => by
      have := I.le; rcases hfar c hc with h1 | h2 <;> omega
  · change iterR cells d (snap cells I).hi = I.hi + d
    rw [hs]
    exact iterR_of_far cells d I.hi fun c hc => by
      have := I.le; rcases hfar c hc with h1 | h2 <;> omega

private theorem closLoop_of_far (sep : ℕ → ℕ) (cores : List Core) (f : ℕ) (B : Iv)
    (hfar : ∀ P ∈ cores, sep P.tag < B.gap P.iv) :
    closLoop sep cores f B = some B := by
  unfold closLoop
  have hfilt : cores.filter (fun P => !decide (P.iv.Sub B) && decide (B.gap P.iv ≤ sep P.tag)) = [] :=
    List.filter_eq_nil_iff.2 fun P hP => by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_and]
      intro _ hle
      exact absurd hle (not_le.2 (hfar P hP))
  rw [hfilt]
  rfl

private theorem recOK_far (F : FPar) (guard : ℕ → Iv → Iv) (hard : ℕ → Iv → Bool) (x : CC) (r : BirthRec)
    (h1 : r.C.Sub r.B) (h2 : r.B.Sub r.S)
    (h3 : ∀ P ∈ x.cores, P.iv.Meets r.C → P.iv.Sub r.C)
    (hc_far : ∀ c ∈ x.cells, c.hi < r.C.lo - (F.cfg r.k).collar ∨ r.C.hi + (F.cfg r.k).collar < c.lo)
    (hB_eq : r.B.lo = r.C.lo - (F.cfg r.k).collar ∧ r.B.hi = r.C.hi + (F.cfg r.k).collar)
    (hcore_far : ∀ P ∈ x.cores, (F.cfg r.k).sep P.tag < r.B.gap P.iv)
    (h5 : qcount x.cells r.B ≤ F.span r.k)
    (h6 : r.S = guard r.k r.B)
    (h7 : UnionOfCells x.cells r.S)
    (h8 : (snap x.cells r.B).Sub r.S)
    (h9 : hard r.k r.S = true)
    (h10 : r.S.len ≤ F.gl (F.a r.k)) :
    RecOK F guard hard x r := by
  refine recOK_of F guard hard x r h1 h2 h3 ?_ h5 h6 h7 h8 h9 h10
  unfold Clos
  rw [preimage_of_far x.cells r.C (F.cfg r.k).collar hc_far]
  have hB : (⟨r.C.lo - (F.cfg r.k).collar, r.C.hi + (F.cfg r.k).collar, by have := r.C.le; omega⟩ : Iv) = r.B :=
    iv_eq hB_eq.1.symm hB_eq.2.symm
  rw [hB]
  exact closLoop_of_far _ _ _ _ hcore_far

private theorem ckGuard_far (H : Hist) (k : ℕ) (B S : Iv)
    (hfar : ∀ c ∈ (fReg ckF.a H k).cells,
      c.hi < B.lo - (3 * ckA (k + 1) + 1 : ℕ) ∨ B.hi + (3 * ckA (k + 1) + 1 : ℕ) < c.lo)
    (hS : S.lo = B.lo - (3 * ckA (k + 1) + 1 : ℕ) ∧ S.hi = B.hi + (3 * ckA (k + 1) + 1 : ℕ)) :
    S = ckGuard H k B := by
  unfold ckGuard
  rw [preimage_of_far _ _ _ hfar]
  exact iv_eq hS.1 hS.2

/-- **The script's history is admissible** (Definition 2.4 with the script's guard oracle; the
mask clause is `true`, the script has none). -/
theorem ck_adm : Adm ckF (ckGuard ckH) (fun _ _ => true) CC.empty ckH where
  ordered := by unfold Hist.Ordered; decide +kernel
  recs := by
    intro r hr
    simp only [ckH, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact recOK_far _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (ckGuard_far _ _ _ _ (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  sep := by unfold SameClockSep; decide +kernel

/-- **(K1)–(K5) hold for the script's formal register** after clock 5. -/
theorem ck_fk : FK ckF 6 (fReg ckF.a ckH 6) where
  k1 := by decide +kernel
  k2 := by unfold Reg.K2 CC.toReg; decide +kernel
  k3 := by decide +kernel
  k5 := by decide +kernel
  cells_disjoint := by decide +kernel

/-! ## 3. A nested history -/

/-- A birth at clock 0 (`C = [0, 3]`) and one at clock 1 (`C = [150, 153]`) whose collar reaches
the first guard: the first core lies inside the second quantum interval and is retired. -/
def nestH : Hist :=
  [⟨0, ivz 0 3, ivz (-58) 61, ivz (-95) 98⟩,
   ⟨1, ivz 150 153, ivz (-130) 240, ivz (-185) 295⟩]

theorem nest_adm : Adm ckF (ckGuard nestH) (fun _ _ => true) CC.empty nestH where
  ordered := by unfold Hist.Ordered; decide +kernel
  recs := by
    intro r hr
    simp only [nestH, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact recOK_far _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (ckGuard_far _ _ _ _ (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
    · exact recOK_of _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) rfl (by decide +kernel)
  sep := by unfold SameClockSep; decide +kernel

/-- The core of clock 0 is current at clock 1 and retired at clock 2; its cell is swallowed. -/
theorem nest_retired :
    (fReg ckF.a nestH 1).cores = [⟨ivz (-58) 61, 8, ivz (-95) 98⟩] ∧
    fReg ckF.a nestH 2 = ⟨[ivz (-185) 295], [⟨ivz (-130) 240, 12, ivz (-185) 295⟩]⟩ := by
  decide +kernel

theorem nest_fk : ∀ t ≤ 2, FK ckF t (fReg ckF.a nestH t) := by
  intro t ht
  interval_cases t
  all_goals exact
    { k1 := by decide +kernel
      k2 := by unfold Reg.K2 CC.toReg; decide +kernel
      k3 := by decide +kernel
      k5 := by decide +kernel
      cells_disjoint := by decide +kernel }

end PX.FH
