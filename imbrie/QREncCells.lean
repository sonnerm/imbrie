import imbrie.QPBXEncF
import imbrie.QPBXEncFChkFix
import imbrie.QPBXMEx
import imbrie.QPBXRec
import imbrie.QPBXTermsC
import imbrie.QPCodexCellRule
import imbrie.QPCodexCellRuleRun
import imbrie.QPCodexRotationMask
import imbrie.QPCodexRotationSpine
import imbrie.QPCodexTrackedRoot
import imbrie.QPEncL1Labels
import imbrie.QPLiveMRed
import imbrie.QPRun
import imbrie.QPT2Code
import imbrie.QPT2Cover

/-! # QREnc · the revised encoder: one charging position per rotation clock

Round of 2026-12-09, encoder revision (`QR_ENC_spec.md`). New file only.

The third rule (`QPCodex.CellRule.toTermF3`) is rule 1 along a guide restricted by a
per-position cell set. Decoding and row recovery hold for every guide
(`QPBXEncGRec.inj_any`, `QPBXEncFRec.recRowsG`), hence for every cell set.

**The revision (M1).** Each rotation clock `s` gets one *owner* position, a position carrying
clock `s`. The owner keeps the physical cells of its step. Every other occurrence of clock `s`
gets no cells, so it charges nothing. The rotation ports of clock `s` are therefore written at
one position of the term. In Lean this is the physical cell map read through a
*deduplicated clock* (`dedupClock`), which has at most one position per clock.

Proved here:
* `maskMass_owned_le`: the mask mass of the owned cells is at most `Σ_{s<j} |W ∩ N_s|`, for every
  term, every clock schedule below `j` and every window `W`.
* `opsR_le_grade`: on every surviving capped F3 labelling, the compiled revised code has at most
  `5699 n` operations (no multiplicity or overlap hypothesis).
* `codeInjR`, `decodeR_code`: the revised code is injective on the labellings of a root and the
  decoder `decodeR` inverts it.
* Witnesses: `dedup_two_positions` (two positions of one clock: exactly one keeps it),
  `decodeT_tR` (the decoder inverts the code on the labelled terminal-life term of `QPEncL1`, which
  has `k` rotations). -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX QPRun QPBXM QPT2Cover QPT2Code QPBXT QPBXTC CLEx
open QPBXEncF QPBXEncFChk QPCodex.CellRule QPCodex.RotationMask QPCodex.RotationSpine QPLiveM

namespace QREnc

variable {L : ℕ}

/-! ## 1. The deduplicated clock and the owned cells -/

/-- The owner of clock `s`: one position carrying it, if there is one. -/
def owner (clk : Clocks) (s : ℕ) : List ℕ :=
  if h : ∃ p, clk p = some s then Classical.choose h else []

theorem clk_owner {clk : Clocks} {s : ℕ} (h : ∃ p, clk p = some s) : clk (owner clk s) = some s := by
  unfold owner
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

/-- **The deduplicated clock**: only the owner of each clock keeps it. -/
def dedupClock (clk : Clocks) : Clocks := fun p =>
  match clk p with
  | some s => if owner clk s = p then some s else none
  | none => none

theorem dedupClock_some {clk : Clocks} {p : List ℕ} {s : ℕ} (h : dedupClock clk p = some s) :
    clk p = some s ∧ owner clk s = p := by
  unfold dedupClock at h
  cases hc : clk p with
  | none => simp [hc] at h
  | some s' =>
    simp only [hc] at h
    by_cases ho : owner clk s' = p
    · simp only [ho, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨rfl, ho⟩
    · simp [ho] at h

/-- The owner keeps its clock. -/
theorem dedupClock_owner {clk : Clocks} {s : ℕ} (h : ∃ p, clk p = some s) :
    dedupClock clk (owner clk s) = some s := by
  unfold dedupClock
  rw [clk_owner h]
  simp

/-- A non-owner occurrence loses its clock. -/
theorem dedupClock_other {clk : Clocks} {p : List ℕ} {s : ℕ} (hp : clk p = some s)
    (ho : owner clk s ≠ p) : dedupClock clk p = none := by
  unfold dedupClock
  rw [hp]
  simp [ho]

/-- Every clock of the deduplicated schedule sits at one position. -/
theorem single_dedup (clk : Clocks) (s : ℕ) : SinglePosition (dedupClock clk) s :=
  ⟨owner clk s, fun _ hp => (dedupClock_some hp).2.symm⟩

/-- **The owned cells**: the cells born at the step of the deduplicated clock. -/
def ownedCells (clk : Clocks) (N : ℕ → Finset (Fin L)) : Cells L := fun p =>
  ((dedupClock clk p).map N).getD ∅

theorem ownedCells_owner {clk : Clocks} (N : ℕ → Finset (Fin L)) {s : ℕ} (h : ∃ p, clk p = some s) :
    ownedCells clk N (owner clk s) = N s := by
  simp [ownedCells, dedupClock_owner h]

theorem ownedCells_other {clk : Clocks} (N : ℕ → Finset (Fin L)) {p : List ℕ} {s : ℕ}
    (hp : clk p = some s) (ho : owner clk s ≠ p) : ownedCells clk N p = ∅ := by
  simp [ownedCells, dedupClock_other hp ho]

/-- **Non-vacuity of the deduplication**: when two positions carry one clock, exactly one of
them keeps its cells. -/
theorem dedup_two_positions (N : ℕ → Finset (Fin L)) (p p' : List ℕ) (hne : p ≠ p') (s : ℕ) :
    let clk : Clocks := fun x => if x = p ∨ x = p' then some s else none
    (ownedCells clk N p = N s ∧ ownedCells clk N p' = ∅) ∨
      (ownedCells clk N p = ∅ ∧ ownedCells clk N p' = N s) := by
  intro clk
  have hp : clk p = some s := by simp [clk]
  have hp' : clk p' = some s := by simp [clk]
  have hex : ∃ x, clk x = some s := ⟨p, hp⟩
  have ho := clk_owner hex
  have hmem : owner clk s = p ∨ owner clk s = p' := by
    by_contra hc
    have : clk (owner clk s) = none := by
      show (if owner clk s = p ∨ owner clk s = p' then some s else none) = none
      simp only [eq_false hc, ↓reduceIte]
    rw [this] at ho
    cases ho
  rcases hmem with h | h
  · left
    refine ⟨?_, ownedCells_other N hp' (by rw [h]; exact hne)⟩
    rw [← h]
    exact ownedCells_owner N hex
  · right
    refine ⟨ownedCells_other N hp (by rw [h]; exact hne.symm), ?_⟩
    rw [← h]
    exact ownedCells_owner N hex

/-! ## 2. The mask mass of the owned cells -/

/-- **The mask mass of the owned cells** is at most one charge per site and clock. -/
theorem maskMass_owned_le (clk : Clocks) (N : ℕ → Finset (Fin L)) (W : Finset (Fin L)) (j : ℕ)
    (hlt : ∀ p s, clk p = some s → s < j) (a : LEx L) :
    maskMass (ownedCells clk N) (img W) a [] ≤ ∑ s ∈ range j, (W ∩ N s).card := by
  have hex := maskMass_exchange (dedupClock clk) N W j
    (fun p s h => hlt p s (dedupClock_some h).1) a []
  dsimp only at hex
  change maskMass (fun p => ((dedupClock clk p).map N).getD ∅) (img W) a [] ≤ _
  rw [hex]
  apply sum_le_sum
  intro s _
  calc
    _ ≤ ∑ _x ∈ W ∩ N s, 1 := sum_le_sum fun x _ =>
      maskCount_le_one_of_singlePosition (dedupClock clk) _ (img W) s x (single_dedup clk s) a
    _ = _ := by simp

/-! ## 3. The physical revised cells and the operation count -/

section Physical
variable (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (cut : Note L → Bool)

/-- **The revised cells**: the physical cells, kept only at the owner of each clock. -/
def cellsR : Cells L := ownedCells (physicalClock F γ L ω j i t cut) (newCells F γ ω L)

/-- The revised mask mass of a physical labelling is at most the number of newborn
root-window sites, summed over earlier clocks. -/
theorem maskMassR_le {C θ β : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ β K) (hω : AJGood.UnitBox ω) {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t)) :
    maskMass (cellsR F γ L ω j i t cut) (usubF (toL τ)) (toL τ) [] ≤
      ∑ s ∈ range j, (rootS (texShellAtC F γ ω L j i t) ∩ newCells F γ ω L s).card := by
  rw [QPCodex.tracked_eq_rootWindow h hω j i t cut hτ]
  exact maskMass_owned_le _ _ _ j (clockAt_lt cut _ _) _

end Physical

section Budget
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
local notation "F" => QXFinal3.F3 P q
variable (hγ : (QXFinal3.F3 P q).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx)
    (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx)
    (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t)
local notation "W" => rootS (texShellAtC F γ ω L j i t)
local notation "N" => newCells F γ ω L
local notation "n" => grade F γ ω L j i

include hγ hf in
/-- The newborn root-window sites cost at most `309` per grade. -/
theorem birthSites_le : ∑ s ∈ range j, (W ∩ N s).card ≤ 309 * n := by
  have hb : ∑ s ∈ range j, (runsMeet (N s) W).card ≤ 309 * n := by
    exact_mod_cast QPCodex.tracked_birth_mass_F3 hγ j i t hf
  exact (sum_le_sum fun s _ => card_le_card (inter_sub_runsMeet (N s) W)).trans hb

include hγ hf in
/-- **The revised mask mass is linear**: at most `309 n`, for every cut. -/
theorem maskMassR_le_grade (cut : Note L → Bool) {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t)) :
    maskMass (cellsR F γ L ω j i t cut) (usubF (toL τ)) (toL τ) [] ≤ 309 * n :=
  (maskMassR_le F γ L ω j i t cut (QXFinal.legal_X P.densityBound hγ) hf.1 hτ).trans
    (birthSites_le hγ i t hf)

include hγ hf in
/-- **OPS-R**: the compiled revised code of a capped F3 labelling, for any rows, cursor and pivot
flags, has at most `5699 n` operations, given the tree bound `4 + opsB ≤ 151 n`. -/
theorem opsR_le_of_tree (cut : Note L → Bool) {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t))
    (plusAt : ℕ → Config L) (val : QPT2Cat.KRow → ℝ) (keep : SInfo L → QPT2Cat.KRow → Bool)
    (c : ℤ) (piv : PX.FH.BirthRec → Bool) (ho : 4 + QPBXFlow.opsB (toL τ) ≤ 151 * n) :
    (QPT2Code.compile (toTermF3 (cellsR F γ L ω j i t cut) plusAt val keep c piv (toL τ)).flow).length ≤
      5699 * n := by
  have hm := maskMassR_le_grade hγ i t hf cut hτ
  have hc := cpF3_le_maskMass (cellsR F γ L ω j i t cut) (usubF (toL τ)) (toL τ) []
  have hp := portF3_le_cpF3 (cellsR F γ L ω j i t cut) (usubF (toL τ)) (toL τ) []
  have hl := opsCF3 (cellsR F γ L ω j i t cut) plusAt val keep c piv (toL τ)
  omega

include hγ hf in
/-- **OPS-R on survivors**: every surviving capped F3 reference labelling. -/
theorem opsR_le_grade {τ : CLEx L}
    (hτ : τ ∈ ltsC (toLExpC (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ)) L ω j i t)
    (plusAt : ℕ → Config L) (val : QPT2Cat.KRow → ℝ) (keep : SInfo L → QPT2Cat.KRow → Bool)
    (c : ℤ) (piv : PX.FH.BirthRec → Bool) :
    (QPT2Code.compile (toTermF3 (cellsR F γ L ω j i t
      (YRuleC.cut (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) L ω j i t)) plusAt val keep c piv
        (toL τ)).flow).length ≤ 5699 * n := by
  have ho : 4 + QPBXFlow.opsB (toL τ) ≤ 151 * n := by
    exact_mod_cast QPBXRun.opsRun_F3O_K γ hγ (QPBXTCCresFin.spine_F3 hγ)
      (QPBXTCCresFin.coinc_F3 hγ _) (Ko := 151) le_rfl L ω j i t hf τ hτ
  exact opsR_le_of_tree hγ i t hf _ (List.mem_filter.mp hτ).1 plusAt val keep c piv ho

end Budget

/-! ## 4. The revised expansion, decoding, rows -/

section Exp
variable {F : RuleFam} {γ : ℝ}

/-- **The revised expansion**: the labellings of `toLExpC Y`, coded by the third rule along the
revised cells. -/
def toLExpR (Y : YRuleC F γ) : LExpC F γ where
  lt := (toLExpC Y).lt
  code := fun L ω j i t τ =>
    toTermF3 (cellsR F γ L ω j i t (Y.cut L ω j i t)) (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun σ _ => Y.keep L ω j i t τ σ) (CD.lo (key F γ ω L j i) + 1) (pivRC Y L ω j i t) (toL τ)

theorem ltsC_R (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) : ltsC (toLExpR Y) L ω j i t = ltsC (toLExpC Y) L ω j i t :=
  rfl

/-- **Term-level injectivity for any cell map**: two labellings of one shadow with equal rule-3
codes along any two cell maps, row selections and guides are equal. -/
theorem toTermF3_inj (cells cells' : Cells L) (plusAt : ℕ → Config L) (val : QPT2Cat.KRow → ℝ)
    (keep keep' : SInfo L → QPT2Cat.KRow → Bool) (q : ℤ) (piv piv' : PX.FH.BirthRec → Bool)
    (pl : PlanC L) (e : CEx L) (τ τ' : CLEx L) (hτ : τ ∈ labelingsC pl e)
    (hτ' : τ' ∈ labelingsC pl e)
    (h : toTermF3 cells plusAt val keep q piv (toL τ) = toTermF3 cells' plusAt val keep' q piv' (toL τ')) :
    τ = τ' := by
  have h1 := congrArg Term.flow h
  rw [toTermF3_eq_G, toTermF3_eq_G] at h1
  simp only [QPBXEncFRec.toTermG] at h1
  have h2 := (Flow.node.inj h1).2.2.1
  have hU : usubF (toL τ') = usubF (toL τ) := QPBXEncFInj.usubF_labelingsC _ _ τ' hτ' τ hτ
  rw [hU] at h2
  exact QPBXEncGRec.inj_any _ _ _ _ _ _ τ τ' hτ hτ' _ _ _ _ h2

/-- **CODE-INJ-R**: the revised code is injective on the labellings of every root. -/
theorem codeInjR (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) :
    ((toLExpR Y).lt L ω j i t).Nodup ∧
      ∀ τ ∈ (toLExpR Y).lt L ω j i t, ∀ τ' ∈ (toLExpR Y).lt L ω j i t,
        (toLExpR Y).code L ω j i t τ = (toLExpR Y).code L ω j i t τ' → τ = τ' :=
  ⟨QPBXLabInj.nodup_labelingsC _ _, fun τ hτ τ' hτ' h =>
    toTermF3_inj _ _ _ _ _ _ _ _ _ _ _ τ τ' hτ hτ' h⟩

/-- **The decoder**: the first labelling of the root whose revised code is `T`. -/
def decodeR (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (T : Term) : Option (CLEx L) :=
  ((toLExpR Y).lt L ω j i t).find? fun τ => decide ((toLExpR Y).code L ω j i t τ = T)

/-- A `find?` decoder over an injective code inverts it. -/
theorem find?_inv {α β : Type*} (l : List α) (f : α → β)
    (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) {a : α} (ha : a ∈ l) :
    l.find? (fun x => decide (f x = f a)) = some a := by
  cases hfa : l.find? (fun x => decide (f x = f a)) with
  | none =>
    have := List.find?_eq_none.mp hfa a ha
    simp at this
  | some b =>
    have hb := List.mem_of_find?_eq_some hfa
    have hp := List.find?_some hfa
    simp only [decide_eq_true_eq] at hp
    rw [hinj b hb a ha hp]

/-- **DECODE-R**: the decoder inverts the revised code on every labelling of every root. -/
theorem decodeR_code (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) {τ : CLEx L} (hτ : τ ∈ (toLExpR Y).lt L ω j i t) :
    decodeR Y L ω j i t ((toLExpR Y).code L ω j i t τ) = some τ :=
  find?_inv _ _ (codeInjR Y L ω j i t).2 hτ

/-- **FIBER-LEN-R at `C_f = 0`**: a surviving code has exactly one term in its fiber. -/
theorem fiberLenR (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (T : Term) :
    ((ltsC (toLExpR Y) L ω j i t).filter
      fun τ => decide ((toLExpR Y).code L ω j i t τ = T)).length ≤ 1 := by
  obtain ⟨hnd, hinj⟩ := codeInjR Y L ω j i t
  refine QPBXLab.length_le_one_of_eq _ ((hnd.filter _).filter _) ?_
  intro a ha b hb
  obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
  obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb
  have hca : (toLExpR Y).code L ω j i t a = T := by simpa using ha2
  have hcb : (toLExpR Y).code L ω j i t b = T := by simpa using hb2
  exact hinj a (List.mem_filter.mp ha1).1 b (List.mem_filter.mp hb1).1 (hca.trans hcb.symm)

/-- **REC-R**: the decoded kept rows of the revised code are a permutation of the term's rows. -/
theorem recRowsR (Y : YRuleC F γ) {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC (Y.cut L ω j i t)) (texShellAtC F γ ω L j i t)) :
    (QPBX.keptRows F γ L ω j i ((toLExpR Y).code L ω j i t τ)).Perm
      (keptRowsOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun σ _ => Y.keep L ω j i t τ σ)
        (toL τ)) := by
  change (QPBX.keptRows F γ L ω j i (toTermF3 _ _ _ _ _ _ (toL τ))).Perm _
  rw [toTermF3_eq_G]
  exact QPBXEncFRec.recRowsG F γ L ω j i t (Y.cut L ω j i t) _ (pivRC Y L ω j i t) τ hτ _

/-- The kept rows of the revised code are those of the canonical code. -/
theorem keptRows_perm_R (Y : YRuleC F γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L}
    (hτ : τ ∈ ltsC (toLExpR Y) L ω j i t) :
    (QPBX.keptRows F γ L ω j i ((toLExpR Y).code L ω j i t τ)).Perm
      (QPBX.keptRows F γ L ω j i ((toLExpC Y).code L ω j i t τ)) := by
  have hτl : τ ∈ labelingsC (stdPlanC (Y.cut L ω j i t)) (texShellAtC F γ ω L j i t) :=
    (List.mem_filter.mp hτ).1
  have h2 := hRecRowsCC F γ L ω j i t (Y.cut L ω j i t)
    (fun σ _ => Y.keep L ω j i t τ σ) (pivRC Y L ω j i t) τ hτl
  exact (recRowsR Y hτl).trans h2.symm

/-- The revised codes are word-only. -/
theorem wordFlow_R (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) : QPBXW3.WordFlow ((toLExpR Y).code L ω j i t τ).flow :=
  wordFlow_toTermF3 _ _ _ _ _ _ _

end Exp

/-! ## 5. The decoder on a concrete labelled term with rotations -/

/-- The term-level decoder: the first labelling of the shadow `e` whose revised code is `T`. -/
def decodeT (cells : Cells L) (plusAt : ℕ → Config L) (val : QPT2Cat.KRow → ℝ)
    (keep : SInfo L → QPT2Cat.KRow → Bool) (q : ℤ) (piv : PX.FH.BirthRec → Bool) (pl : PlanC L)
    (e : CEx L) (T : Term) : Option (CLEx L) :=
  (labelingsC pl e).find? fun τ => decide (toTermF3 cells plusAt val keep q piv (toL τ) = T)

theorem decodeT_code (cells : Cells L) (plusAt : ℕ → Config L) (val : QPT2Cat.KRow → ℝ)
    (keep : SInfo L → QPT2Cat.KRow → Bool) (q : ℤ) (piv : PX.FH.BirthRec → Bool) (pl : PlanC L)
    (e : CEx L) {τ : CLEx L} (hτ : τ ∈ labelingsC pl e) :
    decodeT cells plusAt val keep q piv pl e (toTermF3 cells plusAt val keep q piv (toL τ)) = some τ :=
  find?_inv _ (fun τ => toTermF3 cells plusAt val keep q piv (toL τ))
    (fun a ha b hb h => toTermF3_inj _ _ _ _ _ _ _ _ _ _ _ a b ha hb h) hτ

/-- **Non-vacuity of decoding**: on the labelled terminal-life root of `QPEncL1` (a root shell over
a word whose `k` colleagues each sit over a rotation), the decoder inverts the revised code, for
every clock schedule, every cut and every cell set obtained by deduplication. -/
theorem decodeT_tR (n k : ℕ) (cut : Note (n + 3) → Bool) (cL : Fin (n + 3)) (X : ℕ → Op (n + 3))
    (cR : ℕ) (clk : Clocks) (N : ℕ → Finset (Fin (n + 3))) (plusAt : ℕ → Config (n + 3))
    (val : QPT2Cat.KRow → ℝ) (keep : SInfo (n + 3) → QPT2Cat.KRow → Bool) (q : ℤ)
    (piv : PX.FH.BirthRec → Bool) :
    decodeT (ownedCells clk N) plusAt val keep q piv (stdPlanC cut) (QPEncL1.eR n k cL X cR)
      (toTermF3 (ownedCells clk N) plusAt val keep q piv (toL (QPEncL1.tR n k cL X cR 0))) =
      some (QPEncL1.tR n k cL X cR 0) :=
  decodeT_code _ _ _ _ _ _ _ _ (QPEncL1.tR_zero_mem cut cL X cR)

end QREnc

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QREnc
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
variable (hγ : (QXFinal3.F3g Crec P q).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    (i : (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx)
    (t : ShellIx (St (QXFinal3.F3g Crec P q) γ ω L j).aIdx)
    (hf : CapFail (QXFinal3.F3g Crec P q) γ L ω j i t)
local notation "F" => (QXFinal3.F3g Crec) P q
local notation "W" => rootS (texShellAtC F γ ω L j i t)
local notation "N" => newCells F γ ω L
local notation "n" => grade F γ ω L j i
include hγ hf in
theorem birthSites_leg : ∑ s ∈ range j, (W ∩ N s).card ≤ 309 * n := by
  have hb : ∑ s ∈ range j, (runsMeet (N s) W).card ≤ 309 * n := by
    exact_mod_cast QPCodex.tracked_birth_mass_F3g hγ j i t hf
  exact (sum_le_sum fun s _ => card_le_card (inter_sub_runsMeet (N s) W)).trans hb

include hγ hf in
theorem maskMassR_le_gradeg (cut : Note L → Bool) {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t)) :
    maskMass (cellsR F γ L ω j i t cut) (usubF (toL τ)) (toL τ) [] ≤ 309 * n :=
  (maskMassR_le F γ L ω j i t cut (QXFinal.legal_X P.densityBound hγ) hf.1 hτ).trans
    (birthSites_leg (Crec := Crec) hγ i t hf)

include hγ hf in
theorem opsR_le_of_treeg (cut : Note L → Bool) {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t))
    (plusAt : ℕ → Config L) (val : QPT2Cat.KRow → ℝ) (keep : SInfo L → QPT2Cat.KRow → Bool)
    (c : ℤ) (piv : PX.FH.BirthRec → Bool) (ho : 4 + QPBXFlow.opsB (toL τ) ≤ 151 * n) :
    (QPT2Code.compile (toTermF3 (cellsR F γ L ω j i t cut) plusAt val keep c piv (toL τ)).flow).length ≤
      5699 * n := by
  have hm := (maskMassR_le_gradeg (Crec := Crec)) hγ i t hf cut hτ
  have hc := cpF3_le_maskMass (cellsR F γ L ω j i t cut) (usubF (toL τ)) (toL τ) []
  have hp := portF3_le_cpF3 (cellsR F γ L ω j i t cut) (usubF (toL τ)) (toL τ) []
  have hl := opsCF3 (cellsR F γ L ω j i t cut) plusAt val keep c piv (toL τ)
  omega

include hγ hf in
theorem opsR_le_gradeg {τ : CLEx L}
    (hτ : τ ∈ ltsC (toLExpC (QPBXTCLink.YRuleF3COg Crec (P := P) (q := q) γ)) L ω j i t)
    (plusAt : ℕ → Config L) (val : QPT2Cat.KRow → ℝ) (keep : SInfo L → QPT2Cat.KRow → Bool)
    (c : ℤ) (piv : PX.FH.BirthRec → Bool) :
    (QPT2Code.compile (toTermF3 (cellsR F γ L ω j i t
      (YRuleC.cut (QPBXTCLink.YRuleF3COg Crec (P := P) (q := q) γ) L ω j i t)) plusAt val keep c piv
        (toL τ)).flow).length ≤ 5699 * n := by
  have ho : 4 + QPBXFlow.opsB (toL τ) ≤ 151 * n := by
    exact_mod_cast QPBXRun.opsRun_F3O_Kg γ hγ (QPBXTCCresFin.spine_F3g hγ)
      (QPBXTCCresFin.coinc_F3g hγ _) (Ko := 151) le_rfl L ω j i t hf τ hτ
  exact (opsR_le_of_treeg (Crec := Crec)) hγ i t hf _ (List.mem_filter.mp hτ).1 plusAt val keep c piv ho

end QREnc
