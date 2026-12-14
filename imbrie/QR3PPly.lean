import imbrie.QPLiveMPly
import imbrie.QPBXEncF
import imbrie.QPBXEncFChkFix
import imbrie.QPBXEncG
import imbrie.QPBXMEx
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPCodexCellRule
import imbrie.QPCodexRotationMask
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QREncCells
import imbrie.QR3PEncA
import imbrie.QR3PInv

/-! # QR3PPly · the rule 3′ ply bound: the failure shape, the slotted repair `cells3Q`, the reduction

Round of 2026-12-09 (late), Opus truth/design. New file only. Log `QR_3PPly_log.md`, work order
`QR3PPly_workorder.md`.

**Verdict on `PlyBound3Pg … 2` (paper; see the log).** It is not supported, and expected false. The argument of
`QR_3P_log.md` §1 needs (fact 2) that every rotation position of a clock sits on a *non-stop* tree vertex. That is
wrong: the weak-stop clause of `cutYO` cuts the **creation** note of a stop record (the key `(clock, grade,
sites)` of its tree vertex), not the carry notes the later steps put above it (their clock is later). So the
`conj` nodes of the carry steps between the creation of a stop record and its use stay exposed. Each is a
position of its clock whose local reach is the tracked footprint of the opaque record. Stop records have no
private cell, so they stack: `m` identical colleague shells of one principal (`ad_Â^m`, coefficient `1/m!`) are
`m` such positions with the same reach. Pending residuals (`res` leaves, always opaque) give the same shape
without any cut. Section 3 proves the term-level form (`ply_copies_3P`: ply `3` from a seed and two
colleagues that are carried opaque copies).

**Repair `cells3Q`.** Keep the 3′ cells only at positions whose subterm has a labelled slot (`locAt ∅ = usubF ≠
∅`). A position with a slot holds an uncut creation note over a word, hence (TREE-LINK) a non-stop vertex, and
the private-cell argument of L4 applies. `cells3Q ⊆ cells3P`, so all generic mass lemmas carry over; the
3Q cell map satisfies `CellInv`, so the generic encoder `QR3P.Gen` applies verbatim (`cm3Q`).

Proved here:
* §1 `ply_conjPos` (the rotation positions), `plyCount_eq_card` (the ply is the number of positions).
* §2 `plyCount_le_two_of_geom`: ply `≤ 2` from an antichain of tree vertices with interval windows holding a
  private cell (via `QPLiveM.ply_le_two`); the private cell is needed only when two positions exist.
* §3 `ply_copies_3P`, `ply_copies_3Q`: the failure shape under 3′ (ply `3`) and under 3Q (ply `0`).
* §4 `ply_loc_empty`, `cells3Q`, `cells3Q_sub3P`, `cells3Q_sub`, `plyCount_mono`, `maskMass3Q_le_ply`,
  `cells3Q_inv`.
* §5 `cells3QR`, `cm3Q`, `cellInv_cm3Q`; `PlyBound3Qg`, `maskMass3Q_le_gradeg` (`≤ 309 D n`);
  the frozen geometric leaf `PlyGeom3Qg` and **`plyBound3Q_two_of_geom : PlyGeom3Qg → PlyBound3Qg … 2`**. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open QPBXTC.CLEx
open scoped Classical
open Finset MBL ImbrieModel PX QPRun QPBXM QPT2Cover QPBXT QPBXTC
open QPBXEncF QPBXEncFChk QPBXEncG QPCodex.CellRule QPCodex.RotationMask
open QREnc QPLiveM

namespace QR3P

variable {L : ℕ}

/-! ## 1. Rotation positions; the ply is a number of positions -/

/-- The positions of the `conj` nodes of a labelled monomial (encoder convention: unary child `++[0]`, word seed
`++[0]`, colleague `k` at `++[k+1]`). -/
def ply_conjPos : LEx L → List ℕ → Finset (List ℕ)
  | .opq _, _ => ∅
  | .un k _ _ _ a, pos =>
      (match k with
        | .conj _ => {pos}
        | _ => ∅) ∪ ply_conjPos a (pos ++ [0])
  | .word _ _ _ _ a0 _ _ _ _ as, pos =>
      ply_conjPos a0 (pos ++ [0]) ∪ Finset.univ.biUnion fun k => ply_conjPos (as k) (pos ++ [k.val + 1])

theorem ply_conjPos_prefix : ∀ (a : LEx L) (pos q : List ℕ), q ∈ ply_conjPos a pos → pos <+: q
  | .opq _, _, _, h => by simp [ply_conjPos] at h
  | .un k _ _ _ a, pos, q, h => by
      simp only [ply_conjPos, Finset.mem_union] at h
      rcases h with h | h
      · cases k <;> simp at h
        subst h
        exact List.prefix_refl _
      · exact (List.prefix_append pos [0]).trans (ply_conjPos_prefix a _ q h)
  | .word _ _ _ _ a0 _ _ _ _ as, pos, q, h => by
      simp only [ply_conjPos, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at h
      rcases h with h | ⟨k, h⟩
      · exact (List.prefix_append pos [0]).trans (ply_conjPos_prefix a0 _ q h)
      · exact (List.prefix_append pos [k.val + 1]).trans (ply_conjPos_prefix (as k) _ q h)

private theorem ply_prefix_ne {pos q : List ℕ} {a b : ℕ} (hab : a ≠ b) (ha : pos ++ [a] <+: q)
    (hb : pos ++ [b] <+: q) : False := by
  have h := List.prefix_of_prefix_length_le ha hb (by simp)
  have h' := h.eq_of_length (by simp)
  simp at h'
  exact hab h'

/-- **The ply as a cardinality**: a rotation fold of an indicator counts the positions where it holds. -/
theorem ply_count_eq (f : List ℕ → Prop) [DecidablePred f] (U : Finset ℤ) :
    ∀ (a : LEx L) (pos : List ℕ),
      rotationCharge (fun p _ _ => if f p then 1 else 0) U a pos = ((ply_conjPos a pos).filter f).card
  | .opq _, _ => by simp [rotationCharge, ply_conjPos]
  | .un k S _ _ a, pos => by
      have ih := ply_count_eq f U a (pos ++ [0])
      have hnot : pos ∉ ply_conjPos a (pos ++ [0]) := by
        intro h
        have := (ply_conjPos_prefix a _ pos h).length_le
        simp at this
      cases k with
      | conj T =>
          simp only [rotationCharge, ply_conjPos, Finset.filter_union, ih]
          rw [Finset.card_union_of_disjoint]
          · congr 1
            by_cases hf : f pos <;> simp [hf, Finset.filter_singleton]
          · rw [Finset.disjoint_left]
            intro x hx hx'
            rw [Finset.mem_filter, Finset.mem_singleton] at hx
            rw [Finset.mem_filter] at hx'
            rw [hx.1] at hx'
            exact hnot hx'.1
      | pinch => simp [rotationCharge, ply_conjPos, ih]
      | offd => simp [rotationCharge, ply_conjPos, ih]
      | note _ => simp [rotationCharge, ply_conjPos, ih]
      | shell _ _ _ _ _ => simp [rotationCharge, ply_conjPos, ih]
  | .word _ _ _ _ a0 m _ _ _ as, pos => by
      have ih0 := ply_count_eq f U a0 (pos ++ [0])
      have ihs := fun k : Fin m => ply_count_eq f U (as k) (pos ++ [k.val + 1])
      simp only [rotationCharge, ply_conjPos, Finset.filter_union, Finset.filter_biUnion, ih0, ihs]
      rw [Finset.card_union_of_disjoint, Finset.card_biUnion]
      · intro k _ k' _ hkk'
        rw [Function.onFun, Finset.disjoint_left]
        intro q hq hq'
        have h1 := ply_conjPos_prefix _ _ q (Finset.mem_filter.mp hq).1
        have h2 := ply_conjPos_prefix _ _ q (Finset.mem_filter.mp hq').1
        refine ply_prefix_ne (a := k.val + 1) (b := k'.val + 1) ?_ h1 h2
        intro h
        exact hkk' (Fin.ext (by omega))
      · rw [Finset.disjoint_left]
        intro q hq hq'
        obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hq'
        have h1 := ply_conjPos_prefix _ _ q (Finset.mem_filter.mp hq).1
        have h2 := ply_conjPos_prefix _ _ q (Finset.mem_filter.mp hk).1
        exact ply_prefix_ne (a := 0) (b := k.val + 1) (by omega) h1 h2

/-- The positions of clock `s` whose cells hold `x`. -/
def ply_set (clk : Clocks) (cells : Cells L) (s : ℕ) (x : Fin L) (a : LEx L) : Finset (List ℕ) :=
  (ply_conjPos a []).filter fun p => clk p = some s ∧ x ∈ cells p

theorem plyCount_eq_card (clk : Clocks) (cells : Cells L) (U : Finset ℤ) (s : ℕ) (x : Fin L) (a : LEx L) :
    plyCount clk cells U s x a [] = (ply_set clk cells s x a).card :=
  ply_count_eq (fun p => clk p = some s ∧ x ∈ cells p) U a []

/-! ## 2. The reduction: ply `≤ 2` from tree geometry -/

/-- **Ply two from geometry.** If the positions of clock `s` holding `x` sit on pairwise disjoint leaf groups
`G p` of a leaf set `LP`, their windows `W p` are intervals of root cells inside their groups' cells, all contain
the cell `y`, and (as soon as there are two positions) each window holds a non-repeated cell, then the ply is at
most `2`. -/
theorem plyCount_le_two_of_geom {ι : Type} [DecidableEq ι] (clk : Clocks) (cells : Cells L) (U : Finset ℤ)
    (s : ℕ) (x : Fin L) (a : LEx L) (LP : Finset ι) (cl : ι → Finset ℕ) (G : List ℕ → Finset ι)
    (W : List ℕ → Finset ℕ) (y : ℕ)
    (hG : ∀ p ∈ ply_set clk cells s x a, G p ⊆ LP)
    (hdisj : (↑(ply_set clk cells s x a) : Set (List ℕ)).PairwiseDisjoint G)
    (hW : ∀ p ∈ ply_set clk cells s x a, W p ⊆ (G p).biUnion cl)
    (hiv : ∀ p ∈ ply_set clk cells s x a, ∀ b ∈ W p, ∀ c ∈ W p, ∀ d, b ≤ d → d ≤ c → d ∈ W p)
    (hne : ∀ p ∈ ply_set clk cells s x a, (∃ q ∈ ply_set clk cells s x a, q ≠ p) →
      ∃ u ∈ W p, u ∉ QUY1Frontier.rep LP cl)
    (hy : ∀ p ∈ ply_set clk cells s x a, y ∈ W p) :
    plyCount clk cells U s x a [] ≤ 2 := by
  rw [plyCount_eq_card]
  set A := ply_set clk cells s x a
  by_cases h2 : ∃ p ∈ A, ∃ q ∈ A, p ≠ q
  · obtain ⟨p0, hp0, q0, hq0, hpq⟩ := h2
    have hne' : ∀ p ∈ A, ∃ u ∈ W p, u ∉ QUY1Frontier.rep LP cl := by
      intro p hp
      apply hne p hp
      by_cases hpp : p = p0
      · exact ⟨q0, hq0, fun h => hpq (hpp.symm.trans h.symm)⟩
      · exact ⟨p0, hp0, fun h => hpp h.symm⟩
    have := ply_le_two LP cl A G W hG hdisj hW hiv hne' y
    rwa [Finset.filter_true_of_mem hy] at this
  · have h2' : ∀ p ∈ A, ∀ q ∈ A, p = q := fun p hp q hq => by
      by_contra h
      exact h2 ⟨p, hp, q, hq, h⟩
    have : A.card ≤ 1 := Finset.card_le_one.mpr h2'
    omega

/-! ## 3. The failure shape of rule 3′: carried opaque copies -/

section Copies

/-- A carried opaque record: one exposed rotation over an opaque factor (a cut creation note, a `res` leaf). -/
def ply_cc (T : Op L) (e : TEx L) : LEx L := .un (.conj T) ∅ 0 0 (.opq e)

/-- A word whose seed and two colleagues are the same carried opaque record (e.g. `ad_Â^2` of a stop principal
over a seed with the same carry; for the ply only the three positions matter). -/
def ply_wTerm3 (T : Op L) (e : TEx L) : LEx L :=
  .word 1 ∅ 0 0 (ply_cc T e) 2 (fun _ => ∅) (fun _ => 0) (fun _ => 0) (fun _ => ply_cc T e)

/-- Clock `0` at the three rotation positions. -/
def ply_wClk3 : Clocks := fun p => if p = [0] ∨ p = [1] ∨ p = [2] then some 0 else none

theorem ply_locAt_cc (U : Finset ℤ) (T : Op L) (e : TEx L) :
    locAt U (ply_wTerm3 T e) [0] = loc U (ply_cc T e) ∧ locAt U (ply_wTerm3 T e) [1] = loc U (ply_cc T e) ∧
      locAt U (ply_wTerm3 T e) [2] = loc U (ply_cc T e) := by
  refine ⟨locAt_of ?_, locAt_of ?_, locAt_of ?_⟩ <;> simp [ply_wTerm3, atP]

/-- **Rule 3′ counts every copy.** If the run of `x` in `N 0` meets the local reach of the carried opaque
record (its tracked footprint), the three positions all hold `x`: ply `3`. -/
theorem ply_copies_3P (T : Op L) (e : TEx L) (U : Finset ℤ) (N : ℕ → Finset (Fin L)) (x : Fin L)
    (hx : x ∈ runsMeet (N 0) (sites L (loc U (ply_cc T e)))) :
    plyCount ply_wClk3 (cells3P ply_wClk3 N U (ply_wTerm3 T e)) U 0 x (ply_wTerm3 T e) [] = 3 := by
  obtain ⟨h0, h1, h2⟩ := ply_locAt_cc U T e
  have c0 : x ∈ cells3P ply_wClk3 N U (ply_wTerm3 T e) [0] := by
    simp only [cells3P, ply_wClk3, true_or, ↓reduceIte, h0]; exact hx
  have c1 : x ∈ cells3P ply_wClk3 N U (ply_wTerm3 T e) [1] := by
    simp only [cells3P, ply_wClk3, List.cons.injEq, and_true, or_true, true_or, ↓reduceIte, h1]
    exact hx
  have c2 : x ∈ cells3P ply_wClk3 N U (ply_wTerm3 T e) [2] := by
    simp only [cells3P, ply_wClk3, List.cons.injEq, and_true, or_true, ↓reduceIte, h2]
    exact hx
  have k0 : ply_wClk3 [0] = some 0 := by simp [ply_wClk3]
  have k1 : ply_wClk3 [1] = some 0 := by simp [ply_wClk3]
  have k2 : ply_wClk3 [2] = some 0 := by simp [ply_wClk3]
  generalize cells3P ply_wClk3 N U (ply_wTerm3 T e) = C at c0 c1 c2 ⊢
  simp only [plyCount, ply_wTerm3, ply_cc, rotationCharge, Fin.sum_univ_two, List.nil_append,
    Fin.val_zero, Fin.val_one, zero_add]
  simp [k0, k1, k2, c0, c1, c2]

end Copies

/-! ## 4. The repair: cells only at positions with a labelled slot below -/

/-- The local reach with nothing tracked is the slot set. -/
theorem ply_loc_empty : ∀ a : LEx L, loc ∅ a = usubF a
  | .opq _ => by simp [loc, usubF]
  | .un _ S _ _ a => by simp [loc, usubF, ply_loc_empty a]
  | .word _ S0 _ _ a0 _ S _ _ as => by simp [loc, usubF, ply_loc_empty a0, ply_loc_empty]

/-- **Rule 3Q**: the 3′ cells at positions whose subterm has a labelled slot; nothing at a rotation over an
opaque record (a cut stop record or a pending residual carried between creation and use). -/
def cells3Q (clk : Clocks) (N : ℕ → Finset (Fin L)) (U : Finset ℤ) (a : LEx L) : Cells L :=
  fun p => if locAt ∅ a p = ∅ then ∅ else cells3P clk N U a p

theorem cells3Q_sub3P (clk : Clocks) (N : ℕ → Finset (Fin L)) (U : Finset ℤ) (a : LEx L) (p : List ℕ) :
    cells3Q clk N U a p ⊆ cells3P clk N U a p := by
  unfold cells3Q
  split_ifs
  · exact Finset.empty_subset _
  · exact le_rfl

theorem cells3Q_of_slot (clk : Clocks) (N : ℕ → Finset (Fin L)) (U : Finset ℤ) (a : LEx L) (p : List ℕ)
    (h : locAt ∅ a p ≠ ∅) : cells3Q clk N U a p = cells3P clk N U a p := by
  simp [cells3Q, h]

theorem cells3Q_sub (clk : Clocks) (N : ℕ → Finset (Fin L)) (U : Finset ℤ) (a : LEx L) (p : List ℕ) :
    cells3Q clk N U a p ⊆ ((clk p).map N).getD ∅ :=
  (cells3Q_sub3P clk N U a p).trans (cells3P_sub clk N U a p)

/-- The ply is monotone in the cells. -/
theorem plyCount_mono (clk : Clocks) (c c' : Cells L) (h : ∀ p, c p ⊆ c' p) (U : Finset ℤ) (s : ℕ)
    (x : Fin L) (a : LEx L) (pos : List ℕ) : plyCount clk c U s x a pos ≤ plyCount clk c' U s x a pos := by
  unfold plyCount
  refine rotationCharge_mono _ _ U (fun p _ _ => ?_) a pos
  by_cases h1 : clk p = some s ∧ x ∈ c p
  · simp [h1, h p h1.2]
  · simp [h1]

/-- The repaired map has ply `0` on the failure shape. -/
theorem ply_copies_3Q (T : Op L) (e : TEx L) (U : Finset ℤ) (N : ℕ → Finset (Fin L)) (x : Fin L) :
    plyCount ply_wClk3 (cells3Q ply_wClk3 N U (ply_wTerm3 T e)) U 0 x (ply_wTerm3 T e) [] = 0 := by
  obtain ⟨h0, h1, h2⟩ := ply_locAt_cc (∅ : Finset ℤ) T e
  have hl : loc (∅ : Finset ℤ) (ply_cc T e) = ∅ := by
    rw [ply_loc_empty]; simp [ply_cc, usubF, img]
  have e0 : cells3Q ply_wClk3 N U (ply_wTerm3 T e) [0] = ∅ := by simp [cells3Q, h0, hl]
  have e1 : cells3Q ply_wClk3 N U (ply_wTerm3 T e) [1] = ∅ := by simp [cells3Q, h1, hl]
  have e2 : cells3Q ply_wClk3 N U (ply_wTerm3 T e) [2] = ∅ := by simp [cells3Q, h2, hl]
  generalize cells3Q ply_wClk3 N U (ply_wTerm3 T e) = C at e0 e1 e2 ⊢
  simp only [plyCount, ply_wTerm3, ply_cc, rotationCharge, Fin.sum_univ_two, List.nil_append,
    Fin.val_zero, Fin.val_one, zero_add]
  simp [e0, e1, e2]

/-- The generic mass inequality for the repaired map. -/
theorem maskMass3Q_le_ply (clk : Clocks) (N : ℕ → Finset (Fin L)) (W : Finset (Fin L)) (j : ℕ)
    (hlt : ∀ p s, clk p = some s → s < j) (U : Finset ℤ) (hU : U = img W) (a : LEx L) (D : ℕ)
    (hply : ∀ s < j, ∀ x : Fin L, plyCount clk (cells3Q clk N U a) U s x a [] ≤ D) :
    maskMass (cells3Q clk N U a) U a [] ≤ D * ∑ s ∈ range j, (W ∩ N s).card :=
  maskMass_le_of_ply clk N W j hlt _ (cells3Q_sub clk N U a) U hU a D hply

/-- **3Q-INV**: two labellings of one shadow have the same 3Q cells. -/
theorem cells3Q_inv {pl : PlanC L} {e : CEx L} {τ τ' : CLEx L} (hτ : τ ∈ labelingsC pl e)
    (hτ' : τ' ∈ labelingsC pl e) (clk : Clocks) (N : ℕ → Finset (Fin L)) (U : Finset ℤ) :
    cells3Q clk N U (toL τ) = cells3Q clk N U (toL τ') := by
  have h0 := e3_locEq_labelingsC pl ∅ e τ hτ τ' hτ'
  have h3 := cells3PInv pl e τ τ' hτ hτ' clk N U
  funext p
  have hl : locAt ∅ (toL τ) p = locAt ∅ (toL τ') p := by
    unfold locAt
    rw [h0 p]
  simp only [cells3Q, hl, h3]

/-! ## 5. The physical repaired cells, the repaired ply leaf and its reduction -/

section Physical
variable (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (cut : Note L → Bool)

/-- **The rule 3Q cells of a labelling** of the root `(j, i, t)`. -/
def cells3QR (τ : CLEx L) : Cells L :=
  cells3Q (physicalClock F γ L ω j i t cut) (newCells F γ ω L) (usubF (toL τ)) (toL τ)

end Physical

/-- **The rule 3Q cell map** for the generic encoder `QR3P.Gen`. -/
def cm3Q (F : RuleFam) (γ : ℝ) : Gen.CellMap F γ := fun L ω j i t cut τ => cells3QR F γ L ω j i t cut τ

/-- `CellInv` for the 3Q map: the generic encoder (decoding, rows, `WordFlow`, the top theorems
`Gen.qaStatement_topMg`/`qaStatement_WMg`) applies to it. -/
theorem cellInv_cm3Q (F : RuleFam) (γ : ℝ) : Gen.CellInv (cm3Q F γ) := by
  intro L ω j i t cut τ τ' hτ hτ'
  have hU : usubF (toL τ) = usubF (toL τ') := QPBXEncFInj.usubF_labelingsC _ _ τ hτ τ' hτ'
  show cells3Q (physicalClock F γ L ω j i t cut) (newCells F γ ω L) (usubF (toL τ)) (toL τ) =
    cells3Q (physicalClock F γ L ω j i t cut) (newCells F γ ω L) (usubF (toL τ')) (toL τ')
  rw [hU]
  exact cells3Q_inv hτ hτ' _ _ _

section Budget
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
variable (P : DisorderLaw) (q : QXFinal3.Par)
local notation "F" => (QXFinal3.F3g Crec) P q
local notation "Yref" γ => QPBXTCLink.YRuleF3COg Crec (P := P) (q := q) γ

/-- **PLY-3Q (open run leaf)**: `PlyBound3Pg` with the repaired cells. -/
def PlyBound3Qg (γ : ℝ) (D : ℕ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpC (Yref γ)) L ω j i t,
      ∀ s < j, ∀ x : Fin L,
        plyCount (physicalClock F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t))
          (cells3QR F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t) τ) (usubF (toL τ)) s x
          (toL τ) [] ≤ D

/-- **PLY-GEOM-3Q (open run leaf; paper, `QR_3PPly_log.md` §3)**: the positions of clock `s` whose 3Q cells
hold `x` map (`tp`) to pairwise prefix-incomparable positions of the root's tree; each has a window `W p` of root
cells inside its vertex's cells (L5 (a), extended to all slots and leaf footprints below it), the window is an
interval (L5 (b)), holds a non-repeated cell when a second position exists (L5 (c): uncut creation note over a
word, TREE-LINK, not `Dense`), and contains the root cell of `x` (a run of `N s` lies in one root cell). -/
def PlyGeom3Qg (γ : ℝ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpC (Yref γ)) L ω j i t,
      ∀ s < j, ∀ x : Fin L,
        ∃ (tp : List ℕ → List ℕ) (W : List ℕ → Finset ℕ),
          (∀ p ∈ ply_set (physicalClock F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t))
              (cells3QR F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t) τ) s x (toL τ),
            ∀ p' ∈ ply_set (physicalClock F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t))
              (cells3QR F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t) τ) s x (toL τ),
              p ≠ p' → ¬ tp p <+: tp p') ∧
          (∀ p ∈ ply_set (physicalClock F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t))
              (cells3QR F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t) τ) s x (toL τ),
            W p ⊆ (QUY1Tree.below (QPBXY.rootT F γ L ω j i) (tp p)).biUnion
              (QUY1Tree.leafCells (QPBXY.rootT F γ L ω j i) (QUY1Tree.rootCell (St F γ ω L j)))) ∧
          (∀ p ∈ ply_set (physicalClock F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t))
              (cells3QR F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t) τ) s x (toL τ),
            ∀ b ∈ W p, ∀ c ∈ W p, ∀ d, b ≤ d → d ≤ c → d ∈ W p) ∧
          (∀ p ∈ ply_set (physicalClock F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t))
              (cells3QR F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t) τ) s x (toL τ),
            (∃ p' ∈ ply_set (physicalClock F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t))
              (cells3QR F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t) τ) s x (toL τ), p' ≠ p) →
            ∃ u ∈ W p, u ∉ QUY1Frontier.rep (QUY1Tree.lpos (QPBXY.rootT F γ L ω j i))
              (QUY1Tree.leafCells (QPBXY.rootT F γ L ω j i) (QUY1Tree.rootCell (St F γ ω L j)))) ∧
          (∀ p ∈ ply_set (physicalClock F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t))
              (cells3QR F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t) τ) s x (toL τ),
            QUY1Tree.rootCell (St F γ ω L j) x.val ∈ W p)

variable {Crec P q}

/-- **PLY-3Q at `D = 2` from the geometric leaf.** -/
theorem plyBound3Q_two_of_geom {γ : ℝ} (hg : PlyGeom3Qg Crec P q γ) : PlyBound3Qg Crec P q γ 2 := by
  intro L ω j i t hf τ hτ s hs x
  obtain ⟨tp, W, hA, hW, hiv, hne, hy⟩ := hg L ω j i t hf τ hτ s hs x
  refine plyCount_le_two_of_geom _ _ _ s x _ (QUY1Tree.lpos (QPBXY.rootT F γ L ω j i))
    (QUY1Tree.leafCells (QPBXY.rootT F γ L ω j i) (QUY1Tree.rootCell (St F γ ω L j)))
    (fun p => QUY1Tree.below (QPBXY.rootT F γ L ω j i) (tp p)) W
    (QUY1Tree.rootCell (St F γ ω L j) x.val) (fun p _ => Finset.filter_subset _ _) ?_ hW hiv hne hy
  intro p hp p' hp' hpp'
  exact QUY1Tree.below_disjoint _ (hA p hp p' hp' hpp') (hA p' hp' p hp (Ne.symm hpp'))

/-- **M1 under rule 3Q**: with ply `D`, the 3Q mask mass is at most `309 D n` (as `maskMass3P_le_gradeg`). -/
theorem maskMass3Q_le_gradeg {γ : ℝ} (hγ : (F).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx)
    (hf : CapFail F γ L ω j i t) {D : ℕ} (hply : PlyBound3Qg Crec P q γ D)
    {τ : CLEx L} (hτ : τ ∈ ltsC (toLExpC (Yref γ)) L ω j i t) :
    maskMass (cells3QR F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t) τ) (usubF (toL τ)) (toL τ) [] ≤
      309 * D * grade F γ ω L j i := by
  have hU := QPCodex.tracked_eq_rootWindow (QXFinal.legal_X P.densityBound hγ) hf.1 j i t
    (YRuleC.cut (Yref γ) L ω j i t) (List.mem_filter.mp hτ).1
  have hm := maskMass3Q_le_ply (physicalClock F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t))
    (newCells F γ ω L) (rootS (texShellAtC F γ ω L j i t)) j (clockAt_lt _ _ _) (usubF (toL τ)) hU
    (toL τ) D (hply L ω j i t hf τ hτ)
  have hb := Nat.mul_le_mul_left D (birthSites_leg (Crec := Crec) hγ i t hf)
  have he : D * (309 * grade F γ ω L j i) = 309 * D * grade F γ ω L j i := by
    rw [← Nat.mul_assoc, Nat.mul_comm D 309]
  exact hm.trans (hb.trans he.le)

end Budget

end QR3P
