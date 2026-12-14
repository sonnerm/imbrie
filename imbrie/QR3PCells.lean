import imbrie.QREncCells
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsC
import imbrie.QPBXEncF
import imbrie.QPBXEncFRun
import imbrie.QPBXEncFChkFix
import imbrie.QPBXEncG
import imbrie.QPCodexCellRule
import imbrie.QPCodexCellRuleOps
import imbrie.QPCodexRotationMask
import imbrie.QPLiveMRed

/-! # QR3P · rule 3′: the window-local cell map (no owner dedup)

Round of 2026-12-09 (evening), rule 3′ adopted by Michael. New file only. Log `QR_3P_log.md`,
work order `QR3P_workorder.md`.

**Rule 3′.** At EVERY position `p` of a rotation clock `s` (no owner), the cells are the whole runs
of `N_s = newCells … s` that meet the *local reach* below `p`: the slot sites and the tracked
footprints of opaque leaves below `p`, but **not** the `ndS` of descendant rotations (`loc`, i.e.
`reachF` with the `conj` contribution dropped). `cells3P` is generic in the clock schedule, the
birth sets, the tracked set and the term.

Why the leaf footprints are included (and not only `usubF`): a rotation at `p` is label-transparent
on a run of `N_s` iff the subterm at `p` acts trivially there (`QPBXCarry.hCarry`); the subterm acts
on its slots, on its opaque leaves, and on runs of earlier clocks charged below, which nest inside
runs of `N_s` that already meet the local reach (cells only merge). With `usubF` alone, a change on
a run meeting only an untracked-below leaf footprint would again surface as a slot mismatch (W5).

Proved here (term level unless noted):
* `loc_sub_reachF`, `usubF_sub_loc`: `usubF ≤ loc ≤ reachF`.
* `cells3P_sub`: the 3′ cells at `p` lie in the physical cells of its clock.
* `two_positions_3P` (**non-vacuity**): a term with two positions of one clock whose 3′ cells are
  both nonempty and different (each contains a site the other lacks).
* `maskMass_le_ply`: for ANY cell map inside the clock cells,
  `maskMass ≤ Σ_{s<j} Σ_{x ∈ W ∩ N_s} plyCount s x` (exchange of occurrences, clocks and sites);
  `maskMass_le_of_ply`: with a ply bound `D`, `maskMass ≤ D · Σ_{s<j} |W ∩ N_s|`.
* At `F3g Crec` (physical): `maskMass3P_le_gradeg` (`PlyBound3Pg D → mass ≤ 309 D n`),
  `ops3P_le_gradeg` (`toTermF3`: `≤ 755 n + 16·(309 D n)`).
* Transfer: `codeInj3P`, `decode3P_code`, `fiberLen3P`, `recRows3P`, `keptRows_perm_3P`,
  `wordFlow_3P` for the expansion `toLExp3P` (rule 3 code along the 3′ cells).
* Budget arithmetic: `asmRow_20560` (the `asm_row` condition still holds at `cO = 20560`) and
  `asmRow_not_20600` (it fails at `cO = 20600`). -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX QPRun QPBXM QPT2Cover QPT2Code QPBXT QPBXTC CLEx
open QPBXEncF QPBXEncFChk QPBXEncG QPCodex.CellRule QPCodex.RotationMask
open QREnc QPLiveM

namespace QR3P

variable {L : ℕ}

/-! ## 1. The local reach and the rule 3′ cell map -/

/-- **The local reach** of a node: its slot sites and the tracked footprints of its opaque leaves,
recursively; descendant rotations contribute nothing (`reachF` without the `conj` term). -/
def loc (U : Finset ℤ) : LEx L → Finset ℤ
  | .opq e => U ∩ ndS (TEx.teval e)
  | .un _ S _ _ a => img S ∪ loc U a
  | .word _ S0 _ _ a0 m S _ _ as =>
      img S0 ∪ loc U a0 ∪ (Finset.univ : Finset (Fin m)).biUnion fun k => img (S k) ∪ loc U (as k)

theorem loc_sub_reachF (U : Finset ℤ) : ∀ a : LEx L, loc U a ⊆ reachF U a
  | .opq _ => by simp [loc, reachF]
  | .un k S _ _ a => by
      have ih := loc_sub_reachF U a
      intro x hx
      simp only [loc, Finset.mem_union] at hx
      simp only [reachF, Finset.mem_union]
      rcases hx with hx | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (ih hx))
  | .word _ S0 _ _ a0 m S _ _ as => by
      have ih0 := loc_sub_reachF U a0
      have ihs := fun k => loc_sub_reachF U (as k)
      intro x hx
      simp only [loc, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
      simp only [reachF, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      rcases hx with (hx | hx) | ⟨k, hx | hx⟩
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (ih0 hx))
      · exact Or.inr ⟨k, Or.inl hx⟩
      · exact Or.inr ⟨k, Or.inr (ihs k hx)⟩

theorem usubF_sub_loc (U : Finset ℤ) : ∀ a : LEx L, usubF a ⊆ loc U a
  | .opq _ => by simp [usubF]
  | .un k S _ _ a => by
      have ih := usubF_sub_loc U a
      intro x hx
      simp only [usubF, Finset.mem_union] at hx
      simp only [loc, Finset.mem_union]
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (ih hx)
  | .word _ S0 _ _ a0 m S _ _ as => by
      have ih0 := usubF_sub_loc U a0
      have ihs := fun k => usubF_sub_loc U (as k)
      intro x hx
      simp only [usubF, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
      simp only [loc, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      rcases hx with (hx | hx) | ⟨k, hx | hx⟩
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (ih0 hx))
      · exact Or.inr ⟨k, Or.inl hx⟩
      · exact Or.inr ⟨k, Or.inr (ihs k hx)⟩

/-- The local reach of the node at position `p` (empty if there is none). -/
def locAt (U : Finset ℤ) (a : LEx L) (p : List ℕ) : Finset ℤ :=
  ((atP a p).map (loc U)).getD ∅

/-- **Rule 3′**: at every position of clock `s`, the whole runs of `N s` meeting the local reach
below the position; no cells where there is no clock. No owner dedup. -/
def cells3P (clk : Clocks) (N : ℕ → Finset (Fin L)) (U : Finset ℤ) (a : LEx L) : Cells L :=
  fun p =>
    match clk p with
    | some s => runsMeet (N s) (sites L (locAt U a p))
    | none => ∅

/-- The 3′ cells lie in the cells of the clock's step (so a 3′ mask is a sub-mask of the physical
one, `QPCodex.CellRule.physicalCells`). -/
theorem cells3P_sub (clk : Clocks) (N : ℕ → Finset (Fin L)) (U : Finset ℤ) (a : LEx L) (p : List ℕ) :
    cells3P clk N U a p ⊆ ((clk p).map N).getD ∅ := by
  unfold cells3P
  cases clk p with
  | none => simp
  | some s => simp [runsMeet]

/-- At a position whose node is `n`, the local reach is `loc U n`. -/
theorem locAt_of {U : Finset ℤ} {a n : LEx L} {p : List ℕ} (h : atP a p = some n) :
    locAt U a p = loc U n := by
  simp [locAt, h]

/-! ## 2. Non-vacuity: two positions of one clock keep nonempty, different cells -/

section Witness

/-- The birth set of the witness: two separated sites `1` and `5` of an 8-site chain. -/
def wN : ℕ → Finset (Fin 8) := fun _ => {1, 5}

/-- A leaf with empty footprint. -/
def wLeaf : LEx 8 := .opq (.leaf .ref 0)

/-- The witness term: a word whose seed and only colleague are both rotations (clock 0), the seed
with slot `{1}`, the colleague with slot `{5}`. -/
def wTerm : LEx 8 :=
  .word 1 ∅ 0 0 (.un (.conj 1) {1} 0 0 wLeaf) 1 (fun _ => ∅) (fun _ => 0) (fun _ => 0)
    (fun _ => .un (.conj 1) {5} 0 0 wLeaf)

/-- Its clock: both rotation positions `[0]` (seed) and `[1]` (colleague) carry clock `0`. -/
def wClk : Clocks := fun p => if p = [0] ∨ p = [1] then some 0 else none

theorem w_loc0 : locAt (∅ : Finset ℤ) wTerm [0] = img ({1} : Finset (Fin 8)) := by
  rw [locAt_of (n := .un (.conj 1) {1} 0 0 wLeaf) (by simp [wTerm, atP])]
  simp [loc, wLeaf]

theorem w_loc1 : locAt (∅ : Finset ℤ) wTerm [1] = img ({5} : Finset (Fin 8)) := by
  rw [locAt_of (n := .un (.conj 1) {5} 0 0 wLeaf) (by simp [wTerm, atP])]
  simp [loc, wLeaf]

theorem w_sites (x : Fin 8) : sites 8 (img ({x} : Finset (Fin 8))) = {x} := by
  ext y
  simp only [sites, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨z, hz, he⟩ := QPBXBitsGeo.mem_img'.mp h
    rw [Finset.mem_singleton] at hz
    subst hz
    exact Fin.ext (by exact_mod_cast he.symm)
  · rintro rfl
    exact QPBXBitsGeo.mem_img'.mpr ⟨y, Finset.mem_singleton_self _, rfl⟩

/-- `1` and `5` are in different runs of `{1, 5}` (site `3` is missing). -/
theorem w_not_sameRun : ¬ sameRun (img (wN 0)) ((((1 : Fin 8) : ℕ)) : ℤ) ((((5 : Fin 8) : ℕ)) : ℤ) := by
  intro h
  have h3 := h 3 (by norm_num) (by norm_num)
  obtain ⟨z, hz, he⟩ := QPBXBitsGeo.mem_img'.mp h3
  simp only [wN, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> simp at he

theorem w_not_sameRun' : ¬ sameRun (img (wN 0)) ((((5 : Fin 8) : ℕ)) : ℤ) ((((1 : Fin 8) : ℕ)) : ℤ) := by
  intro h
  apply w_not_sameRun
  intro w h1 h2
  exact h w (by rw [min_comm]; exact h1) (by rw [max_comm]; exact h2)

theorem w_cells0 : cells3P wClk wN ∅ wTerm [0] = runsMeet (wN 0) {1} := by
  simp only [cells3P, wClk, true_or, ↓reduceIte, w_loc0, w_sites]

theorem w_cells1 : cells3P wClk wN ∅ wTerm [1] = runsMeet (wN 0) {5} := by
  simp only [cells3P, wClk, List.cons.injEq, and_true, or_true, ↓reduceIte, w_loc1, w_sites]

/-- **Non-vacuity of rule 3′**: the two positions `[0]` and `[1]` of the witness carry the same clock,
both keep nonempty cells, and the cells differ (each holds a site the other lacks). Under the owner
dedup `QREnc.cellsR` exactly one of them would be empty (`QREnc.dedup_two_positions`). -/
theorem two_positions_3P :
    wClk [0] = some 0 ∧ wClk [1] = some 0 ∧
      (1 : Fin 8) ∈ cells3P wClk wN ∅ wTerm [0] ∧ (5 : Fin 8) ∉ cells3P wClk wN ∅ wTerm [0] ∧
      (5 : Fin 8) ∈ cells3P wClk wN ∅ wTerm [1] ∧ (1 : Fin 8) ∉ cells3P wClk wN ∅ wTerm [1] := by
  refine ⟨by simp [wClk], by simp [wClk], ?_, ?_, ?_, ?_⟩
  · rw [w_cells0]
    exact inter_sub_runsMeet _ _ (by simp [wN])
  · rw [w_cells0]
    intro h
    obtain ⟨_, y, hy, hr⟩ := Finset.mem_filter.mp h
    rw [Finset.mem_inter, Finset.mem_singleton] at hy
    rw [hy.1] at hr
    exact w_not_sameRun' hr
  · rw [w_cells1]
    exact inter_sub_runsMeet _ _ (by simp [wN])
  · rw [w_cells1]
    intro h
    obtain ⟨_, y, hy, hr⟩ := Finset.mem_filter.mp h
    rw [Finset.mem_inter, Finset.mem_singleton] at hy
    rw [hy.1] at hr
    exact w_not_sameRun hr

end Witness

/-! ## 3. The generic mass inequality -/

/-- **The ply count** of a site `x` at clock `s`: the number of rotation occurrences of clock `s`
whose cells contain `x`. -/
def plyCount (clk : Clocks) (cells : Cells L) (U : Finset ℤ) (s : ℕ) (x : Fin L) :
    LEx L → List ℕ → ℕ :=
  rotationCharge (fun p _ _ => if clk p = some s ∧ x ∈ cells p then 1 else 0) U

/-- The rotation fold is monotone in its price. -/
theorem rotationCharge_mono (f g : List ℕ → Op L → Finset ℤ → ℕ) (U : Finset ℤ)
    (h : ∀ p T R, f p T R ≤ g p T R) :
    ∀ (a : LEx L) (pos : List ℕ), rotationCharge f U a pos ≤ rotationCharge g U a pos
  | .opq _, _ => le_rfl
  | .un k S _ _ a, pos => by
      simp only [rotationCharge]
      refine Nat.add_le_add ?_ (rotationCharge_mono f g U h a _)
      cases k <;> simp [h]
  | .word _ _ _ _ a0 _ _ _ _ as, pos => by
      simp only [rotationCharge]
      exact Nat.add_le_add (rotationCharge_mono f g U h a0 _)
        (Finset.sum_le_sum fun k _ => rotationCharge_mono f g U h (as k) _)

private theorem img_card_le (S : Finset (Fin L)) : (img S).card ≤ S.card := by
  have himg : img S = S.image (fun i : Fin L => (i.val : ℤ)) := by
    ext z
    exact QPBXBitsGeo.mem_img'.trans Finset.mem_image.symm
  rw [himg]
  exact Finset.card_image_le

private theorem mask_sub_img (T : Op L) (N W : Finset (Fin L)) (R : Finset ℤ) :
    mask T N (img W) R ⊆ img (W ∩ N) := by
  intro z hz
  simp only [mask, keptSites, Finset.mem_inter] at hz
  obtain ⟨⟨hzW, _⟩, hzK⟩ := hz
  obtain ⟨i, hi, rfl⟩ := QPBXBitsGeo.mem_img'.mp hzW
  obtain ⟨k, hk, he⟩ := QPBXBitsGeo.mem_img'.mp hzK
  have hki : k = i := Fin.ext (by exact_mod_cast he)
  subst hki
  exact QPBXBitsGeo.mem_img'.mpr
    ⟨k, Finset.mem_inter.mpr ⟨hi, (Finset.mem_filter.mp hk).1⟩, rfl⟩

/-- One rotation: its mask is paid by the sites of `W` in its cells, sorted by the clock. -/
private theorem node_bound (clk : Clocks) (N : ℕ → Finset (Fin L)) (W : Finset (Fin L)) (j : ℕ)
    (hlt : ∀ p s, clk p = some s → s < j) (cells : Cells L)
    (hsub : ∀ p, cells p ⊆ ((clk p).map N).getD ∅) (p : List ℕ) (T : Op L) (R : Finset ℤ) :
    (mask T (cells p) (img W) R).card ≤
      ∑ s ∈ range j, ∑ x ∈ W ∩ N s, if clk p = some s ∧ x ∈ cells p then 1 else 0 := by
  have h1 : (mask T (cells p) (img W) R).card ≤ (W ∩ cells p).card :=
    (Finset.card_le_card (mask_sub_img T (cells p) W R)).trans (img_card_le _)
  refine h1.trans ?_
  cases hc : clk p with
  | none =>
    have : cells p = ∅ := by
      have := hsub p
      rw [hc] at this
      exact Finset.subset_empty.mp (by simpa using this)
    simp [this]
  | some t =>
    have hN : cells p ⊆ N t := by simpa [hc] using hsub p
    have he : (W ∩ cells p).card = ∑ x ∈ W ∩ N t, if some t = some t ∧ x ∈ cells p then 1 else 0 := by
      simp only [true_and]
      rw [Finset.sum_boole]
      simp only [Nat.cast_id]
      congr 1
      ext x
      simp only [Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨hw, hx⟩
        exact ⟨⟨hw, hN hx⟩, hx⟩
      · rintro ⟨⟨hw, _⟩, hx⟩
        exact ⟨hw, hx⟩
    rw [he]
    exact Finset.single_le_sum
      (f := fun s => ∑ x ∈ W ∩ N s, if some t = some s ∧ x ∈ cells p then 1 else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (hlt p t hc))

/-- **The generic mass inequality.** For any cell map inside the clock cells, the mask mass is at
most the ply counts of the newborn window sites, summed over clocks and sites. -/
theorem maskMass_le_ply (clk : Clocks) (N : ℕ → Finset (Fin L)) (W : Finset (Fin L)) (j : ℕ)
    (hlt : ∀ p s, clk p = some s → s < j) (cells : Cells L)
    (hsub : ∀ p, cells p ⊆ ((clk p).map N).getD ∅) (a : LEx L) (pos : List ℕ) :
    maskMass cells (img W) a pos ≤
      ∑ s ∈ range j, ∑ x ∈ W ∩ N s, plyCount clk cells (img W) s x a pos := by
  unfold maskMass plyCount
  calc rotationCharge (fun p T R => (mask T (cells p) (img W) R).card) (img W) a pos
      ≤ rotationCharge (fun p _ _ => ∑ s ∈ range j, ∑ x ∈ W ∩ N s,
          if clk p = some s ∧ x ∈ cells p then 1 else 0) (img W) a pos :=
        rotationCharge_mono _ _ _ (fun p T R => node_bound clk N W j hlt cells hsub p T R) a pos
    _ = _ := by
        rw [rotationCharge_sum]
        exact Finset.sum_congr rfl fun s _ => rotationCharge_sum _ _ _ _ _

/-- **Mass from a ply bound**: `maskMass ≤ D · Σ_{s<j} |W ∩ N_s|` (any tracked set equal to `img W`). -/
theorem maskMass_le_of_ply (clk : Clocks) (N : ℕ → Finset (Fin L)) (W : Finset (Fin L)) (j : ℕ)
    (hlt : ∀ p s, clk p = some s → s < j) (cells : Cells L)
    (hsub : ∀ p, cells p ⊆ ((clk p).map N).getD ∅) (U : Finset ℤ) (hU : U = img W) (a : LEx L)
    (D : ℕ) (hply : ∀ s < j, ∀ x : Fin L, plyCount clk cells U s x a [] ≤ D) :
    maskMass cells U a [] ≤ D * ∑ s ∈ range j, (W ∩ N s).card := by
  subst hU
  refine (maskMass_le_ply clk N W j hlt cells hsub a []).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs => ?_
  calc _ ≤ ∑ _x ∈ W ∩ N s, D := Finset.sum_le_sum fun x _ => hply s (Finset.mem_range.mp hs) x
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- The 3′ instance of the generic inequality. -/
theorem maskMass3P_le_ply (clk : Clocks) (N : ℕ → Finset (Fin L)) (W : Finset (Fin L)) (j : ℕ)
    (hlt : ∀ p s, clk p = some s → s < j) (U : Finset ℤ) (hU : U = img W) (a : LEx L) (D : ℕ)
    (hply : ∀ s < j, ∀ x : Fin L, plyCount clk (cells3P clk N U a) U s x a [] ≤ D) :
    maskMass (cells3P clk N U a) U a [] ≤ D * ∑ s ∈ range j, (W ∩ N s).card :=
  maskMass_le_of_ply clk N W j hlt _ (cells3P_sub clk N U a) U hU a D hply

/-! ## 4. The physical 3′ cells -/

section Physical
variable (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (cut : Note L → Bool)

/-- **The rule 3′ cells of a labelling** of the root `(j, i, t)`: physical clock, physical births,
global tracked set `usubF (toL τ)`, local reach read in `toL τ`. -/
def cells3PR (τ : CLEx L) : Cells L :=
  cells3P (physicalClock F γ L ω j i t cut) (newCells F γ ω L) (usubF (toL τ)) (toL τ)

/-- The 3′ mask mass of a physical labelling with ply `D` is at most `D` times the newborn
root-window sites, summed over earlier clocks. -/
theorem maskMass3PR_le {C θ β : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ β K) (hω : AJGood.UnitBox ω) {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t)) (D : ℕ)
    (hply : ∀ s < j, ∀ x : Fin L, plyCount (physicalClock F γ L ω j i t cut)
      (cells3PR F γ L ω j i t cut τ) (usubF (toL τ)) s x (toL τ) [] ≤ D) :
    maskMass (cells3PR F γ L ω j i t cut τ) (usubF (toL τ)) (toL τ) [] ≤
      D * ∑ s ∈ range j, (rootS (texShellAtC F γ ω L j i t) ∩ newCells F γ ω L s).card :=
  maskMass3P_le_ply _ _ _ j (clockAt_lt cut _ _) _
    (QPCodex.tracked_eq_rootWindow h hω j i t cut hτ) _ D hply

end Physical

/-! ## 5. The ply leaf and the mass / OPS consequences at `F3g Crec` -/

section Budget
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
variable (P : DisorderLaw) (q : QXFinal3.Par)
local notation "F" => (QXFinal3.F3g Crec) P q
local notation "Yref" γ => QPBXTCLink.YRuleF3COg Crec (P := P) (q := q) γ

/-- **PLY-3P (open run leaf)**: at a capped `F3g` root, for every surviving labelling, every clock
`s < j` and every site `x`, at most `D` rotation occurrences of clock `s` hold `x` in their 3′ cells.
Paper (`QR_3P_log.md` §1): true at `D = 2`, false at `D = 1` in general. -/
def PlyBound3Pg (γ : ℝ) (D : ℕ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpC (Yref γ)) L ω j i t,
      ∀ s < j, ∀ x : Fin L,
        plyCount (physicalClock F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t))
          (cells3PR F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t) τ) (usubF (toL τ)) s x
          (toL τ) [] ≤ D

variable {Crec P q}

/-- **M1 under rule 3′**: with ply `D`, the 3′ mask mass is at most `309 D n`. -/
theorem maskMass3P_le_gradeg {γ : ℝ} (hγ : (F).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx)
    (hf : CapFail F γ L ω j i t) {D : ℕ} (hply : PlyBound3Pg Crec P q γ D)
    {τ : CLEx L} (hτ : τ ∈ ltsC (toLExpC (Yref γ)) L ω j i t) :
    maskMass (cells3PR F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t) τ) (usubF (toL τ)) (toL τ) [] ≤
      309 * D * grade F γ ω L j i := by
  have hm := maskMass3PR_le F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t)
    (QXFinal.legal_X P.densityBound hγ) hf.1 (List.mem_filter.mp hτ).1 D (hply L ω j i t hf τ hτ)
  have hb := Nat.mul_le_mul_left D (birthSites_leg (Crec := Crec) hγ i t hf)
  have he : D * (309 * grade F γ ω L j i) = 309 * D * grade F γ ω L j i := by rw [← Nat.mul_assoc, Nat.mul_comm D 309]
  exact hm.trans (hb.trans he.le)

/-- **OPS under rule 3′** (rule-3 code, before W1's chains): with ply `D`,
`ops ≤ 755 n + 16 · (309 D n)` (`D = 1`: `5699 n`; `D = 2`: `10643 n`). -/
theorem ops3P_le_gradeg {γ : ℝ} (hγ : (F).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx)
    (hf : CapFail F γ L ω j i t) {D : ℕ} (hply : PlyBound3Pg Crec P q γ D)
    {τ : CLEx L} (hτ : τ ∈ ltsC (toLExpC (Yref γ)) L ω j i t)
    (plusAt : ℕ → Config L) (val : QPT2Cat.KRow → ℝ) (keep : SInfo L → QPT2Cat.KRow → Bool)
    (c : ℤ) (piv : PX.FH.BirthRec → Bool) :
    (QPT2Code.compile (toTermF3 (cells3PR F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t) τ) plusAt val
      keep c piv (toL τ)).flow).length ≤ 755 * grade F γ ω L j i + 16 * (309 * D * grade F γ ω L j i) := by
  have ho : 4 + QPBXFlow.opsB (toL τ) ≤ 151 * grade F γ ω L j i := by
    exact_mod_cast QPBXRun.opsRun_F3O_Kg γ hγ (QPBXTCCresFin.spine_F3g hγ)
      (QPBXTCCresFin.coinc_F3g hγ _) (Ko := 151) le_rfl L ω j i t hf τ hτ
  have hm := maskMass3P_le_gradeg hγ i t hf hply hτ
  set cl := cells3PR F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t) τ
  have hc := cpF3_le_maskMass cl (usubF (toL τ)) (toL τ) []
  have hp := portF3_le_cpF3 cl (usubF (toL τ)) (toL τ) []
  have hl := opsCF3 cl plusAt val keep c piv (toL τ)
  generalize 309 * D * grade F γ ω L j i = X at hm ⊢
  omega

end Budget

/-! ## 6. Transfer: decoding, rows and `WordFlow` along the 3′ cells -/

section Exp
variable {F : RuleFam} {γ : ℝ}

/-- **The 3′ expansion**: the labellings of `toLExpC Y`, coded by the third rule along the 3′ cells
of each labelling. -/
def toLExp3P (Y : YRuleC F γ) : LExpC F γ where
  lt := (toLExpC Y).lt
  code := fun L ω j i t τ =>
    toTermF3 (cells3PR F γ L ω j i t (Y.cut L ω j i t) τ) (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun σ _ => Y.keep L ω j i t τ σ) (CD.lo (key F γ ω L j i) + 1) (pivRC Y L ω j i t) (toL τ)

/-- **CODE-INJ-3P**: injective on the labellings of every root (the cells may differ between the two
labellings: `QREnc.toTermF3_inj` is universal in the cell maps). -/
theorem codeInj3P (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) :
    ((toLExp3P Y).lt L ω j i t).Nodup ∧
      ∀ τ ∈ (toLExp3P Y).lt L ω j i t, ∀ τ' ∈ (toLExp3P Y).lt L ω j i t,
        (toLExp3P Y).code L ω j i t τ = (toLExp3P Y).code L ω j i t τ' → τ = τ' :=
  ⟨QPBXLabInj.nodup_labelingsC _ _, fun τ hτ τ' hτ' h =>
    toTermF3_inj _ _ _ _ _ _ _ _ _ _ _ τ τ' hτ hτ' h⟩

/-- The decoder: the first labelling whose 3′ code is `T`. -/
def decode3P (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (T : Term) : Option (CLEx L) :=
  ((toLExp3P Y).lt L ω j i t).find? fun τ => decide ((toLExp3P Y).code L ω j i t τ = T)

/-- **DECODE-3P.** -/
theorem decode3P_code (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) {τ : CLEx L} (hτ : τ ∈ (toLExp3P Y).lt L ω j i t) :
    decode3P Y L ω j i t ((toLExp3P Y).code L ω j i t τ) = some τ :=
  find?_inv _ _ (codeInj3P Y L ω j i t).2 hτ

/-- **FIBER-LEN-3P at `C_f = 0`.** -/
theorem fiberLen3P (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (T : Term) :
    ((ltsC (toLExp3P Y) L ω j i t).filter
      fun τ => decide ((toLExp3P Y).code L ω j i t τ = T)).length ≤ 1 := by
  obtain ⟨hnd, hinj⟩ := codeInj3P Y L ω j i t
  refine QPBXLab.length_le_one_of_eq _ ((hnd.filter _).filter _) ?_
  intro a ha b hb
  obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
  obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb
  have hca : (toLExp3P Y).code L ω j i t a = T := by simpa using ha2
  have hcb : (toLExp3P Y).code L ω j i t b = T := by simpa using hb2
  exact hinj a (List.mem_filter.mp ha1).1 b (List.mem_filter.mp hb1).1 (hca.trans hcb.symm)

/-- **REC-3P**: the decoded kept rows of the 3′ code are a permutation of the term's rows. -/
theorem recRows3P (Y : YRuleC F γ) {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC (Y.cut L ω j i t)) (texShellAtC F γ ω L j i t)) :
    (QPBX.keptRows F γ L ω j i ((toLExp3P Y).code L ω j i t τ)).Perm
      (keptRowsOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun σ _ => Y.keep L ω j i t τ σ)
        (toL τ)) := by
  change (QPBX.keptRows F γ L ω j i (toTermF3 _ _ _ _ _ _ (toL τ))).Perm _
  rw [toTermF3_eq_G]
  exact QPBXEncFRec.recRowsG F γ L ω j i t (Y.cut L ω j i t) _ (pivRC Y L ω j i t) τ hτ _

/-- The kept rows of the 3′ code are those of the canonical code. -/
theorem keptRows_perm_3P (Y : YRuleC F γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L}
    (hτ : τ ∈ ltsC (toLExp3P Y) L ω j i t) :
    (QPBX.keptRows F γ L ω j i ((toLExp3P Y).code L ω j i t τ)).Perm
      (QPBX.keptRows F γ L ω j i ((toLExpC Y).code L ω j i t τ)) := by
  have hτl : τ ∈ labelingsC (stdPlanC (Y.cut L ω j i t)) (texShellAtC F γ ω L j i t) :=
    (List.mem_filter.mp hτ).1
  have h2 := hRecRowsCC F γ L ω j i t (Y.cut L ω j i t)
    (fun σ _ => Y.keep L ω j i t τ σ) (pivRC Y L ω j i t) τ hτl
  exact (recRows3P Y hτl).trans h2.symm

/-- The 3′ codes are word-only. -/
theorem wordFlow_3P (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) :
    QPBXW3.WordFlow ((toLExp3P Y).code L ω j i t τ).flow :=
  wordFlow_toTermF3 _ _ _ _ _ _ _

end Exp

/-! ## 7. Budget arithmetic of the operation constant -/

/-- The `asm_row` condition of `QUConst` (`(20 cO + 2 cB + 3 cW + 1) log 2 ≤ CT2 / 2`, `CT2 = 10^6`)
still holds at `cO = 20560` with `cB = 50000`, `cW = 70000`. -/
theorem asmRow_20560 :
    ((20 * 20560 + 2 * 50000 + 3 * 70000 + 1 : ℝ)) * Real.log 2 ≤ (10 : ℝ) ^ 6 / 2 := by
  have h := Real.log_two_lt_d9
  nlinarith

/-- … and fails at `cO = 20600`: the operation constant cannot rise by more than `600` there. -/
theorem asmRow_not_20600 :
    ¬ ((20 * 20600 + 2 * 50000 + 3 * 70000 + 1 : ℝ)) * Real.log 2 ≤ (10 : ℝ) ^ 6 / 2 := by
  have h := Real.log_two_gt_d9
  intro h'
  nlinarith

/-- **The 3′ OPS overflow at ply 2.** W1's chains double the code (`opsQC_le_two`), so the proved
route gives `2 · (755 + 16 · 618) n = 21286 n > 20000 n`; even the exact chain exchange (rotation
ports doubled only) gives `755 + 32 · 618 = 20531 > 20000`. At ply 1 both fit. -/
theorem ops_budget_3P :
    20000 < 2 * (755 + 16 * (309 * 2)) ∧ 20000 < 755 + 32 * (309 * 2) ∧
      2 * (755 + 16 * (309 * 1)) ≤ 20000 ∧ 755 + 32 * (309 * 2) ≤ 20560 := by
  norm_num

end QR3P
