import imbrie.QREncAsm
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsC
import imbrie.QPBXEncF
import imbrie.QPBXTCLinkF3
import imbrie.QXFinal3
import imbrie.QPCodexCellRule

/-! # QREB · the encoder bounds M3 (window) and M5 (hard residual): frozen reductions

Round of 2026-12-09, designer for M3/M5. New file only. Verdicts and the work order are in
`QR_EB_log.md` and `QREB_workorder.md`.

* **M5** (`QREnc.HardResidualBoundR`): split into its four components, each a named leaf with its
  own constant (`AncBoundR`, `JmpBoundR`, `LeafBoundR`, `RotBoundR`); the target follows whenever
  the four constants sum to at most `122716` (`hardResidualR_of_parts`). This is exact (no slack):
  `hardBitsR` is by definition the sum of the four fields of `partsR`.
* **M3** (`QREnc.LabelBoundR`): **equivalent** to the existence, on every surviving capped term, of
  *some* guide whose restricted first-pass window is `≤ w n` (`labelBoundR_iff_guide`). The guide may
  depend on the term. The roadmap's sufficient condition `2·labHull ≤ 35000 n` is the special case of
  the charge-free guide (`QREnc.labF3_le_labHull`); it is false on deep capped shells
  (`QU_PLAN_NEST.md` V1, `QUNCLab.not_labRun_F3O`), so the leaf to prove is `GuideWinR` along a
  *charging* guide.

Every statement has a sibling at a constant record (`…g`). -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPT2Cat QPT2Cover QPBXT QPBXTC CLEx
open QPBXEncF QPBXTCLink QXFinal3
open QPCodex.CellRule QREnc

namespace QREB

/-! ## 1. M5: the four components -/

section M5
variable (P : DisorderLaw)
local notation "F" => F3 P QUConst.qStar
local notation "Yref" γ => YRuleF3CO (P := P) (q := QUConst.qStar) γ

/-- **M5a, word-anchor moves**: `4 · anc ≤ K n` on every surviving capped term. -/
def AncBoundR (γ : ℝ) (K : ℕ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpR (Yref γ)) L ω j i t,
      4 * (partsR (Yref γ) L ω j i t τ).anc ≤ K * grade F γ ω L j i

/-- **M5b, connector jumps**: `4 · jmp ≤ K n`. -/
def JmpBoundR (γ : ℝ) (K : ℕ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpR (Yref γ)) L ω j i t,
      4 * (partsR (Yref γ) L ω j i t τ).jmp ≤ K * grade F γ ω L j i

/-- **M5c, opaque leaves**: `4 · leaf ≤ K n`. -/
def LeafBoundR (γ : ℝ) (K : ℕ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpR (Yref γ)) L ω j i t,
      4 * (partsR (Yref γ) L ω j i t τ).leaf ≤ K * grade F γ ω L j i

/-- **M5d, rotation ports**: `4 · rot ≤ K n`. -/
def RotBoundR (γ : ℝ) (K : ℕ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpR (Yref γ)) L ω j i t,
      4 * (partsR (Yref γ) L ω j i t τ).rot ≤ K * grade F γ ω L j i

/-- **M5 from its four components** (exact: `hardBitsR` is the sum of the four fields). -/
theorem hardResidualR_of_parts {γ : ℝ} {Ka Kj Kl Kr : ℕ} (ha : AncBoundR P γ Ka)
    (hj : JmpBoundR P γ Kj) (hl : LeafBoundR P γ Kl) (hr : RotBoundR P γ Kr)
    (hK : Ka + Kj + Kl + Kr ≤ 122716) : HardResidualBoundR P γ := by
  intro L ω j i t hf τ hτ
  have h1 := ha L ω j i t hf τ hτ
  have h2 := hj L ω j i t hf τ hτ
  have h3 := hl L ω j i t hf τ hτ
  have h4 := hr L ω j i t hf τ hτ
  have h5 := Nat.mul_le_mul_right (grade F γ ω L j i) hK
  simp only [hardBitsR]
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at h5
  omega

/-- The four components are exactly the hard residual (so the split loses nothing). -/
theorem parts_of_hardResidualR {γ : ℝ} (h : HardResidualBoundR P γ) :
    AncBoundR P γ 122716 ∧ JmpBoundR P γ 122716 ∧ LeafBoundR P γ 122716 ∧ RotBoundR P γ 122716 := by
  refine ⟨fun L ω j i t hf τ hτ => ?_, fun L ω j i t hf τ hτ => ?_, fun L ω j i t hf τ hτ => ?_,
    fun L ω j i t hf τ hτ => ?_⟩ <;>
  · have h1 := h L ω j i t hf τ hτ
    simp only [hardBitsR] at h1
    omega

end M5

/-! ## 2. M3: the window is the existence of one good guide -/

section M3
variable (P : DisorderLaw)

/-- **M3 leaf, guide form**: on every surviving capped term some guide (chosen per term) has a
restricted first-pass window `≤ w n`. -/
def GuideWinR (q : Par) (γ : ℝ) (w : ℕ) : Prop :=
  ∀ L ω j (i : (St (F3 P q) γ ω L j).ord.idx) (t : ShellIx (St (F3 P q) γ ω L j).aIdx),
    CapFail (F3 P q) γ L ω j i t → ∀ τ ∈ ltsC (toLExpR (YRuleF3CO (P := P) (q := q) γ)) L ω j i t,
      ∃ g : Gd, costF3 (cellsR (F3 P q) γ L ω j i t ((YRuleF3CO (P := P) (q := q) γ).cut L ω j i t))
        (plusRun (F3 P q) γ ω L) (QPT2RL.actRow (F3 P q) γ L ω)
        (fun (σ : SInfo L) (_ : KRow) => (YRuleF3CO (P := P) (q := q) γ).keep L ω j i t τ σ)
        (CD.lo (key (F3 P q) γ ω L j i) + 1) (toL τ) g ≤ w * grade (F3 P q) γ ω L j i

/-- **`LabelBoundR` is exactly `GuideWinR`** (`labF3` is the least window over guides). -/
theorem labelBoundR_iff_guide (q : Par) (γ : ℝ) (w : ℕ) :
    LabelBoundR P q γ w ↔ GuideWinR P q γ w := by
  constructor
  · intro h L ω j i t hf τ hτ
    exact ⟨_, (costF3_gOpt3 _ _ _ _ _ _).trans_le (h L ω j i t hf τ hτ)⟩
  · intro h L ω j i t hf τ hτ
    obtain ⟨g, hg⟩ := h L ω j i t hf τ hτ
    exact (labF3_le_costF3 _ _ _ _ _ _ g).trans hg

end M3

/-! ## 4. The visiting order of a word (for M5a) -/

section Topo

/-- **TOPO-ADJ** (frozen, Sonnet): along the greedy linear extension of an acyclic contact order,
each step either moves right or follows a contact edge. -/
def TopoAdjStmt : Prop :=
  ∀ (k : ℕ) (e : Fin k → Fin k → Bool) (a : Fin k → ℤ) (rk : Fin k → ℕ),
    (∀ x y, e x y = true → rk x < rk y) →
      List.IsChain (fun x y => a x ≤ a y ∨ e x y = true) (topoF e a)

/-- **The contact order of a word is acyclic**: a rank strictly increasing along every edge
(left colleagues by decreasing index, the seed, right colleagues by increasing index). -/
theorem edgeW_rank {m : ℕ} (sd : ℕ → Bool) (rch : Fin (m + 1) → Finset ℤ) :
    ∃ rk : Fin (m + 1) → ℕ, ∀ x y, QPBXEncFInj.edgeW sd rch x y = true → rk x < rk y := by
  refine ⟨fun x => if x.val = 0 then m + 1 else if sd x.val then m + 1 - x.val else m + 1 + x.val,
    fun x y h => ?_⟩
  simp only [QPBXEncFInj.edgeW, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hne, _⟩, hp⟩ := h
  have hx := x.isLt
  have hy := y.isLt
  have hne' : x.val ≠ y.val := fun h' => hne (Fin.ext h')
  unfold pbF at hp
  by_cases hx0 : x.val = 0
  · have hy0 : y.val ≠ 0 := by omega
    simp only [hx0, ↓reduceIte, Bool.not_eq_true'] at hp ⊢
    simp [hy0, hp]
    exact Fin.lt_def.mpr (by simp only [Fin.val_zero]; omega)
  · by_cases hy0 : y.val = 0
    · simp only [hx0, hy0, ↓reduceIte] at hp ⊢
      simp [hp]
      omega
    · simp only [hx0, hy0, ↓reduceIte] at hp ⊢
      cases hsx : sd x.val <;> cases hsy : sd y.val <;> simp [hsx, hsy] at hp ⊢ <;> omega

end Topo

/-! ## 3. Generic siblings at a constant record -/

set_option linter.unusedSectionVars false

section G
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw)
local notation "F" => (F3g Crec) P QUConst.qStar
local notation "Yref" γ => YRuleF3COg Crec (P := P) (q := QUConst.qStar) γ

def AncBoundRg (γ : ℝ) (K : ℕ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpR (Yref γ)) L ω j i t,
      4 * (partsR (Yref γ) L ω j i t τ).anc ≤ K * grade F γ ω L j i

def JmpBoundRg (γ : ℝ) (K : ℕ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpR (Yref γ)) L ω j i t,
      4 * (partsR (Yref γ) L ω j i t τ).jmp ≤ K * grade F γ ω L j i

def LeafBoundRg (γ : ℝ) (K : ℕ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpR (Yref γ)) L ω j i t,
      4 * (partsR (Yref γ) L ω j i t τ).leaf ≤ K * grade F γ ω L j i

def RotBoundRg (γ : ℝ) (K : ℕ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpR (Yref γ)) L ω j i t,
      4 * (partsR (Yref γ) L ω j i t τ).rot ≤ K * grade F γ ω L j i

theorem hardResidualR_of_partsg {γ : ℝ} {Ka Kj Kl Kr : ℕ} (ha : AncBoundRg Crec P γ Ka)
    (hj : JmpBoundRg Crec P γ Kj) (hl : LeafBoundRg Crec P γ Kl) (hr : RotBoundRg Crec P γ Kr)
    (hK : Ka + Kj + Kl + Kr ≤ 122716) : HardResidualBoundRg Crec P γ := by
  intro L ω j i t hf τ hτ
  have h1 := ha L ω j i t hf τ hτ
  have h2 := hj L ω j i t hf τ hτ
  have h3 := hl L ω j i t hf τ hτ
  have h4 := hr L ω j i t hf τ hτ
  have h5 := Nat.mul_le_mul_right (grade F γ ω L j i) hK
  simp only [hardBitsR]
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at h5
  omega

def GuideWinRg (q : Par) (γ : ℝ) (w : ℕ) : Prop :=
  ∀ L ω j (i : (St (F3g Crec P q) γ ω L j).ord.idx) (t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx),
    CapFail (F3g Crec P q) γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpR (YRuleF3COg Crec (P := P) (q := q) γ)) L ω j i t,
      ∃ g : Gd, costF3 (cellsR (F3g Crec P q) γ L ω j i t
          ((YRuleF3COg Crec (P := P) (q := q) γ).cut L ω j i t))
        (plusRun (F3g Crec P q) γ ω L) (QPT2RL.actRow (F3g Crec P q) γ L ω)
        (fun (σ : SInfo L) (_ : KRow) => (YRuleF3COg Crec (P := P) (q := q) γ).keep L ω j i t τ σ)
        (CD.lo (key (F3g Crec P q) γ ω L j i) + 1) (toL τ) g ≤ w * grade (F3g Crec P q) γ ω L j i

theorem labelBoundRg_iff_guide (q : Par) (γ : ℝ) (w : ℕ) :
    LabelBoundRg Crec P q γ w ↔ GuideWinRg Crec P q γ w := by
  constructor
  · intro h L ω j i t hf τ hτ
    exact ⟨_, (costF3_gOpt3 _ _ _ _ _ _).trans_le (h L ω j i t hf τ hτ)⟩
  · intro h L ω j i t hf τ hτ
    obtain ⟨g, hg⟩ := h L ω j i t hf τ hτ
    exact (labF3_le_costF3 _ _ _ _ _ _ g).trans hg

end G
end QREB
