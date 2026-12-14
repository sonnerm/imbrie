import imbrie.QR3PCells
import imbrie.QREBGuide
import imbrie.QRSM
import imbrie.QREBRotCAsm2
import imbrie.QREBRotCW2
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPBXEncF
import imbrie.QPGateCAsm
import imbrie.QPBXTCLinkF3
import imbrie.QXFinal3
import imbrie.QPCodexCellRule
import imbrie.QPCodexCellRuleClock
import imbrie.QREBRot
import imbrie.QREBAnc
import imbrie.QREBAncAFin

/-! # QR3P · rule 3′: the encoder functionals, the frozen leaves and the frozen top

Round of 2026-12-09 (evening). New file only. Work order `QR3P_workorder.md`, log `QR_3P_log.md`.

The functionals of the merged encoder (`QREBRotC`: W1 gap chains + W2 restricted contact) are all
generic in the cell map at the term level (`gOpt3 cells`, `restrictGuide cells`, `reachC cells`,
`QRM5.partsPass` along a guide, `rotWin cells`, `toTermPC chainP cells`). Here they are read along the
rule 3′ cells `cells3PR` (`QR3PCells`) of each labelling.

Proved: `ops3PC_le_gradeg` (merged chain code, ply `D`: `ops ≤ 2·(755 n + 16·309 D n)`),
and `opsBound3P_of_ply1` (the operation budget at ply 1).

Frozen (`def … : Prop`, open): `Cells3PInvStmt` (label invariance, mechanical), `AncBound3Pg`,
`JmpBound3Pg`, `LeafBound3Pg`, `RotBound3Pg` (M5 parts), `OffRotWin3Pg` (M3), `RotWin3PLeStmt`
(rotation-port window from the ply, mechanical-ish), `OpsBound3Pg` (operation budget; **at ply 2 not
reachable at `cO = 20000` by the proved route**, see `QR3P.ops_budget_3P`), and the re-assembled top
`QATop3PStmt`. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPT2Cat QPT2Cover QPT2Code QPBXT QPBXTC CLEx
open QPBXEncF QPGateC QPBXTCLink QXFinal3
open QPCodex.CellRule
open QREBRot QREBAnc QREBRotC

namespace QR3P

/-! ## 1. Label invariance of the 3′ cells (needed for `toTermPC_inj`, which wants one cell map) -/

/-- **3P-INV (Sonnet, mechanical)**: two labellings of one shadow have the same 3′ cells (the local
reach reads slot sites and opaque leaves only, never labels). -/
def Cells3PInvStmt : Prop :=
  ∀ {L : ℕ} (pl : PlanC L) (e : CEx L) (τ τ' : CLEx L), τ ∈ labelingsC pl e → τ' ∈ labelingsC pl e →
    ∀ (clk : QPCodex.CellRule.Clocks) (N : ℕ → Finset (Fin L)) (U : Finset ℤ),
      cells3P clk N U (toL τ) = cells3P clk N U (toL τ')

/-! ## 2. The encoder functionals along the 3′ cells -/

section Term
variable {F : RuleFam} {γ : ℝ} (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L)
local notation "cells3" => cells3PR F γ L ω j i t (Y.cut L ω j i t) τ
local notation "cursor" => (CD.lo (key F γ ω L j i) + 1)

/-- The all-rows guide along the 3′ cells (the 3′ sibling of `QREnc.guideR`). -/
def guide3 : Gd :=
  restrictGuide cells3 (usubF (toL τ)) (toL τ)
    (gOpt3 cells3 (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) cursor (toL τ))

/-- The seven M5 components along the 3′ guide (sibling of `QREnc.partsR`). -/
def parts3 : QRM5.Parts :=
  QRM5.partsPass (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) (usubF (toL τ))
    (guide3 Y L ω j i t τ) (toL τ) [] cursor (fun _ => false)

/-- Anchor moves on the restricted contact order of the 3′ cells (sibling of `QREBAnc.ancRC`). -/
def anc3 : ℕ :=
  ancG (fun p b => reachC cells3 (usubF (toL τ)) b p)
    (gOpt3 cells3 (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) cursor (toL τ)).side
    (toL τ) [] cursor

/-- Gap-chain rotation bits along the 3′ guide, every rotation side (sibling of `QREBRot.rotQ`). -/
def rot3 : ℕ :=
  2 * rotR (fun c A a => QPBXFlowBits.bitsL (chainP c A a)) (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
    (fun _ _ => true) (usubF (toL τ)) (guide3 Y L ω j i t τ) (toL τ) [] cursor (fun _ => false)

end Term

/-! ## 3. Operations of the merged 3′ code (proved from the ply) -/

section Ops
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : Par}
local notation "F" => (F3g Crec) P q
local notation "Yref" γ => YRuleF3COg Crec (P := P) (q := q) γ

/-- **OPS-3PC**: the merged (chain, restricted contact) code along the 3′ cells, ply `D`. At `D = 1`
this is `≤ 11398 n` (today's value); at `D = 2` it is `≤ 21286 n > 20000 n`. -/
theorem ops3PC_le_gradeg {γ : ℝ} (hγ : (F).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx)
    (hf : CapFail F γ L ω j i t) {D : ℕ} (hply : PlyBound3Pg Crec P q γ D)
    {τ : CLEx L} (hτ : τ ∈ ltsC (toLExpC (Yref γ)) L ω j i t)
    (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (c : ℤ) (piv : PX.FH.BirthRec → Bool) :
    (QPT2Code.compile (toTermPC chainP (cells3PR F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t) τ)
      plusAt val keep c piv (toL τ)).flow).length ≤
        2 * (755 * grade F γ ω L j i + 16 * (309 * D * grade F γ ω L j i)) :=
  (opsQC_le_two _ _ _ _ _ _ _ (QREBRotCW2.costEq QREBAnc.flLocal QREBAnc.spineReorder)
    (QREBRotCW2.bitsCEq QREBAnc.flLocal QREBAnc.spineReorder)).trans
    (Nat.mul_le_mul_left 2 (ops3P_le_gradeg hγ i t hf hply hτ plusAt val keep c piv))

end Ops

/-! ## 4. The frozen leaves at `F3g Crec`, `qStar` -/

section Star
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw)
local notation "F" => (F3g Crec) P QUConst.qStar
local notation "Yref" γ => YRuleF3COg Crec (P := P) (q := QUConst.qStar) γ
local notation "Ysel" γ => YRuleF3COGg Crec (P := P) (q := QUConst.qStar) γ

/-- **M5a under 3′** (W2-E): `4 · anc3 ≤ K n`. -/
def AncBound3Pg (γ : ℝ) (K : ℕ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpC (Yref γ)) L ω j i t,
      4 * anc3 (Yref γ) L ω j i t τ ≤ K * grade F γ ω L j i

/-- **M5b under 3′** (jumps along the 3′ guide). -/
def JmpBound3Pg (γ : ℝ) (K : ℕ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpC (Yref γ)) L ω j i t,
      4 * (parts3 (Yref γ) L ω j i t τ).jmp ≤ K * grade F γ ω L j i

/-- **M5c under 3′** (opaque leaves along the 3′ guide). -/
def LeafBound3Pg (γ : ℝ) (K : ℕ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpC (Yref γ)) L ω j i t,
      4 * (parts3 (Yref γ) L ω j i t τ).leaf ≤ K * grade F γ ω L j i

/-- **M5d under 3′** (W1-R): gap-chain bits of every rotation side, `4 · rot3 ≤ K n`. -/
def RotBound3Pg (γ : ℝ) (K : ℕ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpC (Yref γ)) L ω j i t,
      4 * rot3 (Yref γ) L ω j i t τ ≤ K * grade F γ ω L j i

/-- **M3 under 3′** (W5): some guide has window at most its rotation ports plus `K n`. -/
def OffRotWin3Pg (γ : ℝ) (K : ℕ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpC (Yref γ)) L ω j i t,
      ∃ g : Gd, costF3 (cells3PR F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t) τ)
        (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
        (fun (σ : SInfo L) (_ : KRow) => YRuleC.keep (Yref γ) L ω j i t τ σ)
        (CD.lo (key F γ ω L j i) + 1) (toL τ) g ≤
          QREBGuide.rotWin (cells3PR F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t) τ)
            (usubF (toL τ)) g (toL τ) [] + K * grade F γ ω L j i

/-- **RW-3P (Sonnet after PLY)**: the rotation-port window of every guide is at most `2 · 309 D n`
(3′ sibling of `QREBGuide.rotWin_le_gradeg`, with the ply in place of `single_dedup`). -/
def RotWin3PLeStmt (γ : ℝ) (D : ℕ) : Prop :=
  PlyBound3Pg Crec P QUConst.qStar γ D →
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpC (Yref γ)) L ω j i t, ∀ g : Gd,
      QREBGuide.rotWin (cells3PR F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t) τ)
        (usubF (toL τ)) g (toL τ) [] ≤ 2 * (309 * D) * grade F γ ω L j i

/-- **OPS-3P (budget leaf)**: the merged 3′ code has at most `K n` operations, for every row
selection, cursor and pivot flags. `ops3PC_le_gradeg` gives it from `PlyBound3Pg … 1` at
`K = 11398`; at ply 2 the proved route gives only `21286`. -/
def OpsBound3Pg (γ : ℝ) (K : ℕ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpC (Yref γ)) L ω j i t,
      ∀ (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (c : ℤ)
        (piv : PX.FH.BirthRec → Bool),
        (QPT2Code.compile (toTermPC chainP (cells3PR F γ L ω j i t (YRuleC.cut (Yref γ) L ω j i t) τ)
          plusAt val keep c piv (toL τ)).flow).length ≤ K * grade F γ ω L j i

end Star

/-- The OPS leaf at ply 1 is proved (`ops3PC_le_gradeg`); this is the only ply at which today's
`cO = 20000` is reached by the proved route. -/
theorem opsBound3P_of_ply1 {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) {γ : ℝ}
    (hγ : (F3g Crec P QUConst.qStar).InRange γ) (h : PlyBound3Pg Crec P QUConst.qStar γ 1) :
    OpsBound3Pg Crec P γ 11398 := by
  intro L ω j i t hf τ hτ plusAt val keep c piv
  have := ops3PC_le_gradeg hγ i t hf h hτ plusAt val keep c piv
  omega

/-! ## 5. The re-assembled top (frozen) -/

/-- **TOP-3P (Sonnet port, after `Cells3PInvStmt`)**: `QAStatement P` on the rule 3′ merged code,
from the inputs of `QRSM.TopInputsg ConstRec.new` other than `hard`/`window`, and the 3′ leaves:
the ply `D`, the four M5 parts (`Ka+Kj+Kl+Kr ≤ 122716`), the off-rotation window `Kw` with
`Kw + 2·309·D ≤ 35000` (window `cW = 70000 = 2·35000`), and the operation budget `20000`.
Route: `toLExpPC`'s proofs (`QREBRotCQA`, `…Flow`, `…Top`) with `cellsR` replaced by `cells3PR`;
decoding/rows/`WordFlow` transfer (`QR3P.codeInj3P`, `recRows3P`; `toTermPC_inj` needs
`Cells3PInvStmt`); window: `labF3 ≤ costF3 g ≤ rotWin g + Kw n ≤ (Kw + 618 D) n` via `RotWin3PLeStmt`. -/
def QATop3PStmt : Prop :=
  ∀ (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) {Ka Kj Kl Kr Kw D : ℕ},
    Ka + Kj + Kl + Kr ≤ 122716 → Kw + 2 * (309 * D) ≤ 35000 →
    (∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      PlyBound3Pg QRPC.ConstRec.new P QUConst.qStar γ D) →
    (∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      OpsBound3Pg QRPC.ConstRec.new P γ 20000) →
    (∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ → AncBound3Pg QRPC.ConstRec.new P γ Ka) →
    (∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ → JmpBound3Pg QRPC.ConstRec.new P γ Kj) →
    (∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ → LeafBound3Pg QRPC.ConstRec.new P γ Kl) →
    (∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ → RotBound3Pg QRPC.ConstRec.new P γ Kr) →
    (∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ → OffRotWin3Pg QRPC.ConstRec.new P γ Kw) →
    QRSM.TopInputsg QRPC.ConstRec.new P ι → ImbrieModel.QAStatement P

end QR3P
