import imbrie.QFClsAudit2
import imbrie.QFInrTopGoalR1
import imbrie.ext.Definitions
import imbrie.Model
import imbrie.PXCells
import imbrie.PXWeak
import imbrie.QFClsTrS
import imbrie.QPBXRec
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCCls
import imbrie.QPBXTCStopRule
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXWO
import imbrie.QPClsWin
import imbrie.QPClsWinChk
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QRL6
import imbrie.QRM7
import imbrie.QRM7W9G
import imbrie.QRM7W9S
import imbrie.QXFinal3

/-! # QFClsR3S · cls round 3: the leaf `SeesQuietStmt` and the frozen statements of the round-3 pieces

QA workflow, lead `cls`, round 3 (2026-12-10). Log: `QF_CLS_log_r3.md`. New file; nothing existing edited.
**Statements only**, except the two consumer compositions at the end (`tailCoverLeaf_of_seesQuiet`,
`cls_field_of_seesQuiet`), which are proved here.

**The leaf.** `SeesQuietStmt` is the projected form of the conclusion of TB's passive-tail theorem
(`TBPassiveTail.lean`, `TB.Tree.passive_tail_left` / `passive_tail_right`: the root is passive on the tail cells
between the node's end and its first active point, and the root is active in `K_p` or its end projects to `p`),
with TB's hypothesis (E) replaced by the zero-span group alternative of `QFClsW9.TailOrGroup15`. Per surviving term
a zero-span group family `S`; every qualifying entry whose row is thin (the entry's own row, so twins are handled by
the caller) is group-anchored, or
* (sees) some projected root cell in the node's projected hull is root-active or an end of `π I_root`, and
* (quiet) at some occurrence `q` of the node, the root has no active projected point strictly between the
  projection of any non-repeated principal cell and the row's projected active hull, on either side.
No length, grade or `s` appears: the arithmetic is the caller's (`AsmStmt`, from `QFClsB1`, `QFClsAct`, `side15`).

**The assembly** `AsmStmt Crec P`: at `F3g Crec P qStar`, `cutYO (2/3)`, `zsQ₀`, `SeesQuietStmt → TailOrGroup15`
(paper proof in `QF_CLS_log_r3.md` §3; Lean by worker `QFClsAsm`). Consumer compositions, proved here:
`tailCoverLeaf_of_seesQuiet` (the cls leaf `QFInrTopGoalR1.TailCoverLeaf P` of the common target of record
`QFT2sAuditR3.qaStatement_of_leavesR3`) and `cls_field_of_seesQuiet` (the field `cls` of `TopInputsGP`).

**Statements for the round-3 pieces** (workers prove them verbatim):
* node facts at frame-path nodes (`NodeOKStmt`, from the run invariant `QFClsB0.ShOKO`), `NodeBDOffStmt`,
  `NodeActAllStmt`; bridges `QuietOfFramesStmt` (quiet from `FrameBD` frames, Tr1 + Tr5) and `SeesOfKillStmt`
  (sees from `FrameKill` frames at an active site, Tr2 + Tr6);
* positions: `Frame.slot`, `posAll`, `RowOriginPosStmt` (the frame path of a positioned row spells its position),
  `NodePosRunStmt` (at the run: the path from the root reaches the node at `[0,0] ++ q` with `ShO rootE [] q σ`);
* the far-end commutator step through a word (`WordSeedKillStmt`, `WordGenKillStmt`, `GSuppStmt`);
* the `GC` clause `σ.S ⊆ iv` (`SSubIvStmt`) from `GC`'s window clause and `ivOf σ.S ∈ σ.wins`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open MBL ImbrieModel PX QPRun QPBXW QPT2Cat QPT2Cover QPBXT QPBXTC QPBXTCStop QXFinal3

namespace QFClsR3S

open CLEx QPBXTCCert QPBXTCCertYC QPBXTCCls QPClsWin QRL6 QRM7 QFClsTrS

/-! ## 1. The leaf -/

section Leaf
variable (F : RuleFam) (γ : ℝ)

/-- **The root sees a node**: a projected root cell `u` in the node's projected hull that is root-active or an end
of `π I_root`. -/
def RootSees (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (τ : CLEx L) (σ : SInfo L) : Prop :=
  ∃ u, ProjHull (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) σ u ∧ u ∈ projRoot F γ L ω j i ∧
    (u ∈ rootActP F γ L ω j i τ ∨ (∀ v ∈ projRoot F γ L ω j i, u ≤ v) ∨
      (∀ v ∈ projRoot F γ L ω j i, v ≤ u))

/-- **The root is quiet strictly between two projected points**: no projected root-active point in `(lo, hi)`. -/
def RootQuiet (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (τ : CLEx L) (lo hi : ℕ) : Prop :=
  ∀ u ∈ rootActP F γ L ω j i τ, ¬ (lo < u ∧ u < hi)

/-- **`SeesQuietStmt` (the cls leaf, round 3).** Per surviving term of a capped shell, a zero-span group family with
points, such that every tagged entry `x` that is non-root, not `Z`, not projected-prebirth, of grade `> 144`, whose
own row `x.2` is thin, with footprint below `L`, is group-anchored (as in `QFClsW9.TailOrGroup15`), or the root sees
it and, at some occurrence `q`, is quiet between every non-repeated principal cell and the row's active hull. -/
def SeesQuietStmt (cut : CutFam F γ) (Z : ZsO F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ (S : Finset (Finset (List ℕ))) (pt : Finset (List ℕ) → ℕ), QFClsW9.ZGroupFam F γ L ω j i S ∧
          ∀ x ∈ tagF (F := F) (γ := γ) ω τ, rootInfo τ ≠ some x.1 → ¬ Z L ω j i t τ x.1 →
            ¬ psProj F γ L ω j i t τ x.1 → 144 < x.1.grade → ThinRow (1 / 12) x.1.grade x.2 →
            (∀ y, FootN x.1 y → y < (L : ℤ)) → ∀ hne : (act x.2).Nonempty,
              (∃ A ∈ S, ProjHull (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) x.1 (pt A) ∧
                (x.1.grade : ℝ) ≤ 78 / 19 * (QFClsW9.gMass F γ L ω j i A : ℝ)) ∨
              (RootSees F γ L ω j i τ x.1 ∧
                ∃ q, ShO (QPBXTCLink.rootE F γ L ω j i) [] q x.1 ∧
                  (∀ a ∈ zcells F γ L ω j i (q ++ [0]), a ∉ repF F γ L ω j i →
                    RootQuiet F γ L ω j i τ (projC (repF F γ L ω j i) a)
                      (piS (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) ((act x.2).min' hne))) ∧
                  (∀ b ∈ zcells F γ L ω j i (q ++ [0]), b ∉ repF F γ L ω j i →
                    RootQuiet F γ L ω j i τ
                      (piS (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) ((act x.2).max' hne))
                      (projC (repF F γ L ω j i) b)))

end Leaf

/-! ## 2. The assembly (statement) and the consumer compositions (proved) -/

section Asm

/-- **The assembly (worker `QFClsAsm`)**: at `F3g Crec P qStar`, `cutYO (2/3)`, `zsQ₀`, the leaf gives the route
target `QFClsW9.TailOrGroup15`. -/
def AsmStmt (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) : Prop :=
  ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
    SeesQuietStmt (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QRL6V2.zsQ₀ Crec P γ) →
    QFClsW9.TailOrGroup15 (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QRL6V2.zsQ₀ Crec P γ)

/-- **Consumer check (common target of record)**: the assembly and the leaf give the cls leaf
`QFInrTopGoalR1.TailCoverLeaf P` that `QFT2sAuditR3.qaStatement_of_leavesR3` takes. -/
theorem tailCoverLeaf_of_seesQuiet (P : DisorderLaw) (hA : AsmStmt QRPC.ConstRec.new P)
    (hb : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      SeesQuietStmt (F3g QRPC.ConstRec.new P QUConst.qStar) γ
        (QPBXTCLink.cutYO (F3g QRPC.ConstRec.new P QUConst.qStar) γ (2 / 3))
        (QRL6V2.zsQ₀ QRPC.ConstRec.new P γ)) :
    QFInrTopGoalR1.TailCoverLeaf P :=
  fun γ hγ => QFClsW9.tailCover15_of_tailOrGroup15 (QRM7.rootIvStmt_F3g hγ) (hA γ hγ (hb γ hγ))

/-- **Consumer check (the field)**: the assembly and the leaf give the field `cls` of `TopInputsGP`. -/
theorem cls_field_of_seesQuiet (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    (hA : AsmStmt QRPC.ConstRec.new P)
    (hb : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      SeesQuietStmt (F3g QRPC.ConstRec.new P QUConst.qStar) γ
        (QPBXTCLink.cutYO (F3g QRPC.ConstRec.new P QUConst.qStar) γ (2 / 3))
        (QRL6V2.zsQ₀ QRPC.ConstRec.new P γ)) :
    ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QRYC.ClsSlotsg QRPC.ConstRec.new P γ (QRGeoKP.geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ (ι γ)) :=
  QFClsW9C.cls_field_of_tailOrGroup15 P ι fun γ hγ => hA γ hγ (hb γ hγ)

end Asm

/-! ## 3. Node facts and bridges (worker `QFClsBk`) -/

section Bridge
variable (F : RuleFam) (γ : ℝ)

/-- **Node data at every frame-path node of a run term** (from `QFClsB0.ShOKO`, which holds at the root by
`QFClsB0.shOKO_root`): every shell node reached by a frame path in a term of a capped shell has label set `σ.S`,
labels in `labs σ.S`, and a principal supported on a booking `B ⊆ σ.S` inside every window, with zero diagonal;
and no node reached by a frame path is a unary shell. -/
def NodeOKStmt (cut : CutFam F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t,
      (∀ (fs : List (Frame L)) (σ : SInfo L) (c : ℝ) (κ0 : Config L → Config L → ℝ) (S0 : Finset (Fin L))
          (z0 z0' : Config L) (a0 : CLEx L) (n : ℕ) (nums : Fin n → NumD L) (S : Fin n → Finset (Fin L))
          (z z' : Fin n → Config L) (as : Fin n → CLEx L),
          τ = plugAll fs (.shell σ c κ0 S0 z0 z0' a0 n nums S z z' as) →
            S0 = σ.S ∧ z0 ∈ labs σ.S ∧ z0' ∈ labs σ.S ∧
            ∃ B : Finset (Fin L), B ⊆ σ.S ∧
              (∀ I ∈ σ.wins, ∀ s ∈ B, I.lo ≤ ((s : ℕ) : ℤ) ∧ ((s : ℕ) : ℤ) ≤ I.hi) ∧
              MFI.SupportedOn B (lEvalC a0) ∧ ∀ u, lEvalC a0 u u = 0) ∧
      (∀ (fs : List (Frame L)) (k : UKind L) (S0 : Finset (Fin L)) (z0 z0' : Config L) (a : CLEx L),
          τ = plugAll fs (.un k S0 z0 z0' a) →
            ∀ (σ : SInfo L) (c : ℝ) (κ : Config L → Config L → ℝ) (n : ℕ) (cs : Fin n → TEx L),
              k ≠ .shell σ c κ n cs)

end Bridge

section BridgePure

/-- **A node is block-diagonal off its active sites** (pure): a shell node with label set `σ.S` whose principal is
supported on `B ⊆ σ.S` is block-diagonal at every site where it is not active. -/
def NodeBDOffStmt : Prop :=
  ∀ (L : ℕ) (σ : SInfo L) (c : ℝ) (κ0 : Config L → Config L → ℝ) (z0 z0' : Config L) (a0 : CLEx L) (n : ℕ)
    (nums : Fin n → NumD L) (S : Fin n → Finset (Fin L)) (z z' : Fin n → Config L) (as : Fin n → CLEx L)
    (B : Finset (Fin L)), B ⊆ σ.S → MFI.SupportedOn B (lEvalC a0) →
      ∀ y : Fin L, ¬ (y ∈ σ.S ∧ z0 y ≠ z0' y) →
        QFClsPin.BlkD {y} (lEvalC (.shell σ c κ0 σ.S z0 z0' a0 n nums S z z' as))

/-- **Every active site of a nonzero node is in every row's active set** (pure): with the principal supported on a
booking `B ⊆ σ.S` inside every window, a site of `σ.S` where the labels differ lies in the active set of the row of
every window. -/
def NodeActAllStmt : Prop :=
  ∀ (L : ℕ) (plusAt : ℕ → Config L) (σ : SInfo L) (c : ℝ) (κ0 : Config L → Config L → ℝ) (z0 z0' : Config L)
    (a0 : CLEx L) (n : ℕ) (nums : Fin n → NumD L) (S : Fin n → Finset (Fin L)) (z z' : Fin n → Config L)
    (as : Fin n → CLEx L) (B : Finset (Fin L)), B ⊆ σ.S →
      (∀ I ∈ σ.wins, ∀ s ∈ B, I.lo ≤ ((s : ℕ) : ℤ) ∧ ((s : ℕ) : ℤ) ≤ I.hi) → MFI.SupportedOn B (lEvalC a0) →
      lEvalC (.shell σ c κ0 σ.S z0 z0' a0 n nums S z z' as) ≠ 0 →
        ∀ y ∈ σ.S, z0 y ≠ z0' y → ∀ I ∈ σ.wins, ((y : ℕ) : ℤ) ∈ act (rowAt σ plusAt z0 z0' I)

end BridgePure

section Bridge2
variable (F : RuleFam) (γ : ℝ)

/-- **(S1) Quiet from frame conditions** (Tr1 + Tr5): in a nonzero root shell `shell σ0 … (plugAll fs N) …`, if at
every root label site projecting strictly between `lo` and `hi` the node `N` and every frame of `fs` are
block-diagonal, the root is quiet between `lo` and `hi`. -/
def QuietOfFramesStmt : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (σ0 : SInfo L) (c0 : ℝ) (κ00 : Config L → Config L → ℝ) (S00 : Finset (Fin L)) (w0 w0' : Config L)
    (n0 : ℕ) (nums0 : Fin n0 → NumD L) (S1 : Fin n0 → Finset (Fin L)) (y1 y1' : Fin n0 → Config L)
    (as0 : Fin n0 → CLEx L) (fs : List (Frame L)) (N : CLEx L) (lo hi : ℕ),
    lEvalC (.shell σ0 c0 κ00 S00 w0 w0' (plugAll fs N) n0 nums0 S1 y1 y1' as0) ≠ 0 →
    (∀ y ∈ S00, lo < projC (repF F γ L ω j i) (QUY1Tree.rootCell (St F γ ω L j) (y : ℕ)) →
      projC (repF F γ L ω j i) (QUY1Tree.rootCell (St F γ ω L j) (y : ℕ)) < hi →
        QFClsPin.BlkD {y} (lEvalC N) ∧ ∀ f ∈ fs, FrameBD {y} f) →
    RootQuiet F γ L ω j i (.shell σ0 c0 κ00 S00 w0 w0' (plugAll fs N) n0 nums0 S1 y1 y1' as0) lo hi

/-- **(S2) Sees from frame conditions** (Tr2 + Tr6 + `RootActIn`): in a surviving term
`τ = shell σ0 … (plugAll fs N) …` with node `N` (labels `z0, z0'` on `S0`), an active site `y` of the node in the
root's label set, in the node's footprint, with every frame `FrameKill {y}`, makes the root see the node. -/
def SeesOfKillStmt (cut : CutFam F γ) : Prop :=
  QFClsNES.RootActInStmt F γ cut →
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
    ∀ (σ0 : SInfo L) (c0 : ℝ) (κ00 : Config L → Config L → ℝ) (S00 : Finset (Fin L)) (w0 w0' : Config L)
      (n0 : ℕ) (nums0 : Fin n0 → NumD L) (S1 : Fin n0 → Finset (Fin L)) (y1 y1' : Fin n0 → Config L)
      (as0 : Fin n0 → CLEx L) (fs : List (Frame L)) (N : CLEx L) (σ : SInfo L) (S0 : Finset (Fin L))
      (z0 z0' : Config L),
      τ = .shell σ0 c0 κ00 S00 w0 w0' (plugAll fs N) n0 nums0 S1 y1 y1' as0 →
      QFClsAudit2.NodeAt σ S0 z0 z0' N →
      ∀ y : Fin L, y ∈ S0 → z0 y ≠ z0' y → y ∈ S00 → (∀ f ∈ fs, FrameKill {y} f) →
        FootN σ ((y : ℕ) : ℤ) → RootSees F γ L ω j i τ σ

end Bridge2

/-! ## 4. Positions of frame paths (worker `QFClsOc`) -/

section Pos
variable {L : ℕ}

/-- **The position offset of a frame's open slot**, as `QRL6.tagP` places children: unary child at `ukOff k`, word
seed at `[0]`, word generator `k` at `1 :: 2^k`, shell principal at `[0]`, shell connector `k` at `1 :: 1^k ++ [0]`. -/
def Frame.slot : Frame L → List ℕ
  | .un k _ _ _ => QRL6.ukOff k
  | .wseed .. => [0]
  | .wgen _ _ _ _ _ _ _ _ _ _ k => 1 :: List.replicate k.val 2
  | .sprin .. => [0]
  | .sconn _ _ _ _ _ _ _ _ _ _ _ _ _ k => 1 :: (List.replicate k.val 1 ++ [0])

/-- The position spelled by a frame path (outermost frame first). -/
def posAll (fs : List (Frame L)) : List ℕ := (fs.map Frame.slot).flatten

end Pos

/-- **Row origin with positions (pure)**: as `QFClsNES.RowOriginStmt`, and the frame path spells the row's position:
`x.1 = p ++ posAll fs`. -/
def RowOriginPosStmt : Prop :=
  ∀ (L : ℕ) (plusAt : ℕ → Config L) (val : KRow → ℝ) (τ : CLEx L) (p : List ℕ)
    (x : List ℕ × SInfo L × KRow), x ∈ tagP plusAt val τ p →
      ∃ fs : List (Frame L), x.1 = p ++ posAll fs ∧
        ((∃ (c : ℝ) (κ0 : Config L → Config L → ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : CLEx L)
            (n : ℕ) (nums : Fin n → NumD L) (S : Fin n → Finset (Fin L)) (z z' : Fin n → Config L)
            (as : Fin n → CLEx L),
          τ = plugAll fs (.shell x.2.1 c κ0 S0 z0 z0' a0 n nums S z z' as) ∧
            x.2.2 ∈ mtrans val (krows x.2.1 plusAt z0 z0')) ∨
        (∃ (c : ℝ) (κ : Config L → Config L → ℝ) (n : ℕ) (cs : Fin n → TEx L) (S0 : Finset (Fin L))
            (z0 z0' : Config L) (a : CLEx L),
          τ = plugAll fs (.un (.shell x.2.1 c κ n cs) S0 z0 z0' a) ∧
            x.2.2 ∈ mtrans val (krows x.2.1 plusAt z0 z0')))

section PosRun
variable (F : RuleFam) (γ : ℝ)

/-- **Node positions at the run**: every non-root positioned row `x` of a term of a capped shell is a row of a node
reached from the term by a frame path `fs` spelling `x.1 = [0, 0] ++ q`, with `ShO rootE [] q x.2.1`. -/
def NodePosRunStmt (cut : CutFam F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t,
      ∀ x ∈ QRL6.tagPF F γ ω τ, rootInfo τ ≠ some x.2.1 →
        ∃ (fs : List (Frame L)) (q : List ℕ), x.1 = posAll fs ∧ x.1 = [0, 0] ++ q ∧
          ShO (QPBXTCLink.rootE F γ L ω j i) [] q x.2.1 ∧
          ((∃ (c : ℝ) (κ0 : Config L → Config L → ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : CLEx L)
              (n : ℕ) (nums : Fin n → NumD L) (S : Fin n → Finset (Fin L)) (z z' : Fin n → Config L)
              (as : Fin n → CLEx L),
            τ = plugAll fs (.shell x.2.1 c κ0 S0 z0 z0' a0 n nums S z z' as) ∧
              x.2.2 ∈ mtrans (QPT2RL.actRow F γ L ω) (krows x.2.1 (plusRun F γ ω L) z0 z0')) ∨
          (∃ (c : ℝ) (κ : Config L → Config L → ℝ) (n : ℕ) (cs : Fin n → TEx L) (S0 : Finset (Fin L))
              (z0 z0' : Config L) (a : CLEx L),
            τ = plugAll fs (.un (.shell x.2.1 c κ n cs) S0 z0 z0' a) ∧
              x.2.2 ∈ mtrans (QPT2RL.actRow F γ L ω) (krows x.2.1 (plusRun F γ ω L) z0 z0')))

end PosRun

/-! ## 5. The far-end commutator step through a word (worker `QFClsKw`; pure) -/

/-- **Support of the commutator fold**: the fold of commutators of operators supported on `W` is supported on `W`. -/
def GSuppStmt : Prop :=
  ∀ (L : ℕ) (W : Finset (Fin L)) (m : ℕ) (x : Op L) (φ : Fin m → Op L),
    MFI.SupportedOn W x → (∀ k, MFI.SupportedOn W (φ k)) → MFI.SupportedOn W (QPBXMono.G x φ)

/-- **(Kw1) Extension at a generator, path at the seed**: the seed `x` and the generators before `m0` are
block-diagonal on `K` and supported on `WA ∪ K`; generator `m0` is supported on `WB ∪ K`, `WA ∩ WB = ∅`; the
generators after `m0` are block-diagonal on `K`. Then the fold is killed by `dph K`. -/
def WordSeedKillStmt : Prop :=
  ∀ (L : ℕ) (K WA WB : Finset (Fin L)) (m : ℕ) (x : Op L) (φ : Fin m → Op L) (m0 : Fin m),
    QFClsPin.BlkD K x → MFI.SupportedOn (WA ∪ K) x →
    (∀ k : Fin m, k < m0 → QFClsPin.BlkD K (φ k) ∧ MFI.SupportedOn (WA ∪ K) (φ k)) →
    MFI.SupportedOn (WB ∪ K) (φ m0) → Disjoint WA WB →
    (∀ k : Fin m, m0 < k → QFClsPin.BlkD K (φ k)) →
      QFClsPin.dph K (QPBXMono.G x φ) = 0

/-- **(Kw2) Extension at the path generator**: the path enters at generator `k0`, which is block-diagonal on `K` and
supported on `WA ∪ K`; the seed and the generators before `k0` are supported on `WB ∪ K`, `WA ∩ WB = ∅`; the
generators after `k0` are block-diagonal on `K`. Then the fold is killed by `dph K`. -/
def WordGenKillStmt : Prop :=
  ∀ (L : ℕ) (K WA WB : Finset (Fin L)) (m : ℕ) (x : Op L) (φ : Fin m → Op L) (k0 : Fin m),
    QFClsPin.BlkD K (φ k0) → MFI.SupportedOn (WA ∪ K) (φ k0) →
    MFI.SupportedOn (WB ∪ K) x → (∀ k : Fin m, k < k0 → MFI.SupportedOn (WB ∪ K) (φ k)) → Disjoint WA WB →
    (∀ k : Fin m, k0 < k → QFClsPin.BlkD K (φ k)) →
      QFClsPin.dph K (QPBXMono.G x φ) = 0

/-! ## 6. The `GC` clause `σ.S ⊆ iv` (worker `QFClsKw`; pure) -/

/-- **`σ.S` lies in the booking interval** of a colleague clause, when the hull of `σ.S` is one of `σ`'s windows
(true for every `sinfo`, since `(dl t, dr t) ∈ depths t`). -/
def SSubIvStmt : Prop :=
  ∀ (L : ℕ) (Q : Partition L) (σ : SInfo L) (iv : Finset ℕ) (pr cs : QUBxTree.AT),
    QRL6V2C.GC Q σ iv pr cs → QPBXT.ivOf σ.S ∈ σ.wins → ∀ s ∈ σ.S, (s : ℕ) ∈ iv

end QFClsR3S
