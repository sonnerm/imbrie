import imbrie.QRCI
import imbrie.QRM7
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QXFinal3
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertYC
import imbrie.QUY2Erase
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QPClsWinAsm
import imbrie.QPBXTCLinkF3
import imbrie.QRYCDist

/-! # QRL6 · M9 L6 (`HallCapR` through `HallPlyR`) at repair (a′): the oracle `zsStop` and the frozen pieces

Round of 2026-12-09, item M9 L6. Log: `QR_L6_log.md`; work order: `QRL6_workorder.md`. New file; no existing
file edited. **FROZEN after the phase-1 message: do not edit the statements below; add new files.**

**The oracle (repair (a′), Michael 2026-12-09).** `zsStop F γ θ` says of a node tag `σ`: `σ` occurs as a shell
of the root expression `rootE` (the `CEx` that `TM`-matches the root principal's actual tree `rootT`,
`QPBXTCLink.root_facts`) at some `gcons` position `q`, and some `StopAt` position `p` of `rootT` satisfies
`p <+: q ++ [0]`: the node's vertex `q`, or its principal vertex `q ++ [0]`, lies at or below a stop. The clause
`q ++ [0]` is the precise reading of "the node's AT vertex": in `QUBxTree.AT` a colleague is `gcons d iv x pr cs rest`,
whose subtree also contains the LATER colleagues of the word (`rest`, child `2`), so `StopAt q` is a statement about
the node together with its younger siblings; the node's own principal is the child `0`. Copies (variant A of
`QR_CIO2_log.md` §2) have identical principals, so each principal is `Covered` (`StopAt (q ++ [0])`) and every copy is
caught. Shell occurrences `ShO` follow the conventions of `QPBXTCLink.Occ` (notes and conjugations do not move the
position, `pinch`/`offd`/seed/principal add `0`, the colleague list `1`, the chain rest `2`, connectors `1` then
`0`/`1`).

**Positions in a term.** `tagP` is `QPBXTCCertYC.tagged ∘ toL` with the `CLEx` position of each row's node (same
conventions; a `CLEx.shell` is its own entry at its position). For a term of `ltYCx` the root shell sits at `[]`, its
principal tree at `[0, 0]` (rootE's `[]`). `NodeIn q q'`: `q'` lies strictly inside the node at `q` (its principal,
child `0`, or its connectors, child `1`), NOT in the younger siblings (child `2`).

**Frozen pieces.**
* L6a `RowClockWinR` (`L6aStmt`): selection bracket `a_{t+1} ≤ g < a_{t+2}` of every non-root tagged row; for
  unclassified rows `act ≠ ∅`, `g ≤ 12·hull`, `hull ≤ 10⁴·g` (the log's `549` loosened: the count has slack).
* L6b `MovedLenR` (`L6bStmt`): an endpoint component of an unclassified row lies within `hull/4` of the endpoint.
* L6c `AntiChain2R` (`L6cStmt`), **shared core with M7 W4**: three non-root, non-`zsStop` entries at distinct
  positions whose PROJECTED footprint hulls contain one projected point contain a `NodeIn` pair.
* L6d `ChainClockR` (`L6dStmt`): `NodeIn` entries have strictly smaller clocks; every tag has `≤ 3` windows.
* `ClockPlyR` (`ClockPlyStmt`, shared): per projected point and clock, `≤ 6` non-root non-stop tagged rows.
* `PointPlyR` (M7 W4's form): per projected point and dyadic grade bin, `≤ 18` such rows.
* L6e `L6eStmt`: `HallPlyR 12960` at every `zs ⊇ zsStop` (any `ps`) from L6a–d and `ClsBudgetsW`;
  `hallCapR_of_L6e` (proved here) turns it into `HallCapR`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPT2Cat QPT2Cover QPBXT
  QPBXTC QPBXTCStop QXFinal3

namespace QRL6

open PX.FH QPBXTC.CLEx QPBXTCCert QPBXTCCertYC QUY2Erase QPBXTCCls QPClsWin QPBXTCLink QRYCDist QRCI

/-! ## 1. Shell occurrences in a connector-exposing expression (positions of `rootT`) -/

section Occ
variable {L : ℕ}

mutual
/-- **Shell occurrences**: `ShO e p q σ`: in `e` placed at `p`, a shell with tag `σ` sits at the `gcons`
position `q` (conventions of `QPBXTCLink.Occ`). -/
inductive ShO : CEx L → List ℕ → List ℕ → SInfo L → Prop
  | note {m : Note L} {e : CEx L} {p q : List ℕ} {σ : SInfo L} :
      ShO e p q σ → ShO (.note m e) p q σ
  | conj {T : Op L} {e : CEx L} {p q : List ℕ} {σ : SInfo L} :
      ShO e p q σ → ShO (.conj T e) p q σ
  | pinch {e : CEx L} {p q : List ℕ} {σ : SInfo L} :
      ShO e (p ++ [0]) q σ → ShO (.pinch e) p q σ
  | offd {e : CEx L} {p q : List ℕ} {σ : SInfo L} :
      ShO e (p ++ [0]) q σ → ShO (.offd e) p q σ
  | seed {c : ℝ} {s : CEx L} {n : ℕ} {sh : Fin n → CEx L} {p q : List ℕ} {σ : SInfo L} :
      ShO s (p ++ [0]) q σ → ShO (.word c s n sh) p q σ
  | gens {c : ℝ} {s : CEx L} {n : ℕ} {sh : Fin n → CEx L} {p q : List ℕ} {σ : SInfo L} :
      ShOG (List.ofFn sh) (p ++ [1]) q σ → ShO (.word c s n sh) p q σ
/-- Shell occurrences in a colleague list (the head shell sits at the list's position). -/
inductive ShOG : List (CEx L) → List ℕ → List ℕ → SInfo L → Prop
  | here {σ : SInfo L} {c : ℝ} {κ0 : Config L → Config L → ℝ} {prin : CEx L} {n : ℕ}
      {nums : Fin n → NumD L} {cs : Fin n → CEx L} {rest : List (CEx L)} {p : List ℕ} :
      ShOG (.shell σ c κ0 prin n nums cs :: rest) p p σ
  | prin {σ : SInfo L} {c : ℝ} {κ0 : Config L → Config L → ℝ} {prin : CEx L} {n : ℕ}
      {nums : Fin n → NumD L} {cs : Fin n → CEx L} {rest : List (CEx L)} {p q : List ℕ} {σ' : SInfo L} :
      ShO prin (p ++ [0]) q σ' → ShOG (.shell σ c κ0 prin n nums cs :: rest) p q σ'
  | conns {σ : SInfo L} {c : ℝ} {κ0 : Config L → Config L → ℝ} {prin : CEx L} {n : ℕ}
      {nums : Fin n → NumD L} {cs : Fin n → CEx L} {rest : List (CEx L)} {p q : List ℕ} {σ' : SInfo L} :
      ShOC (List.ofFn cs) (p ++ [1]) q σ' → ShOG (.shell σ c κ0 prin n nums cs :: rest) p q σ'
  | rest {e : CEx L} {rest : List (CEx L)} {p q : List ℕ} {σ' : SInfo L} :
      ShOG rest (p ++ [2]) q σ' → ShOG (e :: rest) p q σ'
/-- Shell occurrences in a connector list. -/
inductive ShOC : List (CEx L) → List ℕ → List ℕ → SInfo L → Prop
  | head {e : CEx L} {rest : List (CEx L)} {p q : List ℕ} {σ : SInfo L} :
      ShO e (p ++ [0]) q σ → ShOC (e :: rest) p q σ
  | rest {e : CEx L} {rest : List (CEx L)} {p q : List ℕ} {σ : SInfo L} :
      ShOC rest (p ++ [1]) q σ → ShOC (e :: rest) p q σ
end

end Occ

/-! ## 2. The oracle `zsStop` (canonical; M7 W7a reuses it) -/

section Oracle
variable (F : RuleFam) (γ θ : ℝ)

/-- **The zero-span oracle of repair (a′)**: the node occurs as a shell of the root expression at a `gcons`
position `q` of `rootT`, and a `StopAt` position `p` (weak stop at `θ`) satisfies `p <+: q ++ [0]` (the node's
vertex or its principal vertex is at or below a stop). The consumer's instance is `θ = 2/3`. -/
def zsStop : ZsO F γ := fun L ω j i _t _τ σ =>
  ∃ q p : List ℕ, ShO (rootE F γ L ω j i) [] q σ ∧ QPBXY.StopAt F γ θ L ω j i p ∧ p <+: q ++ [0]

end Oracle

/-! ## 3. Positioned rows of a labeled term -/

section Pos
variable {L : ℕ}

/-- The position offset of the child of a unary node. -/
def ukOff : UKind L → List ℕ
  | .pinch => [0]
  | .offd => [0]
  | .conj _ => []
  | .note _ => []
  | .shell .. => [0]

/-- **Positioned tagged rows** of a labeled term placed at `p`: `QPBXTCCertYC.tagged plusAt val (toL τ)` with the
position of each row's node. Order as `shellRows ∘ toL` (principal's rows, the node's rows, connectors' rows). -/
def tagP (plusAt : ℕ → Config L) (val : KRow → ℝ) : CLEx L → List ℕ → List (List ℕ × SInfo L × KRow)
  | .opq _, _ => []
  | .un k _ z z' a, p =>
      tagP plusAt val a (p ++ ukOff k) ++
        match k with
        | .shell σ _ _ _ _ => (mtrans val (krows σ plusAt z z')).map fun h => (p, σ, h)
        | _ => []
  | .word _ _ _ _ a0 m _ _ _ as, p =>
      tagP plusAt val a0 (p ++ [0]) ++
        (List.ofFn fun k : Fin m => tagP plusAt val (as k) (p ++ 1 :: List.replicate k.val 2)).flatten
  | .shell σ _ _ _ z0 z0' a0 n _ _ _ _ as, p =>
      tagP plusAt val a0 (p ++ [0]) ++
        ((mtrans val (krows σ plusAt z0 z0')).map fun h => (p, σ, h)) ++
        (List.ofFn fun k : Fin n =>
          tagP plusAt val (as k) (p ++ 1 :: (List.replicate k.val 1 ++ [0]))).flatten

/-- **`q'` lies strictly inside the node at `q`**: in its principal (child `0`) or its connectors (child `1`). -/
def NodeIn (q q' : List ℕ) : Prop := ∃ (b : ℕ) (r : List ℕ), b ≤ 1 ∧ q' = q ++ b :: r

/-- The positioned rows of a term at a family. -/
abbrev tagPF (F : RuleFam) (γ : ℝ) (ω : Disorder) (τ : CLEx L) : List (List ℕ × SInfo L × KRow) :=
  tagP (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) τ []

/-- **The projected footprint hull of a node contains the projected point `u`** (projection `QRM7.piS` through
the root cells `ρ` and the repeated cells `O`; footprint `FootN` = windows ∪ contact sites). -/
def ProjHull (ρ : ℕ → ℕ) (O : Finset ℕ) (σ : SInfo L) (u : ℕ) : Prop :=
  ∃ x₁ x₂ : ℤ, FootN σ x₁ ∧ FootN σ x₂ ∧ QRM7.piS ρ O x₁ ≤ u ∧ u ≤ QRM7.piS ρ O x₂

end Pos

/-! ## 4. The frozen pieces (generic family) -/

section Pieces
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (k : YConsts) (pr : ClsPar) (θ : ℝ) (zs ps : ZsO F γ)

/-- **L6a (`RowClockWinR`)**: every non-root tagged row `(σ, h)` of a surviving term has the selection bracket
of its clock `h.t` (W1 `selSet` at the state of clock `h.t + 1`): `a_{h.t+1} ≤ σ.grade < a_{h.t+2}`; an
unclassified one (`effF = none`) has a nonempty active set and `σ.grade ≤ 12·hull ≤ 12·Cw·σ.grade`. -/
def RowClockWinR (Cw : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ x ∈ tagF (F := F) (γ := γ) ω τ, rootInfo τ ≠ some x.1 →
          (F.P γ).a (x.2.t + 1) ≤ x.1.grade ∧ x.1.grade < (F.P γ).a (x.2.t + 2) ∧
          (effF (i := i) (t := t) k (clsW F γ pr zs ps) τ x.1 = none →
            (act x.2).Nonempty ∧ (x.1.grade : ℝ) ≤ 12 * (hullLen x.2 : ℝ) ∧
              (hullLen x.2 : ℝ) ≤ Cw * x.1.grade)

/-- **L6b (`MovedLenR`)**: every site of an endpoint component of an unclassified tagged row lies within a
quarter of the row's hull length from that endpoint (CP2-B §8.2: not thin, not short, `d_U ≤ 4K_A M_U`). -/
def MovedLenR : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ x ∈ tagF (F := F) (γ := γ) ω τ, effF (i := i) (t := t) k (clsW F γ pr zs ps) τ x.1 = none →
          ∀ (s : Bool) (y : ℤ), y ∈ Reg (csW F γ ω j i τ) pr.KA (tgF F γ) (endS x.2 s) →
            4 * |y - endS x.2 s| ≤ hullLen x.2

/-- **L6c (`AntiChain2R`; shared core with M7 W4)**: at a surviving term, among positioned rows of non-root
nodes that are not `zsStop` and whose projected footprint hulls contain one projected point, any three at
pairwise distinct positions contain a pair one inside the other (CP2-B §1.2: incomparable non-stopped nodes have
positive projected length and disjoint projected interiors). -/
def AntiChain2R : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ (u : ℕ) (e₁ e₂ e₃ : List ℕ × SInfo L × KRow),
          e₁ ∈ tagPF F γ ω τ → e₂ ∈ tagPF F γ ω τ → e₃ ∈ tagPF F γ ω τ →
          e₁.1 ≠ e₂.1 → e₁.1 ≠ e₃.1 → e₂.1 ≠ e₃.1 →
          (∀ e ∈ [e₁, e₂, e₃], rootInfo τ ≠ some e.2.1 ∧ ¬ zsStop F γ θ L ω j i t τ e.2.1 ∧
            ProjHull (QUY1Tree.rootCell (St F γ ω L j)) (QRM7.repF F γ L ω j i) e.2.1 u) →
          NodeIn e₁.1 e₂.1 ∨ NodeIn e₂.1 e₁.1 ∨ NodeIn e₁.1 e₃.1 ∨ NodeIn e₃.1 e₁.1 ∨
            NodeIn e₂.1 e₃.1 ∨ NodeIn e₃.1 e₂.1

/-- **L6d (`ChainClockR`)**: at a surviving term, a positioned row strictly inside the node of another has a
strictly smaller clock (`QUBxTree.AT.Chron`: a shell's principal and connectors are built before its pass), and
every node has at most three windows (`QPBXTermsTag.depths`). -/
def ChainClockR : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        (∀ e ∈ tagPF F γ ω τ, e.2.1.wins.length ≤ 3) ∧
        ∀ e₁ ∈ tagPF F γ ω τ, ∀ e₂ ∈ tagPF F γ ω τ, NodeIn e₁.1 e₂.1 → e₂.2.1.clock < e₁.2.1.clock

/-- **`ClockPlyR` (shared; from L6c + L6d)**: per projected point and clock, at most `6` tagged rows of
non-root, non-`zsStop` nodes whose projected hull contains the point (≤ 2 nodes per clock, ≤ 3 rows each). -/
def ClockPlyR : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 → ∀ (u c : ℕ),
        (Finset.univ.filter fun v : Fin (tagF (F := F) (γ := γ) ω τ).length =>
          rootInfo τ ≠ some ((tagF (F := F) (γ := γ) ω τ).get v).1 ∧
          ¬ zsStop F γ θ L ω j i t τ ((tagF (F := F) (γ := γ) ω τ).get v).1 ∧
          ((tagF (F := F) (γ := γ) ω τ).get v).2.t = c ∧
          ProjHull (QUY1Tree.rootCell (St F γ ω L j)) (QRM7.repF F γ L ω j i)
            ((tagF (F := F) (γ := γ) ω τ).get v).1 u).card ≤ 6

/-- **`PointPlyR` (M7 W4's form)**: per projected point and dyadic grade bin, at most `18` tagged rows of
non-root, non-`zsStop` nodes whose projected hull contains the point (`ClockPlyR` and ≤ 3 clocks per grade bin
from the bracket of L6a and `a_{k+1} ≥ 1.7 a_k`). -/
def PointPlyR : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 → ∀ (u b : ℕ),
        (Finset.univ.filter fun v : Fin (tagF (F := F) (γ := γ) ω τ).length =>
          rootInfo τ ≠ some ((tagF (F := F) (γ := γ) ω τ).get v).1 ∧
          ¬ zsStop F γ θ L ω j i t τ ((tagF (F := F) (γ := γ) ω τ).get v).1 ∧
          Nat.log 2 ((tagF (F := F) (γ := γ) ω τ).get v).1.grade = b ∧
          ProjHull (QUY1Tree.rootCell (St F γ ω L j)) (QRM7.repF F γ L ω j i)
            ((tagF (F := F) (γ := γ) ω τ).get v).1 u).card ≤ 18

end Pieces

/-! ## 5. The frozen statements at the consumer's objects (`F3g`, `qStar`, `cutYO (2/3)`, `kTg`, `prPaper`) -/

section F3g
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- The consumer's family. -/
abbrev F3q (P : DisorderLaw) : RuleFam := F3g Crec P QUConst.qStar

/-- The consumer's cut. -/
abbrev cutQ (P : DisorderLaw) (γ : ℝ) : CutFam (F3q Crec P) γ := cutYO (F3q Crec P) γ (2 / 3)

/-- The canonical oracle at the consumer's family. -/
abbrev zsQ (P : DisorderLaw) (γ : ℝ) : ZsO (F3q Crec P) γ := zsStop (F3q Crec P) γ (2 / 3)

/-- **L6a, frozen** (`C_w = 10⁴`, every pair of oracles). -/
def L6aStmt (P : DisorderLaw) (γ : ℝ) (KA p' : ℝ) : Prop :=
  (F3q Crec P).InRange γ → ∀ zs ps : ZsO (F3q Crec P) γ,
    RowClockWinR (F3q Crec P) γ (cutQ Crec P γ) (QPBXY.kTg Crec) (prPaper KA p') zs ps 10000

/-- **L6b, frozen** (at `K_A ≥ cQneed`, `p' > 1`, every pair of oracles). -/
def L6bStmt (P : DisorderLaw) (γ : ℝ) (KA p' : ℝ) : Prop :=
  (F3q Crec P).InRange γ → QPDRP9.cQneed (F3q Crec P) ≤ KA → 1 < p' → ∀ zs ps : ZsO (F3q Crec P) γ,
    MovedLenR (F3q Crec P) γ (cutQ Crec P γ) (QPBXY.kTg Crec) (prPaper KA p') zs ps

/-- **L6c, frozen** (`θ = 2/3`). -/
def L6cStmt (P : DisorderLaw) (γ : ℝ) : Prop :=
  (F3q Crec P).InRange γ → AntiChain2R (F3q Crec P) γ (cutQ Crec P γ) (2 / 3)

/-- **L6d, frozen.** -/
def L6dStmt (P : DisorderLaw) (γ : ℝ) : Prop :=
  (F3q Crec P).InRange γ → ChainClockR (F3q Crec P) γ (cutQ Crec P γ)

/-- **`ClockPlyR`, frozen** (from L6c + L6d; shared with M7). -/
def ClockPlyStmt (P : DisorderLaw) (γ : ℝ) : Prop :=
  (F3q Crec P).InRange γ → ClockPlyR (F3q Crec P) γ (cutQ Crec P γ) (2 / 3)

/-- **`PointPlyR`, frozen** (M7 W4). -/
def PointPlyStmt (P : DisorderLaw) (γ : ℝ) : Prop :=
  (F3q Crec P).InRange γ → PointPlyR (F3q Crec P) γ (cutQ Crec P γ) (2 / 3)

/-- **L6e, frozen**: for every oracle `zs ⊇ zsStop` and every `ps`, the class budgets give the length-bin ply
`12960` of the kept record. -/
def L6eStmt (P : DisorderLaw) (γ : ℝ) (KA p' : ℝ) : Prop :=
  (F3q Crec P).InRange γ → QPDRP9.cQneed (F3q Crec P) ≤ KA → 1 < p' →
    L6aStmt Crec P γ KA p' → L6bStmt Crec P γ KA p' → L6cStmt Crec P γ → L6dStmt Crec P γ →
    ∀ zs ps : ZsO (F3q Crec P) γ, QRM7.ZsLe (zsQ Crec P γ) zs →
      ClsBudgetsW (F3q Crec P) γ (cutQ Crec P γ) (QPBXY.kTg Crec) (prPaper KA p') zs ps →
      HallPlyR (F3q Crec P) γ (cutQ Crec P γ) (QPBXY.kTg Crec) (prPaper KA p') zs ps 12960

variable {Crec}

/-- Witness of L6e's oracle hypothesis: `zs = zsStop` itself (and `zs = zsStop ∨ zs55` likewise). -/
theorem zsLe_zsQ_refl (P : DisorderLaw) (γ : ℝ) : QRM7.ZsLe (zsQ Crec P γ) (zsQ Crec P γ) :=
  fun _ _ _ _ _ _ _ h => h

/-- `G_H = 77760` at the consumer's constants. -/
theorem GH_F3q (P : DisorderLaw) (γ : ℝ) :
    (kOf (T3g Crec P QUConst.qStar) (F3q Crec P) γ).GH = 77760 := by
  simp [kOf, T3g, QPConstEx.T2ofg, QPConstEx.K2g, QPConstEx.K2, QPConstEx.GHT2]

/-- **`HallCapR` from L6e (proved)**: `D' = 38880 = 3·12960`, `2D' = G_H`. -/
theorem hallCapR_of_L6e {P : DisorderLaw} {γ : ℝ} {KA p' : ℝ} (hE : L6eStmt Crec P γ KA p')
    (hγ : (F3q Crec P).InRange γ) (hK : QPDRP9.cQneed (F3q Crec P) ≤ KA) (hp : 1 < p')
    (hA : L6aStmt Crec P γ KA p') (hB : L6bStmt Crec P γ KA p') (hC : L6cStmt Crec P γ)
    (hD : L6dStmt Crec P γ) {zs ps : ZsO (F3q Crec P) γ} (hz : QRM7.ZsLe (zsQ Crec P γ) zs)
    (hBud : ClsBudgetsW (F3q Crec P) γ (cutQ Crec P γ) (QPBXY.kTg Crec) (prPaper KA p') zs ps) :
    HallCapR (F3q Crec P) γ (cutQ Crec P γ) (T3g Crec P QUConst.qStar) (QPBXY.kTg Crec) (prPaper KA p')
      zs ps :=
  hallCapR_of_ply (D' := 38880) (by norm_num) (by norm_num) (by rw [GH_F3q])
    (hE hγ hK hp hA hB hC hD zs ps hz hBud)

end F3g

end QRL6
