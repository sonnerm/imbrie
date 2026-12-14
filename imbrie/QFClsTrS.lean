import imbrie.QFClsPin
import imbrie.QPBXTerms
import imbrie.QPBXTermsC

/-! # QFClsTrS · frozen statements of the transport layer (frames of a labeled monomial)

QA workflow, lead `cls`, round 2 (2026-12-10). Log: `QF_CLS_log_r2.md`. New file; nothing existing edited.
**Statements only** (definitions and `…Stmt` propositions); the proofs are the workers' (`QFClsTrP`, `QFClsKx`).

The passive-tail argument for `QFClsW9.TailOrGroup15` reads the root's labels through two transports along the path
from a node to the root of a labeled monomial `τ : CLEx L`:
* **block-diagonality** on a site set `K` (`BlkD K`, i.e. `dph K X = X`): the node is passive on `K`, the
  off-path operands are block-diagonal on `K`, conjugations on the path are block-diagonal on `K`; then the root's
  principal is block-diagonal on `K` and the root is passive on `K` (`RootPassiveStmt`);
* **dephasing-zero** (`dph K X = 0`): the node is active at a site of `K`, the same conditions; then the root's
  principal is killed by `dph K` and the root is active at a site of `K ⊆ S0` (`RootActiveStmt`).
A connector frame transports dephasing-zero for free (a killed connector has zero diagonal, so its numerator and the
whole shell vanish), and block-diagonality only through the shell's principal (the connectors enter as a Schur
kernel). `KillExtStmt` is the commutator step of the far-end anchor (TB's `K`-mechanism): a block-diagonal operator
and an operator that overlap only in `K` have a commutator killed by `dph K`.

* `Frame`, `Frame.plug`, `plugAll` (outermost frame first): the path API (one-hole contexts of `CLEx`).
* `UkOK`, `FrameBD`, `FrameKill`: the per-frame conditions.
* `BDTransportStmt`, `KillTransportStmt`, `ShellBDStmt`, `ShellKillStmt`, `RootPassiveStmt`, `RootActiveStmt`,
  `KillExtStmt`: the frozen statements (all pure; no run object).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL QPBXT QPBXTC QFClsPin

namespace QFClsTrS

variable {L : ℕ}

/-- **A frame**: a node of a labeled monomial with one child slot open (the slot the path goes through).
`un`: the child of a unary node; `wseed`: the seed of a word; `wgen … k`: the `k`-th generator of a word;
`sprin`: the principal of a shell; `sconn … k`: the `k`-th connector of a shell. The data of the open slot
(for `wgen`/`sconn`, the entry `as k`) is ignored by `plug`. -/
inductive Frame (L : ℕ) where
  | un (k : UKind L) (S : Finset (Fin L)) (z z' : Config L)
  | wseed (c : ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L) (m : ℕ)
      (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L) (as : Fin m → CLEx L)
  | wgen (c : ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : CLEx L) (m : ℕ)
      (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L) (as : Fin m → CLEx L) (k : Fin m)
  | sprin (σ : SInfo L) (c : ℝ) (κ0 : Config L → Config L → ℝ) (S0 : Finset (Fin L))
      (z0 z0' : Config L) (n : ℕ) (nums : Fin n → NumD L) (S : Fin n → Finset (Fin L))
      (z z' : Fin n → Config L) (as : Fin n → CLEx L)
  | sconn (σ : SInfo L) (c : ℝ) (κ0 : Config L → Config L → ℝ) (S0 : Finset (Fin L))
      (z0 z0' : Config L) (a0 : CLEx L) (n : ℕ) (nums : Fin n → NumD L)
      (S : Fin n → Finset (Fin L)) (z z' : Fin n → Config L) (as : Fin n → CLEx L) (k : Fin n)

/-- Fill the open slot of a frame. -/
def Frame.plug : Frame L → CLEx L → CLEx L
  | .un k S z z', a => .un k S z z' a
  | .wseed c S0 z0 z0' m S z z' as, a => .word c S0 z0 z0' a m S z z' as
  | .wgen c S0 z0 z0' a0 m S z z' as k, a => .word c S0 z0 z0' a0 m S z z' (Function.update as k a)
  | .sprin σ c κ0 S0 z0 z0' n nums S z z' as, a => .shell σ c κ0 S0 z0 z0' a n nums S z z' as
  | .sconn σ c κ0 S0 z0 z0' a0 n nums S z z' as k, a =>
      .shell σ c κ0 S0 z0 z0' a0 n nums S z z' (Function.update as k a)

/-- Plug a subterm into a list of frames, **outermost frame first**: `plugAll [f₁, f₂] a = f₁.plug (f₂.plug a)`. -/
def plugAll : List (Frame L) → CLEx L → CLEx L
  | [], a => a
  | f :: fs, a => f.plug (plugAll fs a)

/-- A unary kind is compatible with `K`: only a conjugation asks something (its unitary block-diagonal on `K`). -/
def UkOK (K : Finset (Fin L)) : UKind L → Prop
  | .conj T => BlkD K T
  | _ => True

/-- **Frame condition for block-diagonality**: block-diagonal off-path operands (the values of the other children,
before their compression), a compatible unary kind, and at a connector frame a block-diagonal principal. -/
def FrameBD (K : Finset (Fin L)) : Frame L → Prop
  | .un k _ _ _ => UkOK K k
  | .wseed _ _ _ _ m _ _ _ as => ∀ k : Fin m, BlkD K (CLEx.lEvalC (as k))
  | .wgen _ _ _ _ a0 m _ _ _ as k =>
      BlkD K (CLEx.lEvalC a0) ∧ ∀ k' : Fin m, k' ≠ k → BlkD K (CLEx.lEvalC (as k'))
  | .sprin .. => True
  | .sconn _ _ _ _ _ _ a0 _ _ _ _ _ _ _ => BlkD K (CLEx.lEvalC a0)

/-- **Frame condition for dephasing-zero**: as `FrameBD`, except that a connector frame asks nothing. -/
def FrameKill (K : Finset (Fin L)) : Frame L → Prop
  | .un k _ _ _ => UkOK K k
  | .wseed _ _ _ _ m _ _ _ as => ∀ k : Fin m, BlkD K (CLEx.lEvalC (as k))
  | .wgen _ _ _ _ a0 m _ _ _ as k =>
      BlkD K (CLEx.lEvalC a0) ∧ ∀ k' : Fin m, k' ≠ k → BlkD K (CLEx.lEvalC (as k'))
  | .sprin .. => True
  | .sconn .. => True

/-! ## The frozen statements -/

/-- **(Tr1) Block-diagonality goes up the path.** -/
def BDTransportStmt : Prop :=
  ∀ (L : ℕ) (K : Finset (Fin L)) (fs : List (Frame L)) (a : CLEx L),
    (∀ f ∈ fs, FrameBD K f) → BlkD K (CLEx.lEvalC a) → BlkD K (CLEx.lEvalC (plugAll fs a))

/-- **(Tr2) Dephasing-zero goes up the path.** -/
def KillTransportStmt : Prop :=
  ∀ (L : ℕ) (K : Finset (Fin L)) (fs : List (Frame L)) (a : CLEx L),
    (∀ f ∈ fs, FrameKill K f) → dph K (CLEx.lEvalC a) = 0 → dph K (CLEx.lEvalC (plugAll fs a)) = 0

/-- **(Tr3) A shell whose labels agree on `K ⊆ S0` is block-diagonal on `K`** (whatever its principal). -/
def ShellBDStmt : Prop :=
  ∀ (L : ℕ) (K : Finset (Fin L)) (σ : SInfo L) (c : ℝ) (κ0 : Config L → Config L → ℝ)
    (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : CLEx L) (n : ℕ) (nums : Fin n → NumD L)
    (S : Fin n → Finset (Fin L)) (z z' : Fin n → Config L) (as : Fin n → CLEx L),
    K ⊆ S0 → (∀ y ∈ K, z0 y = z0' y) →
      BlkD K (CLEx.lEvalC (.shell σ c κ0 S0 z0 z0' a0 n nums S z z' as))

/-- **(Tr4) A shell whose labels differ at a site of `K ∩ S0` is killed by `dph K`** (whatever its principal). -/
def ShellKillStmt : Prop :=
  ∀ (L : ℕ) (K : Finset (Fin L)) (σ : SInfo L) (c : ℝ) (κ0 : Config L → Config L → ℝ)
    (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : CLEx L) (n : ℕ) (nums : Fin n → NumD L)
    (S : Fin n → Finset (Fin L)) (z z' : Fin n → Config L) (as : Fin n → CLEx L) (y : Fin L),
    y ∈ K → y ∈ S0 → z0 y ≠ z0' y →
      dph K (CLEx.lEvalC (.shell σ c κ0 S0 z0 z0' a0 n nums S z z' as)) = 0

/-- **(Tr5) Root, passive side**: a nonzero shell whose principal is block-diagonal on `K` has equal labels on
`K ∩ S0`. -/
def RootPassiveStmt : Prop :=
  ∀ (L : ℕ) (K : Finset (Fin L)) (σ : SInfo L) (c : ℝ) (κ0 : Config L → Config L → ℝ)
    (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : CLEx L) (n : ℕ) (nums : Fin n → NumD L)
    (S : Fin n → Finset (Fin L)) (z z' : Fin n → Config L) (as : Fin n → CLEx L),
    CLEx.lEvalC (.shell σ c κ0 S0 z0 z0' a0 n nums S z z' as) ≠ 0 → BlkD K (CLEx.lEvalC a0) →
      ∀ y ∈ K, y ∈ S0 → z0 y = z0' y

/-- **(Tr6) Root, active side**: a nonzero shell whose principal is killed by `dph K`, `K ⊆ S0`, has a site of `K`
where its labels differ. -/
def RootActiveStmt : Prop :=
  ∀ (L : ℕ) (K : Finset (Fin L)) (σ : SInfo L) (c : ℝ) (κ0 : Config L → Config L → ℝ)
    (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : CLEx L) (n : ℕ) (nums : Fin n → NumD L)
    (S : Fin n → Finset (Fin L)) (z z' : Fin n → Config L) (as : Fin n → CLEx L),
    CLEx.lEvalC (.shell σ c κ0 S0 z0 z0' a0 n nums S z z' as) ≠ 0 → K ⊆ S0 →
      dph K (CLEx.lEvalC a0) = 0 → ∃ y ∈ K, z0 y ≠ z0' y

/-- **(Kx) The commutator step of the far-end anchor**: if `A` is block-diagonal on `K`, `A` acts only on
`WA ∪ K`, `B` acts only on `WB ∪ K`, and `WA`, `WB` are disjoint, then `dph K [A, B] = 0`. -/
def KillExtStmt : Prop :=
  ∀ (L : ℕ) (K WA WB : Finset (Fin L)) (A B : Op L), BlkD K A → MFI.SupportedOn (WA ∪ K) A →
    MFI.SupportedOn (WB ∪ K) B → Disjoint WA WB → dph K (PX.comm A B) = 0

end QFClsTrS
