import imbrie.QPBXFlowWin
import imbrie.QPT2CatCode
import imbrie.QPBXTerms
import imbrie.QPConstExT2

/-! # QPBXFlowWO · FLOW at Y's rule: frozen split (design round FLOW-D)

Round QA (2026-12-08), design round **FLOW-D**; work order `BX_workorder4_flow.md`.

`QPBXW3.FlowStmt Y c` (the three fields `flow_ops`, `flow_bits`, `flow_win` of `toTermC` per
surviving labeled term) is split into

* three **term-level** bounds of `toTermC` by label-free (`opsB`) or explicit (`bitsB`, `labHull`)
  functionals of the labeled term, valid for **every** labeled term and every cursor/selection:
  - WIN-C, **proved** (`QPBXFlowWin.win_toTermC_le`): `Σ wlen ≤ 2 labHull τ`;
  - OPS-C (`OpsCStmt`, mechanical): `#ops ≤ 4 + opsB τ`;
  - BITS-C (`BitsCStmt`, mechanical): `Σ fbits ≤ bitsB τ q`;
* the constant rows at the proposed values `c_O = 2000`, `c_B = 10⁵`, `c_W = 1.5·10⁵` (`row_ok`)
  and the re-pinned values `c_O = 20000`, `c_B = 50000`, `c_W = 70000` (`row_new`).

No consistency lemma is used (verdict in `QPBXFlowWin`, counterexample `QPBXFlowCex`).

**Parametricity.** OPS-C, BITS-C, WIN-C and the functionals are statements about `QPBXT.LEx` and
`QPBXW3.flC` only; they survive any re-freeze of `TEx`/`texShellAt` (e.g. TERMS-C exposing
connectors) that keeps `LEx` and `flC`; if `LEx` gains a constructor, each functional gains one
clause and the mechanical proofs one case. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL QPT2Cat QPBXT

namespace QPBXFlow

section Fun
variable {L : ℕ}

/-! ## Label-free and explicit cost functionals of a labeled term -/

/-- The number of row windows of a unary kind (`mtrans` and the selection only drop rows). -/
def rowsMax : UKind L → ℕ
  | .shell σ _ _ _ _ => σ.wins.length
  | _ => 0

/-- **The operation count** of the canonical flow: `12 + rows` per slot, `16` per colleague node. -/
def opsB : LEx L → ℕ
  | .opq _ => 0
  | .un k _ _ _ a => 12 + rowsMax k + opsB a
  | .word _ _ _ _ a0 m _ _ _ as => 12 + opsB a0 + ∑ k : Fin m, (16 + opsB (as k))

/-- The numeric bits of the rows of a unary kind read at the cursor `c′` (each row window once;
`mtrans` repeats a row at most three times, whence the factor `3` in `slotB`'s callers). -/
def rowBits : UKind L → ℤ → ℕ
  | .shell σ _ _ _ _, c' => (σ.wins.map fun I =>
      nbits σ.clock + nbits (I.lo - c').natAbs + nbits (I.hi - I.lo).toNat).sum
  | _, _ => 0

/-- The numeric bits of one slot with sites `W` at cursor `c`: three displacements (entry port,
node, exit port), each at most `|min W − c| + hull W`, plus rows and child at the new cursor. -/
def slotB (W : Finset ℤ) (rows inner : ℤ → ℕ) (c : ℤ) : ℕ :=
  if h : W.Nonempty then
    3 * nbits ((W.min' h - c).natAbs + hullLen W) + rows (W.min' h) + inner (W.min' h)
  else rows c + inner c

/-- The bits of consecutive gaps of a list, from `p`. -/
def gapsZ : ℤ → List ℤ → ℕ
  | _, [] => 0
  | p, x :: xs => nbits (x - p).natAbs + gapsZ x xs

/-- **The numeric bits** of the canonical flow from the cursor `c`: slots, rows, and the colleague
anchors **sorted**, as gaps from the previous anchor (the spine; `QUPortFlow` §2). -/
def bitsB : LEx L → ℤ → ℕ
  | .opq _, _ => 0
  | .un k S _ _ a, c => slotB (QPBXT.img S) (fun c' => 3 * rowBits k c') (fun c' => bitsB a c') c
  | .word _ S0 _ _ a0 m S _ _ as, c =>
      slotB (QPBXT.img S0) (fun _ => 0) (fun c' => bitsB a0 c') c +
      gapsZ c ((List.ofFn fun k : Fin m =>
          if h : (QPBXT.img (S k)).Nonempty then (QPBXT.img (S k)).min' h
          else (QPBXW3.anch (as k)).getD c).insertionSort (· ≤ ·)) +
      ∑ k : Fin m, slotB (QPBXT.img (S k)) (fun _ => 0) (fun c' => bitsB (as k) c')
        (if h : (QPBXT.img (S k)).Nonempty then (QPBXT.img (S k)).min' h
          else (QPBXW3.anch (as k)).getD c)

end Fun

/-! ## Term-level statements (mechanical) -/

/-- **OPS-C** (mechanical): the program of `toTermC τ` has at most `4 + opsB τ` operations.
Route: induction on `τ` through `flC`, `slotFlow`, `spine`; `compile` of a port is 4 operations,
of a word node `4 + kids + rows`; `(mtrans val l).length ≤ l.length`, `filter` shortens;
`mergeSort` is a permutation of `finRange m`. -/
def OpsCStmt : Prop :=
  ∀ (L : ℕ) (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (piv : PX.FH.BirthRec → Bool) (τ : LEx L),
      (QPT2Code.compile (QPBXW3.toTermC plusAt val keep q piv τ).flow).length ≤ 4 + opsB τ

/-- **BITS-C** (mechanical): the numeric bits of `toTermC τ` are at most `bitsB τ q`.
Route: induction on `τ`; `nbits` is monotone; an adjusting port's charge lies in the slot's sites,
so its offset is at most `|min W − c| + hull W` (entry) resp. `< hull W` (exit); every row of a
node is one of the `σ.wins` rows with multiplicity `≤ 3` (`mtrans`); the spine visits the anchors in
`keyLe` order, which is sorted by anchor (`keyLe` total and transitive, `List.sorted_mergeSort`),
so its displacement sequence is that of the sorted anchor list (`insertionSort`). -/
def BitsCStmt : Prop :=
  ∀ (L : ℕ) (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (piv : PX.FH.BirthRec → Bool) (τ : LEx L),
      ((QPT2Code.compile (QPBXW3.toTermC plusAt val keep q piv τ).flow).map QPT2Code.fbits).sum ≤
        bitsB τ q

/-! ## The constant row -/

/-- **The ASM row at the proposed flow constants** `c_O = 2000`, `c_B = 10⁵`, `c_W = 1.5·10⁵`:
`(20c_O + 2c_B + 3c_W + 1) log 2 = 690001 · 0.6931… ≈ 4.783·10⁵ ≤ C_T2/2 = 5·10⁵`. -/
theorem row_ok :
    (20 * (2000 : ℝ) + 2 * 100000 + 3 * 150000 + 1) * Real.log 2 ≤ QPConstEx.CT2 / 2 := by
  have h := Real.log_two_lt_d9
  unfold QPConstEx.CT2
  linarith

/-- **The ASM row at the re-pinned flow constants** `c_O = 20000`, `c_B = 50000`, `c_W = 70000`
(`QUConst.qStar` since 2026-12-08, log `QP_REPIN_log.md`):
`(20c_O + 2c_B + 3c_W + 1) log 2 = 710001 · 0.6931… ≈ 492134 ≤ C_T2/2 = 5·10⁵`. -/
theorem row_new :
    (20 * (20000 : ℝ) + 2 * 50000 + 3 * 70000 + 1) * Real.log 2 ≤ QPConstEx.CT2 / 2 := by
  have h := Real.log_two_lt_d9
  unfold QPConstEx.CT2
  linarith

end QPBXFlow
