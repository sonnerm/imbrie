import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPT2CatCode
import imbrie.QPT2Code

/-! # QPBXWO3 · canonical (sorted, chained) flow encoder and word-only code statements

Defines the canonical sorted-sibling encoder (`anch`, `ble`, `keyLe`, `spine`, `flC`, `toTermC`),
the `WordFlow` predicate, and the frozen statements `WordFlowCStmt` and `CodeCountStmt`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL QPT2Cat QPT2Code QPBXT

namespace QPBXW3

/-! ## REC-C: the canonical (sorted, chained) encoder -/

section Enc
variable {L : ℕ}

/-- The anchor of a labeled term: the least site of its first labeled slot (DFS), if any. -/
def anch : LEx L → Option ℤ
  | .opq _ => none
  | .un _ S _ _ a => if h : (img S).Nonempty then some ((img S).min' h) else anch a
  | .word _ S0 _ _ a0 _ _ _ _ _ =>
      if h : (img S0).Nonempty then some ((img S0).min' h) else anch a0

/-- Lexicographic `≤` on bit strings (`false < true`, a prefix is smaller). -/
def ble : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x = y then ble xs ys else (!x && y)

/-- The sort key order: anchor, then code. -/
def keyLe (p q : ℤ × List Bool) : Bool :=
  decide (p.1 < q.1) || (decide (p.1 = q.1) && ble p.2 q.2)

/-- **The spine**: slot `k` of the list in a node at displacement `a k − p` (sibling-relative),
the next slots nested in it after its own flow. -/
def spine {m : ℕ} (g : Fin m → ℤ → (ℤ → Bool) → List Flow × (ℤ → Bool)) (a : Fin m → ℤ) :
    List (Fin m) → ℤ → (ℤ → Bool) → List Flow × (ℤ → Bool)
  | [], _, r => ([], r)
  | k :: ks, p, r =>
      let x := g k (a k) r
      let y := spine g a ks (a k) x.2
      ([.node (a k - p) .word (x.1 ++ y.1) []], y.2)

/-- **The canonical flow of a labeled term** (as `QPBXRec.fl`, colleague slots sorted and chained). -/
def flC (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) :
    LEx L → ℤ → (ℤ → Bool) → List Flow × (ℤ → Bool)
  | .opq _, _, r => ([], r)
  | .un k S z z' a, c, r =>
      slotFlow c r (img S) (tgt S z (slotPlus plusAt k)) (tgt S z' (slotPlus plusAt k))
        (fun c' r' => flC plusAt val keep a c' r') (nodeRows plusAt val keep k z z')
  | .word _ S0 z0 z0' a0 m S z z' as, c, r =>
      let x0 := slotFlow c r (img S0) (tgt S0 z0 (plusAt 0)) (tgt S0 z0' (plusAt 0))
        (fun c' r' => flC plusAt val keep a0 c' r') (fun _ => [])
      let g : Fin m → ℤ → (ℤ → Bool) → List Flow × (ℤ → Bool) := fun k c' r' =>
        slotFlow c' r' (img (S k)) (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
          (fun c'' r'' => flC plusAt val keep (as k) c'' r'') (fun _ => [])
      let a : Fin m → ℤ := fun k =>
        if h : (img (S k)).Nonempty then (img (S k)).min' h else (anch (as k)).getD c
      let ord := (List.finRange m).mergeSort fun k k' =>
        keyLe (a k, assemble (compileL (g k (a k) x0.2).1))
          (a k', assemble (compileL (g k' (a k') x0.2).1))
      let sp := spine g a ord c x0.2
      (x0.1 ++ sp.1, sp.2)

/-- **The canonical code of a labeled monomial** (the mirror of `QPBXRec.toTerm`). -/
def toTermC (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (piv : PX.FH.BirthRec → Bool) (τ : LEx L) : Term :=
  ⟨.node 0 .word (flC plusAt val keep τ q fun _ => false).1 [], piv⟩

end Enc

/-- **Word-only flows**: every node has kind `word`. -/
inductive WordFlow : Flow → Prop
  | port (d : ℤ) (q : List Bool) : WordFlow (.port d q)
  | node (d : ℤ) (kids : List Flow) (rows : List (ℕ × ℤ × ℕ)) :
      (∀ f ∈ kids, WordFlow f) → WordFlow (.node d .word kids rows)

/-- **WORD-C** (mechanical): the canonical codes are word-only. -/
def WordFlowCStmt : Prop :=
  ∀ (L : ℕ) (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (piv : PX.FH.BirthRec → Bool) (τ : LEx L), WordFlow (toTermC plusAt val keep q piv τ).flow

/-- **CODE** (mechanical): distinct terms with one pivot rule and word-only flows of at most `a`
operations, `b` field bits and `w` window bits number at most `2^{20a + 2b + 3w + 1}`. -/
def CodeCountStmt : Prop :=
  ∀ (ts : List Term) (pv : PX.FH.BirthRec → Bool) (a b w : ℕ), ts.Nodup →
    (∀ T ∈ ts, T.piv = pv ∧ WordFlow T.flow ∧ (compile T.flow).length ≤ a ∧
      ((compile T.flow).map fbits).sum ≤ b ∧ ((compile T.flow).map wlen).sum ≤ w) →
    ts.length ≤ 2 ^ (20 * a + 2 * b + 3 * w + 1)

end QPBXW3
