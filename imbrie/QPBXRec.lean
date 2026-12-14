import imbrie.QPBXTerms
import imbrie.QPT2CatCode
import imbrie.QPT2Code

/-! # QPBXRec · rows and slot-flow primitives of labeled monomials (package REC)

Round QA (2026-12-08), BX ladder step 7 (REC), design round of `BX_workorder.md` §3 step 2;
`BX_workorder2.md`, log `QP_BXD_log.md`.

**The rows of a labeled term** (`BX_design2.md` §§2–3; CP2-T §4.1). A shell node with tag `σ` and
principal label pair `(z, z′)` has the rows `krows σ plusAt z z′`: one `KRow` per gap of its kernel,
`(σ.clock, I, z|_I, z′|_I)` for the windows `I ∈ σ.wins` in kernel order, labels relative to the `+`
of the state at `σ.clock`. At the sample, `mtrans val` applies the **multiplicity transfer** of
risk 3 (a row with value `0` is dropped, its power moves to the remaining rows of the node:
`first f 0 y ≲ rowF y²`, `second f 0 y z ≲ rowF_max² rowF_min`, `second f 0 0 z ≲ rowF z³`). Each copy
is then kept or erased by Y's selection `keep : SInfo L → KRow → Bool`. `keptRowsOf` lists the kept
copies (DFS, children first, the node's own rows on leaving), `erasedOf` the grades `n_h = σ.grade`
of the erased ones.

**Flow primitives** (`img`, `tgt`, `chargeOf`, `flipSet`, `portOf`, `slotFlow`, `slotPlus`,
`nodeRows`) and `plusRun` support building label-flow programs for T2A's machine (`QPT2Code.Flow`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPT2Cat QPT2Code

namespace QPBXT

/-! ## Rows -/

section Rows
variable {L : ℕ}

/-- The sites of the window `I` where `u` differs from `plus` (a `KRow` label). -/
def dset (u plus : Config L) (I : PP.Iv) : Finset ℤ :=
  ((Finset.univ.filter fun s : Fin L => u s ≠ plus s).image fun s => ((s : ℕ) : ℤ)).filter
    fun x => I.lo ≤ x ∧ x ≤ I.hi

/-- **The rows of a shell node** at the principal label pair `(z, z′)`, in kernel order. -/
def krows (σ : SInfo L) (plusAt : ℕ → Config L) (z z' : Config L) : List KRow :=
  σ.wins.map fun I => ⟨σ.clock, I, dset z (plusAt σ.clock) I, dset z' (plusAt σ.clock) I⟩

/-- **Multiplicity transfer** (risk 3, `BX_design2.md` §2; `DivDiffFacts.*_zero`): rows of value `0`
are dropped and their power moves to the remaining rows of the node. -/
def mtrans (val : KRow → ℝ) : List KRow → List KRow
  | [a] => if val a = 0 then [] else [a]
  | [a, b] =>
      if val a = 0 then (if val b = 0 then [] else [b, b]) else if val b = 0 then [a, a] else [a, b]
  | [a, b, c] =>
      match [a, b, c].filter fun h => decide (val h ≠ 0) with
      | [] => []
      | [x] => [x, x, x]
      | [x, y] => [x, y, if |val x| ≤ |val y| then x else y]
      | l => l
  | l => l

/-- **The shell nodes of a labeled term** with their transferred rows (DFS, children first). -/
def shellRows (plusAt : ℕ → Config L) (val : KRow → ℝ) : LEx L → List (SInfo L × List KRow)
  | .opq _ => []
  | .un k _ z z' a =>
      shellRows plusAt val a ++
        match k with
        | .shell σ _ _ _ _ => [(σ, mtrans val (krows σ plusAt z z'))]
        | _ => []
  | .word _ _ _ _ a0 _ _ _ _ as =>
      shellRows plusAt val a0 ++ (List.ofFn fun k => shellRows plusAt val (as k)).flatten

/-- **The kept rows of a labeled term** (the record's rows, `Spec.keptRows`). -/
def keptRowsOf (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (τ : LEx L) : List KRow :=
  (shellRows plusAt val τ).flatMap fun p => p.2.filter (keep p.1)

/-- **The erased copies of a labeled term**: the principal grade of each (`Exp.erased`). -/
def erasedOf (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (τ : LEx L) : List ℕ :=
  (shellRows plusAt val τ).flatMap fun p => (p.2.filter fun h => !keep p.1 h).map fun _ => p.1.grade

end Rows

/-! ## The label-flow program of a labeled term -/

section Flow
variable {L : ℕ}

/-- The sites of `S` as integers. -/
def img (S : Finset (Fin L)) : Finset ℤ := S.image fun s => ((s : ℕ) : ℤ)

/-- The target label on `S`: the sites where `z` differs from `plus`. -/
def tgt (S : Finset (Fin L)) (z plus : Config L) : Finset ℤ :=
  img (S.filter fun s => z s ≠ plus s)

/-- The sites of `W` where the running label `r` is not yet the target `T`. -/
def chargeOf (r : ℤ → Bool) (W T : Finset ℤ) : Finset ℤ := W.filter fun x => r x ≠ decide (x ∈ T)

/-- The running label after XOR with a charge. -/
def flipSet (r : ℤ → Bool) (ch : Finset ℤ) : ℤ → Bool := fun x => xor (r x) (decide (x ∈ ch))

/-- The port XOR-ing the charge `ch` into the running label (offset relative to the cursor `c`;
window from the first to the last charged site; the empty port if `ch = ∅`). -/
def portOf (c : ℤ) (ch : Finset ℤ) : Flow :=
  if h : ch.Nonempty then
    .port (ch.min' h - c)
      (List.ofFn (n := (ch.max' h - ch.min' h).toNat + 1) fun i => decide (ch.min' h + i ∈ ch))
  else .port 0 []

/-- **One labeled slot**: adjust to `T` on `W`, a node (cursor at `min W`) with the child's flow,
adjust to `T′` on `W`, the node's rows on leaving. Returns the flows and the running label. -/
def slotFlow (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ)) :
    List Flow × (ℤ → Bool) :=
  let c' := if h : W.Nonempty then W.min' h else c
  let ch1 := chargeOf r W T
  let r1 := flipSet r ch1
  let kr := inner c' r1
  let ch2 := chargeOf kr.2 W T'
  ([portOf c ch1, .node (c' - c) .word (kr.1 ++ [portOf c' ch2]) (rows c')], flipSet kr.2 ch2)

/-- The `+` of a slot: the shell's clock for a shell principal, else clock `0`. -/
def slotPlus (plusAt : ℕ → Config L) : UKind L → Config L
  | .shell σ _ _ _ _ => plusAt σ.clock
  | _ => plusAt 0

/-- The machine rows `(clock, window offset, length)` of a node at cursor `c′`. -/
def nodeRows (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (k : UKind L) (z z' : Config L) (c' : ℤ) : List (ℕ × ℤ × ℕ) :=
  match k with
  | .shell σ _ _ _ _ => ((mtrans val (krows σ plusAt z z')).filter (keep σ)).map
      fun h => (h.t, h.I.lo - c', (h.I.hi - h.I.lo).toNat)
  | _ => []

end Flow

/-! ## The run `+` configuration -/

/-- The `+` of the actual state at each clock. -/
def plusRun (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ) : ℕ → Config L :=
  fun t => (QPT2Cover.St F γ ω L t).plus

end QPBXT
