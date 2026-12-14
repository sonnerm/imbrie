import imbrie.QPBXLabEnc
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXWO3
import imbrie.QPBXM3W

/-! # QPBXEncF · the charge-flow encoder `toTermF` (package ENC-CF, definitions and WIN-F)

Round of 2026-12-08, package **ENC-CF**; work order `BX_workorder11_enccf.md` (design, §§1–3).

**What changes against `QPBXLab.toTermO`.** Only the code of a labeled term. The skeleton is the
two-pass skeleton of `toTermO` (pass 1 carries the rows of slots entered forward, pass 2 is the
same tree with the rows of the adjoint slots, replayed backwards by `revL`; ports are XORs), with
four changes, all driven by a **guide** `g : Gd` (the data of a nonvanishing product path):

1. **Charges are emitted where they arise** (not at the next labelled slot):
   * an opaque leaf `opq e` emits ONE port, the guide's charge on the tracked sites that `e` can
     change, `g.chI pos ∩ (U ∩ ndS (teval e))` (`ndS X`: sites where some nonzero entry of `X`
     changes the configuration; `U`: the tracked sites, the union of the labelled slot sites of
     the term, `usubF`);
   * a `conj T` node emits the guide's `T`-side charge before its slot and the `T*`-side charge
     after it, each restricted to `U ∩ ndS T` and **split into one port per run of `ndS T`**
     (`portsG`: one hull port per group of charged sites lying in one maximal interval of
     `ndS T`; for `T = Tall_t` the runs are the new cells of clock `t`, so a port costs at most a
     cell and the number of ports does not depend on the guide);
   * a word colleague emits a jump `g.chI pos ∩ (its own tracked sites)` before and after it
     (the reading point of a connector; a word colleague of a path has the empty jump).
2. **Labelled slots emit only residual ports** (`slotF`: the ports of `slotO`, adjusting the
   running label to the oriented targets). On the guide of a nonvanishing path they are empty;
   they are kept so that every term has the right rows (REC) and the code determines the labels
   whatever the guide (CODE-INJ).
3. **Orientation from the guide** (`g.ori`), not greedy (`QPBXLab.adjO`); marker `mkO` as before.
4. **Words are threaded in product order.** The guide's side bits `g.side` say which colleagues
   stand left of the seed in the chosen summand of the nested commutator `QPBXMono.G`
   (`pbF`: before-group in decreasing index, seed, after-group in increasing index). The code
   starts with a header of `m` side markers (`mkA`, `mkB`, in index order), and visits the factors
   in the **greedy topological order** (`topoF`) of the product order restricted to factors in
   contact (`reachF` sets meet): non-contacting factors commute, so this order is as close to the
   anchor order as the product allows (bits), and every contact is threaded consistently.

**The guide is chosen canonically**: `gOpt` minimises the window bits of pass 1 over ALL guides
(`Nat.find`), and `labF := ` that minimum. So `labF ≤ costF g` for every guide (`labF_le_costF`):
a bound on the window of one good guide (the path guide, L1 of the work order) bounds `labF`.
The ops and the numeric bits of the chosen code are bounded by guide-free functionals (the
number of ports per node is guide-free up to the runs of `ndS`), see OPS-CF, BITS-CF.

**Proved here.** `win_toTermF` (WIN-F): the window bits of `toTermF τ` are exactly `2 · labF τ`;
`labF_le_costF`; `wordFlow_toTermF` (WORD-F: every code is word-only, so CODE applies). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPT2Cat QPT2Code QPBXT

namespace QPBXEncF

variable {L : ℕ}

/-! ## 1. Sites, runs and ports -/

/-- **The sites an operator can change**: `s` such that some nonzero entry `X u v` has `u s ≠ v s`.
On a nonvanishing path through `X`, the charge `u ⊕ v` lies in `ndS X` (`charge_sub_ndS`). -/
def ndS (X : Op L) : Finset ℤ :=
  img (Finset.univ.filter fun s : Fin L => ∃ u v : Config L, X u v ≠ 0 ∧ u s ≠ v s)

/-- `x` and `y` lie in one maximal interval of `A`. -/
def sameRun (A : Finset ℤ) (x y : ℤ) : Prop := ∀ w : ℤ, min x y ≤ w → w ≤ max x y → w ∈ A

/-- **The groups of a charge**: the charged sites of each run of `A`. -/
def grp (A ch : Finset ℤ) : Finset (Finset ℤ) :=
  ch.image fun x => ch.filter fun y => sameRun A x y

/-- **The ports of a charge split by the runs of `A`**: one hull port per group. -/
def portsG (c : ℤ) (A ch : Finset ℤ) : List Flow := (grp A ch).toList.map (portOf c)

/-- **The side markers** (empty ports at offsets `2`, `3`; `portOf` never produces them, `mkO`
is at offset `1`): colleague after (`mkA`) or before (`mkB`) the seed. -/
def mkA : Flow := .port 2 []
def mkB : Flow := .port 3 []

/-! ## 2. The guide and the tracked sites -/

/-- **A guide**: the data of a product path, by position (`[]` the root; the child of a unary node
at `pos ++ [0]`; the seed of a word at `pos ++ [0]`, its colleague `k` at `pos ++ [k + 1]`).
`ori`: the slot is entered on its adjoint branch; `side`: the colleague stands left of the seed;
`chI`/`chO`: the charges of a leaf (`chI`), of the `T`/`T*` sides of a `conj` (`chI`/`chO`), and
the reading-point jump of a colleague (`chI`). -/
structure Gd where
  ori : List ℕ → Bool
  side : List ℕ → Bool
  chI : List ℕ → Finset ℤ
  chO : List ℕ → Finset ℤ

instance : Inhabited Gd := ⟨⟨fun _ => false, fun _ => false, fun _ => ∅, fun _ => ∅⟩⟩

/-- **The tracked sites below a node**: the sites of its labelled slots. -/
def usubF : LEx L → Finset ℤ
  | .opq _ => ∅
  | .un _ S _ _ a => img S ∪ usubF a
  | .word _ S0 _ _ a0 m S _ _ as =>
      img S0 ∪ usubF a0 ∪ (Finset.univ : Finset (Fin m)).biUnion fun k => img (S k) ∪ usubF (as k)

/-- **The reach of a factor**: the tracked sites it reads (slot sites) or can change (`ndS` of its
leaves and rotations, inside `U`). Two factors whose reaches are disjoint commute for the
threading. -/
def reachF (U : Finset ℤ) : LEx L → Finset ℤ
  | .opq e => U ∩ ndS (TEx.teval e)
  | .un k S _ _ a =>
      img S ∪ reachF U a ∪ (match k with
        | .conj T => U ∩ ndS T
        | _ => ∅)
  | .word _ S0 _ _ a0 m S _ _ as =>
      img S0 ∪ reachF U a0 ∪
        (Finset.univ : Finset (Fin m)).biUnion fun k => img (S k) ∪ reachF U (as k)

/-! ## 3. The product order of a word and its greedy linear extension -/

/-- **Product order of the factors of a word** (`0` the seed, `k + 1` the colleague `k`; `sd` the
side bits by factor): `G x φ` folds `comm (φ k) ·`, so a summand is
`φ_{i₁} ⋯ φ_{i_l} x φ_{j₁} ⋯ φ_{j_r}`, left factors in decreasing, right in increasing index. -/
def pbF (sd : ℕ → Bool) (j j' : ℕ) : Bool :=
  if j = 0 then !sd j'
  else if j' = 0 then sd j
  else if sd j && sd j' then decide (j' < j)
  else if sd j then true
  else if sd j' then false
  else decide (j < j')

/-- The first element of minimal anchor. -/
def pickMin {k : ℕ} (a : Fin k → ℤ) : List (Fin k) → Option (Fin k)
  | [] => none
  | x :: xs =>
      match pickMin a xs with
      | none => some x
      | some y => if a y < a x then some y else some x

/-- **Greedy linear extension**: repeatedly take, among the remaining factors with no remaining
predecessor (all remaining if there is none), the one of minimal anchor. -/
def topoAux {k : ℕ} (e : Fin k → Fin k → Bool) (a : Fin k → ℤ) : ℕ → List (Fin k) → List (Fin k)
  | 0, rest => rest
  | f + 1, rest =>
      let av := rest.filter fun j => rest.all fun j' => !e j' j
      match pickMin a (if av = [] then rest else av) with
      | none => rest
      | some j => j :: topoAux e a f (rest.erase j)

/-- The visiting order of the factors. -/
def topoF {k : ℕ} (e : Fin k → Fin k → Bool) (a : Fin k → ℤ) : List (Fin k) :=
  topoAux e a k (List.finRange k)

/-! ## 4. The encoder -/

section Enc

/-- **One labelled slot with a given orientation** (`slotO` with `o` in place of `adjO`). -/
def slotF (o : Bool) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ)) :
    List Flow × List Flow × (ℤ → Bool) :=
  let A := if o then T' else T
  let B := if o then T else T'
  let c' := if h : W.Nonempty then W.min' h else c
  let ch1 := chargeOf r W A
  let kr := inner c' (flipSet r ch1)
  let ch2 := chargeOf kr.2.2 W B
  let mk : List Flow := if o then [QPBXLab.mkO] else []
  ([portOf c ch1, .node (c' - c) .word (mk ++ kr.1 ++ [portOf c' ch2]) (if o then [] else rows c')],
   [portOf c ch1, .node (c' - c) .word (mk ++ kr.2.1 ++ [portOf c' ch2]) (if o then rows c' else [])],
   flipSet kr.2.2 ch2)

/-- `slotO` is `slotF` at the greedy orientation. -/
theorem slotO_eq_slotF (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ)) :
    QPBXLab.slotO c r W T T' inner rows = slotF (QPBXLab.adjO r W T T') c r W T T' inner rows :=
  rfl

/-- **A colleague with its reading-point jump** `j` (XORed before and after). -/
def collF (o : Bool) (j : Finset ℤ) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) :
    List Flow × List Flow × (ℤ → Bool) :=
  let x := slotF o c (flipSet r j) W T T' inner fun _ => []
  ([portOf c j] ++ x.1 ++ [portOf c j], [portOf c j] ++ x.2.1 ++ [portOf c j], flipSet x.2.2 j)

/-- **A `conj T` node**: the `T`-side ports, the slot, the `T*`-side ports. -/
def conjF (T : Op L) (U chI chO : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot : (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) : List Flow × List Flow × (ℤ → Bool) :=
  let a := chI ∩ (U ∩ ndS T)
  let b := chO ∩ (U ∩ ndS T)
  let x := slot (flipSet r a)
  (portsG c (ndS T) a ++ x.1 ++ portsG c (ndS T) b, portsG c (ndS T) a ++ x.2.1 ++ portsG c (ndS T) b,
    flipSet x.2.2 b)

/-- **A unary node**: a `conj` emits its two sides around the slot; every other kind is its slot. -/
def unF (k : UKind L) (U chI chO : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot : (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) : List Flow × List Flow × (ℤ → Bool) :=
  match k with
  | .conj T => conjF T U chI chO c r slot
  | _ => slot r

/-- **The side header of a word** (index order). -/
def hdrF (g : Gd) (pos : List ℕ) (m : ℕ) : List Flow :=
  List.ofFn fun k : Fin m => if g.side (pos ++ [k.val + 1]) then mkB else mkA

/-- **The charge-flow encoder, both passes**, along the guide `g`, at position `pos`, from the cursor
`c` and the running label `r`. -/
def flF (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (U : Finset ℤ)
    (g : Gd) : LEx L → List ℕ → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)
  | .opq e, pos, c, r =>
      let ch := g.chI pos ∩ (U ∩ ndS (TEx.teval e))
      ([portOf c ch], [portOf c ch], flipSet r ch)
  | .un k S z z' a, pos, c, r =>
      unF k U (g.chI pos) (g.chO pos) c r fun r0 =>
        slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt k)) (tgt S z' (slotPlus plusAt k))
          (fun c' r' => flF plusAt val keep U g a (pos ++ [0]) c' r')
          (nodeRows plusAt val keep k z z')
  | .word _ S0 z0 z0' a0 m S z z' as, pos, c, r =>
      let fac : Fin (m + 1) → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool) := fun j =>
        Fin.cases
          (fun c' r' => slotF (g.ori (pos ++ [0])) c' r' (img S0) (tgt S0 z0 (plusAt 0))
            (tgt S0 z0' (plusAt 0)) (fun c'' r'' => flF plusAt val keep U g a0 (pos ++ [0]) c'' r'')
            fun _ => [])
          (fun k c' r' => collF (g.ori (pos ++ [k.val + 1]))
            (g.chI (pos ++ [k.val + 1]) ∩ (img (S k) ∪ usubF (as k))) c' r' (img (S k))
            (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
            (fun c'' r'' => flF plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r''))
          j
      let anc : Fin (m + 1) → ℤ := fun j =>
        Fin.cases
          (if h : (img S0).Nonempty then (img S0).min' h else (QPBXW3.anch a0).getD c)
          (fun k => if h : (img (S k)).Nonempty then (img (S k)).min' h
            else (QPBXW3.anch (as k)).getD c) j
      let rch : Fin (m + 1) → Finset ℤ := fun j =>
        Fin.cases (img S0 ∪ reachF U a0) (fun k => img (S k) ∪ reachF U (as k)) j
      let e : Fin (m + 1) → Fin (m + 1) → Bool := fun j j' =>
        decide (j ≠ j') && decide (rch j ∩ rch j').Nonempty &&
          pbF (fun i => g.side (pos ++ [i])) j.val j'.val
      let sp := QPBXLab.spineO fac anc (topoF e anc) c r
      (hdrF g pos m ++ sp.1, hdrF g pos m ++ sp.2.1, sp.2.2)

/-- **The window of pass 1 along a guide** (from the anchor `q` and the plus label; the tracked
sites are those of the term). -/
def costF (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (τ : LEx L) (g : Gd) : ℕ :=
  QPBXFlow.winL (flF plusAt val keep (usubF τ) g τ [] q fun _ => false).1

theorem costF_ex (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (τ : LEx L) : ∃ k, ∃ g : Gd, costF plusAt val keep q τ g = k :=
  ⟨_, default, rfl⟩

/-- **The label functional of the charge-flow encoder**: the least window of pass 1 over all
guides. -/
def labF (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (τ : LEx L) : ℕ :=
  Nat.find (costF_ex plusAt val keep q τ)

/-- **The canonical guide**: one attaining `labF`. -/
def gOpt (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (τ : LEx L) : Gd :=
  Classical.choose (Nat.find_spec (costF_ex plusAt val keep q τ))

theorem costF_gOpt (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (τ : LEx L) : costF plusAt val keep q τ (gOpt plusAt val keep q τ) = labF plusAt val keep q τ :=
  Classical.choose_spec (Nat.find_spec (costF_ex plusAt val keep q τ))

/-- **`labF` is at most the window of any guide.** -/
theorem labF_le_costF (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (q : ℤ) (τ : LEx L) (g : Gd) : labF plusAt val keep q τ ≤ costF plusAt val keep q τ g :=
  Nat.find_min' (costF_ex plusAt val keep q τ) ⟨g, rfl⟩

/-- **The charge-flow code of a labeled monomial**: pass 1, then pass 2 reversed, along `gOpt`. -/
def toTermF (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (piv : PX.FH.BirthRec → Bool) (τ : LEx L) : Term :=
  ⟨.node 0 .word
      ((flF plusAt val keep (usubF τ) (gOpt plusAt val keep q τ) τ [] q fun _ => false).1 ++
        QPBXLab.revL
          (flF plusAt val keep (usubF τ) (gOpt plusAt val keep q τ) τ [] q fun _ => false).2.1) [],
    piv⟩

end Enc

/-! ## 5. WIN-F -/

section Win

theorem winF_portOf (c : ℤ) (ch : Finset ℤ) :
    QPBXFlow.winF (portOf c ch) = QPBXFlow.hullLen ch := by
  unfold portOf QPBXFlow.hullLen
  split_ifs with h
  · rw [QPBXFlow.winF_port, List.length_ofFn]
  · rw [QPBXFlow.winF_port]; rfl

theorem winL_map_portOf (c : ℤ) :
    ∀ l : List (Finset ℤ), QPBXFlow.winL (l.map (portOf c)) = (l.map QPBXFlow.hullLen).sum
  | [] => by simp [QPBXFlow.winL_nil]
  | x :: xs => by
      rw [List.map_cons, QPBXFlow.winL_cons, winF_portOf, winL_map_portOf c xs, List.map_cons,
        List.sum_cons]

/-- **The window of a split charge**: the sum of the hulls of its groups. -/
theorem winL_portsG (c : ℤ) (A ch : Finset ℤ) :
    QPBXFlow.winL (portsG c A ch) = ∑ G ∈ grp A ch, QPBXFlow.hullLen G := by
  rw [portsG, winL_map_portOf, Finset.sum_map_toList]

theorem winL_zero : ∀ l : List Flow, (∀ f ∈ l, QPBXFlow.winF f = 0) → QPBXFlow.winL l = 0
  | [], _ => QPBXFlow.winL_nil
  | f :: fs, h => by
      rw [QPBXFlow.winL_cons, h f List.mem_cons_self,
        winL_zero fs fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem winL_hdrF (g : Gd) (pos : List ℕ) (m : ℕ) : QPBXFlow.winL (hdrF g pos m) = 0 := by
  refine winL_zero _ fun f hf => ?_
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hf
  split_ifs <;> simp [mkA, mkB, QPBXFlow.winF_port]

/-- Both passes of a slot have the same window bits, given that for the child. -/
theorem winL_slotF_eq (o : Bool) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (h : ∀ c r, QPBXFlow.winL (inner c r).2.1 = QPBXFlow.winL (inner c r).1) :
    QPBXFlow.winL (slotF o c r W T T' inner rows).2.1 =
      QPBXFlow.winL (slotF o c r W T T' inner rows).1 := by
  unfold slotF
  simp only
  rw [QPBXFlow.winL_cons, QPBXFlow.winL_cons, QPBXFlow.winL_cons, QPBXFlow.winL_cons,
    QPBXLab.winF_node, QPBXLab.winF_node, QPBXFlow.winL_append, QPBXFlow.winL_append,
    QPBXFlow.winL_append, QPBXFlow.winL_append, h]

theorem winL_collF_eq (o : Bool) (j : Finset ℤ) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool))
    (h : ∀ c r, QPBXFlow.winL (inner c r).2.1 = QPBXFlow.winL (inner c r).1) :
    QPBXFlow.winL (collF o j c r W T T' inner).2.1 = QPBXFlow.winL (collF o j c r W T T' inner).1 := by
  unfold collF
  simp only
  rw [QPBXFlow.winL_append, QPBXFlow.winL_append, QPBXFlow.winL_append, QPBXFlow.winL_append,
    winL_slotF_eq _ _ _ _ _ _ _ _ h]

theorem winL_conjF_eq (T : Op L) (U chI chO : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot : (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool))
    (h : ∀ r, QPBXFlow.winL (slot r).2.1 = QPBXFlow.winL (slot r).1) :
    QPBXFlow.winL (conjF T U chI chO c r slot).2.1 = QPBXFlow.winL (conjF T U chI chO c r slot).1 := by
  unfold conjF
  simp only
  rw [QPBXFlow.winL_append, QPBXFlow.winL_append, QPBXFlow.winL_append, QPBXFlow.winL_append, h]

theorem winL_unF_eq (k : UKind L) (U chI chO : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot : (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool))
    (h : ∀ r, QPBXFlow.winL (slot r).2.1 = QPBXFlow.winL (slot r).1) :
    QPBXFlow.winL (unF k U chI chO c r slot).2.1 = QPBXFlow.winL (unF k U chI chO c r slot).1 := by
  cases k with
  | conj T => exact winL_conjF_eq T U chI chO c r slot h
  | _ => exact h r

/-- **Both passes have the same window bits**, for every labeled term and guide. -/
theorem winL_flF_eq (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (U : Finset ℤ) (g : Gd) :
    ∀ (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      QPBXFlow.winL (flF plusAt val keep U g τ pos c r).2.1 =
        QPBXFlow.winL (flF plusAt val keep U g τ pos c r).1
  | .opq _, _, _, _ => rfl
  | .un k S z z' a, pos, c, r => by
      rw [flF]
      exact winL_unF_eq _ _ _ _ _ _ _ fun r0 =>
        winL_slotF_eq _ _ _ _ _ _ _ _ fun c' r' => winL_flF_eq plusAt val keep U g a _ c' r'
  | .word cc S0 z0 z0' a0 m S z z' as, pos, c, r => by
      rw [flF]
      simp only
      rw [QPBXFlow.winL_append, QPBXFlow.winL_append, QPBXLab.winL_spineO_eq]
      intro j c' r'
      refine Fin.cases ?_ (fun k => ?_) j
      · simp only [Fin.cases_zero]
        exact winL_slotF_eq _ _ _ _ _ _ _ _ fun c'' r'' => winL_flF_eq plusAt val keep U g a0 _ c'' r''
      · simp only [Fin.cases_succ]
        exact winL_collF_eq _ _ _ _ _ _ _ _ fun c'' r'' =>
          winL_flF_eq plusAt val keep U g (as k) _ c'' r''

/-- **WIN-F (proved, every labeled term)**: the window bits of `toTermF τ` are `2 · labF τ`. -/
theorem win_toTermF (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : LEx L) :
    ((QPT2Code.compile (toTermF plusAt val keep q piv τ).flow).map wlen).sum =
      2 * labF plusAt val keep q τ := by
  have h : ((QPT2Code.compile (toTermF plusAt val keep q piv τ).flow).map wlen).sum =
      QPBXFlow.winF (toTermF plusAt val keep q piv τ).flow := rfl
  rw [h, toTermF]
  simp only
  rw [QPBXLab.winF_node, QPBXFlow.winL_append, QPBXLab.winL_revL, winL_flF_eq, ← costF_gOpt, costF]
  ring

/-- **WIN-F, guide form**: the window bits of the code are at most twice the window of ANY guide. -/
theorem win_toTermF_le (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : LEx L) (g : Gd) :
    ((QPT2Code.compile (toTermF plusAt val keep q piv τ).flow).map wlen).sum ≤
      2 * costF plusAt val keep q τ g := by
  rw [win_toTermF]
  exact Nat.mul_le_mul_left 2 (labF_le_costF plusAt val keep q τ g)

end Win

/-! ## 6. WORD-F: the codes are word-only -/

section Word
open QPBXW3 QPBXM3W

theorem allW_cons {f : Flow} {fs : List Flow} (hf : WordFlow f) (hfs : AllW fs) : AllW (f :: fs) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hf
  · exact hfs x hx

theorem allW_append {fs fs' : List Flow} (h : AllW fs) (h' : AllW fs') : AllW (fs ++ fs') := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact h x hx
  · exact h' x hx

theorem allW_nil : AllW ([] : List Flow) := by intro x hx; simp at hx

theorem allW_portsG (c : ℤ) (A ch : Finset ℤ) : AllW (portsG c A ch) := by
  intro x hx
  obtain ⟨G, -, rfl⟩ := List.mem_map.1 hx
  exact portOf_w _ _

theorem allW_hdrF (g : Gd) (pos : List ℕ) (m : ℕ) : AllW (hdrF g pos m) := by
  intro x hx
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
  split_ifs
  · exact WordFlow.port _ _
  · exact WordFlow.port _ _

theorem slotF_w (o : Bool) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (h : ∀ c r, AllW (inner c r).1 ∧ AllW (inner c r).2.1) :
    AllW (slotF o c r W T T' inner rows).1 ∧ AllW (slotF o c r W T T' inner rows).2.1 := by
  have := QPBXLab.slotO_w c r W T T' inner rows h
  unfold slotF
  unfold QPBXLab.slotO at this
  simp only at this ⊢
  refine ⟨?_, ?_⟩
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact portOf_w _ _
    · exact QPBXLab.allW_slot_node _ _ _ _ _ _ (h _ _).1
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact portOf_w _ _
    · exact QPBXLab.allW_slot_node _ _ _ _ _ _ (h _ _).2

theorem flF_w (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (U : Finset ℤ) (g : Gd) :
    ∀ (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      AllW (flF plusAt val keep U g τ pos c r).1 ∧ AllW (flF plusAt val keep U g τ pos c r).2.1
  | .opq _, _, _, _ => by
      rw [flF]
      exact ⟨allW_cons (portOf_w _ _) allW_nil, allW_cons (portOf_w _ _) allW_nil⟩
  | .un k S z z' a, pos, c, r => by
      rw [flF]
      have hs := fun r0 => slotF_w (g.ori pos) c r0 (img S)
        (tgt S z (slotPlus plusAt k)) (tgt S z' (slotPlus plusAt k))
        (fun c' r' => flF plusAt val keep U g a (pos ++ [0]) c' r')
        (nodeRows plusAt val keep k z z')
        (fun c' r' => flF_w plusAt val keep U g a _ c' r')
      cases k with
      | conj T =>
          unfold unF conjF
          simp only
          exact ⟨allW_append (allW_append (allW_portsG _ _ _) (hs _).1) (allW_portsG _ _ _),
            allW_append (allW_append (allW_portsG _ _ _) (hs _).2) (allW_portsG _ _ _)⟩
      | _ => exact hs r
  | .word cc S0 z0 z0' a0 m S z z' as, pos, c, r => by
      rw [flF]
      simp only
      refine ⟨allW_append (allW_hdrF _ _ _) (QPBXLab.spineO_w _ _ ?_ _ c r).1,
        allW_append (allW_hdrF _ _ _) (QPBXLab.spineO_w _ _ ?_ _ c r).2⟩
      all_goals
        intro j c' r'
        refine Fin.cases ?_ (fun k => ?_) j
        · simp only [Fin.cases_zero]
          exact slotF_w _ _ _ _ _ _ _ _ fun c'' r'' => flF_w plusAt val keep U g a0 _ c'' r''
        · simp only [Fin.cases_succ]
          unfold collF
          simp only
          have hs := slotF_w (g.ori (pos ++ [k.val + 1])) c'
            (flipSet r' (g.chI (pos ++ [k.val + 1]) ∩ (img (S k) ∪ usubF (as k)))) (img (S k))
            (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
            (fun c'' r'' => flF plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r'')
            (fun _ => []) (fun c'' r'' => flF_w plusAt val keep U g (as k) _ c'' r'')
          exact ⟨allW_append (allW_append (allW_cons (portOf_w _ _) allW_nil) hs.1)
              (allW_cons (portOf_w _ _) allW_nil),
            allW_append (allW_append (allW_cons (portOf_w _ _) allW_nil) hs.2)
              (allW_cons (portOf_w _ _) allW_nil)⟩

/-- **WORD-F (proved)**: the charge-flow codes are word-only. -/
theorem wordFlow_toTermF (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : LEx L) :
    WordFlow (toTermF plusAt val keep q piv τ).flow := by
  unfold toTermF
  refine WordFlow.node _ _ _ ?_
  have h := flF_w plusAt val keep (usubF τ) (gOpt plusAt val keep q τ) τ [] q fun _ => false
  exact allW_append h.1 (QPBXLab.wf_revL _ h.2)

end Word

end QPBXEncF
