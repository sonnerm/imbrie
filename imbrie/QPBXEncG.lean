import imbrie.QPBXEncFInjDec
import imbrie.QPBXEncFRec
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXEncF

/-! # QPBXEncG · the charge-flow encoder with `conj` rule 2 (`flF2`, `toTermF2`, `labF2`)

Round of 2026-12-08 (second design round of the charge-flow encoder); work order
`BX_workorder12_encg.md`, log `QP_ENCG_log.md`. No existing file is edited.

**Rule 2.** `QPBXEncF.flF` groups the charge of a `conj T` node by the runs of `ndS T` that meet the
tracked sites `U` of the WHOLE term; in the run that count is a product (`QPBXEncFPort.cexP`). Rule 2
keeps only the runs of `ndS T` that meet the node's OWN reach `R := img S ∪ usubF a` (the labelled
slot sites under the node; in the run they lie in the record's booking, `QPBXEncFNest.dIn_under_conj`):

* the `T`-side and `T*`-side charges are `chI ∩ (U ∩ A2 T R)` and `chO ∩ (U ∩ A2 T R)`, where
  `A2 T R` is the union of the runs of `ndS T` meeting `R`; they are split by the runs of `ndS T`
  (`portsG c (ndS T)`), so a node emits at most one port per side per run of `ndS T` meeting `R`,
  whatever the guide and whatever the rest of the term;
* **the charge outside `A2 T R` is not lost**: it is never written by the node, so the running label
  differs from the oriented target on those sites at the next slot boundary, and the slot's residual
  ports (`slotF`, `chargeOf r W A`) write it there. Nothing in REC or CODE-INJ depends on which port
  carries a charge: the groups always cover the charge they are given (`chI ∩ (U ∩ A2) ⊆ ndS T`,
  so `grp (ndS T)` drops nothing), and the decoder reads only cumulative labels.

**One more change** (forced, and invisible in the run): a colleague whose term is itself a
`conj` node shares its guide position with that node, so its reading-point jump drops the same
sites (`dropN`). Under `stdPlanC` every word colleague is a carrier word (a shell) and every carrier
colleague is a connector with `S = ∅`, so the jump is unchanged there; see the log.

**Rule 2 is rule 1 along a restricted guide** (`flF2_eq`): `flF2 g τ = flF (rstG U τ g) τ`, where
`rstG` removes from `chI`, `chO` at each `conj` position the dropped sites. Hence every term-side
theorem of `QPBXEncF*` that holds for ALL guides (WIN, WORD, REC, CODE-INJ) transfers verbatim; only
the counts (OPS, BITS) are redone with the sharper functionals (`QPBXEncGOps`).

Proved here: `flF2_eq`, `win_toTermF2` (WIN: window bits = `2 · labF2`), `labF2_le_costF2`,
`wordFlow_toTermF2` (WORD), `toTermF2_eq_G` (the code is `QPBXEncFRec.toTermG` at a guide). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPT2Cat QPT2Code QPBXT
open QPBXEncF

namespace QPBXEncG

variable {L : ℕ}

/-! ## 1. The runs met by the node's reach -/

/-- **The runs of `ndS T` meeting `R`** (their union). -/
def A2 (T : Op L) (R : Finset ℤ) : Finset ℤ :=
  (ndS T).filter fun x => ∃ y ∈ R, sameRun (ndS T) x y

theorem A2_sub (T : Op L) (R : Finset ℤ) : A2 T R ⊆ ndS T := Finset.filter_subset _ _

theorem sameRun_self' {A : Finset ℤ} {x : ℤ} (hx : x ∈ A) : sameRun A x x := by
  intro w h1 h2
  simp only [min_self, max_self] at h1 h2
  rw [le_antisymm h2 h1]; exact hx

/-- The reach itself (on `ndS T`) lies in its runs. -/
theorem inter_ndS_sub_A2 (T : Op L) (R : Finset ℤ) : R ∩ ndS T ⊆ A2 T R := by
  intro x hx
  rw [Finset.mem_inter] at hx
  exact Finset.mem_filter.2 ⟨hx.2, x, hx.1, sameRun_self' hx.2⟩

/-- The sites a `conj T` node with reach `R` does NOT write (tracked, changeable, in a run of `ndS T`
not meeting `R`). -/
def dropK (U R : Finset ℤ) : UKind L → Finset ℤ
  | .conj T => (U ∩ ndS T) \ A2 T R
  | _ => ∅

/-- The dropped sites of a node (empty unless it is a `conj`). -/
def dropN (U : Finset ℤ) : LEx L → Finset ℤ
  | .un k S _ _ a => dropK U (img S ∪ usubF a) k
  | _ => ∅

theorem sdiff_drop (T : Op L) (U R ch : Finset ℤ) :
    (ch \ ((U ∩ ndS T) \ A2 T R)) ∩ (U ∩ ndS T) = ch ∩ (U ∩ A2 T R) := by
  ext x
  have h := @A2_sub _ T R x
  simp only [Finset.mem_inter, Finset.mem_sdiff]
  tauto

/-- The reach of a `conj` node is never dropped: `usubF` of the node misses `dropN`. -/
theorem usubF_disj_dropN (U : Finset ℤ) (τ : LEx L) : Disjoint (usubF τ) (dropN U τ) := by
  cases τ with
  | opq e => simp [dropN]
  | word => simp [dropN]
  | un k S z z' a =>
      cases k with
      | conj T =>
          rw [Finset.disjoint_left]
          intro x hx hd
          simp only [dropN, dropK, Finset.mem_sdiff, Finset.mem_inter] at hd
          have hx' : x ∈ img S ∪ usubF a := by simpa [usubF] using hx
          exact hd.2 (inter_ndS_sub_A2 T _ (Finset.mem_inter.2 ⟨hx', hd.1.2⟩))
      | _ => simp [dropN, dropK]

/-! ## 2. The encoder -/

section Enc

/-- **A `conj T` node under rule 2**: the charges are restricted to the runs of `ndS T` meeting the
node's reach `R`, and split by the runs of `ndS T`. -/
def conjF2 (T : Op L) (U R chI chO : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot : (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) : List Flow × List Flow × (ℤ → Bool) :=
  let a := chI ∩ (U ∩ A2 T R)
  let b := chO ∩ (U ∩ A2 T R)
  let x := slot (flipSet r a)
  (portsG c (ndS T) a ++ x.1 ++ portsG c (ndS T) b, portsG c (ndS T) a ++ x.2.1 ++ portsG c (ndS T) b,
    flipSet x.2.2 b)

/-- A unary node under rule 2. -/
def unF2 (k : UKind L) (U R chI chO : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot : (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) : List Flow × List Flow × (ℤ → Bool) :=
  match k with
  | .conj T => conjF2 T U R chI chO c r slot
  | _ => slot r

/-- **The rule-2 charge-flow encoder, both passes** (`flF` with the `conj` case of rule 2 and the
colleague jump minus `dropN`). -/
def flF2 (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (U : Finset ℤ)
    (g : Gd) : LEx L → List ℕ → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)
  | .opq e, pos, c, r =>
      let ch := g.chI pos ∩ (U ∩ ndS (TEx.teval e))
      ([portOf c ch], [portOf c ch], flipSet r ch)
  | .un k S z z' a, pos, c, r =>
      unF2 k U (img S ∪ usubF a) (g.chI pos) (g.chO pos) c r fun r0 =>
        slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt k)) (tgt S z' (slotPlus plusAt k))
          (fun c' r' => flF2 plusAt val keep U g a (pos ++ [0]) c' r')
          (nodeRows plusAt val keep k z z')
  | .word _ S0 z0 z0' a0 m S z z' as, pos, c, r =>
      let fac : Fin (m + 1) → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool) := fun j =>
        Fin.cases
          (fun c' r' => slotF (g.ori (pos ++ [0])) c' r' (img S0) (tgt S0 z0 (plusAt 0))
            (tgt S0 z0' (plusAt 0)) (fun c'' r'' => flF2 plusAt val keep U g a0 (pos ++ [0]) c'' r'')
            fun _ => [])
          (fun k c' r' => collF (g.ori (pos ++ [k.val + 1]))
            ((g.chI (pos ++ [k.val + 1]) \ dropN U (as k)) ∩ (img (S k) ∪ usubF (as k))) c' r'
            (img (S k)) (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
            (fun c'' r'' => flF2 plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r''))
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

/-- The window of pass 1 along a guide (rule 2). -/
def costF2 (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (τ : LEx L) (g : Gd) : ℕ :=
  QPBXFlow.winL (flF2 plusAt val keep (usubF τ) g τ [] q fun _ => false).1

theorem costF2_ex (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (τ : LEx L) : ∃ k, ∃ g : Gd, costF2 plusAt val keep q τ g = k :=
  ⟨_, default, rfl⟩

/-- **The label functional of rule 2**: the least window of pass 1 over all guides. -/
def labF2 (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (τ : LEx L) : ℕ :=
  Nat.find (costF2_ex plusAt val keep q τ)

/-- The canonical guide of rule 2. -/
def gOpt2 (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (τ : LEx L) : Gd :=
  Classical.choose (Nat.find_spec (costF2_ex plusAt val keep q τ))

theorem costF2_gOpt2 (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (q : ℤ) (τ : LEx L) :
    costF2 plusAt val keep q τ (gOpt2 plusAt val keep q τ) = labF2 plusAt val keep q τ :=
  Classical.choose_spec (Nat.find_spec (costF2_ex plusAt val keep q τ))

/-- **`labF2` is at most the window of any guide.** -/
theorem labF2_le_costF2 (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (q : ℤ) (τ : LEx L) (g : Gd) : labF2 plusAt val keep q τ ≤ costF2 plusAt val keep q τ g :=
  Nat.find_min' (costF2_ex plusAt val keep q τ) ⟨g, rfl⟩

/-- **The rule-2 code of a labeled monomial**: pass 1, then pass 2 reversed, along `gOpt2`. -/
def toTermF2 (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (piv : PX.FH.BirthRec → Bool) (τ : LEx L) : Term :=
  ⟨.node 0 .word
      ((flF2 plusAt val keep (usubF τ) (gOpt2 plusAt val keep q τ) τ [] q fun _ => false).1 ++
        QPBXLab.revL
          (flF2 plusAt val keep (usubF τ) (gOpt2 plusAt val keep q τ) τ [] q fun _ => false).2.1) [],
    piv⟩

end Enc

/-! ## 3. Rule 2 is rule 1 along a restricted guide -/

section Eq

/-- The subterm at a guide position (`un`: child `0`; `word`: seed `0`, colleague `k` at `k + 1`). -/
def atP : LEx L → List ℕ → Option (LEx L)
  | τ, [] => some τ
  | .opq _, _ :: _ => none
  | .un _ _ _ _ a, 0 :: p => atP a p
  | .un _ _ _ _ _, (_ + 1) :: _ => none
  | .word _ _ _ _ a0 _ _ _ _ _, 0 :: p => atP a0 p
  | .word _ _ _ _ _ m _ _ _ as, (k + 1) :: p => if h : k < m then atP (as ⟨k, h⟩) p else none

theorem atP_nil (τ : LEx L) : atP τ [] = some τ := by
  cases τ <;> simp [atP]

theorem atP_append : ∀ (pos : List ℕ) (τ a : LEx L) (q : List ℕ), atP τ pos = some a →
    atP τ (pos ++ q) = atP a q
  | [], τ, a, q, h => by
      cases τ <;> simp only [atP, Option.some.injEq] at h <;> subst h <;> rfl
  | i :: p, τ, a, q, h => by
      cases τ with
      | opq e => simp [atP] at h
      | un k S z z' b =>
          cases i with
          | zero =>
              simp only [atP] at h
              simp only [List.cons_append, atP]
              exact atP_append p b a q h
          | succ i => simp [atP] at h
      | word c0 S0 z0 z0' a0 m S z z' as =>
          cases i with
          | zero =>
              simp only [atP] at h
              simp only [List.cons_append, atP]
              exact atP_append p a0 a q h
          | succ i =>
              simp only [atP] at h
              simp only [List.cons_append, atP]
              split_ifs at h ⊢ with hi
              · exact atP_append p _ a q h

/-- The dropped sites at a position of `τ0`. -/
def dropAt (U : Finset ℤ) (τ0 : LEx L) (p : List ℕ) : Finset ℤ :=
  ((atP τ0 p).map (dropN U)).getD ∅

theorem dropAt_of (U : Finset ℤ) {τ0 a : LEx L} {p : List ℕ} (h : atP τ0 p = some a) :
    dropAt U τ0 p = dropN U a := by
  simp [dropAt, h]

/-- **The restricted guide**: at every position of `τ0`, the charges minus the sites the node there
drops. -/
def rstG (U : Finset ℤ) (τ0 : LEx L) (g : Gd) : Gd :=
  ⟨g.ori, g.side, fun p => g.chI p \ dropAt U τ0 p, fun p => g.chO p \ dropAt U τ0 p⟩

variable (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)

/-- The factors of a word under rule 2. -/
def facW2 (U : Finset ℤ) (g : Gd) (pos : List ℕ) (S0 : Finset (Fin L)) (z0 z0' : Config L)
    (a0 : LEx L) {m : ℕ} (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L)
    (as : Fin m → LEx L) : Fin (m + 1) → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool) :=
  fun j =>
    Fin.cases
      (fun c' r' => slotF (g.ori (pos ++ [0])) c' r' (img S0) (tgt S0 z0 (plusAt 0))
        (tgt S0 z0' (plusAt 0)) (fun c'' r'' => flF2 plusAt val keep U g a0 (pos ++ [0]) c'' r'')
        fun _ => [])
      (fun k c' r' => collF (g.ori (pos ++ [k.val + 1]))
        ((g.chI (pos ++ [k.val + 1]) \ dropN U (as k)) ∩ (img (S k) ∪ usubF (as k))) c' r'
        (img (S k)) (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
        (fun c'' r'' => flF2 plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r''))
      j

theorem flF2_word (U : Finset ℤ) (g : Gd) (c0 : ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L)
    (a0 : LEx L) (m : ℕ) (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L)
    (as : Fin m → LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool) :
    flF2 plusAt val keep U g (.word c0 S0 z0 z0' a0 m S z z' as) pos c r =
      (hdrF g pos m ++ (QPBXLab.spineO (facW2 plusAt val keep U g pos S0 z0 z0' a0 S z z' as)
          (QPBXEncFInj.ancW c S0 a0 S as)
          (topoF (QPBXEncFInj.edgeW (fun i => g.side (pos ++ [i])) (QPBXEncFInj.rchW U S0 a0 S as))
            (QPBXEncFInj.ancW c S0 a0 S as)) c r).1,
        hdrF g pos m ++ (QPBXLab.spineO (facW2 plusAt val keep U g pos S0 z0 z0' a0 S z z' as)
          (QPBXEncFInj.ancW c S0 a0 S as)
          (topoF (QPBXEncFInj.edgeW (fun i => g.side (pos ++ [i])) (QPBXEncFInj.rchW U S0 a0 S as))
            (QPBXEncFInj.ancW c S0 a0 S as)) c r).2.1,
        (QPBXLab.spineO (facW2 plusAt val keep U g pos S0 z0 z0' a0 S z z' as)
          (QPBXEncFInj.ancW c S0 a0 S as)
          (topoF (QPBXEncFInj.edgeW (fun i => g.side (pos ++ [i])) (QPBXEncFInj.rchW U S0 a0 S as))
            (QPBXEncFInj.ancW c S0 a0 S as)) c r).2.2) := by
  rw [flF2]
  rfl

/-- **Rule 2 is rule 1 along the restricted guide** (at every subterm of `τ0`). -/
theorem flF2_eq_sub (U : Finset ℤ) (g : Gd) (τ0 : LEx L) :
    ∀ (a : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool), atP τ0 pos = some a →
      flF2 plusAt val keep U g a pos c r = flF plusAt val keep U (rstG U τ0 g) a pos c r
  | .opq e, pos, c, r, h => by
      have hd : dropAt U τ0 pos = ∅ := by rw [dropAt_of U h]; rfl
      rw [flF2, flF]
      simp only [rstG, hd, Finset.sdiff_empty]
  | .un k S z z' a, pos, c, r, h => by
      have ha : atP τ0 (pos ++ [0]) = some a := by
        rw [atP_append pos τ0 _ [0] h]; simp only [atP, atP_nil]
      have ih : (fun c' r' => flF2 plusAt val keep U g a (pos ++ [0]) c' r') =
          (fun c' r' => flF plusAt val keep U (rstG U τ0 g) a (pos ++ [0]) c' r') :=
        funext fun c' => funext fun r' => flF2_eq_sub U g τ0 a (pos ++ [0]) c' r' ha
      have hd : dropAt U τ0 pos = dropK U (img S ∪ usubF a) k := by rw [dropAt_of U h]; rfl
      rw [flF2, flF, ih]
      cases k with
      | conj T =>
          simp only [unF2, unF, conjF2, conjF, rstG, hd, dropK, sdiff_drop]
      | pinch => rfl
      | offd => rfl
      | note m => rfl
      | shell σ c0 κ n cs => rfl
  | .word c0 S0 z0 z0' a0 m S z z' as, pos, c, r, h => by
      have hfac : facW2 plusAt val keep U g pos S0 z0 z0' a0 S z z' as =
          QPBXEncFInj.facW plusAt val keep U (rstG U τ0 g) pos S0 z0 z0' a0 S z z' as := by
        funext j
        refine Fin.cases ?_ (fun k => ?_) j
        · have ha : atP τ0 (pos ++ [0]) = some a0 := by
            rw [atP_append pos τ0 _ [0] h]; simp only [atP, atP_nil]
          have ih : (fun c'' r'' => flF2 plusAt val keep U g a0 (pos ++ [0]) c'' r'') =
              (fun c'' r'' => flF plusAt val keep U (rstG U τ0 g) a0 (pos ++ [0]) c'' r'') :=
            funext fun c'' => funext fun r'' => flF2_eq_sub U g τ0 a0 (pos ++ [0]) c'' r'' ha
          simp only [facW2, QPBXEncFInj.facW, Fin.cases_zero, ih]
          rfl
        · have ha : atP τ0 (pos ++ [k.val + 1]) = some (as k) := by
            rw [atP_append pos τ0 _ [k.val + 1] h]
            simp [atP, k.isLt]
          have ih : (fun c'' r'' => flF2 plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r'') =
              (fun c'' r'' => flF plusAt val keep U (rstG U τ0 g) (as k) (pos ++ [k.val + 1]) c'' r'') :=
            funext fun c'' => funext fun r'' =>
              flF2_eq_sub U g τ0 (as k) (pos ++ [k.val + 1]) c'' r'' ha
          have hd : dropAt U τ0 (pos ++ [k.val + 1]) = dropN U (as k) := dropAt_of U ha
          simp only [facW2, QPBXEncFInj.facW, Fin.cases_succ, ih, rstG, hd]
      rw [flF2_word, QPBXEncFInj.flF_word, hfac]
      rfl

/-- **`flF2_eq`**: at the root. -/
theorem flF2_eq (U : Finset ℤ) (g : Gd) (τ : LEx L) (q : ℤ) (r : ℤ → Bool) :
    flF2 plusAt val keep U g τ [] q r = flF plusAt val keep U (rstG U τ g) τ [] q r :=
  flF2_eq_sub plusAt val keep U g τ τ [] q r (atP_nil τ)

/-- The window of a guide under rule 2 is the window of its restriction under rule 1. -/
theorem costF2_eq (q : ℤ) (τ : LEx L) (g : Gd) :
    costF2 plusAt val keep q τ g = costF plusAt val keep q τ (rstG (usubF τ) τ g) := by
  unfold costF2 costF
  rw [flF2_eq]

/-- Rule 2 never beats rule 1: `labF ≤ labF2`. -/
theorem labF_le_labF2 (q : ℤ) (τ : LEx L) : labF plusAt val keep q τ ≤ labF2 plusAt val keep q τ := by
  rw [← costF2_gOpt2, costF2_eq]
  exact labF_le_costF _ _ _ _ _ _

/-- **The rule-2 code is the rule-1 code along a guide** (`QPBXEncFRec.toTermG`). -/
theorem toTermF2_eq_G (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : LEx L) :
    toTermF2 plusAt val keep q piv τ =
      QPBXEncFRec.toTermG plusAt val keep q piv τ
        (rstG (usubF τ) τ (gOpt2 plusAt val keep q τ)) := by
  unfold toTermF2 QPBXEncFRec.toTermG
  rw [flF2_eq]

end Eq

/-! ## 4. WIN-F2 and WORD-F2 -/

section Win
variable (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)

/-- **WIN-F2 (proved, every labeled term)**: the window bits of `toTermF2 τ` are `2 · labF2 τ`. -/
theorem win_toTermF2 (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : LEx L) :
    ((QPT2Code.compile (toTermF2 plusAt val keep q piv τ).flow).map wlen).sum =
      2 * labF2 plusAt val keep q τ := by
  have h : ((QPT2Code.compile (toTermF2 plusAt val keep q piv τ).flow).map wlen).sum =
      QPBXFlow.winF (toTermF2 plusAt val keep q piv τ).flow := rfl
  rw [h, toTermF2]
  simp only
  rw [QPBXLab.winF_node, QPBXFlow.winL_append, QPBXLab.winL_revL, flF2_eq, winL_flF_eq, ← flF2_eq,
    ← costF2_gOpt2, costF2]
  ring

/-- **WIN-F2, guide form.** -/
theorem win_toTermF2_le (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : LEx L) (g : Gd) :
    ((QPT2Code.compile (toTermF2 plusAt val keep q piv τ).flow).map wlen).sum ≤
      2 * costF2 plusAt val keep q τ g := by
  rw [win_toTermF2]
  exact Nat.mul_le_mul_left 2 (labF2_le_costF2 plusAt val keep q τ g)

/-- **WORD-F2 (proved)**: the rule-2 codes are word-only. -/
theorem wordFlow_toTermF2 (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : LEx L) :
    QPBXW3.WordFlow (toTermF2 plusAt val keep q piv τ).flow := by
  rw [toTermF2_eq_G]
  unfold QPBXEncFRec.toTermG
  refine QPBXW3.WordFlow.node _ _ _ ?_
  have h := flF_w plusAt val keep (usubF τ) (rstG (usubF τ) τ (gOpt2 plusAt val keep q τ)) τ [] q
    fun _ => false
  exact allW_append h.1 (QPBXLab.wf_revL _ h.2)

end Win

end QPBXEncG
