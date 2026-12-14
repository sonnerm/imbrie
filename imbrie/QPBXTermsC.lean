import imbrie.QPBXR1
import imbrie.QPBXMEx
import imbrie.QPBXWO
import imbrie.QPBXTerms

/-! # QPBXTermsC · connector-exposing expressions (package TERMS-C, Y6; term level)

Round QA (2026-12-08), package **TERMS-C** of `BX_workorder4_y.md` §2 "Fix (A)"; design
`handoff_TERMSC.md`; log `QP_TERMSC_log.md`.

**Why.** In `QPBXT.TEx` a shell node `shell σ c κ prin n conns` acts on its connectors only through
the scalar kernel `κ`, and `labelings` never descends into `conns`: every interior connector is an
opaque weak factor, and WEIGHT is not provable (`QPBXYFiber`, module doc). The kernel numerators
`eI, bI, cI, dI` are linear in each connector's diagonal (`QLShell.Δ_site`:
`Δ_j = sv(W, u) − sv(W, v)`, `sv = Re (atom j).op (ζ u) (ζ u)`), so the connector can be a child.

**`CEx L`** is `TEx L` with
* `shell σ c κ0 prin n nums conns`: `κ0` is the divided-difference factor of the kernel (data),
  `nums k : NumD L` the numerator datum of connector `k` (a list of `(sign, ζ)`), and the value is
  `c • antisym [(κ0 · Π_k numV (nums k) (value of conns k)) ⊙ value of prin]`;
* `tex e`: an opaque old subtree (used for the root's own outer connectors, paid by `M_t`).

**`toT : CEx L → TEx L`** replaces the new shell by the old one with the kernel
`κ0 · Π_k numF (nums k) (teval (toT (conns k)))`; the value is `ceval := teval ∘ toT`, and its
shell equation holds definitionally.

**Labeled terms `CLEx L`**: `LEx` with an extra node `shell σ c κ0 S0 z0 z0' a0 n nums S z z' as`
(principal slot and one slot per connector). `labelingsC pl e` descends into the connectors;
**`ceval_eq_sum_labelingsC`** (Theorem A (i) for `CEx`, every plan): `ceval e = Σ lEvalC`.
Route: `resol` per slot, `numF` additive in the operator, the shell additive in its kernel, and
`sum_choices_prod` (`Σ_{f ∈ choices} Π_k g_k (f k) = Π_k Σ g_k`).

**The shadow encoding `toL : CLEx L → LEx L`** (the reuse device): a shell becomes the *carrier
word* `word 1 ∅ 0 0 (un (shell σ c κ0 0 ∅) S0 z0 z0' (toL a0)) n S z z' (toL ∘ as)` — the old
shell node (principal slot, rows `krows σ`) as seed, the connectors as colleagues; `opq e` becomes
`opq (toT e)`. Codes, rows, kept/erased copies, flows, `labHull`, `opsB`, `bitsB`, `symW`, `wN` are
read through `toL`, so `LEx`, `flC`, `toTermC` are unchanged (FLOW-D's OPS-C/BITS-C/WIN-C apply
verbatim). `lok_toL`: the row-window soundness `LOK` transfers. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL QPBXM QPBXW QPBXT

namespace QPBXTC

variable {L : ℕ}

/-! ## Numerators -/

/-- **A numerator datum**: signed reading points `ζ`; `numV d X u v = Σ s (Re X(ζu,ζu) − Re X(ζv,ζv))`. -/
abbrev NumD (L : ℕ) := List (ℝ × (Config L → Config L))

/-- The value of a numerator datum at an operator (a difference of diagonal entries). -/
def numV (d : NumD L) (X : Op L) (u v : Config L) : ℝ :=
  (d.map fun p => p.1 * ((X (p.2 u) (p.2 u)).re - (X (p.2 v) (p.2 v)).re)).sum

/-- `numV` as a kernel. -/
def numF (d : NumD L) (X : Op L) : Config L → Config L → ℝ := fun u v => numV d X u v

theorem numV_add (d : NumD L) (X Y : Op L) (u v : Config L) :
    numV d (X + Y) u v = numV d X u v + numV d Y u v := by
  induction d with
  | nil => simp [numV]
  | cons p d ih =>
      simp only [numV, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      simp only [Matrix.add_apply, Complex.add_re]
      ring

theorem numV_zero (d : NumD L) (u v : Config L) : numV d 0 u v = 0 := by
  induction d with
  | nil => simp [numV]
  | cons p d ih =>
      simp only [numV, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      simp

/-- `numF` is additive in the operator. -/
def numHom (d : NumD L) : Op L →+ (Config L → Config L → ℝ) where
  toFun := numF d
  map_zero' := by funext u v; exact numV_zero d u v
  map_add' := fun X Y => by funext u v; exact numV_add d X Y u v

/-- The shell is additive in its kernel. -/
def kerHom (c : ℝ) (X : Op L) : (Config L → Config L → ℝ) →+ Op L :=
  AddMonoidHom.mk' (fun κ => QPBXMono.shellHom c κ X) (fun κ κ' => by
    simp only [QPBXMono.shellHom, AddMonoidHom.mk'_apply]
    rw [← smul_add]
    congr 1
    unfold PX.antisym
    rw [← smul_add]
    congr 1
    ext u v
    simp [add_mul]
    ring)

/-- **The sum over choices of a product is the product of the sums.** -/
theorem sum_choices_prod {α : Type} {R : Type*} [CommSemiring R] :
    ∀ (m : ℕ) (ls : Fin m → List α) (g : Fin m → α → R),
      ((choices m ls).map fun f => ∏ k, g k (f k)).sum = ∏ k, ((ls k).map (g k)).sum
  | 0, ls, g => by simp [choices]
  | m + 1, ls, g => by
      simp only [choices, List.map_flatMap, List.map_map]
      rw [QPBXT.sum_flatMap', Fin.prod_univ_succ]
      have h : ∀ a : α, ((choices m fun k => ls k.succ).map
          ((fun f : Fin (m + 1) → α => ∏ k, g k (f k)) ∘ fun f => (Fin.cons a f : Fin (m + 1) → α))).sum =
          g 0 a * ∏ k : Fin m, ((ls k.succ).map (g k.succ)).sum := by
        intro a
        have e : ((fun f : Fin (m + 1) → α => ∏ k, g k (f k)) ∘
            fun f => (Fin.cons a f : Fin (m + 1) → α)) =
            fun f : Fin m → α => g 0 a * ∏ k : Fin m, g k.succ (f k) := by
          funext f
          simp [Fin.prod_univ_succ]
        rw [e, List.sum_map_mul_left, sum_choices_prod m (fun k => ls k.succ) (fun k => g k.succ)]
      simp only [h]
      rw [List.sum_map_mul_right]

/-! ## Connector-exposing expressions -/

/-- **Connector-exposing expressions** (`TEx` with numerator-split shells and opaque old leaves). -/
inductive CEx (L : ℕ) where
  /-- an opaque old (`TEx`) subtree -/
  | tex (e : TEx L)
  | leaf (k : LeafKind) (X : Op L)
  | pinch (e : CEx L)
  | offd (e : CEx L)
  | res (long : Bool) (e : CEx L) (n : ℕ) (sh : Fin n → CEx L) (D : Op L)
  | conj (T : Op L) (e : CEx L)
  | word (c : ℝ) (seed : CEx L) (m : ℕ) (sh : Fin m → CEx L)
  /-- `c • antisym [(κ0 · Π_k numV (nums k) (conns k)) ⊙ prin]` -/
  | shell (σ : SInfo L) (c : ℝ) (κ0 : Config L → Config L → ℝ) (prin : CEx L) (n : ℕ)
      (nums : Fin n → NumD L) (conns : Fin n → CEx L)
  | note (m : Note L) (e : CEx L)

namespace CEx

/-- **The old expression of a connector-exposing one**: the shell kernel is reassembled. -/
def toT : CEx L → TEx L
  | .tex e => e
  | .leaf k X => .leaf k X
  | .pinch e => .pinch (toT e)
  | .offd e => .offd (toT e)
  | .res lg e n sh D => .res lg (toT e) n (fun k => toT (sh k)) D
  | .conj T e => .conj T (toT e)
  | .word c s m sh => .word c (toT s) m (fun k => toT (sh k))
  | .shell σ c κ0 p n nums cs =>
      .shell σ c (κ0 * ∏ k, numF (nums k) (TEx.teval (toT (cs k)))) (toT p) n (fun k => toT (cs k))
  | .note m e => .note m (toT e)

/-- **The value** of a connector-exposing expression. -/
def ceval (e : CEx L) : Op L := TEx.teval (toT e)

/-- **`ceval = teval ∘ toT`** (by definition). -/
theorem ceval_eq_teval (e : CEx L) : ceval e = TEx.teval (toT e) := rfl

end CEx

open CEx

/-! ## Labeled connector-exposing monomials -/

/-- **Labeled monomials** over `CEx`: `LEx` plus the connector-exposing shell node, with a label pair
on the principal slot and on each connector slot. -/
inductive CLEx (L : ℕ) where
  | opq (e : CEx L)
  | un (k : UKind L) (S : Finset (Fin L)) (z z' : Config L) (a : CLEx L)
  | word (c : ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : CLEx L) (m : ℕ)
      (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L) (as : Fin m → CLEx L)
  | shell (σ : SInfo L) (c : ℝ) (κ0 : Config L → Config L → ℝ) (S0 : Finset (Fin L))
      (z0 z0' : Config L) (a0 : CLEx L) (n : ℕ) (nums : Fin n → NumD L)
      (S : Fin n → Finset (Fin L)) (z z' : Fin n → Config L) (as : Fin n → CLEx L)

namespace CLEx

/-- **The value of a labeled monomial**: every child compressed to its label block. -/
def lEvalC : CLEx L → Op L
  | .opq e => ceval e
  | .un k S z z' a => k.op (cmp S z z' (lEvalC a))
  | .word c S0 z0 z0' a0 _ S z z' as =>
      ((c : ℝ) : ℂ) • QPBXMono.G (cmp S0 z0 z0' (lEvalC a0))
        (fun k => cmp (S k) (z k) (z' k) (lEvalC (as k)))
  | .shell _ c κ0 S0 z0 z0' a0 _ nums S z z' as =>
      QPBXMono.shellHom c (κ0 * ∏ k, numF (nums k) (cmp (S k) (z k) (z' k) (lEvalC (as k))))
        (cmp S0 z0 z0' (lEvalC a0))

/-- **The shadow encoding** into `LEx`: a shell is a carrier word (old shell node as seed,
connectors as colleagues). -/
def toL : CLEx L → LEx L
  | .opq e => .opq (toT e)
  | .un k S z z' a => .un k S z z' (toL a)
  | .word c S0 z0 z0' a0 m S z z' as => .word c S0 z0 z0' (toL a0) m S z z' (fun k => toL (as k))
  | .shell σ c κ0 S0 z0 z0' a0 n _ S z z' as =>
      .word 1 ∅ 0 0 (.un (.shell σ c κ0 0 (fun k => k.elim0)) S0 z0 z0' (toL a0)) n S z z'
        (fun k => toL (as k))

/-- The monomial of a labeled monomial (labels dropped). -/
def lforgetC : CLEx L → CEx L
  | .opq e => e
  | .un .pinch _ _ _ a => .pinch (lforgetC a)
  | .un .offd _ _ _ a => .offd (lforgetC a)
  | .un (.conj T) _ _ _ a => .conj T (lforgetC a)
  | .un (.note m) _ _ _ a => .note m (lforgetC a)
  | .un (.shell σ c κ _ _) _ _ _ a => .shell σ c κ (lforgetC a) 0 (fun k => k.elim0) (fun k => k.elim0)
  | .word c _ _ _ a0 m _ _ _ as => .word c (lforgetC a0) m (fun k => lforgetC (as k))
  | .shell σ c κ0 _ _ _ a0 n nums _ _ _ as => .shell σ c κ0 (lforgetC a0) n nums (fun k => lforgetC (as k))

end CLEx

open CLEx

/-! ## Plans and labelings -/

/-- **A plan over `CEx`**: the cut, and the label sites of every child slot (shell: slot `0` the
principal, slot `k + 1` the `k`-th connector; word: slot `0` the seed, slot `k + 1` the `k`-th shell). -/
structure PlanC (L : ℕ) where
  cut : Note L → Bool
  kidSites : CEx L → ℕ → Finset (Fin L)

/-- **The canonical plan** (as `QPBXT.stdPlan`): the principal slot of a shell on `σ.S`, the shell
slot of `[Â_t, D]` on `σ.ctx`, connector slots and all others unlabeled. -/
def stdPlanC (cut : Note L → Bool) : PlanC L where
  cut := cut
  kidSites := fun e k =>
    match e, k with
    | .shell σ _ _ _ _ _ _, 0 => σ.S
    | .word _ (.leaf .ref _) 1 sh, 1 =>
        match sh 0 with
        | .shell σ _ _ _ _ _ _ => σ.ctx
        | _ => ∅
    | _, _ => ∅

/-- **The labelings of a monomial** (residuals, leaves, old subtrees and cut notes opaque; the
connectors of a shell are labeled children). -/
def labelingsC (pl : PlanC L) : CEx L → List (CLEx L)
  | .tex e => [.opq (.tex e)]
  | .leaf k X => [.opq (.leaf k X)]
  | .res lg e n sh D => [.opq (.res lg e n sh D)]
  | .pinch e => (pairs (pl.kidSites (.pinch e) 0)).flatMap fun w =>
      (labelingsC pl e).map fun a => .un .pinch (pl.kidSites (.pinch e) 0) w.1 w.2 a
  | .offd e => (pairs (pl.kidSites (.offd e) 0)).flatMap fun w =>
      (labelingsC pl e).map fun a => .un .offd (pl.kidSites (.offd e) 0) w.1 w.2 a
  | .conj T e => (pairs (pl.kidSites (.conj T e) 0)).flatMap fun w =>
      (labelingsC pl e).map fun a => .un (.conj T) (pl.kidSites (.conj T e) 0) w.1 w.2 a
  | .note m e => if pl.cut m then [.opq (.note m e)] else
      (pairs (pl.kidSites (.note m e) 0)).flatMap fun w =>
        (labelingsC pl e).map fun a => .un (.note m) (pl.kidSites (.note m e) 0) w.1 w.2 a
  | .word c s m sh =>
      (pairs (pl.kidSites (.word c s m sh) 0)).flatMap fun w0 =>
        (labelingsC pl s).flatMap fun a0 =>
          (choices m fun k => (pairs (pl.kidSites (.word c s m sh) (k.val + 1))).flatMap
              fun w => (labelingsC pl (sh k)).map fun a =>
                ((pl.kidSites (.word c s m sh) (k.val + 1), w), a)).map fun f =>
            CLEx.word c (pl.kidSites (.word c s m sh) 0) w0.1 w0.2 a0 m
              (fun k => (f k).1.1) (fun k => (f k).1.2.1) (fun k => (f k).1.2.2) (fun k => (f k).2)
  | .shell σ c κ0 p n nums cs =>
      (pairs (pl.kidSites (.shell σ c κ0 p n nums cs) 0)).flatMap fun w0 =>
        (labelingsC pl p).flatMap fun a0 =>
          (choices n fun k => (pairs (pl.kidSites (.shell σ c κ0 p n nums cs) (k.val + 1))).flatMap
              fun w => (labelingsC pl (cs k)).map fun a =>
                ((pl.kidSites (.shell σ c κ0 p n nums cs) (k.val + 1), w), a)).map fun f =>
            CLEx.shell σ c κ0 (pl.kidSites (.shell σ c κ0 p n nums cs) 0) w0.1 w0.2 a0 n nums
              (fun k => (f k).1.1) (fun k => (f k).1.2.1) (fun k => (f k).1.2.2) (fun k => (f k).2)

/-! ## Theorem A (i) for `CEx` -/

section Sum

/-- `sum_slot` for any labeled type with an evaluation. -/
theorem sum_slotG {β γ : Type} (ev : γ → Op L) (S : Finset (Fin L)) (l : List β) (v : β → Op L)
    (g : Config L × Config L → β → List γ) (f : Op L →+ Op L)
    (hg : ∀ w b, ((g w b).map ev).sum = f (cmp S w.1 w.2 (v b))) :
    (((pairs S).flatMap fun w => l.flatMap fun b => g w b).map ev).sum = f ((l.map v).sum) := by
  rw [List.map_flatMap, sum_flatMap', ← sum_pairs_hom S l v f, sum_flatMap']
  congr 1
  apply List.map_congr_left
  intro w _
  rw [List.map_flatMap, sum_flatMap']
  congr 1
  apply List.map_congr_left
  intro b _
  exact hg w b

theorem sum_singleC (S : Finset (Fin L)) (l : List (CLEx L)) (k : UKind L)
    (f : Op L →+ Op L) (hf : ∀ X, k.op X = f X) :
    (((pairs S).flatMap fun w => l.map fun a => CLEx.un k S w.1 w.2 a).map lEvalC).sum =
      f ((l.map lEvalC).sum) := by
  have := sum_slotG lEvalC S l lEvalC (fun w a => [CLEx.un k S w.1 w.2 a]) f
    (fun w a => by simp [lEvalC, hf])
  simpa only [flatMap_single] using this

/-- The value of a labeled slot item. -/
def slotEvC (x : (Finset (Fin L) × Config L × Config L) × CLEx L) : Op L :=
  cmp x.1.1 x.1.2.1 x.1.2.2 (lEvalC x.2)

/-- A labeled slot sums to its child. -/
theorem sum_slotItems (S : Finset (Fin L)) (l : List (CLEx L)) :
    (((pairs S).flatMap fun w => l.map fun a => ((S, w), a)).map slotEvC).sum =
      (l.map lEvalC).sum := by
  rw [List.map_flatMap]
  simp only [List.map_map, Function.comp_def, slotEvC]
  have h2 := sum_pairs_hom S l lEvalC (AddMonoidHom.id _)
  simp only [AddMonoidHom.id_apply] at h2
  exact h2

/-- **Theorem A (i) for connector-exposing expressions**: the labelings sum to the value, for every
plan. -/
theorem ceval_eq_sum_labelingsC (pl : PlanC L) :
    ∀ e : CEx L, ceval e = ((labelingsC pl e).map lEvalC).sum
  | .tex e => by simp [labelingsC, lEvalC]
  | .leaf k X => by simp [labelingsC, lEvalC]
  | .res lg e n sh D => by simp [labelingsC, lEvalC]
  | .pinch e => by
      rw [labelingsC, sum_singleC _ _ _ QPBXMono.pinchHom (fun _ => rfl),
        ← ceval_eq_sum_labelingsC pl e]; rfl
  | .offd e => by
      rw [labelingsC, sum_singleC _ _ _ QPBXMono.offdHom (fun _ => rfl),
        ← ceval_eq_sum_labelingsC pl e]; rfl
  | .conj T e => by
      rw [labelingsC, sum_singleC _ _ _ (QPBXMono.conjHom T) (fun _ => rfl),
        ← ceval_eq_sum_labelingsC pl e]; rfl
  | .note m e => by
      by_cases hc : pl.cut m = true
      · simp [labelingsC, hc, lEvalC]
      · simp only [labelingsC, hc, Bool.false_eq_true, ↓reduceIte]
        rw [sum_singleC _ _ _ (AddMonoidHom.id _) (fun _ => rfl), ← ceval_eq_sum_labelingsC pl e]
        rfl
  | .word c s m sh => by
      have hφ : ∀ k : Fin m, (((pairs (pl.kidSites (.word c s m sh) (k.val + 1))).flatMap
            fun w => (labelingsC pl (sh k)).map fun a =>
              ((pl.kidSites (.word c s m sh) (k.val + 1), w), a)).map slotEvC).sum =
            ceval (sh k) := by
        intro k
        rw [sum_slotItems]
        exact (ceval_eq_sum_labelingsC pl (sh k)).symm
      rw [labelingsC]
      refine Eq.symm ((sum_slotG lEvalC _ (labelingsC pl s) lEvalC _
        ((QPBXMono.smulHom ((c : ℝ) : ℂ)).comp (QPBXMono.Ghom fun k => ceval (sh k)))
        (fun w0 a0 => ?_)).trans ?_)
      · rw [List.map_map]
        have e1 : ((choices m fun k => ((pairs (pl.kidSites (.word c s m sh) (k.val + 1))).flatMap
              fun w => (labelingsC pl (sh k)).map fun a =>
                ((pl.kidSites (.word c s m sh) (k.val + 1), w), a))).map
              (lEvalC ∘ fun f => CLEx.word c (pl.kidSites (.word c s m sh) 0) w0.1 w0.2 a0 m
                (fun k => (f k).1.1) (fun k => (f k).1.2.1) (fun k => (f k).1.2.2)
                (fun k => (f k).2))) =
            ((choices m fun k => ((pairs (pl.kidSites (.word c s m sh) (k.val + 1))).flatMap
              fun w => (labelingsC pl (sh k)).map fun a =>
                ((pl.kidSites (.word c s m sh) (k.val + 1), w), a))).map
              fun f => QPBXMono.G (cmp (pl.kidSites (.word c s m sh) 0) w0.1 w0.2 (lEvalC a0))
                (fun k => slotEvC (f k))).map (QPBXMono.smulHom ((c : ℝ) : ℂ)) := by
          rw [List.map_map]; rfl
        rw [e1, ← map_list_sum, QPBXMono.sum_choices]
        simp only [hφ]
        rfl
      · rw [← ceval_eq_sum_labelingsC pl s]
        rfl
  | .shell σ c κ0 p n nums cs => by
      have hφ : ∀ k : Fin n, (((pairs (pl.kidSites (.shell σ c κ0 p n nums cs) (k.val + 1))).flatMap
            fun w => (labelingsC pl (cs k)).map fun a =>
              ((pl.kidSites (.shell σ c κ0 p n nums cs) (k.val + 1), w), a)).map slotEvC).sum =
            ceval (cs k) := by
        intro k
        rw [sum_slotItems]
        exact (ceval_eq_sum_labelingsC pl (cs k)).symm
      have hK : ((choices n fun k => ((pairs (pl.kidSites (.shell σ c κ0 p n nums cs)
            (k.val + 1))).flatMap fun w => (labelingsC pl (cs k)).map fun a =>
              ((pl.kidSites (.shell σ c κ0 p n nums cs) (k.val + 1), w), a))).map
            fun f => κ0 * ∏ k, numF (nums k) (slotEvC (f k))).sum =
          κ0 * ∏ k, numF (nums k) (ceval (cs k)) := by
        rw [List.sum_map_mul_left, sum_choices_prod n _ (fun k x => numF (nums k) (slotEvC x))]
        congr 1
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [← hφ k]
        have := map_list_sum (numHom (nums k))
          (((pairs (pl.kidSites (.shell σ c κ0 p n nums cs) (k.val + 1))).flatMap fun w =>
            (labelingsC pl (cs k)).map fun a =>
              ((pl.kidSites (.shell σ c κ0 p n nums cs) (k.val + 1), w), a)).map slotEvC)
        rw [List.map_map] at this
        exact this.symm
      rw [labelingsC]
      refine Eq.symm ((sum_slotG lEvalC _ (labelingsC pl p) lEvalC _
        (QPBXMono.shellHom c (κ0 * ∏ k, numF (nums k) (ceval (cs k))))
        (fun w0 a0 => ?_)).trans ?_)
      · rw [List.map_map]
        have e1 : ((choices n fun k => ((pairs (pl.kidSites (.shell σ c κ0 p n nums cs)
              (k.val + 1))).flatMap fun w => (labelingsC pl (cs k)).map fun a =>
                ((pl.kidSites (.shell σ c κ0 p n nums cs) (k.val + 1), w), a))).map
              (lEvalC ∘ fun f => CLEx.shell σ c κ0 (pl.kidSites (.shell σ c κ0 p n nums cs) 0)
                w0.1 w0.2 a0 n nums (fun k => (f k).1.1) (fun k => (f k).1.2.1)
                (fun k => (f k).1.2.2) (fun k => (f k).2))) =
            ((choices n fun k => ((pairs (pl.kidSites (.shell σ c κ0 p n nums cs)
              (k.val + 1))).flatMap fun w => (labelingsC pl (cs k)).map fun a =>
                ((pl.kidSites (.shell σ c κ0 p n nums cs) (k.val + 1), w), a))).map
              fun f => κ0 * ∏ k, numF (nums k) (slotEvC (f k))).map
              (kerHom c (cmp (pl.kidSites (.shell σ c κ0 p n nums cs) 0) w0.1 w0.2 (lEvalC a0))) := by
          rw [List.map_map]; rfl
        rw [e1, ← map_list_sum, hK]
        rfl
      · rw [← ceval_eq_sum_labelingsC pl p]
        rfl

end Sum

/-! ## Soundness of tags, transported to the shadow -/

section Sound
open QPBXR1

/-- Every shell node of a connector-exposing expression carries a tag with `WOK` (old subtrees are
opaque and need nothing). -/
def CSound : CEx L → Prop
  | .tex _ => True
  | .leaf _ _ => True
  | .pinch e => CSound e
  | .offd e => CSound e
  | .res _ e n sh _ => CSound e ∧ ∀ k : Fin n, CSound (sh k)
  | .conj _ e => CSound e
  | .word _ s m sh => CSound s ∧ ∀ k : Fin m, CSound (sh k)
  | .shell σ _ _ p n _ cs => WOK σ ∧ CSound p ∧ ∀ k : Fin n, CSound (cs k)
  | .note _ e => CSound e

/-- Tag soundness of the old expression gives tag soundness. -/
theorem csound_of_tsound : ∀ e : CEx L, TSound (toT e) → CSound e
  | .tex _, _ => trivial
  | .leaf _ _, _ => trivial
  | .pinch e, h => csound_of_tsound e h
  | .offd e, h => csound_of_tsound e h
  | .res _ e _ sh _, h => ⟨csound_of_tsound e h.1, fun k => csound_of_tsound (sh k) (h.2 k)⟩
  | .conj _ e, h => csound_of_tsound e h
  | .word _ s _ sh, h => ⟨csound_of_tsound s h.1, fun k => csound_of_tsound (sh k) (h.2 k)⟩
  | .shell _ _ _ p _ _ cs, h =>
      ⟨h.1, csound_of_tsound p h.2.1, fun k => csound_of_tsound (cs k) (h.2.2 k)⟩
  | .note _ e, h => csound_of_tsound e h

/-- The soundness of a labeled monomial: shell principal slots carry `σ.S` and a `WOK` tag. -/
def CLOK : CLEx L → Prop
  | .opq _ => True
  | .un k S _ _ a => (match k with
      | .shell σ _ _ _ _ => S = σ.S ∧ WOK σ
      | _ => True) ∧ CLOK a
  | .word _ _ _ _ a0 _ _ _ _ as => CLOK a0 ∧ ∀ k, CLOK (as k)
  | .shell σ _ _ S0 _ _ a0 _ _ _ _ _ as => (S0 = σ.S ∧ WOK σ) ∧ CLOK a0 ∧ ∀ k, CLOK (as k)

/-- **`LOK` transfers to the shadow.** -/
theorem lok_toL : ∀ τ : CLEx L, CLOK τ → LOK (toL τ)
  | .opq _, _ => trivial
  | .un _ _ _ _ a, h => ⟨h.1, lok_toL a h.2⟩
  | .word _ _ _ _ a0 _ _ _ _ as, h => ⟨lok_toL a0 h.1, fun k => lok_toL (as k) (h.2 k)⟩
  | .shell _ _ _ _ _ _ a0 _ _ _ _ _ as, h =>
      ⟨⟨h.1, lok_toL a0 h.2.1⟩, fun k => lok_toL (as k) (h.2.2 k)⟩

/-- **The labelings of a sound expression under the canonical plan are sound.** -/
theorem labelingsC_clok (cut : Note L → Bool) :
    ∀ e : CEx L, CSound e → ∀ a ∈ labelingsC (stdPlanC cut) e, CLOK a
  | .tex e, _, a, ha => by
      simp only [labelingsC, List.mem_singleton] at ha; subst ha; trivial
  | .leaf k X, _, a, ha => by
      simp only [labelingsC, List.mem_singleton] at ha; subst ha; trivial
  | .res lg e n sh D, _, a, ha => by
      simp only [labelingsC, List.mem_singleton] at ha; subst ha; trivial
  | .pinch e, h, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w, -, b, hb, rfl⟩ := ha
      exact ⟨trivial, labelingsC_clok cut e h b hb⟩
  | .offd e, h, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w, -, b, hb, rfl⟩ := ha
      exact ⟨trivial, labelingsC_clok cut e h b hb⟩
  | .conj T e, h, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w, -, b, hb, rfl⟩ := ha
      exact ⟨trivial, labelingsC_clok cut e h b hb⟩
  | .note m e, h, a, ha => by
      by_cases hc : (stdPlanC cut).cut m = true
      · simp only [labelingsC, hc, ite_true, List.mem_singleton] at ha; subst ha; trivial
      · simp only [labelingsC, hc, Bool.false_eq_true, ite_false, List.mem_flatMap,
          List.mem_map] at ha
        obtain ⟨w, -, b, hb, rfl⟩ := ha
        exact ⟨trivial, labelingsC_clok cut e h b hb⟩
  | .word c s m sh, h, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w0, -, a0, ha0, f, hf, rfl⟩ := ha
      refine ⟨labelingsC_clok cut s h.1 a0 ha0, fun k => ?_⟩
      have hk := mem_choices_iff hf k
      simp only [List.mem_flatMap, List.mem_map] at hk
      obtain ⟨w, -, b, hb, hfk⟩ := hk
      show CLOK (f k).2
      rw [← hfk]
      exact labelingsC_clok cut (sh k) (h.2 k) b hb
  | .shell σ c κ0 p n nums cs, h, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w0, -, a0, ha0, f, hf, rfl⟩ := ha
      refine ⟨⟨rfl, h.1⟩, labelingsC_clok cut p h.2.1 a0 ha0, fun k => ?_⟩
      have hk := mem_choices_iff hf k
      simp only [List.mem_flatMap, List.mem_map] at hk
      obtain ⟨w, -, b, hb, hfk⟩ := hk
      show CLOK (f k).2
      rw [← hfk]
      exact labelingsC_clok cut (cs k) (h.2.2 k) b hb

end Sound

end QPBXTC
