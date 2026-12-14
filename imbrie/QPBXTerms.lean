import imbrie.QPBXMono
import imbrie.QPBXBlk
import imbrie.QPBXMEx
import imbrie.QPBXWO

/-! # QPBXTerms · tagged expressions and labeled monomials (package TERMS, BX ladder step 5)

Round QA (2026-12-08), design round of `BX_workorder.md` §3 step 2; work order update
`BX_workorder2.md`, log `QP_BXD_log.md`.

**Tagged expressions.** `QPBXM.Ex` has no field from which the *rows* of a shell can be read:
the shell node carries the kernel `κ` as a function, not its run index, shape or windows.
`TEx L` is `Ex L` with one extra datum per shell node, `SInfo L` (the run index of the state the
shell was formed in, its shape, its principal grade and window scale, the label sites of its
principal and the row windows). `TEx.forget : TEx L → Ex L` drops the tags. The tagged transport
along the run (`QPBXTermsTag.texAt`) satisfies `forget (texAt …) = exAt …` (package TAG).

**Labeled monomials** (`resolved_expansion.md` 07, 15 (i); `BX_workorder.md` §2.5):
* `LEx L` — a **labeled monomial**: a monomial with, at every child slot, a label pair `(z, z′)` on
  the slot's sites; its value `lEval` compresses every child by `cmp S z z′` before applying the
  node;
* `pairs S`, `sum_flatMap'`, `flatMap_single`, `sum_pairs_cmp`, `sum_pairs_hom` — list-sum helpers
  for resolving labels (`QPBXBlk.resol`), consumed by `QPBXTermsC`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL PX QPBXM QPBXW

namespace QPBXT

/-! ## Tagged expressions -/

/-- **The tag of a shell node**: what the rows of the shell are read from (`QPBXRec`).
* `clock` — the run index `j′` of the state `St F γ ω L j′` in which the shell was formed (the
  clock `t` of its rows, `QPT2Cat.KRow.t`; *not* the PX clock `X.k` of the notes);
* `shape` — the shape of its `ShellIx` (`QPBXM.shape`): `base`, `oneL l`, …;
* `grade` — the principal's grade `p` (the `n_h` of an erased copy of the shell);
* `δ` — the principal's window `Weak.win P X i` (the cutoff scale of `f_δ`);
* `S` — the label sites of its principal: the largest window `winS Σ_g (dl t) (dr t)`;
* `wins` — the row windows, in kernel order (`QPBXTermsTag.depths`), as site intervals;
* `ctx` — the contact sites: the principal's booking and the bookings of the atoms meeting it (the
  label sites of the `[Â_t, D]` slot: `d v − d u` reads `u, v` only there when `u = v` off the
  principal, `BLK.cmp_comm_diag_loc`). -/
structure SInfo (L : ℕ) where
  clock : ℕ
  shape : ShellIx Unit
  grade : ℕ
  δ : ℝ
  S : Finset (Fin L)
  wins : List PP.Iv
  ctx : Finset (Fin L)

/-- **Tagged expressions**: `QPBXM.Ex` with an `SInfo` at every shell node. -/
inductive TEx (L : ℕ) where
  | leaf (k : LeafKind) (X : Op L)
  | pinch (e : TEx L)
  | offd (e : TEx L)
  | res (long : Bool) (e : TEx L) (n : ℕ) (sh : Fin n → TEx L) (D : Op L)
  | conj (T : Op L) (e : TEx L)
  | word (c : ℝ) (seed : TEx L) (m : ℕ) (sh : Fin m → TEx L)
  | shell (σ : SInfo L) (c : ℝ) (κ : Config L → Config L → ℝ) (prin : TEx L) (n : ℕ)
      (conns : Fin n → TEx L)
  | note (m : Note L) (e : TEx L)

namespace TEx
variable {L : ℕ}

/-- Drop the tags. -/
def forget : TEx L → Ex L
  | .leaf k X => .leaf k X
  | .pinch e => .pinch (forget e)
  | .offd e => .offd (forget e)
  | .res lg e n sh D => .res lg (forget e) n (fun k => forget (sh k)) D
  | .conj T e => .conj T (forget e)
  | .word c s m sh => .word c (forget s) m (fun k => forget (sh k))
  | .shell _ c κ p n cs => .shell c κ (forget p) n (fun k => forget (cs k))
  | .note m e => .note m (forget e)

/-- The value of a tagged expression. -/
def teval (e : TEx L) : Op L := Ex.eval (forget e)

end TEx

open TEx

theorem mem_choices_iff {α : Type} : ∀ {m : ℕ} {ls : Fin m → List α} {f : Fin m → α},
    f ∈ choices m ls → ∀ k, f k ∈ ls k
  | 0, _, _, _, k => Fin.elim0 k
  | m + 1, ls, f, hf, k => by
      simp only [choices, List.mem_flatMap, List.mem_map] at hf
      obtain ⟨a, ha, g, hg, rfl⟩ := hf
      refine Fin.cases ?_ (fun k => ?_) k
      · simpa using ha
      · simpa using mem_choices_iff hg k

/-! ## Labeled monomials -/

/-- The unary node kinds of a labeled monomial. -/
inductive UKind (L : ℕ) where
  | pinch
  | offd
  | conj (T : Op L)
  | note (m : Note L)
  | shell (σ : SInfo L) (c : ℝ) (κ : Config L → Config L → ℝ) (n : ℕ) (conns : Fin n → TEx L)

/-- **A labeled monomial**: an opaque factor (a leaf, a cut note, or a residual left inside the
monomial), a unary node with the label pair `(z, z′)` on the sites `S` of its child slot, or a word
whose seed and shells each carry a label pair on their slot's sites. -/
inductive LEx (L : ℕ) where
  | opq (e : TEx L)
  | un (k : UKind L) (S : Finset (Fin L)) (z z' : Config L) (a : LEx L)
  | word (c : ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : LEx L) (m : ℕ)
      (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L) (as : Fin m → LEx L)

/-- The node operation of a unary kind. -/
def UKind.op {L : ℕ} : UKind L → Op L → Op L
  | .pinch, X => PX.pinch X
  | .offd, X => X - PX.pinch X
  | .conj T, X => T * X * star T
  | .note _, X => X
  | .shell _ c κ _ _, X => ((c : ℝ) : ℂ) • PX.antisym (Matrix.of fun u v => (κ u v : ℂ) * X u v)

namespace LEx
variable {L : ℕ}

/-- **The value of a labeled monomial**: every child is compressed to its label block. -/
def lEval : LEx L → Op L
  | .opq e => teval e
  | .un k S z z' a => k.op (cmp S z z' (lEval a))
  | .word c S0 z0 z0' a0 _ S z z' as =>
      ((c : ℝ) : ℂ) • QPBXMono.G (cmp S0 z0 z0' (lEval a0)) (fun k => cmp (S k) (z k) (z' k) (lEval (as k)))

end LEx

/-- The label pairs of a slot with sites `S`. -/
def pairs {L : ℕ} (S : Finset (Fin L)) : List (Config L × Config L) := (labs S ×ˢ labs S).toList

/-! ## Label-resolution sum helpers -/

section Sum
variable {L : ℕ}

/-- `cmp` as an additive map. -/
def cmpHom (S : Finset (Fin L)) (z z' : Config L) : Op L →+ Op L :=
  AddMonoidHom.mk' (cmp S z z') (fun x y => by simp [QPBXW.cmp, mul_add, add_mul])

theorem sum_flatMap' {β γ : Type*} [AddCommMonoid γ] (l : List β) (g : β → List γ) :
    (l.flatMap g).sum = (l.map fun b => (g b).sum).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem flatMap_single {β γ : Type*} (l : List β) (f : β → γ) :
    (l.flatMap fun b => [f b]) = l.map f := by
  induction l with
  | nil => simp
  | cons b l ih => simp [List.flatMap_cons, ih]

theorem sum_pairs_cmp (S : Finset (Fin L)) (X : Op L) :
    ((pairs S).map fun w => cmp S w.1 w.2 X).sum = X := by
  rw [pairs, Finset.sum_map_toList, Finset.sum_product]
  exact QPBXBlk.resol S X

/-- `Σ_{(z,z′)} Σ_b h (cmp S z z′ (v b)) = h (Σ_b v b)` for an additive `h` (`resol`). -/
theorem sum_pairs_hom {β : Type} (S : Finset (Fin L)) (l : List β) (v : β → Op L)
    (h : Op L →+ Op L) :
    ((pairs S).flatMap fun w => l.map fun b => h (cmp S w.1 w.2 (v b))).sum =
      h ((l.map v).sum) := by
  rw [sum_flatMap']
  have h1 : ∀ w : Config L × Config L, (l.map fun b => h (cmp S w.1 w.2 (v b))).sum =
      h (cmp S w.1 w.2 ((l.map v).sum)) := by
    intro w
    show _ = (h.comp (cmpHom S w.1 w.2)) ((l.map v).sum)
    rw [map_list_sum, List.map_map]
    rfl
  simp only [h1]
  calc ((pairs S).map fun w => h (cmp S w.1 w.2 ((l.map v).sum))).sum
      = h (((pairs S).map fun w => cmp S w.1 w.2 ((l.map v).sum)).sum) := by
        rw [map_list_sum, List.map_map]; rfl
    _ = h ((l.map v).sum) := by rw [sum_pairs_cmp]

end Sum

end QPBXT
