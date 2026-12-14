import imbrie.QPBXTermsC
import imbrie.QPBXTerms
import imbrie.QPBXWO

/-!
# Configuration paths in the labelled terms

A surviving labelled term has a choice of product order at every commutator,
of orientation at every shell, of the intermediate configurations in each
rotation, and of an actual numerator reading point for every connector. This
lemma applies before any charges have been dropped by the cell rule.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL QPBXT QPBXTC QPBXW

namespace QAEncoder
namespace Thread

variable {L : ℕ}

abbrev Route (L : ℕ) := Config L → Config L → Prop

def Slot (S : Finset (Fin L)) (z z' : Config L) (A : Route L) : Route L :=
  fun u v => Agree S z u ∧ Agree S z' v ∧ A u v

def Glue (A B : Route L) : Route L := fun u v => ∃ w, A u w ∧ B w v

def Sides (A B : Route L) : Route L := fun u v => Glue A B u v ∨ Glue B A u v

def Either (A : Route L) : Route L := fun u v => A u v ∨ A v u

def Entry (X : Op L) : Route L := fun u v => X u v ≠ 0

def Step (k : UKind L) (A : Route L) : Route L :=
  match k with
  | .conj T => fun u v => ∃ x y, Entry T u x ∧ A x y ∧ Entry T v y
  | .shell .. => Either A
  | _ => A

def Reading (d : NumD L) (A : Route L) : Route L :=
  fun u v => ∃ p ∈ d, A (p.2 u) (p.2 u) ∨ A (p.2 v) (p.2 v)

def Path : CLEx L → Route L
  | .opq e => Entry (CEx.ceval e)
  | .un k S z z' a => Step k (Slot S z z' (Path a))
  | .word _ S₀ z₀ z₀' a _ S z z' as =>
      (List.ofFn fun i => Slot (S i) (z i) (z' i) (Path (as i))).foldl
        (fun r b => Sides b r) (Slot S₀ z₀ z₀' (Path a))
  | .shell _ _ _ S₀ z₀ z₀' a _ nums S z z' as =>
      Either fun u v => Slot S₀ z₀ z₀' (Path a) u v ∧
        ∀ i, Reading (nums i) (Slot (S i) (z i) (z' i) (Path (as i))) u v

def Follows (X : Op L) (A : Route L) := ∀ u v, X u v ≠ 0 → A u v

variable {X Y : Op L} {A B : Route L}

private theorem slot (S : Finset (Fin L)) (z z' : Config L) (h : Follows X A) :
    Follows (cmp S z z' X) (Slot S z z' A) := by
  intro u v he
  rw [QPBXBlk.cmp_apply] at he
  by_cases ha : Agree S z u
  · by_cases hb : Agree S z' v
    · exact ⟨ha, hb, h _ _ (by simpa [ha,hb] using he)⟩
    · simp [hb] at he
  · simp [ha] at he

private theorem glue (hx : Follows X A) (hy : Follows Y B) : Follows (X * Y) (Glue A B) := by
  intro u v h
  rw [Matrix.mul_apply] at h
  obtain ⟨w, _, hw⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨w, hx _ _ (left_ne_zero_of_mul hw), hy _ _ (right_ne_zero_of_mul hw)⟩

private theorem sides (hx : Follows X A) (hy : Follows Y B) : Follows (PX.comm X Y) (Sides A B) := by
  intro u v h
  by_cases he : (X * Y) u v = 0
  · exact Or.inr (glue hy hx _ _ (by simpa [PX.comm, he] using h))
  · exact Or.inl (glue hx hy _ _ he)

private theorem reverse (hx : Follows X A) : Follows (star X) (fun u v => A v u) := by
  intro u v h
  apply hx v u
  intro he
  exact h (by simp [Matrix.star_apply, he])

private theorem either (hx : Follows X A) : Follows (PX.antisym X) (Either A) := by
  intro u v h
  by_cases h1 : X u v = 0
  · refine Or.inr (hx _ _ ?_)
    intro h2
    exact h (by simp [PX.antisym, h1, h2])
  · exact Or.inl (hx _ _ h1)

private theorem scalar (c : ℝ) (hx : Follows X A) : Follows ((c : ℂ) • X) A := by
  intro u v h
  apply hx u v
  intro he
  exact h (by simp [he])

private theorem step (k : UKind L) (hx : Follows X A) : Follows (k.op X) (Step k A) := by
  cases k with
  | note => exact hx
  | pinch =>
    intro u v h
    by_cases he : u = v
    · subst v; exact hx u u (by simpa [UKind.op, PX.pinch] using h)
    · simp [UKind.op, PX.pinch, he] at h
  | offd =>
    intro u v h
    by_cases he : u = v
    · subst v; simp [UKind.op, PX.pinch] at h
    · exact hx _ _ (by simpa [UKind.op, PX.pinch, Matrix.diagonal_apply, he] using h)
  | conj T =>
    intro u v h
    have ht : Follows T (Entry T) := fun _ _ h => h
    obtain ⟨y, ⟨x, hx, hxy⟩, hy⟩ := glue (glue ht hx) (reverse ht) u v h
    exact ⟨x,y,hx,hxy,hy⟩
  | shell σ c κ _ _ =>
    change Follows ((c : ℂ) • PX.antisym (Matrix.of fun u v => (κ u v : ℂ) * X u v)) (Either A)
    refine scalar c (either ?_)
    intro u v h
    simp only [Matrix.of_apply] at h
    exact hx _ _ (right_ne_zero_of_mul h)

private theorem fold {m : ℕ} (φ : Fin m → Op L) (R : Fin m → Route L)
    (h : ∀ i, Follows (φ i) (R i)) (hx : Follows X A) : Follows (QPBXMono.G X φ)
      ((List.ofFn R).foldl (fun r b => Sides b r) A) := by
  induction m generalizing X A with
  | zero => simpa [QPBXMono.G] using hx
  | succ m ih =>
    simp only [QPBXMono.G, List.ofFn_succ, List.foldl_cons]
    exact ih _ _ (fun i => h i.succ) (sides (h 0) hx)

private theorem reading {d : NumD L} (hx : Follows X A) {u v : Config L}
    (h : numF d X u v ≠ 0) : Reading d A u v := by
  by_contra hn
  apply h
  unfold numF numV
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  have h1 : X (p.2 u) (p.2 u) = 0 := by
    by_contra hne
    exact hn ⟨p,hp,Or.inl (hx _ _ hne)⟩
  have h2 : X (p.2 v) (p.2 v) = 0 := by
    by_contra hne
    exact hn ⟨p,hp,Or.inr (hx _ _ hne)⟩
  simp [h1,h2]

/-- The configurations of every principal and every connector follow one
common nonzero path. Repeated copies can choose their paths independently. -/
theorem path : ∀ a : CLEx L, Follows (CLEx.lEvalC a) (Path a)
  | .opq _ => fun _ _ h => h
  | .un k S z z' a => step k (slot S z z' (path a))
  | .word c S₀ z₀ z₀' a _ S z z' as =>
    scalar c (fold _ _ (fun i => slot (S i) (z i) (z' i) (path (as i))) (slot S₀ z₀ z₀' (path a)))
  | .shell σ c κ S₀ z₀ z₀' a n nums S z z' as => by
    let B (i) := cmp (S i) (z i) (z' i) (CLEx.lEvalC (as i))
    let K := κ * ∏ i, numF (nums i) (B i)
    let X := cmp S₀ z₀ z₀' (CLEx.lEvalC a)
    rw [Path]
    change Follows ((c : ℂ) • PX.antisym (Matrix.of fun u v => (K u v : ℂ) * X u v)) _
    refine scalar c (either ?_)
    intro u v h
    simp only [Matrix.of_apply, K, Pi.mul_apply, Finset.prod_apply] at h
    refine ⟨slot S₀ z₀ z₀' (path a) _ _ (right_ne_zero_of_mul h), ?_⟩
    have h1 := left_ne_zero_of_mul h
    simp only [ne_eq, Complex.ofReal_eq_zero] at h1
    have h2 := right_ne_zero_of_mul h1
    intro i
    exact reading (slot (S i) (z i) (z' i) (path (as i)))
      ((prod_ne_zero_iff.mp h2) _ (mem_univ i))

end Thread
end QAEncoder
