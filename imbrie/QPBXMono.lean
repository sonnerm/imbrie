import imbrie.QPBXWO

/-! # QPBXMono · package MONO of the BX ladder: commutator folds and additive node maps

Defines the word commutator fold `G`, proves `sum_choices` (sum over `choices` equals the fold at
the sums), and provides additive maps (`Ghom`, `pinchHom`, `offdHom`, `smulHom`, `conjHom`,
`shellHom`) consumed by `QPBXTerms` and `QPBXTermsC`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL QPBXW

namespace QPBXMono

variable {L : ℕ}

/-- The fold of `comm` of a word, at the seed `x`. -/
def G {m : ℕ} (x : Op L) (φ : Fin m → Op L) : Op L :=
  (List.ofFn φ).foldl (fun Y A => PX.comm A Y) x

theorem comm_add_right (A x y : Op L) : PX.comm A (x + y) = PX.comm A x + PX.comm A y := by
  unfold PX.comm; noncomm_ring

theorem comm_add_left (A B y : Op L) : PX.comm (A + B) y = PX.comm A y + PX.comm B y := by
  unfold PX.comm; noncomm_ring

/-- The fold is additive in the seed. -/
theorem G_add : ∀ {m : ℕ} (x y : Op L) (φ : Fin m → Op L), G (x + y) φ = G x φ + G y φ
  | 0, x, y, φ => by simp [G]
  | m + 1, x, y, φ => by
      simp only [G, List.ofFn_succ, List.foldl_cons, comm_add_right]
      exact G_add (PX.comm (φ 0) x) (PX.comm (φ 0) y) (fun k => φ k.succ)

/-- The fold as an additive map of the seed. -/
def Ghom {m : ℕ} (φ : Fin m → Op L) : Op L →+ Op L :=
  AddMonoidHom.mk' (fun x => G x φ) (fun x y => G_add x y φ)

def commL (D : Op L) : Op L →+ Op L :=
  AddMonoidHom.mk' (fun A => PX.comm A D) (fun A B => comm_add_left A B D)

theorem sum_choices {α : Type} (ev : α → Op L) :
    ∀ (m : ℕ) (ls : Fin m → List α) (x : Op L),
      ((choices m ls).map fun f => G x (fun k => ev (f k))).sum =
        G x (fun k => ((ls k).map ev).sum)
  | 0, ls, x => by simp [choices, G]
  | m + 1, ls, x => by
      have key : ∀ a : α,
          (((choices m fun k => ls k.succ).map fun f => (Fin.cons a f : Fin (m + 1) → α)).map
            fun f => G x (fun k => ev (f k))).sum =
          G (PX.comm (ev a) x) (fun k => ((ls k.succ).map ev).sum) := by
        intro a
        rw [List.map_map]
        have : ((fun f : Fin (m + 1) → α => G x (fun k => ev (f k))) ∘
            fun f : Fin m → α => (Fin.cons a f : Fin (m + 1) → α)) =
            fun f => G (PX.comm (ev a) x) (fun k => ev (f k)) := by
          funext f
          simp [G, List.ofFn_succ]
        rw [this]
        exact sum_choices ev m (fun k => ls k.succ) (PX.comm (ev a) x)
      simp only [choices]
      rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
      simp only [Function.comp_def, key]
      have h3 := map_list_sum (Ghom (fun k => ((ls k.succ).map ev).sum))
        ((ls 0).map fun a => PX.comm (ev a) x)
      have h4 := map_list_sum (commL x) (((ls 0).map ev))
      simp only [List.map_map, Function.comp_def] at h3 h4
      change (List.map (fun a => G (PX.comm (ev a) x) fun k => ((ls k.succ).map ev).sum)
        (ls 0)).sum = _
      have h5 : (List.map (fun a => G (PX.comm (ev a) x) fun k => ((ls k.succ).map ev).sum)
        (ls 0)).sum = G (PX.comm (((ls 0).map ev).sum) x) fun k => ((ls k.succ).map ev).sum := by
        have := h3
        simp only [Ghom, AddMonoidHom.mk'_apply] at this h4
        rw [← this]
        congr 1
        exact h4.symm
      rw [h5]
      simp [G, List.ofFn_succ]

def pinchHom : Op L →+ Op L :=
  AddMonoidHom.mk' PX.pinch (fun x y => by
    unfold PX.pinch; ext i j; by_cases h : i = j <;> simp [h])

def offdHom : Op L →+ Op L :=
  AddMonoidHom.mk' (fun x => x - PX.pinch x) (fun x y => by
    have := pinchHom.map_add x y
    simp only [pinchHom, AddMonoidHom.mk'_apply] at this
    rw [this]; abel)

def smulHom (c : ℂ) : Op L →+ Op L := AddMonoidHom.mk' (fun x => c • x) (smul_add c)

def conjHom (T : Op L) : Op L →+ Op L :=
  AddMonoidHom.mk' (fun x => T * x * star T) (fun x y => by rw [mul_add, add_mul])

def shellHom (c : ℝ) (κ : Config L → Config L → ℝ) : Op L →+ Op L :=
  AddMonoidHom.mk' (fun X => ((c : ℝ) : ℂ) •
      PX.antisym (Matrix.of fun u v => (κ u v : ℂ) * X u v)) (fun x y => by
    rw [← smul_add]
    congr 1
    unfold PX.antisym
    rw [← smul_add]
    congr 1
    ext u v
    simp [mul_add]
    ring)

end QPBXMono
