import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # QPDRA2Ext · McShane extension along coordinate lines (package DRA2)

Log: `QP_DRA2_log.md` §2. Generic in the coordinate type `κ`.

A function `g` on a set `D` of points of `κ → ℝ`, with `|g y − g x| ≤ Σ_{c∈S} β_c |y_c − x_c|` for
every two points of `D` that are *line-connected* (`Rel A S x y`: equal off `S`, and for each `c ∈ S`
the segment between `x_c` and `y_c` lies in the section `A c`), extends to a function `G` on all of
`κ → ℝ` (`ext`, a McShane infimum over the line-connected points of `D`) with

* `ext_eq`: `G = g` on `D ∩ Prod A`;
* `ext_lip`: on each coordinate line `c ∈ S` through a point of `Prod A`, `G` is `β_c`-Lipschitz on
  every segment contained in `A c`;
* `ext_deriv`: `|∂_c G| ≤ β_c` at every point at which `A c` is a neighbourhood.

No regularity of `g` is assumed beyond the pairwise bound, which is also necessary (`QPDRA2`).
-/

set_option autoImplicit false

noncomputable section
open Set
open scoped Topology

namespace QPDRA2

variable {κ : Type*}

/-- **Line-connected points**: equal off `S`, and coordinatewise on `S` the segment lies in the
section. -/
def Rel (A : κ → Set ℝ) (S : Finset κ) (x y : κ → ℝ) : Prop :=
  (∀ k ∉ S, x k = y k) ∧ ∀ c ∈ S, uIcc (x c) (y c) ⊆ A c

/-- The weighted `ℓ¹` distance on the coordinates of `S`. -/
def rho (S : Finset κ) (β : κ → ℝ) (x y : κ → ℝ) : ℝ := ∑ c ∈ S, β c * |x c - y c|

/-- **The pairwise bound on `D`**. -/
def PairLip (A : κ → Set ℝ) (S : Finset κ) (β : κ → ℝ) (D : Set (κ → ℝ)) (g : (κ → ℝ) → ℝ) :
    Prop :=
  ∀ x ∈ D, ∀ y ∈ D, Rel A S x y → |g y - g x| ≤ rho S β x y

section Basic
variable {A : κ → Set ℝ} {S : Finset κ} {β : κ → ℝ}

theorem Rel.symm {x y : κ → ℝ} (h : Rel A S x y) : Rel A S y x :=
  ⟨fun k hk => (h.1 k hk).symm, fun c hc => by rw [uIcc_comm]; exact h.2 c hc⟩

theorem Rel.trans {x y z : κ → ℝ} (h : Rel A S x y) (h' : Rel A S y z) : Rel A S x z :=
  ⟨fun k hk => (h.1 k hk).trans (h'.1 k hk), fun c hc =>
    uIcc_subset_uIcc_union_uIcc.trans (union_subset (h.2 c hc) (h'.2 c hc))⟩

theorem Rel.refl {x : κ → ℝ} (hx : ∀ k, x k ∈ A k) : Rel A S x x :=
  ⟨fun _ _ => rfl, fun c _ => by rw [uIcc_self]; exact singleton_subset_iff.mpr (hx c)⟩

theorem rho_comm (x y : κ → ℝ) : rho S β x y = rho S β y x := by
  unfold rho; congr 1; funext c; rw [abs_sub_comm]

theorem rho_self (x : κ → ℝ) : rho S β x x = 0 := by simp [rho]

theorem rho_triangle (hβ : ∀ c ∈ S, 0 ≤ β c) (x y z : κ → ℝ) :
    rho S β x z ≤ rho S β x y + rho S β y z := by
  unfold rho
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c hc => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (hβ c hc)

theorem rho_update [DecidableEq κ] (z : κ → ℝ) {c : κ} (hc : c ∈ S) (s t : ℝ) :
    rho S β (Function.update z c s) (Function.update z c t) = β c * |s - t| := by
  unfold rho
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hb; simp [Function.update_of_ne hb]
  · intro h; exact absurd hc h

theorem rel_update [DecidableEq κ] {z : κ → ℝ} (hz : ∀ k, z k ∈ A k) {c : κ} (hc : c ∈ S) {s t : ℝ}
    (hst : uIcc s t ⊆ A c) : Rel A S (Function.update z c s) (Function.update z c t) := by
  refine ⟨fun k hk => ?_, fun b _ => ?_⟩
  · have : k ≠ c := fun h => hk (h ▸ hc)
    simp [Function.update_of_ne this]
  · by_cases hb : b = c
    · subst hb; simpa using hst
    · simp only [Function.update_of_ne hb, uIcc_self]
      exact singleton_subset_iff.mpr (hz b)

end Basic

section Ext
variable (A : κ → Set ℝ) (S : Finset κ) (β : κ → ℝ) (D : Set (κ → ℝ)) (g : (κ → ℝ) → ℝ)

/-- **The McShane extension** over the line-connected points of `D` (`0` where there is none). -/
def ext (x : κ → ℝ) : ℝ :=
  ⨅ d : {d // d ∈ D ∧ Rel A S x d}, (g d.1 + rho S β x d.1)

variable {A S β D g}

theorem ext_bdd (hβ : ∀ c ∈ S, 0 ≤ β c) (hg : PairLip A S β D g) {x : κ → ℝ}
    {d0 : κ → ℝ} (hd0 : d0 ∈ D ∧ Rel A S x d0) :
    BddBelow (range fun d : {d // d ∈ D ∧ Rel A S x d} => g d.1 + rho S β x d.1) := by
  refine ⟨g d0 - rho S β x d0, ?_⟩
  rintro _ ⟨⟨d, hdD, hd⟩, rfl⟩
  have h1 := hg d0 hd0.1 d hdD (hd0.2.symm.trans hd)
  have h2 := rho_triangle hβ d0 x d
  rw [rho_comm (x := d0) (y := x)] at h2
  have h3 := neg_abs_le (g d - g d0)
  simp only
  linarith

/-- **The extension equals `g` on `D ∩ Prod A`.** -/
theorem ext_eq (hβ : ∀ c ∈ S, 0 ≤ β c) (hg : PairLip A S β D g) {x : κ → ℝ} (hxD : x ∈ D)
    (hx : ∀ k, x k ∈ A k) : ext A S β D g x = g x := by
  have hxx : x ∈ D ∧ Rel A S x x := ⟨hxD, Rel.refl hx⟩
  refine le_antisymm ?_ ?_
  · have := ciInf_le (ext_bdd hβ hg hxx) ⟨x, hxx⟩
    simp only [rho_self, add_zero] at this
    exact this
  · have : Nonempty {d // d ∈ D ∧ Rel A S x d} := ⟨⟨x, hxx⟩⟩
    refine le_ciInf fun ⟨d, hdD, hd⟩ => ?_
    have := hg x hxD d hdD hd
    have h3 := le_abs_self (g d - g x)
    simp only
    linarith [neg_abs_le (g d - g x)]

/-- **One-sided McShane bound** between line-connected points. -/
theorem ext_le (hβ : ∀ c ∈ S, 0 ≤ β c) (hg : PairLip A S β D g) {x y : κ → ℝ}
    (hxy : Rel A S x y) : ext A S β D g y ≤ ext A S β D g x + rho S β x y := by
  by_cases hne : Nonempty {d // d ∈ D ∧ Rel A S x d}
  · obtain ⟨⟨d0, hd0⟩⟩ := hne
    have hd0y : d0 ∈ D ∧ Rel A S y d0 := ⟨hd0.1, hxy.symm.trans hd0.2⟩
    rw [← sub_le_iff_le_add]
    have : Nonempty {d // d ∈ D ∧ Rel A S x d} := ⟨⟨d0, hd0⟩⟩
    refine le_ciInf fun ⟨d, hdD, hd⟩ => ?_
    have hdy : d ∈ D ∧ Rel A S y d := ⟨hdD, hxy.symm.trans hd⟩
    have h1 := ciInf_le (ext_bdd hβ hg hd0y) ⟨d, hdy⟩
    have h2 := rho_triangle hβ y x d
    rw [rho_comm (x := y) (y := x)] at h2
    simp only at h1 ⊢
    unfold ext
    linarith
  · have hne' : ¬ Nonempty {d // d ∈ D ∧ Rel A S y d} := by
      rintro ⟨⟨d, hd⟩⟩; exact hne ⟨⟨d, hd.1, hxy.trans hd.2⟩⟩
    rw [not_nonempty_iff] at hne hne'
    have h0 : 0 ≤ rho S β x y :=
      Finset.sum_nonneg fun c hc => mul_nonneg (hβ c hc) (abs_nonneg _)
    unfold ext
    rw [Real.iInf_of_isEmpty, Real.iInf_of_isEmpty]
    linarith

theorem ext_abs (hβ : ∀ c ∈ S, 0 ≤ β c) (hg : PairLip A S β D g) {x y : κ → ℝ}
    (hxy : Rel A S x y) : |ext A S β D g y - ext A S β D g x| ≤ rho S β x y := by
  have h1 := ext_le hβ hg hxy
  have h2 := ext_le hβ hg hxy.symm
  rw [rho_comm (x := y)] at h2
  rw [abs_le]; constructor <;> linarith

/-- **Lipschitz on every set of the line whose segments lie in the section.** -/
theorem ext_lipOn [DecidableEq κ] (hβ : ∀ c ∈ S, 0 ≤ β c) (hg : PairLip A S β D g) {z : κ → ℝ}
    (hz : ∀ k, z k ∈ A k) {c : κ} (hc : c ∈ S) {T : Set ℝ}
    (hT : ∀ s ∈ T, ∀ t ∈ T, uIcc s t ⊆ A c) :
    LipschitzOnWith (Real.toNNReal (β c)) (fun u => ext A S β D g (Function.update z c u)) T := by
  refine LipschitzOnWith.of_dist_le' fun s hs t ht => ?_
  rw [Real.dist_eq, Real.dist_eq]
  have h := ext_abs hβ hg (rel_update hz hc (hT t ht s hs))
  rw [rho_update z hc, abs_sub_comm t s] at h
  exact h

/-- **M2 for the extension**: `β_c`-Lipschitz on every segment of the section. -/
theorem ext_lip [DecidableEq κ] (hβ : ∀ c ∈ S, 0 ≤ β c) (hg : PairLip A S β D g) {z : κ → ℝ}
    (hz : ∀ k, z k ∈ A k) {c : κ} (hc : c ∈ S) {a b : ℝ} (hab : uIcc a b ⊆ A c) :
    LipschitzOnWith (Real.toNNReal (β c)) (fun u => ext A S β D g (Function.update z c u))
      (uIcc a b) :=
  ext_lipOn hβ hg hz hc fun _ hs _ ht => (ordConnected_uIcc.uIcc_subset hs ht).trans hab

/-- **The derivative bound for the extension** at every point where the section is a
neighbourhood. -/
theorem ext_deriv [DecidableEq κ] (hβ : ∀ c ∈ S, 0 ≤ β c) (hg : PairLip A S β D g) {z : κ → ℝ}
    (hz : ∀ k, z k ∈ A k) {c : κ} (hc : c ∈ S) {s : ℝ} (hs : A c ∈ 𝓝 s) :
    |deriv (fun u => ext A S β D g (Function.update z c u)) s| ≤ β c := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hs
  have hT : ∀ p ∈ Metric.ball s δ, ∀ q ∈ Metric.ball s δ, uIcc p q ⊆ A c := by
    intro p hp q hq
    have ho : (Metric.ball s δ).OrdConnected := by rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo
    exact (ho.uIcc_subset hp hq).trans hball
  have h := norm_deriv_le_of_lipschitzOn (Metric.ball_mem_nhds s hδ) (ext_lipOn hβ hg hz hc hT)
  rw [Real.norm_eq_abs, Real.coe_toNNReal _ (hβ c hc)] at h
  exact h

end Ext

end QPDRA2
