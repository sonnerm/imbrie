import imbrie.QPCIComp

/-! # QPCIScLift (package SCENE): the fibred block lift (CP2 (11) + (26), abstract form)

Round QA (2026-12-07), package **SCENE** (closes `QPCI.Scene`). Log: `QP_SCENE_log.md`.

Pure finite-dimensional algebra on `Op L`; nothing of the run is read here.

* `AgreeOn N X` — entries of `X` vanish unless both configurations agree on `N`
  (`X` is block diagonal in the configurations of `N`; diagonal operators, operators supported
  off `N`, and their products/sums/partial traces over sets containing `N`).
* `FibOn Q X` — entries vanish unless the configurations agree off `Q` (`X` flips only in `Q`).
* `QTriv Q X` — entries with a common `Q`-part do not depend on it (with `AgreeOn Q`: `X = 1_Q ⊗ X'`).
* `fib_lift` — **the lift of (26)**: if `A` is supported on `N` and flips only in `Q ⊆ N`, and `R`
  is Hermitian, block diagonal in `N`, trivial on `Q` and supported on `J ⊇ N`, then the slice of `A`
  at any outer context `e` lifts into `A + R` (`ι u = u ⊗ |e_{N∖Q}⟩ ⊗ φ`, `φ` an eigenvector of the
  remainder on the fibre `e_{N∖Q}`), with image vectors fixed to any given `w` off `J`.
* `lift_conj` (frame `S_N`), `lift_window` (from `Config L` to the window `Config n`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open Matrix MBL MFI

namespace QPCI.Sc

open ImbrieModel.LLAStep ImbrieModel.IntervalAverage ImbrieModel.BHFibers
open ImbrieModel.FrozenSector (Interval)

variable {L : ℕ}

/-! ## The three entry predicates -/

/-- Entries vanish unless the two configurations agree on `N`. -/
def AgreeOn (N : Finset (Fin L)) (X : Op L) : Prop :=
  ∀ x y, X x y ≠ 0 → ∀ i ∈ N, x i = y i

/-- Entries vanish unless the two configurations agree off `Q` (`X` flips only in `Q`). -/
def FibOn (Q : Finset (Fin L)) (X : Op L) : Prop :=
  ∀ x y, X x y ≠ 0 → ∀ i, i ∉ Q → x i = y i

/-- Entries whose two configurations share their `Q`-part do not depend on it. -/
def QTriv (Q : Finset (Fin L)) (X : Op L) : Prop :=
  ∀ (z z' : Inside Q) (o o' : Outside Q),
    X ((labels Q).symm (z, o)) ((labels Q).symm (z, o')) =
      X ((labels Q).symm (z', o)) ((labels Q).symm (z', o'))

theorem labels_symm_mem (Q : Finset (Fin L)) (z : Inside Q) (o : Outside Q) {i : Fin L}
    (h : i ∈ Q) : (labels Q).symm (z, o) i = z ⟨i, h⟩ := by
  simp [labels, Equiv.piEquivPiSubtypeProd, h]

theorem labels_symm_not (Q : Finset (Fin L)) (z : Inside Q) (o : Outside Q) {i : Fin L}
    (h : i ∉ Q) : (labels Q).symm (z, o) i = o ⟨i, h⟩ := by
  simp [labels, Equiv.piEquivPiSubtypeProd, h]

/-! ## Closure of `AgreeOn` and `QTriv` -/

theorem mat_tsum_apply {ι : Type*} {f : ι → Op L} (hs : Summable f) (x y : Config L) :
    (∑' i, f i) x y = ∑' i, f i x y := by
  have hs' : Summable (fun i => (f i : Config L → Config L → ℂ)) := hs
  have h1 := Pi.tsum_apply (x := x) hs'
  have h2 := Pi.tsum_apply (x := y) (Pi.summable.1 hs' x)
  exact (congrFun h1 y).trans h2

section Closure
variable {N Q : Finset (Fin L)}

theorem AgreeOn.mono {N' : Finset (Fin L)} {X : Op L} (h : AgreeOn N X) (hN : N' ⊆ N) :
    AgreeOn N' X := fun x y hx i hi => h x y hx i (hN hi)

theorem AgreeOn.add {X Y : Op L} (hX : AgreeOn N X) (hY : AgreeOn N Y) : AgreeOn N (X + Y) := by
  intro x y hxy i hi
  by_contra hne
  apply hxy
  have h1 : X x y = 0 := by by_contra h; exact hne (hX x y h i hi)
  have h2 : Y x y = 0 := by by_contra h; exact hne (hY x y h i hi)
  simp [h1, h2]

theorem AgreeOn.neg {X : Op L} (hX : AgreeOn N X) : AgreeOn N (-X) := by
  intro x y hxy i hi
  exact hX x y (by simpa using hxy) i hi

theorem AgreeOn.sub {X Y : Op L} (hX : AgreeOn N X) (hY : AgreeOn N Y) : AgreeOn N (X - Y) := by
  rw [sub_eq_add_neg]; exact hX.add hY.neg

theorem AgreeOn.zero : AgreeOn N (0 : Op L) := fun _ _ h => absurd rfl h

theorem AgreeOn.mul {X Y : Op L} (hX : AgreeOn N X) (hY : AgreeOn N Y) : AgreeOn N (X * Y) := by
  intro x y hxy i hi
  rw [Matrix.mul_apply] at hxy
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
  have h1 : X x a ≠ 0 := left_ne_zero_of_mul ha
  have h2 : Y a y ≠ 0 := right_ne_zero_of_mul ha
  exact (hX x a h1 i hi).trans (hY a y h2 i hi)

theorem AgreeOn.sum {ι : Type*} (s : Finset ι) {f : ι → Op L} (h : ∀ i ∈ s, AgreeOn N (f i)) :
    AgreeOn N (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (AgreeOn.zero (N := N))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem AgreeOn.tsum {ι : Type*} {f : ι → Op L} (h : ∀ i, AgreeOn N (f i)) :
    AgreeOn N (∑' i, f i) := by
  by_cases hs : Summable f
  · intro x y hxy i hi
    rw [mat_tsum_apply hs] at hxy
    by_contra hne
    apply hxy
    have : ∀ k, f k x y = 0 := fun k => by
      by_contra h0; exact hne (h k x y h0 i hi)
    simp [this]
  · rw [tsum_eq_zero_of_not_summable hs]; exact AgreeOn.zero

theorem agreeOn_of_diag {X : Op L} (h : X.IsDiag) : AgreeOn N X := by
  intro x y hxy i _
  by_contra hne
  have : x ≠ y := fun e => hne (by rw [e])
  exact hxy (h this)

theorem agreeOn_of_supported {X : Op L} (h : SupportedOn Nᶜ X) : AgreeOn N X := by
  intro x y hxy i hi
  by_contra hne
  exact hxy (supported_entry_zero h (by simpa using hi) hne)

theorem fibOn_of_supported {X : Op L} (h : SupportedOn Q X) : FibOn Q X := by
  intro x y hxy i hi
  by_contra hne
  exact hxy (supported_entry_zero h hi hne)

theorem FibOn.add {X Y : Op L} (hX : FibOn Q X) (hY : FibOn Q Y) : FibOn Q (X + Y) := by
  intro x y hxy i hi
  by_contra hne
  apply hxy
  have h1 : X x y = 0 := by by_contra h; exact hne (hX x y h i hi)
  have h2 : Y x y = 0 := by by_contra h; exact hne (hY x y h i hi)
  simp [h1, h2]

theorem FibOn.zero : FibOn Q (0 : Op L) := fun _ _ h => absurd rfl h

theorem FibOn.sum {ι : Type*} (s : Finset ι) {f : ι → Op L} (h : ∀ i ∈ s, FibOn Q (f i)) :
    FibOn Q (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (FibOn.zero (Q := Q))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem FibOn.tsum {ι : Type*} {f : ι → Op L} (h : ∀ i, FibOn Q (f i)) :
    FibOn Q (∑' i, f i) := by
  by_cases hs : Summable f
  · intro x y hxy i hi
    rw [mat_tsum_apply hs] at hxy
    by_contra hne
    apply hxy
    have : ∀ k, f k x y = 0 := fun k => by
      by_contra h0; exact hne (h k x y h0 i hi)
    simp [this]
  · rw [tsum_eq_zero_of_not_summable hs]; exact FibOn.zero

theorem fibOn_of_diag {X : Op L} (h : X.IsDiag) : FibOn Q X := by
  intro x y hxy i _
  by_contra hne
  have : x ≠ y := fun e => hne (by rw [e])
  exact hxy (h this)

theorem QTriv.add {X Y : Op L} (hX : QTriv Q X) (hY : QTriv Q Y) : QTriv Q (X + Y) := by
  intro z z' o o'; simp only [Matrix.add_apply, hX z z' o o', hY z z' o o']

theorem QTriv.neg {X : Op L} (hX : QTriv Q X) : QTriv Q (-X) := by
  intro z z' o o'; simp only [Matrix.neg_apply, hX z z' o o']

theorem QTriv.sub {X Y : Op L} (hX : QTriv Q X) (hY : QTriv Q Y) : QTriv Q (X - Y) := by
  rw [sub_eq_add_neg]; exact hX.add hY.neg

theorem QTriv.zero : QTriv Q (0 : Op L) := fun _ _ _ _ => rfl

theorem QTriv.sum {ι : Type*} (s : Finset ι) {f : ι → Op L} (h : ∀ i ∈ s, QTriv Q (f i)) :
    QTriv Q (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (QTriv.zero (Q := Q))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem QTriv.tsum {ι : Type*} {f : ι → Op L} (h : ∀ i, QTriv Q (f i)) : QTriv Q (∑' i, f i) := by
  by_cases hs : Summable f
  · intro z z' o o'
    rw [mat_tsum_apply hs, mat_tsum_apply hs]
    exact tsum_congr fun k => h k z z' o o'
  · rw [tsum_eq_zero_of_not_summable hs]; exact QTriv.zero

/-- Product: both factors block diagonal on `Q` and trivial on `Q`. -/
theorem QTriv.mul {X Y : Op L} (hX : QTriv Q X) (hY : QTriv Q Y) (hXa : AgreeOn Q X) :
    QTriv Q (X * Y) := by
  have key : ∀ (z : Inside Q) (o o' : Outside Q),
      (X * Y) ((labels Q).symm (z, o)) ((labels Q).symm (z, o')) =
        ∑ o1 : Outside Q, X ((labels Q).symm (z, o)) ((labels Q).symm (z, o1)) *
          Y ((labels Q).symm (z, o1)) ((labels Q).symm (z, o')) := by
    intro z o o'
    rw [Matrix.mul_apply, ← (labels Q).symm.sum_comp, Fintype.sum_prod_type,
      Finset.sum_eq_single z]
    · intro z1 _ hz1
      refine Finset.sum_eq_zero fun o1 _ => ?_
      by_contra h0
      have h1 := hXa _ _ (left_ne_zero_of_mul h0)
      apply hz1
      funext i
      have := h1 i.1 i.2
      rw [labels_symm_mem Q _ _ i.2, labels_symm_mem Q _ _ i.2] at this
      exact this.symm
    · intro h; exact absurd (Finset.mem_univ z) h
  intro z z' o o'
  rw [key, key]
  exact Finset.sum_congr rfl fun o1 _ => by rw [hX z z' o o1, hY z z' o1 o']

/-- An operator supported on a set disjoint from `Q` is trivial on `Q`. -/
theorem qTriv_of_supported {S : Finset (Fin L)} {X : Op L} (h : SupportedOn S X)
    (hd : Disjoint S Q) : QTriv Q X := by
  have reduce : ∀ (z : Inside Q) (o o' : Outside Q),
      X ((labels Q).symm (z, o)) ((labels Q).symm (z, o')) =
        X ((labels Q).symm ((fun _ => 0), o)) ((labels Q).symm ((fun _ => 0), o')) := by
    intro z o o'
    by_cases hag : ∀ k, k ∉ S → (labels Q).symm (z, o) k = (labels Q).symm (z, o') k
    · have hT : ∀ j ∈ Q, j ∉ S := fun j hj hjS => Finset.disjoint_left.mp hd hjS hj
      have h1 := supported_entry_reset h (fun _ => 0) Q hT _ _ hag
      have hag' : ∀ k, k ∉ S → (labels Q).symm ((fun _ => 0), o) k =
          (labels Q).symm ((fun _ => 0), o') k := by
        intro k hk
        by_cases hkQ : k ∈ Q
        · rw [labels_symm_mem Q _ _ hkQ, labels_symm_mem Q _ _ hkQ]
        · have := hag k hk
          rw [labels_symm_not Q _ _ hkQ, labels_symm_not Q _ _ hkQ] at this ⊢; exact this
      have h2 := supported_entry_reset h (fun _ => 0) Q hT _ _ hag'
      rw [h1, h2]
      have e : ∀ (z1 : Inside Q) (o1 : Outside Q), reset Q (fun _ => 0) ((labels Q).symm (z1, o1)) =
          reset Q (fun _ => 0) ((labels Q).symm ((fun _ => 0), o1)) := by
        intro z1 o1
        funext k
        by_cases hkQ : k ∈ Q
        · simp [reset, hkQ]
        · simp only [reset, hkQ, ↓reduceIte]
          rw [labels_symm_not Q _ _ hkQ, labels_symm_not Q _ _ hkQ]
      rw [e z o, e z o']
    · obtain ⟨k, hk, hne⟩ : ∃ k, k ∉ S ∧
          (labels Q).symm (z, o) k ≠ (labels Q).symm (z, o') k := by
        by_contra hc
        exact hag fun k hk => by_contra fun hne => hc ⟨k, hk, hne⟩
      have hkQ : k ∉ Q := by
        intro hkQ; apply hne
        rw [labels_symm_mem Q _ _ hkQ, labels_symm_mem Q _ _ hkQ]
      have hne' : (labels Q).symm ((fun _ => 0), o) k ≠ (labels Q).symm ((fun _ => 0), o') k := by
        rw [labels_symm_not Q _ _ hkQ, labels_symm_not Q _ _ hkQ] at hne ⊢; exact hne
      rw [supported_entry_zero h hk hne, supported_entry_zero h hk hne']
  intro z z' o o'
  rw [reduce z, reduce z']

/-- `localize J` keeps `AgreeOn N` for `N ⊆ J`. -/
theorem AgreeOn.localize {J : Finset (Fin L)} {X : Op L} (h : AgreeOn N X) (hNJ : N ⊆ J) :
    AgreeOn N (localize J X) := by
  intro x y hxy i hi
  simp only [MBL.localize, Matrix.of_apply] at hxy
  split_ifs at hxy with hout
  · by_contra hne
    apply hxy
    have : ∀ w, X (splice J x w) (splice J y w) = 0 := by
      intro w
      by_contra h0
      have := h _ _ h0 i hi
      simp only [splice, hNJ hi, ↓reduceIte] at this
      exact hne this
    simp [this]
  · exact absurd rfl hxy

/-- `localize J` keeps `QTriv Q` for `Q ⊆ J`. -/
theorem QTriv.localize {J : Finset (Fin L)} {X : Op L} (h : QTriv Q X) (hQJ : Q ⊆ J) :
    QTriv Q (localize J X) := by
  have hsp : ∀ (z : Inside Q) (o : Outside Q) (w : Config L),
      splice J ((labels Q).symm (z, o)) w =
        (labels Q).symm (z, fun i => if i.1 ∈ J then o i else w i.1) := by
    intro z o w
    funext k
    by_cases hkQ : k ∈ Q
    · simp only [splice, hQJ hkQ, ↓reduceIte]
      rw [labels_symm_mem Q _ _ hkQ, labels_symm_mem Q _ _ hkQ]
    · rw [labels_symm_not Q _ _ hkQ]
      by_cases hkJ : k ∈ J
      · simp only [splice, hkJ, ↓reduceIte]; rw [labels_symm_not Q _ _ hkQ]
      · simp only [splice, hkJ, ↓reduceIte]
  have hout : ∀ (z z' : Inside Q) (o o' : Outside Q),
      (∀ j, j ∉ J → (labels Q).symm (z, o) j = (labels Q).symm (z, o') j) ↔
      (∀ j, j ∉ J → (labels Q).symm (z', o) j = (labels Q).symm (z', o') j) := by
    intro z z' o o'
    constructor <;> intro hh j hj <;>
    · have hjQ : j ∉ Q := fun hq => hj (hQJ hq)
      have := hh j hj
      rw [labels_symm_not Q _ _ hjQ, labels_symm_not Q _ _ hjQ] at this ⊢; exact this
  intro z z' o o'
  simp only [MBL.localize, Matrix.of_apply]
  rw [if_congr (hout z z' o o') rfl rfl]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hsp, hsp, hsp, hsp]
  exact h z z' _ _

end Closure

/-! ## An eigenvector on an invariant fibre -/

theorem eig_on {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (h : Matrix Ω Ω ℂ) (hh : h.IsHermitian)
    (p : Ω → Prop) (o0 : Ω) (hp0 : p o0) (hinv : ∀ o o', h o o' ≠ 0 → (p o ↔ p o')) :
    ∃ (g : Ω → ℂ) (lam : ℝ), h *ᵥ g = (lam : ℂ) • g ∧ (∑ o, star (g o) * g o) = 1 ∧
      ∀ o, ¬ p o → g o = 0 := by
  set h' : Matrix {o // p o} {o // p o} ℂ := h.submatrix Subtype.val Subtype.val with hh'def
  have hh' : h'.IsHermitian := hh.submatrix _
  set i0 : {o // p o} := ⟨o0, hp0⟩
  set v : {o // p o} → ℂ := ⇑(hh'.eigenvectorBasis i0) with hv
  set lam := hh'.eigenvalues i0
  have hvec : h' *ᵥ v = (lam : ℂ) • v := hh'.mulVec_eigenvectorBasis i0
  set g : Ω → ℂ := fun o => if hp : p o then v ⟨o, hp⟩ else 0 with hg
  have sumg : ∀ f : Ω → ℂ, ∑ o, f o * g o = ∑ o' : {o // p o}, f o' * v o' := by
    intro f
    have e1 : ∀ o' : {o // p o}, f o' * v o' = f o'.1 * g o'.1 := by
      intro o'; simp [hg, o'.2]
    rw [Finset.sum_congr rfl fun o' _ => e1 o']
    rw [← Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp) (fun o => f o * g o)]
    rw [Finset.sum_filter_of_ne]
    intro o _ h0; by_contra hpo; apply h0; simp [hg, hpo]
  refine ⟨g, lam, ?_, ?_, ?_⟩
  · funext o
    rw [Matrix.mulVec, dotProduct]
    change ∑ o', h o o' * g o' = (lam : ℂ) * g o
    rw [sumg]
    by_cases hpo : p o
    · have := congrFun hvec ⟨o, hpo⟩
      rw [Matrix.mulVec, dotProduct] at this
      simp only [hh'def, Matrix.submatrix_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [this, hg]; simp [hpo]
    · have z : ∀ o' : {o // p o}, h o o' = 0 := by
        intro o'; by_contra h0
        exact hpo ((hinv o o' h0).2 o'.2)
      simp [z, hg, hpo]
  · have := eig_dot hh' i0 i0
    simp only [ite_true] at this
    rw [sumg (fun o => star (g o))]
    rw [← this, dotProduct]
    refine Finset.sum_congr rfl fun o' _ => ?_
    simp [hg, o'.2, hv]
  · intro o ho; simp [hg, ho]

/-! ## The lift -/

section LiftSec
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The fibred lift (CP2 (11) + (26), abstract)**. -/
theorem fib_lift {Q N J : Finset (Fin L)} (hQN : Q ⊆ N) (hNJ : N ⊆ J) {A R : Op L}
    (hAN : SupportedOn N A) (hAQ : FibOn Q A) (hR : R.IsHermitian) (hRN : AgreeOn N R)
    (hRQ : QTriv Q R) (hRJ : SupportedOn J R) (e : Outside Q) (w : Config L) :
    ∃ l : QPCI.Lift (slice Q A e) (A + R), ∀ u x, l.map u x ≠ 0 → ∀ i, i ∉ J → x i = w i := by
  set lab := labels Q with hlab
  let z0 : Inside Q := fun _ => 0
  let h : Matrix (Outside Q) (Outside Q) ℂ := fun o o' => R (lab.symm (z0, o)) (lab.symm (z0, o'))
  have hh : h.IsHermitian := by
    ext o o'
    exact hR.apply _ _
  let p : Outside Q → Prop := fun o =>
    (∀ i : {i : Fin L // i ∉ Q}, i.1 ∈ N → o i = e i) ∧ (∀ i : {i : Fin L // i ∉ Q}, i.1 ∉ J → o i = w i.1)
  let o0 : Outside Q := fun i => if i.1 ∈ N then e i else w i.1
  have hp0 : p o0 := by
    refine ⟨fun i hi => by simp [o0, hi], fun i hi => ?_⟩
    have : i.1 ∉ N := fun hn => hi (hNJ hn)
    simp [o0, this]
  have hinv : ∀ o o', h o o' ≠ 0 → (p o ↔ p o') := by
    intro o o' h0
    have hN := hRN _ _ h0
    have hJ : ∀ i : {i : Fin L // i ∉ Q}, i.1 ∉ J → o i = o' i := by
      intro i hi
      by_contra hne
      apply h0
      apply supported_entry_zero hRJ hi
      rwa [labels_symm_not Q _ _ i.2, labels_symm_not Q _ _ i.2]
    have hN' : ∀ i : {i : Fin L // i ∉ Q}, i.1 ∈ N → o i = o' i := by
      intro i hi
      have := hN i.1 hi
      rwa [labels_symm_not Q _ _ i.2, labels_symm_not Q _ _ i.2] at this
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i hi => (hN' i hi).symm.trans (h1 i hi), fun i hi => (hJ i hi).symm.trans (h2 i hi)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i hi => (hN' i hi).trans (h1 i hi), fun i hi => (hJ i hi).trans (h2 i hi)⟩
  obtain ⟨g, lam, hgv, hg1, hgp⟩ := eig_on h hh p o0 hp0 hinv
  let ψ : (Inside Q → ℂ) →ₗ[ℂ] (Config L → ℂ) :=
    { toFun := fun u x => u (lab x).1 * g (lab x).2
      map_add' := by intro u v; funext x; simp [add_mul]
      map_smul' := by intro c u; funext x; simp [mul_assoc] }
  have hψ : ∀ u x, ψ u x = u (lab x).1 * g (lab x).2 := fun _ _ => rfl
  have hsum : ∀ F : Config L → ℂ, ∑ x, F x = ∑ z, ∑ o, F (lab.symm (z, o)) := by
    intro F
    rw [← lab.symm.sum_comp, Fintype.sum_prod_type]
  -- entries of `A` on the fibre
  have hAe : ∀ (z z' : Inside Q) (o : Outside Q), p o →
      A (lab.symm (z, o)) (lab.symm (z', o)) = slice Q A e z z' := by
    intro z z' o hpo
    have hT : ∀ j ∈ Finset.univ.filter (fun k => k ∉ N), j ∉ N := fun j hj => (Finset.mem_filter.1 hj).2
    have hag : ∀ (o1 : Outside Q) k, k ∉ N → lab.symm (z, o1) k = lab.symm (z', o1) k := by
      intro o1 k hk
      have hkQ : k ∉ Q := fun hq => hk (hQN hq)
      rw [labels_symm_not Q _ _ hkQ, labels_symm_not Q _ _ hkQ]
    show _ = A (lab.symm (z, e)) (lab.symm (z', e))
    rw [supported_entry_reset hAN (fun _ => 0) _ hT _ _ (hag o),
      supported_entry_reset hAN (fun _ => 0) _ hT _ _ (hag e)]
    have hr : ∀ z1 : Inside Q, reset (Finset.univ.filter fun k => k ∉ N) (fun _ => 0) (lab.symm (z1, o)) =
        reset (Finset.univ.filter fun k => k ∉ N) (fun _ => 0) (lab.symm (z1, e)) := by
      intro z1
      funext k
      by_cases hk : k ∈ N
      · simp only [reset, Finset.mem_filter, Finset.mem_univ, true_and, hk, not_true_eq_false,
          ↓reduceIte]
        by_cases hkQ : k ∈ Q
        · rw [labels_symm_mem Q _ _ hkQ, labels_symm_mem Q _ _ hkQ]
        · rw [labels_symm_not Q _ _ hkQ, labels_symm_not Q _ _ hkQ]
          exact hpo.1 ⟨k, hkQ⟩ hk
      · simp [reset, hk]
    rw [hr z, hr z']
  refine ⟨⟨ψ, ?_, lam, ?_⟩, ?_⟩
  · -- isometry
    intro u v
    rw [dotProduct, hsum]
    have : ∀ z o, star (ψ u (lab.symm (z, o))) * ψ v (lab.symm (z, o)) =
        (star (u z) * v z) * (star (g o) * g o) := by
      intro z o
      rw [hψ, hψ, Equiv.apply_symm_apply]
      simp only [star_mul']
      ring
    simp only [Pi.star_apply] at this ⊢
    simp only [this, ← Finset.mul_sum, hg1, mul_one]
    rfl
  · -- block
    intro u
    funext x
    obtain ⟨⟨z, o⟩, rfl⟩ : ∃ q, lab.symm q = x := ⟨lab x, lab.symm_apply_apply x⟩
    rw [Matrix.add_mulVec, Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hA : (A *ᵥ ψ u) (lab.symm (z, o)) = ψ (slice Q A e *ᵥ u) (lab.symm (z, o)) := by
      rw [Matrix.mulVec, dotProduct, hsum]
      have step : ∀ z', ∑ o', A (lab.symm (z, o)) (lab.symm (z', o')) * ψ u (lab.symm (z', o')) =
          A (lab.symm (z, o)) (lab.symm (z', o)) * (u z' * g o) := by
        intro z'
        rw [Finset.sum_eq_single o]
        · rw [hψ, Equiv.apply_symm_apply]
        · intro o' _ ho'
          have : A (lab.symm (z, o)) (lab.symm (z', o')) = 0 := by
            by_contra h0
            apply ho'
            funext i
            have := hAQ _ _ h0 i.1 i.2
            rw [labels_symm_not Q _ _ i.2, labels_symm_not Q _ _ i.2] at this
            exact this.symm
          rw [this, zero_mul]
        · intro hh; exact absurd (Finset.mem_univ o) hh
      simp only [step]
      rw [hψ, Equiv.apply_symm_apply]
      by_cases hpo : p o
      · simp only [hAe _ _ o hpo, Matrix.mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun z' _ => by ring
      · simp [hgp o hpo]
    have hRv : (R *ᵥ ψ u) (lab.symm (z, o)) = (lam : ℂ) * ψ u (lab.symm (z, o)) := by
      rw [Matrix.mulVec, dotProduct, hsum, Finset.sum_eq_single z]
      · have e1 : ∀ o', R (lab.symm (z, o)) (lab.symm (z, o')) * ψ u (lab.symm (z, o')) =
            u z * (h o o' * g o') := by
          intro o'
          rw [hψ, Equiv.apply_symm_apply, hRQ z z0 o o']
          ring
        simp only [e1, ← Finset.mul_sum]
        have := congrFun hgv o
        rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
        rw [this, hψ, Equiv.apply_symm_apply]
        ring
      · intro z' _ hz'
        refine Finset.sum_eq_zero fun o' _ => ?_
        have : R (lab.symm (z, o)) (lab.symm (z', o')) = 0 := by
          by_contra h0
          apply hz'
          funext i
          have := hRN _ _ h0 i.1 (hQN i.2)
          rw [labels_symm_mem Q _ _ i.2, labels_symm_mem Q _ _ i.2] at this
          exact this.symm
        rw [this, zero_mul]
      · intro hh; exact absurd (Finset.mem_univ z) hh
    rw [hA, hRv]
  · -- support
    intro u x hx i hi
    have hgx : g (lab x).2 ≠ 0 := by
      intro h0; apply hx; change u (lab x).1 * g (lab x).2 = 0; rw [h0, mul_zero]
    have hp : p (lab x).2 := by
      by_contra hn; exact hgx (hgp _ hn)
    have hiQ : i ∉ Q := fun hq => hi (hNJ (hQN hq))
    exact hp.2 ⟨i, hiQ⟩ hi

/-- **Conjugation of a lift** by a unitary supported on `T ⊆ J`; the support off `J` is kept. -/
theorem lift_conj {K : Matrix κ κ ℂ} {M : Op L} (U : unitaryGroup (Config L) ℂ)
    {T J : Finset (Fin L)} (hU : SupportedOn T (U : Op L)) (hTJ : T ⊆ J) (w : Config L)
    (l : QPCI.Lift K M) (hl : ∀ u x, l.map u x ≠ 0 → ∀ i, i ∉ J → x i = w i) :
    ∃ l' : QPCI.Lift K (star (U : Op L) * M * (U : Op L)),
      ∀ u x, l'.map u x ≠ 0 → ∀ i, i ∉ J → x i = w i := by
  set V : Op L := star (U : Op L)
  have hVU : V * (U : Op L) = 1 := Unitary.coe_star_mul_self U
  have hUV : (U : Op L) * V = 1 := Unitary.coe_mul_star_self U
  have hV : SupportedOn T V := SupportedOn.star' hU
  refine ⟨⟨(Matrix.mulVecLin V).comp l.map, ?_, l.shift, ?_⟩, ?_⟩
  · intro u v
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    have : Vᴴ * V = 1 := by
      change star V * V = 1
      simp only [V, star_star]; exact hUV
    rw [this, Matrix.one_mulVec, l.iso]
  · intro u
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
    rw [Matrix.mulVec_mulVec, mul_assoc, mul_assoc, hUV, mul_one, ← Matrix.mulVec_mulVec,
      l.block, Matrix.mulVec_add, Matrix.mulVec_smul]
  · intro u x hx i hi
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hx
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    have h1 : V x y ≠ 0 := left_ne_zero_of_mul hy
    have h2 : l.map u y ≠ 0 := right_ne_zero_of_mul hy
    have hxy : x i = y i := by
      by_contra hne
      exact h1 (supported_entry_zero hV (fun ht => hi (hTJ ht)) hne)
    rw [hxy]; exact hl u y h2 i hi

end LiftSec

/-! ## From the volume to the window -/

section Window
variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem sum_fill (I : Interval L n) (w : Config L) (F : Config L → ℂ)
    (hF : ∀ y, ¬ Out I w y → F y = 0) : ∑ y, F y = ∑ v, F (I.fill w v) := by
  have hinj : Function.Injective (I.fill w) := by
    intro v v' h
    rw [← fill_in I w v, ← fill_in I w v', h]
  rw [← Finset.sum_image (fun a _ b _ hab => hinj hab)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro y _ hy
  apply hF
  intro ho
  apply hy
  rw [Finset.mem_image]
  exact ⟨fun i => y (I.site i), Finset.mem_univ _, fill_of_out I ho⟩

/-- **A lift for `embed I M` whose image is fixed to `w` off the window is a lift for `M`.** -/
theorem lift_window (I : Interval L n) {K : Matrix κ κ ℂ} {M : Op n} (w : Config L)
    (l : QPCI.Lift K (embed I M)) (hl : ∀ u x, l.map u x ≠ 0 → ∀ i, i ∉ sites I → x i = w i) :
    Nonempty (QPCI.Lift K M) := by
  have hz : ∀ u y, ¬ Out I w y → l.map u y = 0 := by
    intro u y hy
    by_contra h0
    exact hy fun j hj => (hl u y h0 j hj).symm
  refine ⟨⟨(LinearMap.funLeft ℂ ℂ (I.fill w)).comp l.map, ?_, l.shift, ?_⟩⟩
  · intro u v
    simp only [LinearMap.comp_apply]
    rw [← l.iso u v, dotProduct, dotProduct]
    symm
    apply sum_fill I w
    intro y hy
    simp [hz v y hy]
  · intro u
    funext v
    simp only [LinearMap.comp_apply, LinearMap.funLeft_apply, Pi.add_apply, Pi.smul_apply]
    have hb := congrFun (l.block u) (I.fill w v)
    simp only [Pi.add_apply, Pi.smul_apply] at hb
    rw [← hb, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    have hF : ∀ y, ¬ Out I w y → embed I M (I.fill w v) y * l.map u y = 0 := by
      intro y hy; rw [hz u y hy, mul_zero]
    rw [sum_fill I w _ hF]
    refine Finset.sum_congr rfl fun v' _ => ?_
    rw [embed_apply]
    have ho : Out I (I.fill w v) (I.fill w v') :=
      out_trans I (out_symm I (fill_out I w v)) (fill_out I w v')
    simp only [ho, ↓reduceIte, fill_in]
    rfl

end Window

end QPCI.Sc
