import imbrie.PVFourContext

/-! # PV, point 08 of `cap_price.md`: two-sided telescoping of the full inverse coefficient

* `telescope`: for any `Φ : ℕ → ℕ → G` in an abelian group, `Φ L R` is the base value plus
  single-end differences plus mixed differences.
* Operator version. Sites (whole cells) `Fin n`, cell labels `σ`, configurations
  `Cfg n σ = Fin n → σ`, matrices `Mat n σ`. A diagonal reference is a finite family of atoms
  `F.atom j`, each a real function of the labels on its support. The principal `W` is `Local` on
  `P = [p, q]`. The window `win l r = [p-l, q+r]`; the context `(l, r)` evaluates every label
  outside `win l r` at the fixed label `plus` (point 03: a fixed plus label per whole cell).
  `phi f W l r` is the reset of the *full* coefficient: entry `f(gap l r u v) W u v`, with
  `gap l r u v` the energy difference of the reset pair.
* `full_eq`: the full inverse `f(ad D) W` (entries `f(E u - E v) W u v`) equals the sum of the
  base shell, one-end shells and mixed shells (`oneL`, `oneR`, `mixD`, `mixBC`, `mixBE`), each
  indexed by at most two atoms.
* Which atoms contribute: `eI_contrib`, `bI_contrib`, `dI_contrib`. With the bare buffer
  invariant of point 07 (`BareBuffer`, a hypothesis here) only positive atoms meeting `P`
  contribute (`*_eq_zero`), and `full_eq_conn` restricts the sums to them.
* Support: `oneL_local` … `mixBE_local`: a shell indexed by connectors `C_j` (and `C_k`) is
  `Local` on `P ∪ sup C_j (∪ sup C_k)`, given that these supports are intervals. -/

set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open Finset

namespace PV

/-! ## Scalar telescoping -/

theorem telescope {G : Type*} [AddCommGroup G] (Φ : ℕ → ℕ → G) (L R : ℕ) :
    Φ L R = Φ 0 0 + ∑ l ∈ range L, (Φ (l+1) 0 - Φ l 0) + ∑ r ∈ range R, (Φ 0 (r+1) - Φ 0 r) +
      ∑ l ∈ range L, ∑ r ∈ range R, (Φ (l+1) (r+1) - Φ (l+1) r - Φ l (r+1) + Φ l r) := by
  have inner : ∀ l, ∑ r ∈ range R, (Φ (l+1) (r+1) - Φ (l+1) r - Φ l (r+1) + Φ l r) =
      (Φ (l+1) R - Φ l R) - (Φ (l+1) 0 - Φ l 0) := by
    intro l
    have h := Finset.sum_range_sub (fun r => Φ (l+1) r - Φ l r) R
    beta_reduce at h
    rw [← h]
    apply sum_congr rfl
    intro r _
    abel
  simp_rw [inner]
  have h₁ := Finset.sum_range_sub (fun l => Φ l R) L
  have h₂ := Finset.sum_range_sub (fun l => Φ l 0) L
  have h₃ := Finset.sum_range_sub (fun r => Φ 0 r) R
  beta_reduce at h₁ h₂ h₃
  rw [h₂, h₃, sum_sub_distrib, h₁, h₂]
  abel

/-! ## Configurations, locality, atoms -/

variable {n : ℕ} {σ : Type*}

abbrev Cfg (n : ℕ) (σ : Type*) := Fin n → σ
abbrev Mat (n : ℕ) (σ : Type*) := Matrix (Cfg n σ) (Cfg n σ) ℂ

/-- Equal to `u` on `S` and to `w` off `S`. -/
def splice (S : Finset (Fin n)) (u w : Cfg n σ) : Cfg n σ := fun i => if i ∈ S then u i else w i

def AgreeOff (S : Finset (Fin n)) (u v : Cfg n σ) : Prop := ∀ i ∉ S, u i = v i

/-- `X` is `X_S ⊗ 1`: it changes labels only in `S` and its entries do not depend on the
labels off `S` (cf. `CrowdedLocal.Entries`, there for `σ = Bool`). -/
structure Local (S : Finset (Fin n)) (X : Mat n σ) : Prop where
  zero : ∀ u v, ¬ AgreeOff S u v → X u v = 0
  splice : ∀ u v, AgreeOff S u v → ∀ w, X (splice S u w) (splice S v w) = X u v

/-- The entrywise product with a real scalar kernel. -/
def ofScalar (s : Cfg n σ → Cfg n σ → ℝ) (W : Mat n σ) : Mat n σ :=
  fun u v => (s u v : ℂ) * W u v

namespace Local
variable {S T : Finset (Fin n)} {X Y : Mat n σ}

theorem agree (hX : Local S X) {u v : Cfg n σ} (h : X u v ≠ 0) : AgreeOff S u v := by
  by_contra h'
  exact h (hX.zero u v h')

theorem zero_mat (S : Finset (Fin n)) : Local S (0 : Mat n σ) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem add (hX : Local S X) (hY : Local S Y) : Local S (X + Y) :=
  ⟨fun u v h => by simp [hX.zero u v h, hY.zero u v h],
   fun u v h w => by simp [Matrix.add_apply, hX.splice u v h w, hY.splice u v h w]⟩

theorem smul (c : ℂ) (hX : Local S X) : Local S (c • X) :=
  ⟨fun u v h => by simp [hX.zero u v h],
   fun u v h w => by simp [hX.splice u v h w]⟩

theorem scalar (hX : Local S X) (g : Cfg n σ → Cfg n σ → ℂ)
    (hg : ∀ u v w, AgreeOff S u v → g (PV.splice S u w) (PV.splice S v w) = g u v) :
    Local S (fun u v => g u v * X u v : Mat n σ) :=
  ⟨fun u v h => by simp [hX.zero u v h],
   fun u v h w => by
     show g _ _ * X _ _ = g u v * X u v
     rw [hg u v w h, hX.splice u v h w]⟩

theorem mono (hX : Local T X) (hTS : T ⊆ S) : Local S X := by
  refine ⟨fun u v h => hX.zero u v (fun h' => h fun i hi => h' i (fun hT => hi (hTS hT))), ?_⟩
  intro u v h w
  by_cases hT : AgreeOff T u v
  · have e₁ : PV.splice S u w = PV.splice T u (PV.splice S u w) := by
      funext i
      by_cases hi : i ∈ T
      · simp [PV.splice, hi, hTS hi]
      · simp [PV.splice, hi]
    have e₂ : PV.splice S v w = PV.splice T v (PV.splice S u w) := by
      funext i
      by_cases hi : i ∈ T
      · simp [PV.splice, hi, hTS hi]
      · by_cases hs : i ∈ S
        · simp [PV.splice, hi, hs, hT i hi]
        · simp [PV.splice, hi, hs]
    rw [e₁, e₂, hX.splice u v hT]
  · rw [hX.zero u v hT]
    apply hX.zero
    intro h'
    apply hT
    intro i hi
    by_cases hs : i ∈ S
    · have := h' i hi
      simpa [PV.splice, hs] using this
    · exact h i hs

/-- A matrix local on `T` all of whose nonzero entries force `T ⊆ S` is local on `S`. -/
theorem of_nonzero (hX : Local T X) (h : ∀ u v, X u v ≠ 0 → T ⊆ S) : Local S X := by
  by_cases hz : ∃ u v, X u v ≠ 0
  · obtain ⟨u, v, huv⟩ := hz
    exact hX.mono (h u v huv)
  · push Not at hz
    have : X = 0 := by ext u v; exact hz u v
    rw [this]
    exact zero_mat S

end Local

theorem ofScalar_apply (s : Cfg n σ → Cfg n σ → ℝ) (W : Mat n σ) (u v : Cfg n σ) :
    ofScalar s W u v = (s u v : ℂ) * W u v := rfl

theorem ofScalar_ne {s : Cfg n σ → Cfg n σ → ℝ} {W : Mat n σ} {u v : Cfg n σ}
    (h : ofScalar s W u v ≠ 0) : s u v ≠ 0 ∧ W u v ≠ 0 := by
  rw [ofScalar_apply] at h
  exact ⟨fun h' => h (by simp [h']), fun h' => h (by simp [h'])⟩

theorem ofScalar_sub (s t : Cfg n σ → Cfg n σ → ℝ) (W : Mat n σ) :
    ofScalar s W - ofScalar t W = ofScalar (fun u v => s u v - t u v) W := by
  ext u v
  simp [ofScalar, sub_mul]

theorem ofScalar_add (s t : Cfg n σ → Cfg n σ → ℝ) (W : Mat n σ) :
    ofScalar s W + ofScalar t W = ofScalar (fun u v => s u v + t u v) W := by
  ext u v
  simp [ofScalar, add_mul]

theorem ofScalar_sum {κ : Type*} (js : Finset κ) (s : κ → Cfg n σ → Cfg n σ → ℝ) (W : Mat n σ) :
    ∑ j ∈ js, ofScalar (s j) W = ofScalar (fun u v => ∑ j ∈ js, s j u v) W := by
  ext u v
  simp [ofScalar, Matrix.sum_apply, Finset.sum_mul]

/-- A diagonal atom: a real function of the labels on `sup`. -/
structure Atom (n : ℕ) (σ : Type*) where
  sup : Finset (Fin n)
  val : Cfg n σ → ℝ
  reads : ∀ u u' : Cfg n σ, (∀ i ∈ sup, u i = u' i) → val u = val u'

/-- Entrywise form of `[X, diag(a)] = 0`. -/
def Commutes (a : Atom n σ) (X : Mat n σ) : Prop := ∀ u v, X u v ≠ 0 → a.val u = a.val v

/-- Every block of an interval support: an order-convex set of sites. -/
def IsIval (S : Finset (Fin n)) : Prop :=
  ∀ a b i : Fin n, a ∈ S → b ∈ S → a ≤ i → i ≤ b → i ∈ S

/-! ## The frame: principal interval, atoms, windows, reset contexts -/

structure Frame (n : ℕ) (σ ι : Type*) where
  plus : σ
  p : ℕ
  q : ℕ
  atom : ι → Atom n σ

namespace Frame
variable {ι : Type*} [Fintype ι] (F : Frame n σ ι)

/-- The principal extended by `l` cells to the left and `r` to the right, clipped. -/
def win (l r : ℕ) : Finset (Fin n) := univ.filter fun i : Fin n => F.p ≤ i.val + l ∧ i.val ≤ F.q + r

def P : Finset (Fin n) := F.win 0 0

/-- Labels outside `S` evaluated at `plus`. -/
def ev (S : Finset (Fin n)) (u : Cfg n σ) : Cfg n σ := splice S u (fun _ => F.plus)

def Δ (j : ι) (l r : ℕ) (u v : Cfg n σ) : ℝ :=
  (F.atom j).val (F.ev (F.win l r) u) - (F.atom j).val (F.ev (F.win l r) v)

/-- Energy difference of the reset pair in context `(l, r)`. -/
def gap (l r : ℕ) (u v : Cfg n σ) : ℝ := ∑ j, F.Δ j l r u v

def E (u : Cfg n σ) : ℝ := ∑ j, (F.atom j).val u

/-- Increments of atom `j` at the corner `(l, r)`: `b` (right end varied at `l`),
`e` (left end varied at `r`), `c` (left end varied at `r+1`), `d` (mixed). -/
def bI (j : ι) (l r : ℕ) (u v : Cfg n σ) : ℝ := F.Δ j l (r+1) u v - F.Δ j l r u v
def eI (j : ι) (l r : ℕ) (u v : Cfg n σ) : ℝ := F.Δ j (l+1) r u v - F.Δ j l r u v
def cI (j : ι) (l r : ℕ) (u v : Cfg n σ) : ℝ := F.eI j l (r+1) u v
def dI (j : ι) (l r : ℕ) (u v : Cfg n σ) : ℝ :=
  F.Δ j (l+1) (r+1) u v - F.Δ j (l+1) r u v - F.Δ j l (r+1) u v + F.Δ j l r u v

open ImbrieModel.RecordStage (first second)

/-- The full inverse `f(ad D) W`. -/
def full (f : ℝ → ℝ) (W : Mat n σ) : Mat n σ := ofScalar (fun u v => f (F.E u - F.E v)) W
/-- Reset of the full coefficient in context `(l, r)`. -/
def phi (f : ℝ → ℝ) (W : Mat n σ) (l r : ℕ) : Mat n σ := ofScalar (fun u v => f (F.gap l r u v)) W

def base (f : ℝ → ℝ) (W : Mat n σ) : Mat n σ := F.phi f W 0 0
def oneL (f : ℝ → ℝ) (W : Mat n σ) (l : ℕ) (j : ι) : Mat n σ :=
  ofScalar (fun u v => F.eI j l 0 u v * first f (F.gap (l+1) 0 u v) (F.gap l 0 u v)) W
def oneR (f : ℝ → ℝ) (W : Mat n σ) (r : ℕ) (j : ι) : Mat n σ :=
  ofScalar (fun u v => F.bI j 0 r u v * first f (F.gap 0 (r+1) u v) (F.gap 0 r u v)) W
def mixD (f : ℝ → ℝ) (W : Mat n σ) (l r : ℕ) (j : ι) : Mat n σ :=
  ofScalar (fun u v => F.dI j l r u v * first f (F.gap (l+1) (r+1) u v) (F.gap (l+1) r u v)) W
def mixBC (f : ℝ → ℝ) (W : Mat n σ) (l r : ℕ) (j k : ι) : Mat n σ :=
  ofScalar (fun u v => F.bI j l r u v * F.cI k l r u v *
    second f (F.gap (l+1) (r+1) u v) (F.gap l r u v) (F.gap l (r+1) u v)) W
def mixBE (f : ℝ → ℝ) (W : Mat n σ) (l r : ℕ) (j k : ι) : Mat n σ :=
  ofScalar (fun u v => F.bI j l r u v * F.eI k l r u v *
    second f (F.gap (l+1) r u v) (F.gap (l+1) (r+1) u v) (F.gap l r u v)) W

/-! ### The differences of `phi` are the shells -/

theorem phi_left (f : ℝ → ℝ) (W : Mat n σ) (l : ℕ) :
    F.phi f W (l+1) 0 - F.phi f W l 0 = ∑ j, F.oneL f W l j := by
  simp only [phi, oneL, ofScalar_sub, ofScalar_sum]
  congr 1
  funext u v
  rw [← Finset.sum_mul]
  simp only [eI, Finset.sum_sub_distrib]
  exact (ImbrieModel.RecordStage.first_sub f _ _).symm

theorem phi_right (f : ℝ → ℝ) (W : Mat n σ) (r : ℕ) :
    F.phi f W 0 (r+1) - F.phi f W 0 r = ∑ j, F.oneR f W r j := by
  simp only [phi, oneR, ofScalar_sub, ofScalar_sum]
  congr 1
  funext u v
  rw [← Finset.sum_mul]
  simp only [bI, Finset.sum_sub_distrib]
  exact (ImbrieModel.RecordStage.first_sub f _ _).symm

theorem phi_mixed (f : ℝ → ℝ) (W : Mat n σ) (l r : ℕ) :
    F.phi f W (l+1) (r+1) - F.phi f W (l+1) r - F.phi f W l (r+1) + F.phi f W l r =
      ∑ j, F.mixD f W l r j + ∑ j, ∑ k, (F.mixBC f W l r j k + F.mixBE f W l r j k) := by
  simp only [phi, mixD, mixBC, mixBE, ofScalar_sub, ofScalar_add, ofScalar_sum]
  congr 1
  funext u v
  have h := (DivDiff.ofReal f).indexed univ 0 (fun j => F.Δ j l r u v) (fun j => F.Δ j l (r+1) u v)
    (fun j => F.Δ j (l+1) r u v) (fun j => F.Δ j (l+1) (r+1) u v) trivial trivial trivial trivial
  simp only [DivDiff.ofReal, zero_add] at h
  simp only [gap, dI, bI, cI, eI]
  rw [h]

/-! ### Windows and resets -/

theorem mem_win {l r : ℕ} {i : Fin n} : i ∈ F.win l r ↔ F.p ≤ i.val + l ∧ i.val ≤ F.q + r := by
  simp [win]

theorem mem_P {i : Fin n} : i ∈ F.P ↔ F.p ≤ i.val ∧ i.val ≤ F.q := by
  simp [P, win]

theorem win_mono {l r l' r' : ℕ} (hl : l ≤ l') (hr : r ≤ r') : F.win l r ⊆ F.win l' r' := by
  intro i hi
  rw [mem_win] at hi ⊢
  omega

theorem P_sub (l r : ℕ) : F.P ⊆ F.win l r := F.win_mono (Nat.zero_le _) (Nat.zero_le _)

theorem ev_apply (S : Finset (Fin n)) (u : Cfg n σ) (i : Fin n) :
    F.ev S u i = if i ∈ S then u i else F.plus := rfl

theorem ev_splice {S T : Finset (Fin n)} (h : S ⊆ T) (u w : Cfg n σ) :
    F.ev S (splice T u w) = F.ev S u := by
  funext i
  by_cases hi : i ∈ S
  · simp [ev_apply, splice, hi, h hi]
  · simp [ev_apply, hi]

theorem Δ_splice {T : Finset (Fin n)} {l r : ℕ} (h : F.win l r ⊆ T) (j : ι) (u v w : Cfg n σ) :
    F.Δ j l r (splice T u w) (splice T v w) = F.Δ j l r u v := by
  simp only [Δ, F.ev_splice h]

theorem gap_splice {T : Finset (Fin n)} {l r : ℕ} (h : F.win l r ⊆ T) (u v w : Cfg n σ) :
    F.gap l r (splice T u w) (splice T v w) = F.gap l r u v := by
  simp only [gap, F.Δ_splice h]

/-! ### Each atom's contribution -/

/-- An atom not reading the new left cell `p-l-1` has the same value in both contexts. -/
theorem Δ_left_eq {j : ι} {l r : ℕ} (h : ∀ i ∈ (F.atom j).sup, i.val + l + 1 ≠ F.p)
    (u v : Cfg n σ) : F.Δ j (l+1) r u v = F.Δ j l r u v := by
  have key : ∀ x : Cfg n σ, (F.atom j).val (F.ev (F.win (l+1) r) x) =
      (F.atom j).val (F.ev (F.win l r) x) := by
    intro x
    apply (F.atom j).reads
    intro i hi
    have hi' := h i hi
    have : (i ∈ F.win (l+1) r ↔ i ∈ F.win l r) := by
      rw [mem_win, mem_win]; omega
    simp only [ev_apply, this]
  simp only [Δ, key]

/-- An atom not reading the new right cell `q+r+1` has the same value in both contexts. -/
theorem Δ_right_eq {j : ι} {l r : ℕ} (h : ∀ i ∈ (F.atom j).sup, i.val ≠ F.q + r + 1)
    (u v : Cfg n σ) : F.Δ j l (r+1) u v = F.Δ j l r u v := by
  have key : ∀ x : Cfg n σ, (F.atom j).val (F.ev (F.win l (r+1)) x) =
      (F.atom j).val (F.ev (F.win l r) x) := by
    intro x
    apply (F.atom j).reads
    intro i hi
    have hi' := h i hi
    have : (i ∈ F.win l (r+1) ↔ i ∈ F.win l r) := by
      rw [mem_win, mem_win]; omega
    simp only [ev_apply, this]
  simp only [Δ, key]

/-- An atom not meeting `P` contributes nothing to a pair that agrees off `P`. -/
theorem Δ_zero_of_disjoint {j : ι} {u v : Cfg n σ} (huv : AgreeOff F.P u v)
    (h : ∀ i ∈ (F.atom j).sup, i ∉ F.P) (l r : ℕ) : F.Δ j l r u v = 0 := by
  rw [Δ, sub_eq_zero]
  apply (F.atom j).reads
  intro i hi
  simp only [ev_apply, huv i (h i hi)]

/-- An atom commuting with `W` contributes nothing at a nonzero entry of `W`. -/
theorem Δ_zero_of_commutes {W : Mat n σ} (hW : Local F.P W) {j : ι}
    (hc : Commutes (F.atom j) W) {u v : Cfg n σ} (huv : W u v ≠ 0) (l r : ℕ) :
    F.Δ j l r u v = 0 := by
  have hT : Local (F.win l r) W := hW.mono (F.P_sub l r)
  have ag : AgreeOff (F.win l r) u v := hT.agree huv
  have hne : W (F.ev (F.win l r) u) (F.ev (F.win l r) v) ≠ 0 := by
    simp only [ev]
    rw [hT.splice u v ag]
    exact huv
  rw [Δ, hc _ _ hne, sub_self]

/-- Which atoms can contribute to the left increment `e` at `(l, r)`: those reading the new
left cell `p-l-1`, meeting `P`, not commuting with `W`, and not inside `P`. -/
theorem eI_contrib {W : Mat n σ} (hW : Local F.P W) {j : ι} {l r : ℕ} {u v : Cfg n σ}
    (huv : W u v ≠ 0) (h : F.eI j l r u v ≠ 0) :
    (∃ i ∈ (F.atom j).sup, i.val + l + 1 = F.p) ∧ (∃ i ∈ (F.atom j).sup, i ∈ F.P) ∧
      ¬ Commutes (F.atom j) W ∧ ¬ (F.atom j).sup ⊆ F.P := by
  have ag := hW.agree huv
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hn
    push Not at hn
    exact h (by rw [eI, F.Δ_left_eq hn, sub_self])
  · by_contra hn
    push Not at hn
    exact h (by rw [eI, F.Δ_zero_of_disjoint ag hn, F.Δ_zero_of_disjoint ag hn, sub_self])
  · intro hc
    exact h (by rw [eI, F.Δ_zero_of_commutes hW hc huv, F.Δ_zero_of_commutes hW hc huv, sub_self])
  · intro hs
    apply h
    rw [eI, F.Δ_left_eq, sub_self]
    intro i hi
    have := (F.mem_P).mp (hs hi)
    omega

theorem bI_contrib {W : Mat n σ} (hW : Local F.P W) {j : ι} {l r : ℕ} {u v : Cfg n σ}
    (huv : W u v ≠ 0) (h : F.bI j l r u v ≠ 0) :
    (∃ i ∈ (F.atom j).sup, i.val = F.q + r + 1) ∧ (∃ i ∈ (F.atom j).sup, i ∈ F.P) ∧
      ¬ Commutes (F.atom j) W ∧ ¬ (F.atom j).sup ⊆ F.P := by
  have ag := hW.agree huv
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hn
    push Not at hn
    exact h (by rw [bI, F.Δ_right_eq hn, sub_self])
  · by_contra hn
    push Not at hn
    exact h (by rw [bI, F.Δ_zero_of_disjoint ag hn, F.Δ_zero_of_disjoint ag hn, sub_self])
  · intro hc
    exact h (by rw [bI, F.Δ_zero_of_commutes hW hc huv, F.Δ_zero_of_commutes hW hc huv, sub_self])
  · intro hs
    apply h
    rw [bI, F.Δ_right_eq, sub_self]
    intro i hi
    have := (F.mem_P).mp (hs hi)
    omega

/-- A nonzero mixed increment of one atom reads both new cells. -/
theorem dI_contrib {W : Mat n σ} (hW : Local F.P W) {j : ι} {l r : ℕ} {u v : Cfg n σ}
    (huv : W u v ≠ 0) (h : F.dI j l r u v ≠ 0) :
    (∃ i ∈ (F.atom j).sup, i.val + l + 1 = F.p) ∧ (∃ i ∈ (F.atom j).sup, i.val = F.q + r + 1) ∧
      ¬ Commutes (F.atom j) W ∧ ¬ (F.atom j).sup ⊆ F.P := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hn
    push Not at hn
    exact h (by rw [dI, F.Δ_left_eq hn, F.Δ_left_eq hn]; ring)
  · by_contra hn
    push Not at hn
    exact h (by rw [dI, F.Δ_right_eq hn, F.Δ_right_eq hn]; ring)
  · intro hc
    exact h (by simp only [dI, F.Δ_zero_of_commutes hW hc huv]; ring)
  · intro hs
    apply h
    have hn : ∀ i ∈ (F.atom j).sup, i.val + l + 1 ≠ F.p := by
      intro i hi
      have := (F.mem_P).mp (hs hi)
      omega
    rw [dI, F.Δ_left_eq hn, F.Δ_left_eq hn]
    ring

/-! ### The bare buffer invariant (point 07), as a hypothesis -/

/-- Point 07 at the one record `W`: every atom outside the positive class `pos` whose support is
not inside `P` commutes with `W`. Not proved here: it is an invariant of the run. -/
def BareBuffer (pos : Set ι) (W : Mat n σ) : Prop :=
  ∀ j, j ∉ pos → ¬ (F.atom j).sup ⊆ F.P → Commutes (F.atom j) W

/-- Positive atoms meeting the principal: the possible connectors. -/
def conn (pos : Set ι) : Finset ι := univ.filter fun j => j ∈ pos ∧ ∃ i ∈ (F.atom j).sup, i ∈ F.P

theorem mem_conn_of {pos : Set ι} {W : Mat n σ} (h07 : F.BareBuffer pos W) {j : ι}
    (hm : ∃ i ∈ (F.atom j).sup, i ∈ F.P) (hc : ¬ Commutes (F.atom j) W)
    (hs : ¬ (F.atom j).sup ⊆ F.P) : j ∈ F.conn pos := by
  simp only [conn, mem_filter, mem_univ, true_and]
  refine ⟨?_, hm⟩
  by_contra hp
  exact hc (h07 j hp hs)

/-- The full inverse is the reset at a window containing every non-commuting atom meeting `P`
(point 08: outside atoms cancel exactly). -/
theorem full_eq_phi {W : Mat n σ} (hW : Local F.P W) (f : ℝ → ℝ) {L R : ℕ}
    (hfull : ∀ j, (∃ i ∈ (F.atom j).sup, i ∈ F.P) → ¬ Commutes (F.atom j) W →
      (F.atom j).sup ⊆ F.win L R) :
    F.full f W = F.phi f W L R := by
  ext u v
  simp only [full, phi, ofScalar_apply]
  by_cases huv : W u v = 0
  · simp [huv]
  have ag := hW.agree huv
  congr 3
  simp only [E, gap, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hc : Commutes (F.atom j) W
  · rw [F.Δ_zero_of_commutes hW hc huv, hc u v huv, sub_self]
  by_cases hm : ∃ i ∈ (F.atom j).sup, i ∈ F.P
  · have hs := hfull j hm hc
    rw [Δ]
    congr 1 <;> apply (F.atom j).reads <;> intro i hi <;> simp [ev_apply, hs hi]
  · push Not at hm
    rw [F.Δ_zero_of_disjoint ag hm, sub_eq_zero]
    apply (F.atom j).reads
    intro i hi
    exact ag i (hm i hi)

/-- **Point 08 + 09, operator form.** The full inverse is the base shell plus one-end shells plus
mixed shells (one connector `mixD`, two ordered connectors `mixBC`, `mixBE`). -/
theorem full_eq {W : Mat n σ} (hW : Local F.P W) (f : ℝ → ℝ) {L R : ℕ}
    (hfull : ∀ j, (∃ i ∈ (F.atom j).sup, i ∈ F.P) → ¬ Commutes (F.atom j) W →
      (F.atom j).sup ⊆ F.win L R) :
    F.full f W = F.base f W + ∑ l ∈ range L, ∑ j, F.oneL f W l j +
      ∑ r ∈ range R, ∑ j, F.oneR f W r j +
      ∑ l ∈ range L, ∑ r ∈ range R,
        (∑ j, F.mixD f W l r j + ∑ j, ∑ k, (F.mixBC f W l r j k + F.mixBE f W l r j k)) := by
  rw [F.full_eq_phi hW f hfull, telescope (F.phi f W) L R]
  simp only [phi_left, phi_right, phi_mixed, base]

/-! ### Under the bare buffer invariant, only connectors index shells -/

section conn
variable {pos : Set ι} {W : Mat n σ} (hW : Local F.P W) (h07 : F.BareBuffer pos W)
include hW h07

theorem oneL_eq_zero (f : ℝ → ℝ) (l : ℕ) {j : ι} (hj : j ∉ F.conn pos) : F.oneL f W l j = 0 := by
  ext u v
  by_contra hne
  obtain ⟨hs, hw⟩ := ofScalar_ne hne
  have he : F.eI j l 0 u v ≠ 0 := fun h0 => hs (by simp [h0])
  obtain ⟨-, hm, hc, hsub⟩ := F.eI_contrib hW hw he
  exact hj (F.mem_conn_of h07 hm hc hsub)

theorem oneR_eq_zero (f : ℝ → ℝ) (r : ℕ) {j : ι} (hj : j ∉ F.conn pos) : F.oneR f W r j = 0 := by
  ext u v
  by_contra hne
  obtain ⟨hs, hw⟩ := ofScalar_ne hne
  have he : F.bI j 0 r u v ≠ 0 := fun h0 => hs (by simp [h0])
  obtain ⟨-, hm, hc, hsub⟩ := F.bI_contrib hW hw he
  exact hj (F.mem_conn_of h07 hm hc hsub)

theorem mixD_eq_zero (f : ℝ → ℝ) (l r : ℕ) {j : ι} (hj : j ∉ F.conn pos) :
    F.mixD f W l r j = 0 := by
  ext u v
  by_contra hne
  obtain ⟨hs, hw⟩ := ofScalar_ne hne
  have he : F.dI j l r u v ≠ 0 := fun h0 => hs (by simp [h0])
  -- the mixed increment needs the left increment at `r` or at `r+1` to be nonzero
  have : F.eI j l r u v ≠ 0 ∨ F.cI j l r u v ≠ 0 := by
    by_contra hh
    push Not at hh
    apply he
    simp only [eI, cI] at hh
    simp only [dI]
    linarith [hh.1, hh.2]
  rcases this with h | h
  · obtain ⟨-, hm, hc, hsub⟩ := F.eI_contrib hW hw h
    exact hj (F.mem_conn_of h07 hm hc hsub)
  · obtain ⟨-, hm, hc, hsub⟩ := F.eI_contrib hW hw h
    exact hj (F.mem_conn_of h07 hm hc hsub)

theorem mixBC_eq_zero (f : ℝ → ℝ) (l r : ℕ) {j k : ι} (hjk : j ∉ F.conn pos ∨ k ∉ F.conn pos) :
    F.mixBC f W l r j k = 0 := by
  ext u v
  by_contra hne
  obtain ⟨hs, hw⟩ := ofScalar_ne hne
  have hb : F.bI j l r u v ≠ 0 := fun h0 => hs (by simp [h0])
  have hc' : F.cI k l r u v ≠ 0 := fun h0 => hs (by simp [h0])
  obtain ⟨-, hm, hc, hsub⟩ := F.bI_contrib hW hw hb
  obtain ⟨-, hm', hc'', hsub'⟩ := F.eI_contrib hW hw hc'
  rcases hjk with h | h
  · exact h (F.mem_conn_of h07 hm hc hsub)
  · exact h (F.mem_conn_of h07 hm' hc'' hsub')

theorem mixBE_eq_zero (f : ℝ → ℝ) (l r : ℕ) {j k : ι} (hjk : j ∉ F.conn pos ∨ k ∉ F.conn pos) :
    F.mixBE f W l r j k = 0 := by
  ext u v
  by_contra hne
  obtain ⟨hs, hw⟩ := ofScalar_ne hne
  have hb : F.bI j l r u v ≠ 0 := fun h0 => hs (by simp [h0])
  have he : F.eI k l r u v ≠ 0 := fun h0 => hs (by simp [h0])
  obtain ⟨-, hm, hc, hsub⟩ := F.bI_contrib hW hw hb
  obtain ⟨-, hm', hc'', hsub'⟩ := F.eI_contrib hW hw he
  rcases hjk with h | h
  · exact h (F.mem_conn_of h07 hm hc hsub)
  · exact h (F.mem_conn_of h07 hm' hc'' hsub')

/-- **Point 08–09 with 07.** The window need only contain the connectors, and every shell sum
runs over connectors (positive atoms meeting `P`): at most two of them index a shell. -/
theorem full_eq_conn (f : ℝ → ℝ) {L R : ℕ}
    (hfull : ∀ j ∈ F.conn pos, (F.atom j).sup ⊆ F.win L R) :
    F.full f W = F.base f W + ∑ l ∈ range L, ∑ j ∈ F.conn pos, F.oneL f W l j +
      ∑ r ∈ range R, ∑ j ∈ F.conn pos, F.oneR f W r j +
      ∑ l ∈ range L, ∑ r ∈ range R,
        (∑ j ∈ F.conn pos, F.mixD f W l r j +
          ∑ j ∈ F.conn pos, ∑ k ∈ F.conn pos, (F.mixBC f W l r j k + F.mixBE f W l r j k)) := by
  have hfull' : ∀ j, (∃ i ∈ (F.atom j).sup, i ∈ F.P) → ¬ Commutes (F.atom j) W →
      (F.atom j).sup ⊆ F.win L R := by
    intro j hm hc
    by_cases hs : (F.atom j).sup ⊆ F.P
    · exact hs.trans (F.P_sub L R)
    · exact hfull j (F.mem_conn_of h07 hm hc hs)
  rw [F.full_eq hW f hfull']
  have s₁ : ∀ l, ∑ j, F.oneL f W l j = ∑ j ∈ F.conn pos, F.oneL f W l j := fun l =>
    (sum_subset (subset_univ _) fun j _ hj => F.oneL_eq_zero hW h07 f l hj).symm
  have s₂ : ∀ r, ∑ j, F.oneR f W r j = ∑ j ∈ F.conn pos, F.oneR f W r j := fun r =>
    (sum_subset (subset_univ _) fun j _ hj => F.oneR_eq_zero hW h07 f r hj).symm
  have s₃ : ∀ l r, ∑ j, F.mixD f W l r j = ∑ j ∈ F.conn pos, F.mixD f W l r j := fun l r =>
    (sum_subset (subset_univ _) fun j _ hj => F.mixD_eq_zero hW h07 f l r hj).symm
  have s₄ : ∀ l r, ∑ j, ∑ k, (F.mixBC f W l r j k + F.mixBE f W l r j k) =
      ∑ j ∈ F.conn pos, ∑ k ∈ F.conn pos, (F.mixBC f W l r j k + F.mixBE f W l r j k) := by
    intro l r
    rw [← sum_subset (subset_univ (F.conn pos))]
    · apply sum_congr rfl
      intro j hj
      exact (sum_subset (subset_univ _) fun k _ hk => by
        rw [F.mixBC_eq_zero hW h07 f l r (Or.inr hk), F.mixBE_eq_zero hW h07 f l r (Or.inr hk),
          add_zero]).symm
    · intro j _ hj
      apply sum_eq_zero
      intro k _
      rw [F.mixBC_eq_zero hW h07 f l r (Or.inl hj), F.mixBE_eq_zero hW h07 f l r (Or.inl hj),
        add_zero]
  simp only [s₁, s₂, s₃, s₄]

end conn

/-! ### Support of a shell -/

theorem phi_local {W : Mat n σ} (hW : Local F.P W) (f : ℝ → ℝ) (l r : ℕ) :
    Local (F.win l r) (F.phi f W l r) :=
  (hW.mono (F.P_sub l r)).scalar _ fun u v w _ => by simp only [F.gap_splice subset_rfl]

theorem oneL_win {W : Mat n σ} (hW : Local F.P W) (f : ℝ → ℝ) (l : ℕ) (j : ι) :
    Local (F.win (l+1) 0) (F.oneL f W l j) := by
  have h₀ : F.win l 0 ⊆ F.win (l+1) 0 := F.win_mono (by omega) le_rfl
  exact (hW.mono (F.P_sub (l+1) 0)).scalar _ fun u v w _ => by
    simp only [eI, F.Δ_splice h₀, F.Δ_splice subset_rfl, F.gap_splice h₀, F.gap_splice subset_rfl]

theorem oneR_win {W : Mat n σ} (hW : Local F.P W) (f : ℝ → ℝ) (r : ℕ) (j : ι) :
    Local (F.win 0 (r+1)) (F.oneR f W r j) := by
  have h₀ : F.win 0 r ⊆ F.win 0 (r+1) := F.win_mono le_rfl (by omega)
  exact (hW.mono (F.P_sub 0 (r+1))).scalar _ fun u v w _ => by
    simp only [bI, F.Δ_splice h₀, F.Δ_splice subset_rfl, F.gap_splice h₀, F.gap_splice subset_rfl]

section mixwin
variable {W : Mat n σ} (hW : Local F.P W) (f : ℝ → ℝ) (l r : ℕ)
include hW

theorem mixD_win (j : ι) : Local (F.win (l+1) (r+1)) (F.mixD f W l r j) := by
  have h₁ : F.win l r ⊆ F.win (l+1) (r+1) := F.win_mono (by omega) (by omega)
  have h₂ : F.win (l+1) r ⊆ F.win (l+1) (r+1) := F.win_mono le_rfl (by omega)
  have h₃ : F.win l (r+1) ⊆ F.win (l+1) (r+1) := F.win_mono (by omega) le_rfl
  exact (hW.mono (F.P_sub _ _)).scalar _ fun u v w _ => by
    simp only [dI, F.Δ_splice h₁, F.Δ_splice h₂, F.Δ_splice h₃, F.Δ_splice subset_rfl,
      F.gap_splice h₂, F.gap_splice subset_rfl]

theorem mixBC_win (j k : ι) : Local (F.win (l+1) (r+1)) (F.mixBC f W l r j k) := by
  have h₁ : F.win l r ⊆ F.win (l+1) (r+1) := F.win_mono (by omega) (by omega)
  have h₃ : F.win l (r+1) ⊆ F.win (l+1) (r+1) := F.win_mono (by omega) le_rfl
  exact (hW.mono (F.P_sub _ _)).scalar _ fun u v w _ => by
    simp only [bI, cI, eI, F.Δ_splice h₁, F.Δ_splice h₃, F.Δ_splice subset_rfl,
      F.gap_splice h₁, F.gap_splice h₃, F.gap_splice subset_rfl]

theorem mixBE_win (j k : ι) : Local (F.win (l+1) (r+1)) (F.mixBE f W l r j k) := by
  have h₁ : F.win l r ⊆ F.win (l+1) (r+1) := F.win_mono (by omega) (by omega)
  have h₂ : F.win (l+1) r ⊆ F.win (l+1) (r+1) := F.win_mono le_rfl (by omega)
  have h₃ : F.win l (r+1) ⊆ F.win (l+1) (r+1) := F.win_mono (by omega) le_rfl
  exact (hW.mono (F.P_sub _ _)).scalar _ fun u v w _ => by
    simp only [bI, eI, F.Δ_splice h₁, F.Δ_splice h₂, F.Δ_splice h₃,
      F.gap_splice h₁, F.gap_splice h₂, F.gap_splice subset_rfl]

end mixwin

/-! Geometry: an interval reaching from `P` to a new cell covers the window on that side. -/

theorem cover {S₁ S₂ : Finset (Fin n)} {l r : ℕ} (h₁ : IsIval S₁) (h₂ : IsIval S₂)
    (hl : ∃ a ∈ S₁, a.val + l + 1 = F.p) (hl' : ∃ b ∈ S₁, F.p ≤ b.val)
    (hr : ∃ c ∈ S₂, c.val = F.q + r + 1) (hr' : ∃ b ∈ S₂, b.val ≤ F.q) :
    F.win (l+1) (r+1) ⊆ F.P ∪ S₁ ∪ S₂ := by
  intro i hi
  rw [mem_win] at hi
  obtain ⟨a, ha, hal⟩ := hl
  obtain ⟨b, hb, hbP⟩ := hl'
  obtain ⟨c, hc, hcr⟩ := hr
  obtain ⟨b', hb', hbP'⟩ := hr'
  by_cases hp : i.val < F.p
  · exact mem_union_left _ (mem_union_right _
      (h₁ a b i ha hb (Fin.le_iff_val_le_val.mpr (by omega)) (Fin.le_iff_val_le_val.mpr (by omega))))
  by_cases hq : F.q < i.val
  · exact mem_union_right _
      (h₂ b' c i hb' hc (Fin.le_iff_val_le_val.mpr (by omega)) (Fin.le_iff_val_le_val.mpr (by omega)))
  exact mem_union_left _ (mem_union_left _ (F.mem_P.mpr (by omega)))

/-- An interval reading both new cells covers the whole new window. -/
theorem cover_both {S : Finset (Fin n)} {l r : ℕ} (h : IsIval S)
    (hl : ∃ a ∈ S, a.val + l + 1 = F.p) (hr : ∃ c ∈ S, c.val = F.q + r + 1) :
    F.win (l+1) (r+1) ⊆ S := by
  intro i hi
  rw [mem_win] at hi
  obtain ⟨a, ha, hal⟩ := hl
  obtain ⟨c, hc, hcr⟩ := hr
  exact h a c i ha hc (Fin.le_iff_val_le_val.mpr (by omega)) (Fin.le_iff_val_le_val.mpr (by omega))

theorem cover_left {S : Finset (Fin n)} {l : ℕ} (h : IsIval S)
    (hl : ∃ a ∈ S, a.val + l + 1 = F.p) (hm : ∃ b ∈ S, b ∈ F.P) :
    F.win (l+1) 0 ⊆ F.P ∪ S := by
  intro i hi
  rw [mem_win] at hi
  obtain ⟨a, ha, hal⟩ := hl
  obtain ⟨b, hb, hbP⟩ := hm
  rw [mem_P] at hbP
  by_cases hp : i.val < F.p
  · exact mem_union_right _
      (h a b i ha hb (Fin.le_iff_val_le_val.mpr (by omega)) (Fin.le_iff_val_le_val.mpr (by omega)))
  exact mem_union_left _ (F.mem_P.mpr (by omega))

theorem cover_right {S : Finset (Fin n)} {r : ℕ} (h : IsIval S)
    (hr : ∃ c ∈ S, c.val = F.q + r + 1) (hm : ∃ b ∈ S, b ∈ F.P) :
    F.win 0 (r+1) ⊆ F.P ∪ S := by
  intro i hi
  rw [mem_win] at hi
  obtain ⟨c, hc, hcr⟩ := hr
  obtain ⟨b, hb, hbP⟩ := hm
  rw [mem_P] at hbP
  by_cases hq : F.q < i.val
  · exact mem_union_right _
      (h b c i hb hc (Fin.le_iff_val_le_val.mpr (by omega)) (Fin.le_iff_val_le_val.mpr (by omega)))
  exact mem_union_left _ (F.mem_P.mpr (by omega))

/-! **Support of the shells (point 10, first sentence).** A shell indexed by connectors with
interval supports is local on the principal and those supports. -/

section support
variable {W : Mat n σ} (hW : Local F.P W) (f : ℝ → ℝ)
include hW

theorem oneL_local (l : ℕ) {j : ι} (hj : IsIval (F.atom j).sup) :
    Local (F.P ∪ (F.atom j).sup) (F.oneL f W l j) := by
  apply (F.oneL_win hW f l j).of_nonzero
  intro u v hne
  obtain ⟨hs, hw⟩ := ofScalar_ne hne
  have he : F.eI j l 0 u v ≠ 0 := fun h0 => hs (by simp [h0])
  obtain ⟨hl, hm, -, -⟩ := F.eI_contrib hW hw he
  exact F.cover_left hj hl hm

theorem oneR_local (r : ℕ) {j : ι} (hj : IsIval (F.atom j).sup) :
    Local (F.P ∪ (F.atom j).sup) (F.oneR f W r j) := by
  apply (F.oneR_win hW f r j).of_nonzero
  intro u v hne
  obtain ⟨hs, hw⟩ := ofScalar_ne hne
  have he : F.bI j 0 r u v ≠ 0 := fun h0 => hs (by simp [h0])
  obtain ⟨hr, hm, -, -⟩ := F.bI_contrib hW hw he
  exact F.cover_right hj hr hm

theorem mixD_local (l r : ℕ) {j : ι} (hj : IsIval (F.atom j).sup) :
    Local (F.P ∪ (F.atom j).sup) (F.mixD f W l r j) := by
  apply (F.mixD_win hW f l r j).of_nonzero
  intro u v hne
  obtain ⟨hs, hw⟩ := ofScalar_ne hne
  have he : F.dI j l r u v ≠ 0 := fun h0 => hs (by simp [h0])
  obtain ⟨hl, hr, -, -⟩ := F.dI_contrib hW hw he
  exact (F.cover_both hj hl hr).trans subset_union_right

theorem mixBC_local (l r : ℕ) {j k : ι} (hj : IsIval (F.atom j).sup) (hk : IsIval (F.atom k).sup) :
    Local (F.P ∪ (F.atom k).sup ∪ (F.atom j).sup) (F.mixBC f W l r j k) := by
  apply (F.mixBC_win hW f l r j k).of_nonzero
  intro u v hne
  obtain ⟨hs, hw⟩ := ofScalar_ne hne
  have hb : F.bI j l r u v ≠ 0 := fun h0 => hs (by simp [h0])
  have hc : F.eI k l (r+1) u v ≠ 0 := fun h0 => hs (by simp [cI, h0])
  obtain ⟨hr, ⟨b, hb', hbP⟩, -, -⟩ := F.bI_contrib hW hw hb
  obtain ⟨hl, ⟨b', hb'', hbP'⟩, -, -⟩ := F.eI_contrib hW hw hc
  exact F.cover hk hj hl ⟨b', hb'', (F.mem_P.mp hbP').1⟩ hr ⟨b, hb', (F.mem_P.mp hbP).2⟩

theorem mixBE_local (l r : ℕ) {j k : ι} (hj : IsIval (F.atom j).sup) (hk : IsIval (F.atom k).sup) :
    Local (F.P ∪ (F.atom k).sup ∪ (F.atom j).sup) (F.mixBE f W l r j k) := by
  apply (F.mixBE_win hW f l r j k).of_nonzero
  intro u v hne
  obtain ⟨hs, hw⟩ := ofScalar_ne hne
  have hb : F.bI j l r u v ≠ 0 := fun h0 => hs (by simp [h0])
  have he : F.eI k l r u v ≠ 0 := fun h0 => hs (by simp [h0])
  obtain ⟨hr, ⟨b, hb', hbP⟩, -, -⟩ := F.bI_contrib hW hw hb
  obtain ⟨hl, ⟨b', hb'', hbP'⟩, -, -⟩ := F.eI_contrib hW hw he
  exact F.cover hk hj hl ⟨b', hb'', (F.mem_P.mp hbP').1⟩ hr ⟨b, hb', (F.mem_P.mp hbP).2⟩

end support

end Frame

end PV
