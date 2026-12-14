import imbrie.PXWeak
import imbrie.ADReferenceAssign

/-! # QRCSEdge · EdgeReads at clocks `≥ 1`: the algebra behind it (truth check QRCS, 2026-12-09)

Log: `QR_CS_log.md` §1.

`QRCov.EdgeReadsPos` asks every non-table atom of the local run to act trivially at every decoupled
free site `z`. The earlier paper argument ("everything visiting `z` is `0`") is not literally right
after clock 0: the pending stock of the start contains the transverse letter `X_z` itself
(`QUSup.pend_dec`), whose residual is not `0`, and words seeded by it flip `z`. What is true is weaker
and enough: at a decoupled `z` (no field, both bonds `0`, transverse field `1`) every operator the run
builds COMMUTES WITH `X_z` (it lies in `M(rest) ⊗ span{1, X_z}`), and the diagonal part (pinch) of such
an operator acts trivially at `z`. Positive atoms are pinches, bare atoms at `z` are `0`, tables live on
committed cells (which a free `z` is not in).

This file proves the algebraic layer, independent of the run:

* `FlipInv z A`: `A (s + e_z) (t + e_z) = A s t` (`e_z = Pi.single z 1`);
  `flipInv_iff_commute`: it is `Commute (siteOp z σˣ) A`.
* Closure: `zero`, `one`, `add`, `neg`, `sub`, `smul`, `mul`, `sum`, `conjTranspose`, `pow`, **`exp`**,
  `comm`, `antisym`, conjugation (`conj`); the entrywise product with a flip-invariant scalar
  (`flipInv_entrywise`, hence **`flipInv_schur`**: a Schur multiplier `f(e_s − e_t)` with energies that do
  not see `z`, i.e. W4's `f_δ(ad D)` when `D` acts trivially at `z`, `energy_flip_of_supp`).
* **`supp_pinch_of_flipInv`**: if `A` is flip-invariant at every `z ∈ Z`, then `pinch A` is supported on
  `Zᶜ`. `flipInv_of_supp`: an operator supported off `z` is flip-invariant at `z` (gates of other cells,
  bare atoms, tables).

What is NOT here: the run invariant itself (every record, shell, pending record and frame factor of the
local completed run is flip-invariant at every decoupled free site), i.e. the induction through
`compPrimT`/`splitT`/`stepData`. See the log. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Matrix

namespace QRCS

open MBL

variable {L : ℕ}

/-- The configuration with site `z` flipped. -/
abbrev fz (z : Fin L) (s : Config L) : Config L := s + (Pi.single z 1 : Config L)

theorem fz_fz (z : Fin L) (s : Config L) : fz z (fz z s) = s := by
  funext i
  by_cases h : i = z
  · subst h
    simp only [fz, Pi.add_apply, Pi.single_eq_same]
    generalize s i = a
    fin_cases a <;> rfl
  · simp [fz, Pi.single_eq_of_ne h]

theorem fz_ne (z : Fin L) (s : Config L) {i : Fin L} (h : i ≠ z) : fz z s i = s i := by
  simp [fz, Pi.single_eq_of_ne h]

theorem fz_self (z : Fin L) (s : Config L) : fz z s z ≠ s z := by
  simp only [fz, Pi.add_apply, Pi.single_eq_same]
  generalize s z = a
  fin_cases a <;> decide

/-- `fz z` as a permutation of configurations. -/
def fzEquiv (z : Fin L) : Config L ≃ Config L where
  toFun := fz z
  invFun := fz z
  left_inv := fz_fz z
  right_inv := fz_fz z

/-- **Flip invariance at `z`**: `A` commutes with `X_z` (see `flipInv_iff_commute`). -/
def FlipInv (z : Fin L) (A : Op L) : Prop := ∀ s t, A (fz z s) (fz z t) = A s t

section Closure
variable {z : Fin L} {A B : Op L}

theorem flipInv_zero (z : Fin L) : FlipInv z (0 : Op L) := fun _ _ => rfl

theorem flipInv_one (z : Fin L) : FlipInv z (1 : Op L) := by
  intro s t
  simp only [one_apply]
  by_cases h : s = t
  · subst h; simp
  · have : fz z s ≠ fz z t := fun e => h (by rw [← fz_fz z s, e, fz_fz])
    simp [h, this]

theorem flipInv_add (hA : FlipInv z A) (hB : FlipInv z B) : FlipInv z (A + B) := by
  intro s t; simp [hA s t, hB s t]

theorem flipInv_neg (hA : FlipInv z A) : FlipInv z (-A) := by
  intro s t; simp [hA s t]

theorem flipInv_sub (hA : FlipInv z A) (hB : FlipInv z B) : FlipInv z (A - B) := by
  intro s t; simp [hA s t, hB s t]

theorem flipInv_smul (c : ℂ) (hA : FlipInv z A) : FlipInv z (c • A) := by
  intro s t; simp [hA s t]

theorem flipInv_mul (hA : FlipInv z A) (hB : FlipInv z B) : FlipInv z (A * B) := by
  intro s t
  simp only [mul_apply]
  rw [← (fzEquiv z).sum_comp]
  refine Finset.sum_congr rfl fun u _ => ?_
  show A (fz z s) (fz z u) * B (fz z u) (fz z t) = _
  rw [hA, hB]

theorem flipInv_sum {ι : Type*} (S : Finset ι) (F : ι → Op L) (h : ∀ i ∈ S, FlipInv z (F i)) :
    FlipInv z (∑ i ∈ S, F i) := by
  intro s t
  simp only [Matrix.sum_apply]
  exact Finset.sum_congr rfl fun i hi => h i hi s t

theorem flipInv_conjTranspose (hA : FlipInv z A) : FlipInv z Aᴴ := by
  intro s t; simp [conjTranspose_apply, hA t s]

theorem flipInv_pow (hA : FlipInv z A) (n : ℕ) : FlipInv z (A ^ n) := by
  induction n with
  | zero => simpa using flipInv_one z
  | succ n ih => rw [pow_succ]; exact flipInv_mul ih hA

/-- The commutator `[A, B]` of PX (`PX.comm`). -/
theorem flipInv_comm (hA : FlipInv z A) (hB : FlipInv z B) : FlipInv z (PX.comm A B) :=
  flipInv_sub (flipInv_mul hA hB) (flipInv_mul hB hA)

/-- W5's antisymmetrization `(X − X*)/2` (`PX.antisym`). -/
theorem flipInv_antisym (hA : FlipInv z A) : FlipInv z (PX.antisym A) :=
  flipInv_smul _ (flipInv_sub hA (flipInv_conjTranspose hA))

/-- Conjugation by a flip-invariant operator. -/
theorem flipInv_conj {U : Op L} (hU : FlipInv z U) (hA : FlipInv z A) :
    FlipInv z (U * A * Uᴴ) :=
  flipInv_mul (flipInv_mul hU hA) (flipInv_conjTranspose hU)

/-- **Entrywise product with a flip-invariant scalar** (the form of W4's Schur multiplier and of PV's
`ofScalar` shells after `pull`). -/
theorem flipInv_entrywise (c : Config L → Config L → ℂ) (hc : ∀ s t, c (fz z s) (fz z t) = c s t)
    (hA : FlipInv z A) : FlipInv z (Matrix.of fun s t => c s t * A s t) := by
  intro s t; simp [hc s t, hA s t]

/-- **W4: a Schur multiplier with energies that do not see `z`** preserves flip invariance. -/
theorem flipInv_schur (f : ℝ → ℂ) (e : Config L → ℝ) (he : ∀ s, e (fz z s) = e s)
    (hA : FlipInv z A) : FlipInv z (ImbrieModel.AHMultiplier.schur f e A) := by
  intro s t
  show f (e (fz z s) - e (fz z t)) * A (fz z s) (fz z t) = f (e s - e t) * A s t
  rw [he, he, hA]

/-- A diagonal operator that does not see `z` is flip-invariant at `z`. -/
theorem flipInv_diagonal (d : Config L → ℂ) (hd : ∀ s, d (fz z s) = d s) :
    FlipInv z (diagonal d) := by
  intro s t
  by_cases h : s = t
  · subst h; simp [hd]
  · have : fz z s ≠ fz z t := fun e => h (by rw [← fz_fz z s, e, fz_fz])
    simp [diagonal_apply_ne _ h, diagonal_apply_ne _ this]

/-- The pinch of a flip-invariant operator is flip-invariant. -/
theorem flipInv_pinch (hA : FlipInv z A) : FlipInv z (PX.pinch A) :=
  flipInv_diagonal _ fun s => hA s s

end Closure

/-! ## Flip invariance is commutation with `X_z` -/

/-- The Pauli `σˣ`. -/
def sx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

theorem sx_apply (a b : Fin 2) : sx a b = if a = b then 0 else 1 := by
  fin_cases a <;> fin_cases b <;> rfl

theorem siteOp_sx_mul (z : Fin L) (A : Op L) (s t : Config L) :
    (siteOp z sx * A) s t = A (fz z s) t := by
  rw [MFI.siteOp_mul_apply]
  have hupd : ∀ b : Fin 2, b ≠ s z → Function.update s z b = fz z s := by
    intro b hb
    funext i
    by_cases h : i = z
    · subst h
      simp only [Function.update_self, fz, Pi.add_apply, Pi.single_eq_same]
      revert hb
      generalize s i = a
      fin_cases a <;> fin_cases b <;> simp
    · rw [Function.update_of_ne h, fz_ne z s h]
  rw [Fin.sum_univ_two]
  generalize hs : s z = a
  fin_cases a
  · simp only [Fin.zero_eta, Fin.isValue, sx_apply, ↓reduceIte, zero_mul, zero_add,
      show ((0 : Fin 2) = 1) = False from by decide, one_mul]
    rw [hupd 1 (by rw [hs]; decide)]
  · simp only [Fin.mk_one, Fin.isValue, sx_apply, show ((1 : Fin 2) = 0) = False from by decide,
      ↓reduceIte, one_mul, add_zero, zero_mul]
    rw [hupd 0 (by rw [hs]; decide)]

theorem mul_siteOp_sx (z : Fin L) (A : Op L) (s t : Config L) :
    (A * siteOp z sx) s t = A s (fz z t) := by
  rw [MFI.mul_siteOp_apply]
  have hupd : ∀ b : Fin 2, b ≠ t z → Function.update t z b = fz z t := by
    intro b hb
    funext i
    by_cases h : i = z
    · subst h
      simp only [Function.update_self, fz, Pi.add_apply, Pi.single_eq_same]
      revert hb
      generalize t i = a
      fin_cases a <;> fin_cases b <;> simp
    · rw [Function.update_of_ne h, fz_ne z t h]
  rw [Fin.sum_univ_two]
  generalize ht : t z = a
  fin_cases a
  · simp only [Fin.zero_eta, Fin.isValue, sx_apply, ↓reduceIte, mul_zero, zero_add,
      show ((1 : Fin 2) = 0) = False from by decide, mul_one]
    rw [hupd 1 (by rw [ht]; decide)]
  · simp only [Fin.mk_one, Fin.isValue, sx_apply, show ((0 : Fin 2) = 1) = False from by decide,
      ↓reduceIte, mul_one, mul_zero, add_zero]
    rw [hupd 0 (by rw [ht]; decide)]

/-- **`FlipInv z A ↔ [X_z, A] = 0`.** -/
theorem flipInv_iff_commute (z : Fin L) (A : Op L) : FlipInv z A ↔ Commute (siteOp z sx) A := by
  constructor
  · intro h
    ext s t
    rw [siteOp_sx_mul, mul_siteOp_sx, ← h (fz z s) t, fz_fz]
  · intro h s t
    have := congrFun (congrFun h.eq s) (fz z t)
    rw [siteOp_sx_mul, mul_siteOp_sx, fz_fz] at this
    exact this

/-- **Exponentials** (the frame factors `e^{G}` and `e^{Â}`) preserve flip invariance. -/
theorem flipInv_exp {z : Fin L} {A : Op L} (hA : FlipInv z A) : FlipInv z (NormedSpace.exp A) := by
  rw [flipInv_iff_commute] at hA ⊢
  exact hA.exp_right

/-- An operator acting trivially at `z` is flip-invariant there. -/
theorem flipInv_of_supp {S : Finset (Fin L)} {A : Op L} (h : MFI.SupportedOn S A) {z : Fin L}
    (hz : z ∉ S) : FlipInv z A :=
  (flipInv_iff_commute z A).2 (h z hz sx)

/-! ## The pinch of a flip-invariant operator acts trivially at `z` -/

/-- **Key lemma.** If `A` is flip-invariant at every site of `Z`, its diagonal part `pinch A` is
supported on `Zᶜ`. -/
theorem supp_pinch_of_flipInv (Z : Finset (Fin L)) {A : Op L} (h : ∀ z ∈ Z, FlipInv z A) :
    MFI.SupportedOn Zᶜ (PX.pinch A) := by
  unfold PX.pinch
  apply ImbrieModel.RegularStage.ReferenceAssign.diagonal_supported_reads
  -- induction on the set of sites where `s` and `t` differ
  suffices H : ∀ (n : ℕ) (s t : Config L),
      (Finset.univ.filter fun i => s i ≠ t i).card = n → (∀ i ∈ Zᶜ, s i = t i) → A s s = A t t by
    intro s t hst
    exact H _ s t rfl hst
  intro n
  induction n with
  | zero =>
    intro s t hc _
    have : s = t := by
      funext i
      by_contra hi
      have : i ∈ Finset.univ.filter fun i => s i ≠ t i := by simp [hi]
      rw [Finset.card_eq_zero] at hc
      simp [hc] at this
    rw [this]
  | succ n ih =>
    intro s t hc hst
    obtain ⟨z, hz⟩ : (Finset.univ.filter fun i => s i ≠ t i).Nonempty := by
      rw [← Finset.card_pos, hc]; omega
    have hzne : s z ≠ t z := (Finset.mem_filter.1 hz).2
    have hzZ : z ∈ Z := by
      by_contra hn
      exact hzne (hst z (by simpa using hn))
    -- flip `z` in `s`: one fewer difference
    have hfz : fz z s z = t z := by
      have h1 := fz_self z s
      revert h1 hzne
      generalize s z = a
      generalize t z = b
      generalize fz z s z = c
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp
    have hsub : (Finset.univ.filter fun i => fz z s i ≠ t i) =
        (Finset.univ.filter fun i => s i ≠ t i).erase z := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hi : i = z
      · subst hi; simp [hfz]
      · simp [hi, fz_ne z s hi]
    have hc' : (Finset.univ.filter fun i => fz z s i ≠ t i).card = n := by
      rw [hsub, Finset.card_erase_of_mem hz, hc]; rfl
    have hst' : ∀ i ∈ Zᶜ, fz z s i = t i := by
      intro i hi
      have hiz : i ≠ z := fun e => by simp [e, hzZ] at hi
      rw [fz_ne z s hiz]
      exact hst i hi
    rw [← ih _ t hc' hst']
    exact (h z hzZ s s).symm

/-- A diagonal energy function read off an operator acting trivially at `z` does not see `z`
(the hypothesis of `flipInv_schur` for `e = Re D s s`). -/
theorem energy_flip_of_supp {S : Finset (Fin L)} {D : Op L} (h : MFI.SupportedOn S D) {z : Fin L}
    (hz : z ∉ S) (s : Config L) : D (fz z s) (fz z s) = D s s :=
  (flipInv_of_supp h hz) s s

/-- **Single-site corollary**: the pinch of an operator commuting with `X_z` acts trivially at `z`. -/
theorem supp_pinch_single {z : Fin L} {A : Op L} (h : FlipInv z A) :
    MFI.SupportedOn ({z} : Finset (Fin L))ᶜ (PX.pinch A) :=
  supp_pinch_of_flipInv {z} fun y hy => by rw [Finset.mem_singleton.1 hy]; exact h

/-- **Non-vacuity / sharpness.** `X_z` itself is flip-invariant, acts nontrivially at `z`, and its
pinch is `0`: flip invariance does NOT give support off `z` for records (only for their diagonal parts),
which is why EdgeReads is a statement about positive atoms and not about the ledger. -/
theorem sx_flipInv (z : Fin L) : FlipInv z (siteOp z sx) :=
  (flipInv_iff_commute z _).2 (Commute.refl _)

theorem pinch_sx (z : Fin L) : PX.pinch (siteOp z sx) = 0 := by
  ext s t
  simp only [PX.pinch, diagonal_apply, siteOp, Matrix.of_apply, Matrix.zero_apply]
  split_ifs <;> simp [sx_apply]

end QRCS
