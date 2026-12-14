import imbrie.ext.bounded_mbl.Stage
import imbrie.ext.properties.light_cone.Local

/-!
# Exact diagonalization confined to a window

Compress to one copy of the window, diagonalize within each spectator sector,
and use the same basis for every configuration outside the window.
-/

open MBL Matrix MBL.Imbrie
noncomputable section
namespace BoundedMBL

variable {L : ℕ}

private abbrev Spins (W : Finset (Fin L)) := {j // j ∈ W} → Fin 2

private def splitWindow (W : Finset (Fin L)) :
    Config L ≃ Spins W × ({j // j ∉ W} → Fin 2) :=
  Equiv.piEquivPiSubtypeProd (fun j => j ∈ W) (fun _ => Fin 2)

private def extendWindow (W : Finset (Fin L)) (A : Matrix (Spins W) (Spins W) ℂ) : Op L :=
  (blockDiagonal (fun _ => A)).submatrix (splitWindow W) (splitWindow W)

private theorem extend_apply (W : Finset (Fin L)) (A : Matrix (Spins W) (Spins W) ℂ)
    (s t : Config L) : extendWindow W A s t =
      if ∀ j, j ∉ W → s j = t j then A (fun j => s j) (fun j => t j) else 0 := by
  have h : (splitWindow W s).2 = (splitWindow W t).2 ↔ ∀ j, j ∉ W → s j = t j :=
    ⟨fun e j hj => congrFun e ⟨j, hj⟩, fun e => funext fun j => e j j.2⟩
  simp only [extendWindow, submatrix_apply, blockDiagonal_apply, h]
  rfl

private theorem extend_fixed (W : Finset (Fin L)) (A : Matrix (Spins W) (Spins W) ℂ) :
    localize W (extendWindow W A) = extendWindow W A := by
  ext s t
  by_cases h : ∀ j, j ∉ W → s j = t j
  · have hin (x w : Config L) : (fun j : {j // j ∈ W} => splice W x w j) = fun j : {j // j ∈ W} => x j := by
      funext j
      simp [splice, j.2]
    have hout (w : Config L) : ∀ j, j ∉ W → splice W s w j = splice W t w j := by
      intro j hj
      simp [splice, hj]
    simp only [localize, of_apply, extend_apply, eq_true h, fun w => eq_true (hout w), hin, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    push_cast
    rw [← mul_pow, inv_mul_cancel₀ (two_ne_zero), one_pow, one_mul]
  · simp [localize, extend_apply, h]

private theorem extend_mul (W : Finset (Fin L)) (A B : Matrix (Spins W) (Spins W) ℂ) :
    extendWindow W A * extendWindow W B = extendWindow W (A * B) := by
  simp only [extendWindow, submatrix_mul_equiv, ← blockDiagonal_mul]

private theorem extend_star (W : Finset (Fin L)) (A : Matrix (Spins W) (Spins W) ℂ) :
    star (extendWindow W A) = extendWindow W (star A) := by
  simp only [extendWindow, star_eq_conjTranspose, conjTranspose_submatrix, blockDiagonal_conjTranspose]

private theorem extend_one (W : Finset (Fin L)) : extendWindow W 1 = 1 := by
  unfold extendWindow
  change (blockDiagonal (1 : ({j // j ∉ W} → Fin 2) → Matrix (Spins W) (Spins W) ℂ)).submatrix _ _ = _
  rw [blockDiagonal_one, submatrix_one_equiv]

/-- The matrix unit between two distinct window patterns acts identically on
each exterior spectator sector. -/
theorem exists_window_transition (W : Finset (Fin L)) {s t : Config L} (hne : s ≠ t)
    (out : ∀ j ∉ W, s j = t j) :
    ∃ X : Op L, MFI.SupportedOn W X ∧ X*X=0 ∧ X ≠ 0 ∧
      ∀ u v, X u v ≠ 0 → (∀ j ∈ W, u j = s j) ∧ (∀ j ∈ W, v j = t j) ∧
        (∀ j ∉ W, u j = v j) := by
  classical
  let a : Spins W := fun j => s j
  let b : Spins W := fun j => t j
  have ba : b ≠ a := by
    intro h
    apply hne
    funext j
    by_cases hj : j ∈ W
    · exact (congrFun h ⟨j,hj⟩).symm
    · exact out j hj
  let A := Matrix.single a b (1 : ℂ)
  refine ⟨extendWindow W A,?_,?_,?_,?_⟩
  · rw [← extend_fixed W A]
    exact MFI.supportedOn_localize _ _
  · rw [extend_mul,show A*A=0 from Matrix.single_mul_single_of_ne _ _ _ _ ba _]
    ext u v
    simp [extend_apply]
  · intro h
    have z := congrFun (congrFun h s) t
    rw [extend_apply,ite_eq_left out] at z
    exact one_ne_zero (by simpa only [A,a,b,Matrix.single_apply_same,Matrix.zero_apply] using z)
  · intro u v huv
    rw [extend_apply] at huv
    split_ifs at huv with h
    · have mem : a = (fun j : {j // j ∈ W} => u j) ∧ b = (fun j : {j // j ∈ W} => v j) :=
        by_contra fun hn => huv (Matrix.single_apply_of_ne _ _ _ _ _ hn)
      exact ⟨fun j hj => (congrFun mem.1 ⟨j,hj⟩).symm,
        fun j hj => (congrFun mem.2 ⟨j,hj⟩).symm,h⟩
    · exact (huv rfl).elim

/-- A Hermitian window operator with a prescribed flip set has a diagonalizer with the
same support and flip constraints, while preserving a label of the window spins. -/
theorem exists_controlled_sector_diagonalizer {F W : Finset (Fin L)} {A : Op L}
    {κ : Type*} [DecidableEq κ] (q : ({j // j ∈ W} → Fin 2) → κ)
    (hA : ControlledOn F W A) (hH : A.IsHermitian)
    (hq : ∀ s t : Config L, q (fun j => s j) ≠ q (fun j => t j) → A s t = 0) :
    ∃ S : unitaryGroup (Config L) ℂ, ControlledOn F W (S : Op L) ∧
      ((S : Op L) * A * star (S : Op L)).IsDiag ∧
      (∀ s t : Config L, q (fun j => s j) ≠ q (fun j => t j) → (S : Op L) s t = 0) := by
  classical
  let φ := splitWindow W
  let embed (s : Spins W) := φ.symm (s, 0)
  let B := A.submatrix embed embed
  have hfix := WeakLink.localize_eq_of_commute A W fun j hj Q => (hA.support j hj Q).symm
  have hin (s : Spins W) (j : {j // j ∈ W}) : embed s j = s j :=
    congrFun (congrArg Prod.fst (φ.apply_symm_apply (s, 0))) j
  have hout (s : Spins W) (j : {j // j ∉ W}) : embed s j = 0 :=
    congrFun (congrArg Prod.snd (φ.apply_symm_apply (s, 0))) j
  have hext : A = extendWindow W B := by
    ext s t
    rw [extend_apply]
    split_ifs with h
    · exact fixed_apply_congr hfix (fun j hj => (hin (fun x => s x) ⟨j,hj⟩).symm)
        (fun j hj => (hin (fun x => t x) ⟨j,hj⟩).symm) h
        (fun j hj => (hout _ ⟨j,hj⟩).trans (hout _ ⟨j,hj⟩).symm)
    · push Not at h
      obtain ⟨j, hj, hst⟩ := h
      exact fixed_apply_eq_zero hfix hj hst
  let spectators (s : Spins W) := fun j : {j : {j // j ∈ W} // j.val ∉ F} => s j
  let rawLabel (s : Spins W) := (spectators s, q s)
  let label (s : Spins W) : ↥(Finset.univ.image rawLabel) :=
    ⟨rawLabel s,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have restricted (s : Spins W) : (fun j : {j // j ∈ W} => embed s j) = s := funext (hin s)
  obtain ⟨V, ⟨d, hd⟩, hV⟩ := HeavyTail.exists_ctrl_diag B (hH.submatrix embed) label (by
    intro s t ne
    by_cases same : spectators s = spectators t
    · apply hq
      rw [restricted,restricted]
      exact fun e => ne (Subtype.ext (Prod.ext same e))
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp same
      exact hA.flips _ _ ⟨j.val.val, j.2, by rwa [hin, hin]⟩)
  let S : unitaryGroup (Config L) ℂ := ⟨extendWindow W (V : Matrix _ _ ℂ), by
    have hv : (V : Matrix (Spins W) (Spins W) ℂ) * star (V : Matrix (Spins W) (Spins W) ℂ) = 1 :=
      Unitary.coe_mul_star_self V
    rw [mem_unitaryGroup_iff, extend_star, extend_mul, hv, extend_one]⟩
  refine ⟨S, ⟨?_, ?_⟩, ?_,?_⟩
  · rintro s t ⟨j, hj, hst⟩
    change extendWindow W _ s t = 0
    rw [extend_apply]
    split_ifs with h
    · by_cases hjW : j ∈ W
      · exact hV _ _ fun he => hst (congrFun (congrArg Prod.fst (congrArg Subtype.val he)) ⟨⟨j, hjW⟩, hj⟩)
      · exact (hst (h j hjW)).elim
    · rfl
  · change MFI.SupportedOn W (extendWindow W (V : Matrix (Spins W) (Spins W) ℂ))
    rw [← extend_fixed W (V : Matrix (Spins W) (Spins W) ℂ)]
    exact MFI.supportedOn_localize _ _
  · change (extendWindow W _ * A * star (extendWindow W _)).IsDiag
    rw [hext, extend_star, extend_mul, extend_mul, hd]
    intro s t hst
    rw [extend_apply]
    split_ifs with h
    · apply diagonal_apply_ne
      intro e
      apply hst
      funext j
      by_cases hj : j ∈ W
      · exact congrFun e ⟨j,hj⟩
      · exact h j hj
    · rfl

  · intro s t ne
    change extendWindow W _ s t = 0
    rw [extend_apply]
    split_ifs
    · exact hV _ _ fun he => ne (congrArg Prod.snd (congrArg Subtype.val he))
    · rfl

/-- A Hermitian window operator admits a diagonalizer with the same support and flip set. -/
theorem exists_controlled_diagonalizer {F W : Finset (Fin L)} {A : Op L}
    (hA : ControlledOn F W A) (hH : A.IsHermitian) :
    ∃ S : unitaryGroup (Config L) ℂ, ControlledOn F W (S : Op L) ∧
      ((S : Op L) * A * star (S : Op L)).IsDiag := by
  obtain ⟨S,ctrl,diag,_⟩ := exists_controlled_sector_diagonalizer (fun _ => ()) hA hH
    (fun _ _ ne => (ne rfl).elim)
  exact ⟨S,ctrl,diag⟩

end BoundedMBL
