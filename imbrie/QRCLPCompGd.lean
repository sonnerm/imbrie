import imbrie.QRCLCpass

/-! # QRCLPCompGd · W1, the `gd` half of `CompPrimFlipS`

`splitT = S · TmapL(phys W) · S*` is flip-invariant at `z` from `FlipSt z X` alone (the hypotheses
`SInv`, `HermSt`, `FreeAt`, and "`z` in no core" are not needed for this half): `S` and the physical frame are
flip-invariant (`flipInv_S`), `pinch` is entrywise in `s_i = t_i`, `tau = localize` is flip-invariant for any
index set, `Tcore` uses `flipInv_adFun` with `K = tabSum` flip-invariant. Log: `QR_CL_log.md`, "CompPrimFlipS gd". -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QRCLP

open MBL QRCL

variable {L : ℕ} {z : Fin L}

theorem flipInv_pinchF (F : Finset (Fin L)) {A : Op L} (hA : QRCS.FlipInv z A) :
    QRCS.FlipInv z (I1FTens.pinch F A) := by
  intro s t
  rw [I1FTens.pinch_apply, I1FTens.pinch_apply, hA s t]
  have key : ∀ j, (QRCS.fz z s j = QRCS.fz z t j ↔ s j = t j) := by
    intro j
    by_cases h : j = z
    · subst h
      simp only [QRCS.fz, Pi.add_apply, Pi.single_eq_same]
      exact add_left_inj _
    · rw [QRCS.fz_ne z s h, QRCS.fz_ne z t h]
  simp only [key]

theorem flipInv_localize (S : Finset (Fin L)) {A : Op L} (hA : QRCS.FlipInv z A) :
    QRCS.FlipInv z (localize S A) := by
  intro s t
  have key : ∀ j, (QRCS.fz z s j = QRCS.fz z t j ↔ s j = t j) := by
    intro j
    by_cases h : j = z
    · subst h
      simp only [QRCS.fz, Pi.add_apply, Pi.single_eq_same]
      exact add_left_inj _
    · rw [QRCS.fz_ne z s h, QRCS.fz_ne z t h]
  unfold localize
  simp only [Matrix.of_apply, key]
  by_cases hz : z ∈ S
  · have hsp : ∀ u w : Config L, splice S (QRCS.fz z u) w = QRCS.fz z (splice S u w) := by
      intro u w
      funext j
      by_cases hj : j = z
      · subst hj; simp [splice, hz, QRCS.fz]
      · simp only [splice]
        by_cases hjS : j ∈ S
        · simp [hjS, QRCS.fz_ne z _ hj, splice]
        · simp [hjS, QRCS.fz_ne z _ hj, splice]
    have hA' : ∀ s t, A (QRCS.fz z s) (QRCS.fz z t) = A s t := hA
    simp only [hsp, hA']
  · have hsp : ∀ u w : Config L, splice S (QRCS.fz z u) w = splice S u w := by
      intro u w
      funext j
      by_cases hj : j = z
      · subst hj; simp [splice, hz]
      · simp only [splice]
        by_cases hjS : j ∈ S
        · simp [hjS, QRCS.fz_ne z _ hj]
        · simp [hjS]
    simp only [hsp]

theorem flipInv_phys {X : PX.State L} (hX : FlipSt z X) {A : Op L} (hA : QRCS.FlipInv z A) :
    QRCS.FlipInv z (I1OpPhys.phys X A) := by
  unfold I1OpPhys.phys
  have hS := flipInv_S hX
  rw [Matrix.star_eq_conjTranspose]
  exact QRCS.flipInv_mul (QRCS.flipInv_mul (QRCS.flipInv_conjTranspose hS) hA) hS

theorem flipInv_tabSum {X : PX.State L} (hX : FlipSt z X) (K : Finset (Fin L)) :
    QRCS.FlipInv z (I1TCover.tabSum X K) :=
  QRCS.flipInv_sum _ _ fun j _ => flipInv_phys hX (hX.atom j)

theorem flipInv_Tcore {X : PX.State L} (hX : FlipSt z X) (par : I1FRun.Params)
    (gt : PP.Iv → ℝ × ℝ) (Pc : PP.Core) {W : Op L} (hW : QRCS.FlipInv z W) :
    QRCS.FlipInv z (I1FRun.Tcore par (I1TCover.coreOfReg X gt Pc) W) := by
  unfold I1FRun.Tcore
  refine QRCS.flipInv_add (QRCS.flipInv_smul _ ?_) (QRCS.flipInv_smul _ ?_)
  · exact flipInv_adFun _ (flipInv_tabSum hX _) hW
  · exact flipInv_localize _ hW

theorem flipInv_Tlist {X : PX.State L} (hX : FlipSt z X) (par : I1FRun.Params) (gt : PP.Iv → ℝ × ℝ)
    (l : List PP.Core) {W : Op L} (hW : QRCS.FlipInv z W) :
    QRCS.FlipInv z (I1FRun.Tlist par (l.map (I1TCover.coreOfReg X gt)) W) := by
  induction l generalizing W with
  | nil => exact hW
  | cons a l ih => exact ih (flipInv_Tcore hX par gt a hW)

theorem flipInv_gd (par : I1FRun.Params) (P : PX.Params) (L : ℕ) (Fr : PP.Reg) (gt : PP.Iv → ℝ × ℝ)
    (X : PX.State L) (z : Fin L) (hX : FlipSt z X) (i : X.ord.idx) :
    QRCS.FlipInv z ((I1WTRun.compPrimT par P Fr gt X).gd i) := by
  show QRCS.FlipInv z (I1WTRun.splitT par X Fr gt (X.ord.entry i).op)
  unfold I1WTRun.splitT I1TCover.TmapL I1TCover.coreList
  have hS := flipInv_S hX
  rw [Matrix.star_eq_conjTranspose]
  refine QRCS.flipInv_mul (QRCS.flipInv_mul hS ?_) (QRCS.flipInv_conjTranspose hS)
  exact flipInv_Tlist hX par gt _ (flipInv_pinchF _ (flipInv_phys hX (hX.ord i)))

end QRCLP
