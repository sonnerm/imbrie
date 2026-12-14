import imbrie.QRCLEdge

/-! # QRCLCpass · item 8 of the QRCL work order: `CpassFlip`

The pass `cpassC` from flip-invariant data: every item of `wstateZ` is a sum, scalar multiple, nested
commutator, product or `exp` of flip-invariant items (`QRCS.flipInv_*`). Log: `QR_CL_log.md`, Item 8. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRCL

open MBL ImbrieModel PX PX.FC

variable {L : ℕ}

section Cp
variable {z : Fin L} (P : PX.Params) {X : PX.State L} (π : I1WPass.Prim X) (lng : X.ord.idx → Prop)

theorem flipInv_listProd (l : List (Matrix.unitaryGroup (Config L) ℂ))
    (h : ∀ u ∈ l, QRCS.FlipInv z (u : Op L)) : QRCS.FlipInv z ((l.prod : Matrix.unitaryGroup (Config L) ℂ) : Op L) := by
  induction l with
  | nil => exact QRCS.flipInv_one z
  | cons a l ih =>
    rw [List.prod_cons, Submonoid.coe_mul]
    exact QRCS.flipInv_mul (h a (by simp)) (ih fun u hu => h u (by simp [hu]))

theorem flipInv_S (hX : FlipSt z X) : QRCS.FlipInv z ((X.S : Matrix.unitaryGroup (Config L) ℂ) : Op L) := by
  unfold PX.State.S BHComponents.gates
  apply flipInv_listProd
  intro u hu
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
  exact hX.gate j

theorem flipInv_D (hX : FlipSt z X) : QRCS.FlipInv z X.D :=
  QRCS.flipInv_sum _ _ fun j _ => hX.atom j

theorem flipInv_Ahat (hπ : PrimFlip z π) (i : X.ord.idx) (t : ShellIx X.aIdx) :
    QRCS.FlipInv z (I1WPass.Ahat P X π i t) :=
  QRCS.flipInv_smul _ (hπ.A i t)

theorem flipInv_Aghat (hπ : PrimFlip z π) (i : X.ord.idx) : QRCS.FlipInv z (I1WPass.Aghat P X π i) :=
  QRCS.flipInv_sum _ _ fun t _ => flipInv_Ahat P π hπ i t

theorem flipInv_AhatTot (hπ : PrimFlip z π) : QRCS.FlipInv z (Ahat_tot P X π lng) :=
  QRCS.flipInv_sum _ _ fun i _ => flipInv_Aghat P π hπ i

theorem flipInv_goff (hX : FlipSt z X) (hπ : PrimFlip z π) (i : X.ord.idx) :
    QRCS.FlipInv z (I1WPass.goff X π i) :=
  QRCS.flipInv_sub (hX.ord i) (hπ.gd i)

theorem flipInv_R (hX : FlipSt z X) (hπ : PrimFlip z π) (i : X.ord.idx) :
    QRCS.FlipInv z (R P X π lng i) := by
  unfold R
  split_ifs
  · exact hX.ord i
  · exact QRCS.flipInv_add (flipInv_goff π hX hπ i)
      (QRCS.flipInv_comm (flipInv_Aghat P π hπ i) (flipInv_D hX))

theorem flipInv_nest (hπ : PrimFlip z π) {m : ℕ} (F₀ : Op L) (hF : QRCS.FlipInv z F₀)
    (w : Fin m → AccIx P X π lng) : QRCS.FlipInv z (nest P X π lng F₀ w) := by
  unfold nest
  generalize List.ofFn w = l
  induction l generalizing F₀ with
  | nil => exact hF
  | cons a l ih =>
    exact ih _ (QRCS.flipInv_comm (flipInv_Ahat P π hπ _ _) hF)

theorem flipInv_sOp (hX : FlipSt z X) (hπ : PrimFlip z π) (s : Seed P X π lng) :
    QRCS.FlipInv z (sOp P X π lng s) := by
  unfold sOp
  split
  · exact hX.ord _
  · exact hπ.gd _
  · exact flipInv_goff π hX hπ _
  · exact flipInv_R P π lng hX hπ _
  · exact hX.ord _

theorem flipInv_wOp (hX : FlipSt z X) (hπ : PrimFlip z π) (w : Word P X π lng) :
    QRCS.FlipInv z (wOp P X π lng w) :=
  QRCS.flipInv_smul _ (flipInv_nest P π lng hπ _ (flipInv_sOp P π lng hX hπ _) _)

theorem flipInv_qOp (hX : FlipSt z X) (hπ : PrimFlip z π) (w : QWord P X π lng) :
    QRCS.FlipInv z (qOp P X π lng w) :=
  QRCS.flipInv_smul _ (flipInv_nest P π lng hπ _ (hX.pend _) _)

theorem flipInv_zOp (hX : FlipSt z X) (hπ : PrimFlip z π) (w : ZWord P X π lng) :
    QRCS.FlipInv z (zOp P X π lng w) :=
  QRCS.flipInv_smul _ (flipInv_nest P π lng hπ _ (flipInv_R P π lng hX hπ _) _)

theorem flipSt_wstateZ (hX : FlipSt z X) (hπ : PrimFlip z π) : FlipSt z (wstateZ P X π lng) where
  atom j := by
    rcases j with j | i
    · exact hX.atom j
    · exact hπ.gd _
  ord i := by
    rcases i with i | w
    · exact hX.ord _
    · exact flipInv_wOp P π lng hX hπ _
  pend q := by
    rcases q with ((q | i | w | w) | w)
    · exact hX.pend q
    · exact flipInv_R P π lng hX hπ _
    · exact flipInv_wOp P π lng hX hπ _
    · exact flipInv_qOp P π lng hX hπ _
    · exact flipInv_zOp P π lng hX hπ _
  gate c := hX.gate c
  U := by
    show QRCS.FlipInv z (NormedSpace.exp (gen P X π lng) * (X.U : Op L))
    refine QRCS.flipInv_mul (QRCS.flipInv_exp ?_) hX.U
    exact QRCS.flipInv_mul (QRCS.flipInv_mul (QRCS.flipInv_conjTranspose (flipInv_S hX))
      (flipInv_AhatTot P π lng hπ)) (flipInv_S hX)

end Cp

/-- **Item 8 (`CpassFlip`)**. -/
theorem cpassFlip : CpassFlip := by
  intro P L Y π lng z hX hπ
  exact flipSt_wstateZ P π lng hX hπ

end QRCL
