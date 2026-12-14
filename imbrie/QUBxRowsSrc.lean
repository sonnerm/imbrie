import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QUBxTree

/-! # QUBxRowsSrc · booking-in-context and reach-padding helpers

Geometry and run helpers shared by row-window and pivot-box arguments:
* `WinIn`: a window lies in the hull of a booking;
* `mem_ivOf`, `mem_ctxG_of_book`: the principal's booking lies in `ctxG`;
* `St_clock`, `Qu_key`, `pad_le_reach`: PX clock `j + 1`, residual box `Qu (key ...)`, and
  RS (X8) reach dominating earlier birth-box padding. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RS PX.RP QPRun QPT2Cover QUBxTree

namespace QUBxRowsSrc

/-- A window lies in the hull of a booking (sites as natural numbers). -/
def WinIn (I : PP.Iv) (B : Finset ℕ) : Prop :=
  ∃ a ∈ B, ∃ b ∈ B, (a : ℤ) ≤ I.lo ∧ I.hi ≤ (b : ℤ)

/-! ## The principal's booking lies in its context -/

theorem mem_ivOf {L : ℕ} {S : Finset (Fin L)} {x : Fin L} (hx : x ∈ S) :
    (ivOf S).lo ≤ (x : ℤ) ∧ (x : ℤ) ≤ (ivOf S).hi := by
  have hS : S.Nonempty := ⟨x, hx⟩
  have h1 : (S.min' hS : ℕ) ≤ (x : ℕ) := Fin.le_iff_val_le_val.mp (S.min'_le x hx)
  have h2 : (x : ℕ) ≤ (S.max' hS : ℕ) := Fin.le_iff_val_le_val.mp (S.le_max' x hx)
  unfold ivOf
  simp only [hS, ↓reduceDIte]
  exact ⟨(Nat.cast_le (α := ℤ)).mpr h1, (Nat.cast_le (α := ℤ)).mpr h2⟩

/-- **A site of the principal's booking lies in its context** (`ctxG` is the cell preimage of the
collar of `I(Σ_g)`). -/
theorem mem_ctxG_of_book {L : ℕ} (P : Params) (R : PP.Reg) (X : State L) (i : X.ord.idx) {y : ℕ}
    (hy : y ∈ sitesN X (X.ord.entry i).book) :
    (ctxG P R X i).lo ≤ (y : ℤ) ∧ (y : ℤ) ≤ (ctxG P R X i).hi := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  have h1 := mem_ivOf hx
  have h2 := RT.preimage_lo_le R.cells (ivOf (X.part.phys (X.ord.entry i).book)) (12 * P.a X.k)
  have h3 := RT.le_preimage_hi R.cells (ivOf (X.part.phys (X.ord.entry i).book)) (12 * P.a X.k)
  exact ⟨h2.trans h1.1, h1.2.trans h3⟩

/-! ## Run clock, residual box, and reach of RS (X8) -/

/-- The state after `j` steps has PX clock `j + 1`. -/
theorem St_clock (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) : (St F γ ω L j).k = j + 1 := by
  have h := PX.RP.runStW_clock (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
    (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
    (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par) j
  have h1 : (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L)).st.k = 1 := rfl
  show (F.runAt γ ω L j).1.st.k = j + 1
  unfold RuleFam.runAt
  omega

/-- The residual box of the key of a principal is the box `Q_g`. -/
theorem Qu_key (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) (i : (St F γ ω L j).ord.idx) :
    QPT2Cat.Qu (key F γ ω L j i) =
      (boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (St F γ ω L j) i).sites := by
  simp only [QPT2Cat.Qu, QPEvents.regKey, CD.lo, CD.hi, Birth.Geometry.Ival.sites, sub_add_cancel]

/-- **The reach dominates the box padding of an earlier clock**: for a birth at formal step `k < j`
(PX clock `k + 1`), `K_cmp a + h + C_inv a + 3 ≤ h_{j+1} + 1`, given `a_{k+1} ≥ 1` and `k₀ ≤ k + 1`. -/
theorem pad_le_reach (bp : BoxPar) (P : Params) {k j : ℕ} (hk0 : bp.k0 ≤ k + 1)
    (ha : 1 ≤ P.a (k + 1)) (hkj : k + 1 ≤ j) :
    bp.Kcmp * P.a (k + 1) + (reach bp P (k + 1) + bp.Cinv * P.a (k + 1) + 3) ≤
      reach bp P (j + 1) + 1 := by
  have h1 : reach bp P (k + 1 + 1) =
      reach bp P (k + 1) + (bp.Cinv + bp.Kcmp + 3) * P.a (k + 1) := by
    unfold reach
    rw [Finset.sum_Ico_succ_top hk0]
  have h2 : reach bp P (k + 1 + 1) ≤ reach bp P (j + 1) := by
    unfold reach
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl (by omega))
      (fun _ _ _ => Nat.zero_le _)
  rw [Nat.add_mul, Nat.add_mul] at h1
  omega

end QUBxRowsSrc
