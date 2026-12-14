import imbrie.QFClsW9
import imbrie.I1RPCell
import imbrie.QPBXTCCert
import imbrie.QPBXTCCls
import imbrie.QPBXTCStopRule
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QRM7

/-! # QFClsAct · `ActProjStmt` (B1b): the projection does not stretch site distances

QA workflow, lead `cls`, task `cls-r1-act`. Log: `QF_CLS_cls-r1-act.md`. New file; nothing existing edited.

* `cellOf_le_add`: reproduction of `QPExtHull.cellOf_le_add` (that file is uncompiled and heavy).
* `projC_add_le`: `projC O (c + d) ≤ projC O c + d`.
* `piS_lip`: for `y₁ ≤ y₂`, `piS ρ O y₂ ≤ piS ρ O y₁ + (y₂ - y₁)` along the root cell map.
* `actProj`: `QFClsW9.ActProjStmt F γ cut` for every family.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open PX QPRun QPT2Cover QPBXTCStop

namespace QFClsAct

open QPBXTCCert QPBXTCCls QRM7

/-- One site to the right moves the cell index by at most one; by induction, `d` sites by at most `d`. -/
theorem cellOf_le_add {L : ℕ} (PF : Partition L) :
    ∀ d (y z : Fin L), z.val = y.val + d → (PF.cellOf z).val ≤ (PF.cellOf y).val + d := by
  intro d
  induction d with
  | zero =>
    intro y z h
    have : z = y := Fin.ext (by omega)
    rw [this]; omega
  | succ d ih =>
    intro y z h
    have hm : y.val + d < L := by have := z.isLt; omega
    have h1 := ih y ⟨y.val + d, hm⟩ rfl
    have hz : z = ⟨(⟨y.val + d, hm⟩ : Fin L).val + 1, by have := z.isLt; simp only; omega⟩ :=
      Fin.ext (by simp only; omega)
    have h2 := I1RPCell.cellOf_succ PF ⟨y.val + d, hm⟩ (by have := z.isLt; simp only; omega)
    rw [hz, h2]
    split_ifs <;> omega

/-- Sites `y ≤ z` (naturals below `L`): the cell index is `1`-Lipschitz. -/
theorem cell_lip {L : ℕ} (P : Partition L) {y z : ℕ} (hyz : y ≤ z) (hz : z < L) :
    (P.cellOf ⟨z, hz⟩ : ℕ) ≤ (P.cellOf ⟨y, by omega⟩ : ℕ) + (z - y) :=
  cellOf_le_add P (z - y) ⟨y, by omega⟩ ⟨z, hz⟩ (by simp only; omega)

theorem projC_succ_le' (O : Finset ℕ) (c : ℕ) : projC O (c + 1) ≤ projC O c + 1 := by
  unfold projC
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · exact Nat.le_succ _
  · exact Finset.card_insert_le c _

theorem projC_add_le (O : Finset ℕ) (c d : ℕ) : projC O (c + d) ≤ projC O c + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := projC_succ_le' O (c + d)
    rw [← Nat.add_assoc]
    omega

theorem projC_zero (O : Finset ℕ) : projC O 0 = 0 := by
  simp [projC]

/-- **The projection of the root cell map is `1`-Lipschitz in the site.** -/
theorem piS_lip {L : ℕ} (X : PX.State L) (O : Finset ℕ) {y₁ y₂ : ℤ} (h : y₁ ≤ y₂) :
    piS (QUY1Tree.rootCell X) O y₂ ≤ piS (QUY1Tree.rootCell X) O y₁ + (y₂ - y₁).toNat := by
  unfold piS
  by_cases hb : y₂.toNat < L
  · have ha : y₁.toNat ≤ y₂.toNat := by omega
    have hr : QUY1Tree.rootCell X y₂.toNat ≤ QUY1Tree.rootCell X y₁.toNat + (y₂.toNat - y₁.toNat) := by
      have ha' : y₁.toNat < L := by omega
      simp only [QUY1Tree.rootCell, hb, ha', ↓reduceDIte]
      exact cell_lip X.part ha hb
    have h1 := projC_mono O hr
    have h2 := projC_add_le O (QUY1Tree.rootCell X y₁.toNat) (y₂.toNat - y₁.toNat)
    have h3 : y₂.toNat - y₁.toNat ≤ (y₂ - y₁).toNat := by omega
    omega
  · have : QUY1Tree.rootCell X y₂.toNat = 0 := by
      simp only [QUY1Tree.rootCell, hb, ↓reduceDIte]
    rw [this, projC_zero]
    omega

/-- **B1b (`ActProjStmt`)**, for every family and cut family. [Lean] -/
theorem actProj (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) : QFClsW9.ActProjStmt F γ cut := by
  intro L ω j i t _ τ _ x _ h _ hthin y₁ hy₁ y₂ hy₂ hle
  have hne : (act h).Nonempty := ⟨y₁, hy₁⟩
  have hlt : ((hullLen h : ℤ) : ℝ) < 1 / 12 * (x.1.grade : ℝ) := by
    rcases hthin with he | hl
    · exact absurd he (Finset.nonempty_iff_ne_empty.1 hne)
    · exact hl
  have hH : hullLen h = (act h).max' hne - (act h).min' hne := by
    simp only [hullLen, hne, ↓reduceDIte]
  have hmax := Finset.le_max' (act h) y₂ hy₂
  have hmin := Finset.min'_le (act h) y₁ hy₁
  have hL := piS_lip (St F γ ω L j) (repF F γ L ω j i) hle
  have hint : ((piS (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) y₂ -
      piS (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) y₁ : ℕ) : ℤ) ≤ hullLen h := by
    omega
  have hreal : ((piS (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) y₂ -
      piS (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) y₁ : ℕ) : ℝ) ≤ ((hullLen h : ℤ) : ℝ) := by
    have := (Int.cast_le (R := ℝ)).2 hint
    simpa using this
  exact lt_of_le_of_lt hreal hlt

end QFClsAct
