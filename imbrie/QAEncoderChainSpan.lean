import imbrie.QAEncoderChain

/-! Passing predicate, window, bill, and total tariff bound for a rotation chain. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

namespace QAEncoder.Chain
variable {L : ℕ}

def Passes (clk : QPCodex.CellRule.Clocks) (cl : QPCodex.CellRule.Cells L) (s : ℕ) (z : ℤ) (p : List ℕ) : Prop :=
  clk p = some s ∧ ∃ x ∈ QPBXT.img (cl p), ∃ y ∈ QPBXT.img (cl p), z ∈ Ico x y

def window (W : Finset (Fin L)) : Finset ℤ := Icc (QPBXT.ivOf W).lo (QPBXT.ivOf W).hi

theorem window_contains {W : Finset (Fin L)} {x y : ℤ} (hx : x ∈ QPBXT.img W) (hy : y ∈ QPBXT.img W) :
    Ico x y ⊆ window W := by
  obtain ⟨u,hu,rfl⟩ := QPBXBitsGeo.mem_img'.mp hx
  obtain ⟨v,hv,rfl⟩ := QPBXBitsGeo.mem_img'.mp hy
  intro z hz
  obtain ⟨hl,hr⟩ := mem_Ico.mp hz
  exact mem_Icc.mpr ⟨(QPKeys.ivOf_mem hu).1.trans hl,hr.le.trans (QPKeys.ivOf_mem hv).2⟩

def bill (clk : QPCodex.CellRule.Clocks) (cl : QPCodex.CellRule.Cells L) (N : ℕ → Finset (Fin L))
    (W : Finset (Fin L)) (j : ℕ) (p : List ℕ) : ℝ :=
  ∑ s ∈ range j, ∑ z ∈ (window W).filter (fun z => Passes clk cl s z p),
    tariff s (QPBXT.img (QPBXEncFChk.runsMeet (N s) W)) z

theorem bill_nonneg (clk : QPCodex.CellRule.Clocks) (cl : QPCodex.CellRule.Cells L) (N : ℕ → Finset (Fin L))
    (W : Finset (Fin L)) (j : ℕ) (p : List ℕ) : 0 ≤ bill clk cl N W j p :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => tariff_nonneg _ _ _

theorem all_tariffs (N : ℕ → Finset (Fin L)) (W : Finset (Fin L)) (j : ℕ) :
    ∑ s ∈ range j, ∑ z ∈ window W, tariff s (QPBXT.img (QPBXEncFChk.runsMeet (N s) W)) z ≤
      (∑ s ∈ range j, ((QPBXEncFChk.runsMeet (N s) W).card : ℝ)) + (QPBXT.ivOf W).len := by
  have he : (window W).card = (QPBXT.ivOf W).len := by
    rw [window,Int.card_Icc,PP.Iv.len]
    congr 1
    omega
  have ht (s : ℕ) : ∑ z ∈ window W, tariff s (QPBXT.img (QPBXEncFChk.runsMeet (N s) W)) z ≤
      ((QPBXEncFChk.runsMeet (N s) W).card : ℝ) + (QPBXT.ivOf W).len * fee s := by
    simp only [tariff,sum_add_distrib,sum_boole,sum_const,nsmul_eq_mul,he]
    apply add_le_add_left
    have hb : ((window W).filter (· ∈ QPBXT.img (QPBXEncFChk.runsMeet (N s) W))) ⊆ QPBXT.img (QPBXEncFChk.runsMeet (N s) W) :=
      fun _ hz => (mem_filter.mp hz).2
    have hi : QPBXT.img (QPBXEncFChk.runsMeet (N s) W) = (QPBXEncFChk.runsMeet (N s) W).image
        (fun x : Fin L => (x.val : ℤ)) := by
      ext z
      exact QPBXBitsGeo.mem_img'.trans mem_image.symm
    have hcard := card_le_card hb
    rw [hi] at hcard ⊢
    exact_mod_cast hcard.trans card_image_le
  refine (sum_le_sum (s := range j) fun s _ => ht s).trans ?_
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (fee_sum j) (Nat.cast_nonneg _)).trans_eq
    (mul_one _))

end QAEncoder.Chain
