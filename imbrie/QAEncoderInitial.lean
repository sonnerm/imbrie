import imbrie.QPBXBitsGeo

/-! # Hull-length bound for subsets of `QPBXT.img W` -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

namespace QAEncoder.Trace
variable {L : ℕ}

theorem hull_bound {E : Finset ℤ} {W : Finset (Fin L)} (h : E ⊆ QPBXT.img W) :
    QPBXFlow.hullLen E ≤ (QPBXT.ivOf W).len := by
  by_cases he : E.Nonempty
  · obtain ⟨i, hi, h1⟩ := QPBXBitsGeo.mem_img'.mp (h (E.min'_mem he))
    obtain ⟨j, hj, h2⟩ := QPBXBitsGeo.mem_img'.mp (h (E.max'_mem he))
    have hw : W.Nonempty := ⟨i, hi⟩
    have h3 := Fin.le_def.mp (min'_le _ _ hi)
    have h4 := Fin.le_def.mp (le_max' _ _ hj)
    have h5 := E.min'_le_max' he
    simp only [QPBXFlow.hullLen, he, QPBXT.ivOf, hw, ↓reduceDIte, PP.Iv.len]
    omega
  · simp [QPBXFlow.hullLen, he]

end QAEncoder.Trace
