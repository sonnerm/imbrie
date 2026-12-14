import imbrie.QAEncoderBits

/-! Displacement of a supported operator stays inside its image. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel

namespace QAEncoder.Trace
variable {L : ℕ} {U : Finset ℤ} {u v : Config L}

theorem displacement {V : Op L} {o : Bool} {B : Finset (Fin L)}
    (h : MFI.SupportedOn B V) (he : Thread.oriented o (Thread.Entry V) u v) :
    bits U (v-u) ⊆ QPBXT.img B := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := QPBXBitsGeo.mem_img'.mp (mem_inter.mp hz).1
  have hn : v x ≠ u x := sub_ne_zero.mp (mem_filter.mp hx).2
  refine QPBXBitsGeo.mem_img'.mpr ⟨x,?_,rfl⟩
  by_contra hout
  cases o
  · exact he (LLAStep.supported_entry_zero h hout hn.symm)
  · exact he (LLAStep.supported_entry_zero h hout hn)

end QAEncoder.Trace
