import imbrie.QRM11L
import imbrie.QPS3bCollar
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCCert
import imbrie.QPT2CatDef
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule

/-! # QRM11P · `AllRec PivInQuC` (every cut family, every `RuleFam`)

A pivot `b ∈ c.piv` of an actual record is a birth of the local history (`mem_piv_recC_any`), and its own
triple is among `birthsAt … b.k`, so `BoxOK` gives `bbox b.k b.S ⊆ Qu e ⊆ QuC e`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT2Cover

namespace QRM11P
open QPBXTCCertP QPBXTCCert QPT2Cat QPBXT QPBXTC QPBXTCStop

theorem pq_pivInQuC_recC (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool)
    (τ : QPBXTC.CLEx L) :
    QRM11L.PivInQuC F γ L (key F γ ω L j i) (recC F γ L ω j i pv keep τ) := by
  intro b hb
  obtain ⟨hH, hB⟩ := QPS3b.mem_piv_recC_any hb
  refine (hB (b.C, b.B, b.S) ?_ rfl).trans (Qu_subset_QuC _)
  unfold I1OpRun.birthsAt
  exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hH, by simp⟩, rfl⟩

/-- **`AllRec PivInQuC`**, for every `RuleFam` and every cut family. -/
theorem pq_allRec_pivInQuC (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) :
    AllRec F γ cut (fun L e _ c => QRM11L.PivInQuC F γ L e c) := by
  intro L ω j i t _ pv τ _ _ keep
  exact pq_pivInQuC_recC F γ L ω j i pv keep τ

end QRM11P
