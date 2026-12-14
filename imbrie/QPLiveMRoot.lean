import imbrie.QPLiveMRed
import imbrie.QPBXEncFNest
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm

/-! Every live shell occurrence lies in the root window of a legal run. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPBXM QPBXT QPBXTC QPBXEncFNest

namespace QPLiveM

private theorem liveList_sub {L : ℕ} (W : Finset (Fin L)) (cut : Note L → Bool) :
    ∀ (fr : Bool) (b : ℕ) (e : CEx L), DIn W e →
      ∀ x ∈ liveList cut fr b e, x.1 ⊆ W
  | _, _, .tex _, _ => by simp [liveList]
  | _, _, .leaf _ _, _ => by simp [liveList]
  | _, _, .res .., _ => by simp [liveList]
  | fr, b, .offd e, h => liveList_sub W cut fr b e h
  | fr, b, .pinch e, h => liveList_sub W cut fr b e h
  | fr, b, .conj _ e, h => liveList_sub W cut fr b e h
  | fr, b, .note m e, h => by
      by_cases hm : cut m
      · simp [liveList, hm]
      · simpa [liveList, hm] using liveList_sub W cut fr b e h
  | fr, b, .word _ s _ sh, h => by
      intro x hx
      simp only [liveList, List.mem_append, List.mem_flatten, List.mem_ofFn] at hx
      rcases hx with hx | ⟨_, ⟨r, rfl⟩, hx⟩
      · exact liveList_sub W cut fr b s h.1 x hx
      · exact liveList_sub W cut fr b (sh r) (h.2 r) x hx
  | fr, b, .shell σ _ _ p _ _ cs, h => by
      intro x hx
      simp only [liveList, List.mem_append, List.mem_flatten, List.mem_ofFn] at hx
      rcases hx with (hx | hx) | ⟨_, ⟨r, rfl⟩, hx⟩
      · split_ifs at hx
        · simp at hx
        · obtain rfl := List.mem_singleton.mp hx
          exact h.1
      · exact liveList_sub W cut false σ.clock p h.2.1 x hx
      · exact liveList_sub W cut true σ.clock (cs r) (h.2.2 r) x hx

/-- The principal's booking contains the windows at every depth of its expression.
The root window covers this booking, and the root's own connectors are opaque. -/
theorem liveInRootR_of_legal {F : RuleFam} {γ C θ₀ β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ₀ β' K) (Y : YRuleC F γ) :
    LiveInRootR Y := by
  intro L ω j i t hf
  have hb : ∀ k, I1RPShell.Book (F.runAt γ ω L k).1 := fun k =>
    QPBXTCRows.book_of_wf (QPFacts.run_inv h hf.1 L k).1.wf
  apply liveList_sub
  refine ⟨Finset.Subset.rfl, ?_, fun _ => trivial⟩
  exact DIn.mono (phys_sub_winS _ _ _ _) ((dinv_texCAt F γ ω L hb j).ord i)

end QPLiveM
