import imbrie.QAShellReset
import imbrie.QAEncoderReindex
import imbrie.QPTwoCopyAverage

/-! # Paired shell variation after averaging over plus labels -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open PX PX.PW

namespace QAShell

variable {L : ℕ} {Y Z : GState L} {P P' : Params}
  (C : QUNv.PCtx P P' Y Z)

theorem average (hχ : P'.χ = P.χ) (hp : Z.st.part = Y.st.part)
    (cs : I1WPrim.Units L) (hd : cs.Pairwise (fun c c' => Disjoint c.1 c'.1))
    (hg : ∀ c ∈ cs, 0 ≤ c.2 ∧ c.2 ≤ 1)
    (a : QULocNF.AccN P Y.st (QUNv.lF P Y)) {R D : ℝ}
    (hw : Width (Weak.win P Y.st a.1.1) (Weak.win P' Z.st (QUNear.eoU C.e a.1.1)) R D)
    (hs : MFI.SupportedOn (Y.st.part.phys (Y.st.ord.entry a.1.1).book) (Y.st.ord.entry a.1.1).op)
    (hs' : MFI.SupportedOn (Z.st.part.phys (Z.st.ord.entry (QUNear.eoU C.e a.1.1)).book)
      (Z.st.ord.entry (QUNear.eoU C.e a.1.1)).op) :
    ‖I1WPrim.shellS P' cs Z.st (QUNv.eAccU C a).1.1 (QUNv.eAccU C a).1.2 - I1WPrim.shellS P cs Y.st a.1.1 a.1.2‖ ≤
      cost C.e P R D a.1.1 a.1.2 := by
  have hz : Z.st.plus = Y.st.plus := funext fun x => C.e.plus x (Finset.mem_univ _)
  rw [QUNv.eAccU_fst,eAccU_second]
  unfold I1WPrim.shellS
  simp only [hz]
  exact TwoCopyAverage.average_two cs hd hg Y.st.plus _ _
    (reset C.e hχ hp a.1.1 a.1.2 hw hs hs')

end QAShell
