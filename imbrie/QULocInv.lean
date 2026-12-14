import imbrie.QULocNF
import imbrie.I1WPass
import imbrie.FCRun
import imbrie.I1RLRun

/-! # QULocInv · metadata invariants of the completed pass are those of the formal pass

Round QA, worker QULoc (upstream LOCRUN's open item 5, `CClock.interC`; log `QU_LOC_log.md` §4).

Every metadata of the pass `FC.cpassC P Y π lng` is a primitive-free function of the normal form of the
name (`QULocNF`). So a property of the pass that reads only metadata holds for one primitive iff it
holds for any other. Proved for upstream's `I1RLRun.InterOK` ((P2) and `book ⊆ base` of the pending
records): `interOK_iff`, and **`interOK_wPassC`**: `InterOK (wPassC par W x) ↔ InterOK (gpassF W.P x.Y)`,
with no hypothesis (no split agreement, no gate). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW

namespace QULocInv

open I1WPass (Prim)
open QULocNF

variable {L : ℕ}

section Pi
variable (P : Params) (Y : GState L) (lng : Y.st.ord.idx → Prop) (π : Prim Y.st)

theorem bookC_pendE (x : (PX.FC.cpassC P Y π lng).st.pend.idx) :
    ((PX.FC.cpassC P Y π lng).st.pend.entry x).book = pBookN P Y.st lng (pendE P Y lng π x) := by
  rcases x with ((q | i | ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hm, hr⟩⟩, hk⟩ | ⟨m, ⟨⟨q, ws⟩, hm, hr⟩⟩) |
    ⟨m, ⟨⟨⟨i, hi⟩, ws⟩, hm, hr⟩⟩)
  · rfl
  · rfl
  · cases κ with
    | unsel => exact absurd rfl hk
    | diag => exact absurd rfl hk
    | off => exact absurd rfl hk
    | res => rfl
    | long => rfl
  · rfl
  · rfl

theorem baseC_pendE (x : (PX.FC.cpassC P Y π lng).st.pend.idx) :
    ((PX.FC.cpassC P Y π lng).st.pend.entry x).base = pBaseN P Y.st lng (pendE P Y lng π x) := by
  rcases x with ((q | i | ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hm, hr⟩⟩, hk⟩ | ⟨m, ⟨⟨q, ws⟩, hm, hr⟩⟩) |
    ⟨m, ⟨⟨⟨i, hi⟩, ws⟩, hm, hr⟩⟩)
  · rfl
  · rfl
  · cases κ with
    | unsel => exact absurd rfl hk
    | diag => exact absurd rfl hk
    | off => exact absurd rfl hk
    | res => rfl
    | long => rfl
  · rfl
  · rfl

/-- `InterOK` of the pass, read through the normal forms. -/
def InterN : Prop :=
  (∀ n : PIdxN P Y.st lng, PKOutputs.IsInterval (gIN P Y (pOrigN P Y lng n)) ∧
      (gIN P Y (pOrigN P Y lng n)).Nonempty) ∧
    (∀ n : PIdxN P Y.st lng, gIN P Y (pOrigN P Y lng n) ⊆ Y.st.part.phys (pBaseN P Y.st lng n)) ∧
    (∀ n : PIdxN P Y.st lng, pAnchorN P Y.st lng n ∈ gIN P Y (pOrigN P Y lng n)) ∧
    ∀ n : PIdxN P Y.st lng, pBookN P Y.st lng n ⊆ pBaseN P Y.st lng n

theorem interOK_iff_N : I1RLRun.InterOK (PX.FC.cpassC P Y π lng) ↔ InterN P Y lng := by
  constructor
  · rintro ⟨⟨hiv, hsub, han⟩, hbb⟩
    refine ⟨fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩
    · have h := hiv ((pendE P Y lng π).symm n)
      rw [oriI_pendE, Equiv.apply_symm_apply] at h
      exact h
    · have h := hsub ((pendE P Y lng π).symm n)
      rw [oriI_pendE, base_pendE, Equiv.apply_symm_apply] at h
      exact h
    · have h := han ((pendE P Y lng π).symm n)
      rw [oriI_pendE, anchor_pendE, Equiv.apply_symm_apply] at h
      exact h
    · have h := hbb ((pendE P Y lng π).symm n)
      rw [bookC_pendE, baseC_pendE, Equiv.apply_symm_apply] at h
      exact h
  · rintro ⟨hiv, hsub, han, hbb⟩
    refine ⟨⟨fun q => ?_, fun q => ?_, fun q => ?_⟩, fun q => ?_⟩
    · rw [oriI_pendE]
      exact hiv _
    · rw [oriI_pendE, base_pendE]
      exact hsub _
    · rw [oriI_pendE, anchor_pendE]
      exact han _
    · rw [bookC_pendE, baseC_pendE]
      exact hbb _

end Pi

/-- **`InterOK` does not read the primitives.** -/
theorem interOK_iff (P : Params) (Y : GState L) (lng : Y.st.ord.idx → Prop) (π π' : Prim Y.st) :
    I1RLRun.InterOK (PX.FC.cpassC P Y π lng) ↔ I1RLRun.InterOK (PX.FC.cpassC P Y π' lng) :=
  (interOK_iff_N P Y lng π).trans (interOK_iff_N P Y lng π').symm

/-- **`CClock.interC` from the formal pass on the same state** (no split agreement, no gate). -/
theorem interOK_wPassC (par : I1FRun.Params) (W : I1WRun.WPar) (x : I1WRun.WSt L) :
    I1RLRun.InterOK (PX.FC.wPassC par W x) ↔ I1RLRun.InterOK (I1JPass.gpassF W.P x.Y) := by
  have e2 : I1JPass.gpassF W.P x.Y =
      PX.FC.cpassC W.P x.Y (I1WPass.rulePrim W.P x.Y.st) (I1JPass.IsLongF W.P x.Y.st) := by
    rw [PX.FC.cpassC_rulePrim]
    rfl
  rw [e2]
  exact interOK_iff W.P x.Y _ _ _

end QULocInv
