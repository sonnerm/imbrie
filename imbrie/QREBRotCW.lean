import imbrie.QREBRotCBr
import imbrie.QREBRotInj
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXEncF
import imbrie.QPBXEncFRun
import imbrie.QPBXEncFInjDec
import imbrie.QPBXEncFInj
import imbrie.QPBXLabRec
import imbrie.QPCodexCellRule
import imbrie.QPBXTermsC
import imbrie.QPBXM3W
import imbrie.QREBAnc

/-! # QREBRotCW · W1-M: the writer interface `WrOK`, the contact interface `RfOK`, and `reachC_labelingsC`

`WrOK pw` collects what the decoding, row and word lemmas need from a `conj` port writer; it holds for
the old writer `portsG` and for W1's gap chains `chainP`. `RfOK rf` says the contact does not read the
labels of a labelling; it holds for `rfC cells U` (`reachC_labelingsC`). -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel QPBXT
open QPBXEncF hiding bitsF
open QPBXEncFInj QPBXLabRec QPCodex.CellRule
open QPBXTC CLEx QPBXM3W

namespace QREBRotC
open QREBRot QREBAnc

/-- What the decoding and the traces need from a `conj` port writer. -/
structure WrOK (pw : Wr) : Prop where
  inj : ∀ {L : ℕ} (T : Op L) (U chI chO chI' chO' : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot slot' : (ℤ → Bool) → QREBRot.Pass) (Q : Prop)
    (_ : ∀ r0, ∃ p n, (slot r0).1 = [p, n] ∧ isNode p = false ∧ isNode n = true)
    (_ : ∀ r0, ∃ p n, (slot' r0).1 = [p, n] ∧ isNode p = false ∧ isNode n = true)
    (_ : ∀ r0, (slot r0).1 = (slot' r0).1 → Q ∧ (slot r0).2.2 = (slot' r0).2.2)
    (_ : (conjP pw T U chI chO c r slot).1 = (conjP pw T U chI' chO' c r slot').1),
    Q ∧ (conjP pw T U chI chO c r slot).2.2 = (conjP pw T U chI' chO' c r slot').2.2
  noMk : ∀ c A ch, QPBXLab.mkO ∉ pw c A ch
  allW : ∀ c A ch, AllW (pw c A ch)
  ps : ∀ c A ch, ch ⊆ A → ∀ r, PS (pw c A ch) (pw c A ch) c r (flipSet r ch) []

theorem wrOK_chain : WrOK chainP :=
  ⟨fun T U chI chO chI' chO' c r slot slot' Q hs hs' hI h =>
      conjQ_inj T U chI chO chI' chO' c r slot slot' Q hs hs' hI h,
    chainP_noMk, allW_chainP, fun c A ch h r => PS_chainP c A ch h r⟩

theorem wrOK_ports : WrOK portsG :=
  ⟨fun T U chI chO chI' chO' c r slot slot' Q hs hs' hI h =>
      QPBXEncFInj.conjF_inj T U chI chO chI' chO' c r slot slot' Q hs hs' hI h,
    QPBXEncFInj.portsG_noMk, allW_portsG, fun c A ch h r => QPBXEncFRec.PS_portsG c A ch h r⟩

variable {L : ℕ}

/-- The contact does not read the labels of a labelling. -/
structure RfOK (rf : List ℕ → LEx L → Finset ℤ) : Prop where
  lab : ∀ (pl : PlanC L) (e : CEx L), ∀ τ ∈ labelingsC pl e, ∀ τ' ∈ labelingsC pl e,
    ∀ pos, rf pos (toL τ) = rf pos (toL τ')
  shell : ∀ (pos : List ℕ) (k : UKind L), (∀ T, k ≠ UKind.conj T) → ∀ (S : Finset (Fin L))
    (z z' u u' : Config L) (a b : LEx L), rf (pos ++ [0]) a = rf (pos ++ [0]) b →
    rf pos (.un k S z z' a) = rf pos (.un k S u u' b)

theorem reachC_un_case (cells : Cells L) (U : Finset ℤ) (k : UKind L) (S : Finset (Fin L))
    (l : List (CLEx L))
    (IH : ∀ a ∈ l, ∀ a' ∈ l, (∀ pos, reachC cells U (toL a) pos = reachC cells U (toL a') pos) ∧
      reachF U (toL a) = reachF U (toL a')) :
    ∀ τ ∈ (pairs S).flatMap (fun w => l.map fun a => CLEx.un k S w.1 w.2 a),
      ∀ τ' ∈ (pairs S).flatMap (fun w => l.map fun a => CLEx.un k S w.1 w.2 a),
        ∀ pos, reachC cells U (toL τ) pos = reachC cells U (toL τ') pos := by
  intro τ hτ τ' hτ' pos
  obtain ⟨w, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
  obtain ⟨w', _, a', ha', rfl⟩ := QPBXLabInj.mem_unItems hτ'
  obtain ⟨h1, h2⟩ := IH a ha a' ha'
  simp only [toL, reachC, h1 (pos ++ [0]), h2]

/-- **The restricted reaches do not depend on the labels.** -/
theorem reachC_labelingsC (cells : Cells L) (pl : PlanC L) (U : Finset ℤ) :
    ∀ (e : CEx L), ∀ τ ∈ labelingsC pl e, ∀ τ' ∈ labelingsC pl e,
      ∀ pos, reachC cells U (toL τ) pos = reachC cells U (toL τ') pos
  | .tex e => by
      intro τ hτ τ' hτ' pos
      simp only [labelingsC, List.mem_singleton] at hτ hτ'
      rw [hτ, hτ']
  | .leaf k X => by
      intro τ hτ τ' hτ' pos
      simp only [labelingsC, List.mem_singleton] at hτ hτ'
      rw [hτ, hτ']
  | .res lg e n sh D => by
      intro τ hτ τ' hτ' pos
      simp only [labelingsC, List.mem_singleton] at hτ hτ'
      rw [hτ, hτ']
  | .pinch e => by
      simp only [labelingsC]
      exact reachC_un_case cells U _ _ _ (fun a ha a' ha' =>
        ⟨reachC_labelingsC cells pl U e a ha a' ha', reachF_labelingsC pl U e a ha a' ha'⟩)
  | .offd e => by
      simp only [labelingsC]
      exact reachC_un_case cells U _ _ _ (fun a ha a' ha' =>
        ⟨reachC_labelingsC cells pl U e a ha a' ha', reachF_labelingsC pl U e a ha a' ha'⟩)
  | .conj T e => by
      intro τ hτ τ' hτ' pos
      simp only [labelingsC] at hτ hτ'
      obtain ⟨w, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
      obtain ⟨w', _, a', ha', rfl⟩ := QPBXLabInj.mem_unItems hτ'
      simp only [toL, reachC, reachC_labelingsC cells pl U e a ha a' ha' (pos ++ [0]),
        reachF_labelingsC pl U e a ha a' ha']
  | .note m e => by
      simp only [labelingsC]
      split_ifs
      · intro τ hτ τ' hτ' pos
        simp only [List.mem_singleton] at hτ hτ'
        rw [hτ, hτ']
      · exact reachC_un_case cells U _ _ _ (fun a ha a' ha' =>
          ⟨reachC_labelingsC cells pl U e a ha a' ha', reachF_labelingsC pl U e a ha a' ha'⟩)
  | .word c s m sh => by
      intro τ hτ τ' hτ' pos
      obtain ⟨w0, a0, z, z', as, _, ha0, _, has, rfl⟩ := QPBXLabInj.mem_labelingsC_word hτ
      obtain ⟨v0, b0, u, u', bs, _, hb0, _, hbs, rfl⟩ := QPBXLabInj.mem_labelingsC_word hτ'
      have hk : ∀ k, reachC cells U (toL (as k)) (pos ++ [k.val + 1]) =
          reachC cells U (toL (bs k)) (pos ++ [k.val + 1]) := fun k =>
        reachC_labelingsC cells pl U (sh k) _ (has k) _ (hbs k) _
      simp only [toL, reachC, hk, reachC_labelingsC cells pl U s a0 ha0 b0 hb0 (pos ++ [0])]
  | .shell σ c κ0 p n nums cs => by
      intro τ hτ τ' hτ' pos
      obtain ⟨w0, a0, z, z', as, _, ha0, _, has, rfl⟩ := QPBXLabInj.mem_labelingsC_shell hτ
      obtain ⟨v0, b0, u, u', bs, _, hb0, _, hbs, rfl⟩ := QPBXLabInj.mem_labelingsC_shell hτ'
      have hk : ∀ k, reachC cells U (toL (as k)) (pos ++ [k.val + 1]) =
          reachC cells U (toL (bs k)) (pos ++ [k.val + 1]) := fun k =>
        reachC_labelingsC cells pl U (cs k) _ (has k) _ (hbs k) _
      simp only [toL, reachC, hk, reachC_labelingsC cells pl U p a0 ha0 b0 hb0 (pos ++ [0] ++ [0])]

theorem rfOK_C (cells : Cells L) (U : Finset ℤ) : RfOK (rfC cells U) := by
  refine ⟨fun pl e τ hτ τ' hτ' pos => reachC_labelingsC cells pl U e τ hτ τ' hτ' pos,
    fun pos k hk S z z' u u' a b h => ?_⟩
  cases k with
  | conj T => exact absurd rfl (hk T)
  | _ => simp only [rfC, reachC] at h ⊢; rw [h]

end QREBRotC
