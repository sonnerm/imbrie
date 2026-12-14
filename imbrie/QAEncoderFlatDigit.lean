import imbrie.QAEncoderDigitShell
import imbrie.QAEncoderDigitTop
import imbrie.QAEncoderFlatGauge

/-! Charge all packed connector jumps and opaque leaves using the
local logarithmic charges already included in the common allowance. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX

namespace QAEncoder.Flat
variable {L : ℕ}
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
local notation "F" => QXFinal3.F3g Crec P QUConst.qStar

theorem clt {Sh : QPBXT.SInfo L → (Config L → Config L → ℝ) → (n : ℕ) → (Fin n → QPBXTC.NumD L) → Prop} :
    ∀ {a : QPBXTC.CLEx L}, QPBXTCStruct.CLT Sh a → QPBXTCStruct.CLT Sh (slim a)
  | .opq _, _ => trivial
  | .un k S z z' a, h => by
    rcases cases_node k S z z' a with he | ⟨_,_,_,he⟩
    · rw [he]; exact ⟨h.1,clt h.2⟩
    · rw [he]; trivial
  | .word .., h => ⟨clt h.1,fun i => clt (h.2 i)⟩
  | .shell .., h => ⟨h.1,clt h.2.1,fun i => clt (h.2.2 i)⟩

theorem jumps_le (hγ : (F).InRange γ) {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx}
    {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} (hf : QPT2Cover.CapFail F γ L ω j i t) {a : QPBXTC.CLEx L}
    (ha : a ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (QPBXTCLink.cutYO F γ (2/3) L ω j i t))
      (QPBXTC.texShellAtC F γ ω L j i t))
    (g : QPBXEncF.Gd) :
    Digits.bill (QPBXEncF.usubF (slim a).toL) g (slim a).toL [] (CD.lo (QPT2Cover.key F γ ω L j i)+1) ≤
      1368 * QPT2Cover.grade F γ ω L j i := by
  let c := CD.lo (QPT2Cover.key F γ ω L j i)+1
  let U := QPBXEncF.usubF (slim a).toL
  let H := insert c U
  let n := QPT2Cover.grade F γ ω L j i
  have hl := QXFinal.legal_X P.densityBound hγ
  have hsize : Digits.size H ≤ 86 * n := by
    have host := Anchors.root_host hγ hf ha
    rw [← tracked a] at host
    have hr := Anchors.root_rate j (H := H) (n := n) host (QPT2Cover.scale_le_grade hl hf.1 hf.2.2.1)
    have hor : 0 ≤ Anchors.rate j * n := mul_nonneg (Anchors.rate_nonneg _) (Nat.cast_nonneg _)
    have : (Digits.size H : ℝ) ≤ 86 * n := by
      linarith only [hr,hor,show (0:ℝ) ≤ 6*j*Digits.size H by positivity,Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast this
  have hd : 18 * Digits.digits U (slim a) ≤ 2048 * n :=
    (Nat.le_add_left _ _).trans (Meter.budget hγ hf ha (fun _ => false))
  obtain ⟨site,_⟩ := (QPT2Cover.St F γ ω L j).part.phys_nonempty
    ((QPBXTCRows.book_of_wf (QUWt.wf_runAt hl hf.1 L j)).ord i).1
  have ht := clt (QPBXTCStruct.clt_root F γ ω L _ j i t a ha)
  have hs := slots (Thread.physical_slots ha)
  have hsub : QR3P.loc U (slim a).toL ⊆ H :=
    (Digits.loc_sub (slim a).toL (Subset.refl _)).trans (subset_insert _ _)
  have hb := Digits.Layout.bound U g (Digits.layout U g site (slim a) hs ht) [] hsub (mem_insert_self c U)
  apply hb.trans
  have he := Digits.extra_le (slim a) H c
  change 9 * Digits.digits U (slim a) + Digits.extra (slim a) H c ≤ 1368 * n
  omega

end QAEncoder.Flat
