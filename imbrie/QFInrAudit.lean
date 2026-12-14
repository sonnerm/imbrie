import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2Code
import imbrie.QPT2Cover

/-! # QFInrAudit · Q4 of the inert-predicate audit: `nested_inQ`

QA workflow 2026-12-10, worker `inr-audit`. Log: `imbrie/QF_INR_audit.md`. New file; nothing existing edited.

A safe core own block `CoreOwnAtP G P v bv` puts `bv` among the recorded pivots `c.piv` of the record
`c = recC F γ L ω j i pv keep τ`; the pivots of a record are `pivOf`-flagged births, and `pivOf pv b = pv b && BoxOK b`;
`BoxOK bv` quantifies over all births at clock `bv.k` with block `bv.B` (among them `bv` itself), so the birth box
of `bv` lies in `Qu e`. A birth `b` whose box is nested in the box of `bv` then has its box in `Qu e`.
No `G.inert` / `ReadCov` is read.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel QPRun QPT2Cat QPT2Cover QPT2Code QPBXT QPBXTC

namespace QFInrAudit

open QPBXTCCert QPBXTCCertP

/-- **A recorded pivot of a record is a birth of the local history and is `BoxOK`** (`e = key F γ ω L j i`):
the pivots of `recC F γ L ω j i pv keep τ` are the `pivOf`-flagged births, `pivOf pv b = pv b && BoxOK b`. -/
theorem mem_locHist_boxOK_of_mem_piv {F : RuleFam} {γ : ℝ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {pv : PX.FH.BirthRec → Bool} {keep : SInfo L → Bool} {τ : CLEx L}
    {bv : PX.FH.BirthRec} (h : bv ∈ (QPBXTCCert.recC F γ L ω j i pv keep τ).piv) :
    bv ∈ locHist F γ L ω j (key F γ ω L j i) ∧
      QUBxRowsRef.BoxOK F γ L ω j (key F γ ω L j i) bv := by
  have e : (QPBXTCCert.recC F γ L ω j i pv keep τ).piv =
      (locHist F γ L ω j (key F γ ω L j i)).filter (codeOfC F γ L ω j i pv keep τ).piv :=
    QUBxRowsRef.recSt_piv F γ L ω j i _
  rw [e, List.mem_filter] at h
  have h2 : QPBXY.pivOf F γ L ω j i pv bv = true := h.2
  have h3 : pv bv = true ∧ QUBxRowsRef.BoxOK F γ L ω j (key F γ ω L j i) bv := by
    simpa [QPBXY.pivOf] using h2
  exact ⟨h.1, h3.2⟩

/-- **Nested boxes of a recorded pivot** (the statement of `nested_inQ` with `bv ∈ c.piv` as the hypothesis). -/
theorem nested_of_mem_piv {F : RuleFam} {γ : ℝ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {pv : PX.FH.BirthRec → Bool} {keep : SInfo L → Bool} {τ : CLEx L}
    {bv b : PX.FH.BirthRec} (h : bv ∈ (QPBXTCCert.recC F γ L ω j i pv keep τ).piv)
    (hsub : QUBxRowsRef.bbox F γ L b.k b.S ⊆ QUBxRowsRef.bbox F γ L bv.k bv.S) :
    QUBxRowsRef.bbox F γ L b.k b.S ⊆ Qu (key F γ ω L j i) := by
  obtain ⟨hH, hbox⟩ := mem_locHist_boxOK_of_mem_piv h
  have hq : (bv.C, bv.B, bv.S) ∈ I1OpRun.birthsAt (locHist F γ L ω j (key F γ ω L j i)) bv.k := by
    unfold I1OpRun.birthsAt
    exact List.mem_map.mpr ⟨bv, List.mem_filter.mpr ⟨hH, by simp⟩, rfl⟩
  have h1 : QUBxRowsRef.bbox F γ L bv.k bv.S ⊆ Qu (key F γ ω L j i) :=
    hbox (bv.C, bv.B, bv.S) hq rfl
  exact Finset.Subset.trans hsub h1

/-- **`nested_inQ`.** For a record `c = recC F γ L ω j i pv keep τ`, a plan `P` for it, a safe core own block
`CoreOwnAtP G P v bv`, and a birth `b ∈ c.hist` whose birth box is inside the box of `bv`, the box of `b` is
inside `Qu (key F γ ω L j i)` (`Qu` is `QPT2Cat.Qu`). The plan's key `e` is arbitrary: only `bv ∈ c.piv` is read. -/
theorem nested_inQ {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {pv : PX.FH.BirthRec → Bool} {keep : SInfo L → Bool} {τ : CLEx L}
    {e : CD.Key} {n : ℕ} {C : I1BRun.Consts} {dstar : ℝ} (G : DRGeoP)
    (P : Plan T F γ L e n (QPBXTCCert.recC F γ L ω j i pv keep τ) C dstar)
    {v : Fin (QPBXTCCert.recC F γ L ω j i pv keep τ).rows.length} {bv : PX.FH.BirthRec}
    (hv : CoreOwnAtP G P v bv) {b : PX.FH.BirthRec}
    (_hb : b ∈ (QPBXTCCert.recC F γ L ω j i pv keep τ).hist)
    (hsub : QUBxRowsRef.bbox F γ L b.k b.S ⊆ QUBxRowsRef.bbox F γ L bv.k bv.S) :
    QUBxRowsRef.bbox F γ L b.k b.S ⊆ Qu (key F γ ω L j i) :=
  nested_of_mem_piv (hv.1) hsub

end QFInrAudit
