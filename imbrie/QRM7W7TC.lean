import imbrie.QRM7W7TA
import imbrie.QRM7W7TB
import imbrie.QRM7W7XD
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTCStopRule
import imbrie.QXFinal3
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QRL6
import imbrie.QRL6V2C
import imbrie.QRL6V2C2
import imbrie.QPBXTCLinkF3

/-! # QRM7W7TC · `W7OwnStop` proved; `BudZspanR` at F3g with no W7 leaf

Round of 2026-12-09 (W7OwnStop by the advisor's twin-lemma route, Michael's decision). Log: `QR_M7_W7OWN_log.md`.
New file; no existing file edited.

* `w7t_twin_stop`: two distinct `NodeIn`-incomparable occurrences `q`, `q'` of the same tag σ in `rootE`; then
  `StopAt (q ++ [0])` (`Dense`). If the twin's principal has a leaf this is the advisor's argument (`CellIvStmt`,
  `own_out`); otherwise the twin lies strictly below a leaf of `rootT` containing σ's window sites (piece 2,
  `QRM7W7TB.w7t_occ_below`), so every leaf cell of the own principal is repeated.
* `w7OwnStop_of_legal`: `W7OwnStop F γ cut θ` for every family with a legal run and `θ ≤ 1` (piece 1,
  `QRM7W7TA.w7t_twin_not_nested`, excludes nested twins).
* `w7OwnStop_F3g`, `budZspanR_F3g_final`: at F3g, `θ = 2/3`, given `InRange γ` only. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cover QPBXT QPBXTCStop QXFinal3

namespace QRM7
open PX.FH QPBXTCCertYC QPBXTCCls QPClsWin QPBXTCLink QRL6 QRL6V2C

/-- **The twin lemma**: two distinct `NodeIn`-incomparable occurrences of the same tag; then the principal of the
first is a stop (`Dense`: every cell of its leaves is repeated). The twin's own stop is not used. -/
theorem w7t_twin_stop {F : RuleFam} {γ C θ0 β' θ : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (hθ : θ ≤ 1)
    {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    (hf : CapFail F γ L ω j i t) {q q' : List ℕ} {σ : SInfo L}
    (hs : ShO (rootE F γ L ω j i) [] q σ) (hs' : ShO (rootE F γ L ω j i) [] q' σ)
    (hne : q ≠ q') (h1 : ¬ NodeIn q q') (h2 : ¬ NodeIn q' q) :
    QPBXY.StopAt F γ θ L ω j i (q ++ [0]) := by
  by_contra hns
  have hnd := fun hd => hns (Or.inr (Or.inr hd))
  obtain ⟨n, hn, hnr⟩ := nrep_of_not_dense hθ hnd
  obtain ⟨l, hl, hl'⟩ := Finset.mem_biUnion.1 hn
  have hl'' := hl'
  simp only [QUY1Tree.leafCells, Finset.mem_image] at hl''
  obtain ⟨y, hy, rfl⟩ := hl''
  rcases w7t_occ_below h hf.1 hs' with hb | ⟨p', hp', hlt, k, ms, c, iv, hleaf, hw⟩
  · obtain ⟨I, hI, hIy⟩ := QRM7.ll_leafIv_foot h hf.1 hs l hl y hy
    obtain ⟨hiv, hwin⟩ := cellIvStmt_of_legal h L ω j i t hf q' σ hs' hb
    obtain ⟨⟨c₁, hc₁, hc₁'⟩, ⟨c₂, hc₂, hc₂'⟩⟩ := hwin I hI (y : ℤ) hIy
    simp only [Int.toNat_natCast] at hc₁' hc₂'
    have hm := hiv c₁ c₂ _ hc₁ hc₂ hc₁' hc₂'
    exact own_out (Ne.symm hne) h2 h1 hn hnr hm
  · have hyiv : y ∈ iv := hw y (QRM7.ll_leafIv_foot h hf.1 hs l hl y hy)
    have hp'l : p' ∈ QUY1Tree.lpos (QPBXY.rootT F γ L ω j i) :=
      (QUY1Tree.mem_lpos _ _).2 ⟨_, hleaf, trivial⟩
    have hcell : QUY1Tree.rootCell (St F γ ω L j) y ∈
        QUY1Tree.leafCells (QPBXY.rootT F γ L ω j i) (QUY1Tree.rootCell (St F γ ω L j)) p' := by
      simp only [QUY1Tree.leafCells, QUY1Tree.leafIv, hleaf]
      exact Finset.mem_image_of_mem _ hyiv
    have he := nrep_unique hnr (QUY1Tree.below_sub _ _ hl) hp'l hl' hcell
    subst he
    have hpre : q ++ [0] <+: q' := (Finset.mem_filter.1 hl).2.trans hp'
    obtain ⟨r, hr⟩ := hpre
    exact h1 ⟨0, r, zero_le_one, by simpa using hr.symm⟩


/-- **`W7OwnStop` for every family with a legal run** (`θ ≤ 1`, any cut family). -/
theorem w7OwnStop_of_legal {F : RuleFam} {γ C θ0 β' θ : ℝ} {K : Count.Consts} {cut : CutFam F γ}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (hθ : θ ≤ 1) : W7OwnStop F γ cut θ := by
  intro L ω j i t hf τ hτ _ e q ⟨he, hr, ⟨q', hsh', hst⟩, hq⟩
  obtain ⟨q'', hq'', hsh⟩ := QRL6G.tagPF_shO hτ he hr
  have h1 : q'' = q := List.append_cancel_left (hq''.symm.trans hq)
  subst h1
  by_cases hqq : q'' = q'
  · subst hqq; exact hst
  · exact w7t_twin_stop h hθ hf hsh hsh' hqq (w7t_twin_not_nested F γ hsh hsh')
      (w7t_twin_not_nested F γ hsh' hsh)

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`W7OwnStop` at F3g** (the frozen leaf of `QRM7W7G`, unchanged). -/
theorem w7OwnStop_F3g (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) :
    W7OwnStop (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (2 / 3) :=
  w7OwnStop_of_legal (QXFinal.legal_X P.densityBound hγ) (by norm_num)

/-- **`BudZspanR` at F3g with no W7 leaf.** -/
theorem budZspanR_F3g_final (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (KA p' : ℝ) (ps : ZsO (F3g Crec P QUConst.qStar) γ) :
    BudZspanR (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QPBXY.kTg Crec)
      (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') (QRL6V2.zsQ₀ Crec P γ) ps) :=
  budZspanR_F3gO P hγ KA p' ps (w7OwnStop_F3g P hγ)

end QRM7
