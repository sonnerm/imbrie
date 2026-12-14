import imbrie.QPBXTCStopRule
import imbrie.QPBXTCKept
import imbrie.QPBXTCRows

/-! # QPBXTCStopTransfer · the TERMS-C pieces at the corrected rule (package STOP-G)

Round QA (2026-12-08), package **STOP-G**; log `QP_STOPG_log.md`.

Transfer of the Sonnet pieces of `BX_workorder5_termsC.md` §2 to `YRuleF3CG` (`QPBXTCStopRule`),
as far as they build at the time of writing (`QPBXTCKept`, `QPBXTCRows`; `QPBXTCCover` needs no
transfer: `NodeCoverStmt` does not mention the rule).

* **KEPT** (C2) transfers verbatim: `QPBXTCKept.kept` is stated for every `YRuleC` (`kept_F3G`).
* **ROWS-ALL** (C7) is stated at `QPBXY.cutY` (`RowsAllStmtC` hard-codes `ltYC`), but its proof
  `QPBXTCRows.rowsAll_of_legal` uses the cut only through `labelingsC_all`, which holds for every
  plan. `rowsAll_every_of_legal` is that proof with the cut quantified (`RowsAllEveryCutStmt`);
  then `rowsAllCx_of_every` gives ROWS-ALL at every cut family, in particular at `cutYG`
  (`rowsAll_F3G`), and at `cutY` it is the old statement (`rowsAllStmtCx_cutY`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RP QPBXTCRows

namespace QPBXTCStop

/-- **KEPT at the corrected rule at `F3`** (`QPBXTCKept.kept`, every rule). -/
theorem kept_F3G {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) : QPBXTC.KeptStmtC (YRuleF3CG P q γ) :=
  QPBXTCKept.kept (fun ω L t g => QUWt.window_F3 hγ ω L t g) (QXFinal.eps_X hγ).1
    (QPConstEx.τT_pos _) (YRuleF3CG P q γ)

section Root
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- **ROWS-ALL for every cut** (the proof of `QPBXTCRows.rowsAll_of_legal`, cut quantified). -/
theorem rowsAll_every_of_legal (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hs : (F.P γ).s ≤ 12) : RowsAllEveryCutStmt F γ := by
  intro L ω j i t hf cut' τ hτ p hp r hr
  have hinv := QPFacts.run_inv h hf.1 L j
  have hW : WellFormed (F.Pr γ ω) ω 0 (QPT2Cover.St F γ ω L j) := hinv.1.wf
  have hb : I1RPShell.Book (F.runAt γ ω L j).1 := book_of_wf hW
  have ht : t ∈ Weak.shells (QPT2Cover.St F γ ω L j) i :=
    (Finset.mem_filter.1 hf.2.2.2.2.1).1
  set ctx := ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (QPT2Cover.St F γ ω L j) i with hctx
  have hbook : ∀ y ∈ QUBxTree.sitesN (QPT2Cover.St F γ ω L j) ((QPT2Cover.St F γ ω L j).ord.entry i).book,
      ctx.lo ≤ (y : ℤ) ∧ (y : ℤ) ≤ ctx.hi := fun y hy =>
    QUBxRowsSrc.mem_ctxG_of_book (F.Pr γ ω) (F.runAt γ ω L j).2 (QPT2Cover.St F γ ω L j) i hy
  have htb : ∀ y ∈ QUBxTree.sitesN (QPT2Cover.St F γ ω L j)
      (Weak.tBook (QPT2Cover.St F γ ω L j) i t), ctx.lo ≤ (y : ℤ) ∧ (y : ℤ) ≤ ctx.hi := by
    intro y hy
    obtain ⟨s, hs', rfl⟩ := Finset.mem_image.1 hy
    have hc := (Partition.mem_phys _).1 hs'
    unfold Weak.tBook at hc
    rcases Finset.mem_union.1 hc with hc | hc
    · exact hbook _ (Finset.mem_image.2 ⟨s, (Partition.mem_phys _).2 hc, rfl⟩)
    · obtain ⟨B, hB, hcB⟩ := mem_foldr_union _ _ hc
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hB
      obtain ⟨hA, hAB, hcard⟩ := QUTreeConn.conn_facts hW ht ha
      have hcard' : ((QPT2Cover.St F γ ω L j).atom a).book.card ≤
          12 * (F.Pr γ ω).a (QPT2Cover.St F γ ω L j).k :=
        hcard.trans (Nat.mul_le_mul_right _ hs)
      exact QUTreeConn.sites_in_ctx (F.Pr γ ω) hinv.2.1.part hinv.2.2.cells_disjoint i
        (hW.j2.ord i).2.2 hA hAB hcard'
        (Finset.mem_image.2 ⟨s, (Partition.mem_phys _).2 hcB, rfl⟩)
  have hroot : CWin (SOR ctx j) (QPBXTC.texShellAtC F γ ω L j i t) := by
    refine ⟨⟨le_rfl, fun I hI => ?_⟩, ?_, fun k => trivial⟩
    · obtain ⟨a, ha, b, hb', h1, h2⟩ := win_tBook (F.Pr γ ω) j hb ht I hI
      exact ⟨(htb a ha).1.trans h1, h2.trans (htb b hb').2⟩
    · exact CWin.mono (fun σ hσ => sor_of_sob hbook hσ) _ ((cgood_texCAt h hf.1 L j).ord i)
  have hall : CAll (SOR ctx j) τ := labelingsC_all _ _ _ hroot τ hτ
  obtain ⟨hp1, hp2⟩ := shellRows_toL _ _ _ τ hall p hp
  obtain ⟨z, z', hr'⟩ := hp2 r hr
  obtain ⟨e1, e2⟩ := krows_spec _ _ _ _ _ hr'
  have := hp1.2 r.I e2
  exact ⟨e1 ▸ hp1.1, this.1, this.2⟩

end Root

/-- **ROWS-ALL at the corrected cut at `F3`.** -/
theorem rowsAll_F3G (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ)
    (hγ : (QXFinal3.F3 P q).InRange γ) :
    RowsAllStmtCx (QXFinal3.F3 P q) γ (cutYG (QXFinal3.F3 P q) γ (2 / 3)) :=
  rowsAllCx_of_every _ _ _
    (rowsAll_every_of_legal (QXFinal.legal_X P.densityBound hγ) (QUTreeF3.s_le_F3 P q γ))

end QPBXTCStop
