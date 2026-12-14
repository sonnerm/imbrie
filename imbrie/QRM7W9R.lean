import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QRClsKP
import imbrie.QXFinal3

/-! # QRM7W9R · M7 W9: `RootIvStmt` proved at F3g

Round of 2026-12-09, Sonnet. Log: `QR_M7_W9R_log.md`. New file; no existing file edited. The former
`w9_budThinR_F3g_of_tail` (`BudThinR` from `TailBridgeStmt`) and `QRClsKP.clsSlotsg_KP_tail` (`clsSlotsg_KP` from
`TailBridgeStmt` and `TagSumW`) were removed as unused (now in the attic).

`projRoot` is the `projC`-image of `rootCells`; along the canonical legal run (unit box, from `CapFail`)
`rootCells (rootT i) = book(i)` (cover `CGood.ord` and `NGood.ord`), the booking is an interval of cells
(`WellFormed.j2`), and `projC` is monotone with steps `≤ 1`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT2Cover QPBXTC QXFinal3

namespace QRM7

/-! ## `projC` is monotone with steps `≤ 1` -/

section Proj

theorem projC_succ_le (O : Finset ℕ) (c : ℕ) : projC O (c + 1) ≤ projC O c + 1 := by
  unfold projC
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · exact Nat.le_succ _
  · exact Finset.card_insert_le c _

/-- Discrete intermediate value: `projC` takes every value between its values at `c1 ≤ c2` on `[c1, c2]`. -/
theorem projC_ivt (O : Finset ℕ) {c1 c2 u : ℕ} (h : c1 ≤ c2) (h1 : projC O c1 ≤ u) (h2 : u ≤ projC O c2) :
    ∃ c, c1 ≤ c ∧ c ≤ c2 ∧ projC O c = u := by
  induction c2, h using Nat.le_induction with
  | base => exact ⟨c1, le_rfl, le_rfl, le_antisymm h1 h2⟩
  | succ n hn ih =>
    by_cases hu : u ≤ projC O n
    · obtain ⟨c, a, b, e⟩ := ih hu
      exact ⟨c, a, by omega, e⟩
    · have := projC_succ_le O n
      exact ⟨n + 1, by omega, le_rfl, by omega⟩

end Proj

/-! ## The root cells are the booking -/

section Cells
variable {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

theorem rootCells_eq_book (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) (i : (St F γ ω L j).ord.idx) :
    QUY1Tree.rootCells (QPBXY.rootT F γ L ω j i) (QUY1Tree.rootCell (St F γ ω L j)) =
      ((St F γ ω L j).ord.entry i).book.image Fin.val := by
  apply Finset.Subset.antisymm
  · intro z hz
    unfold QUY1Tree.rootCells at hz
    obtain ⟨l, hl, hz⟩ := Finset.mem_biUnion.1 hz
    unfold QUY1Tree.leafCells at hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    have hls := QPBXTCCover.leafIv_sub _ l y hy
    have hN := ((QPBXTCCover.nGood_runTrees h hω L j).ord i).1 hls
    unfold QUBxTree.sitesN at hN
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 hN
    have hxb := (PX.Partition.mem_phys _).1 hx
    refine Finset.mem_image.2 ⟨_, hxb, ?_⟩
    have hyL : y < L := by rw [← hxy]; exact x.isLt
    have : x = ⟨y, hyL⟩ := Fin.ext hxy
    subst this
    simp [QUY1Tree.rootCell, hyL]
  · exact QUTreeCover.rootCover_of_hit ((QUTreeCover.cGood_runTrees h hω L j).ord i)

/-- **`RootIvStmt` for every family with a legal run.** -/
theorem rootIv_of_legal (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) : RootIvStmt F γ := by
  intro L ω j i t hf a b u ha hb hau hub
  have hω : AJGood.UnitBox ω := hf.1
  have hX := (QPFacts.run_inv h hω L j).1.wf
  have hbk := (hX.j2.ord i).2.2.2
  unfold projRoot at ha hb ⊢
  rw [rootCells_eq_book h hω L j i] at ha hb ⊢
  obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨z2, hz2, rfl⟩ := Finset.mem_image.1 hb
  obtain ⟨c1, hc1, rfl⟩ := Finset.mem_image.1 hz1
  obtain ⟨c2, hc2, rfl⟩ := Finset.mem_image.1 hz2
  rcases le_total (c1 : ℕ) c2 with hc | hc
  · obtain ⟨c, k1, k2, e⟩ := projC_ivt _ hc hau hub
    have hcn : c < (St F γ ω L j).part.n := lt_of_le_of_lt k2 c2.isLt
    have hcb : (⟨c, hcn⟩ : Fin _) ∈ ((St F γ ω L j).ord.entry i).book :=
      hbk c1 c2 ⟨c, hcn⟩ hc1 hc2 k1 k2
    exact Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨⟨c, hcn⟩, hcb, rfl⟩, e⟩
  · have := projC_mono (repF F γ L ω j i) hc
    have e : projC (repF F γ L ω j i) c2 = u := by omega
    exact Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨c2, hc2, rfl⟩, e⟩

end Cells

/-! ## The consumers at F3g -/

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`RootIvStmt` at F3g** (only `InRange`, which gives the legal run). -/
theorem rootIvStmt_F3g {P : DisorderLaw} {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) :
    RootIvStmt (F3g Crec P QUConst.qStar) γ :=
  rootIv_of_legal (QXFinal.legal_X P.densityBound hγ)

end F3g

end QRM7
