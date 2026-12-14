import imbrie.QFClsB1

/-! # QFClsHP · probe cls-r3-hp: the host-port case at connectors (premises of the `factT` argument)

QA workflow, input `cls`, round 3, Sonnet worker.  Log: `imbrie/QF_CLS_cls-r3-hp.md`.  New file.

Checks of the run premises used by the lead's argument (`QF_CLS_log_r3.md` §2.1) that a host shell `N1` whose
principal is active at a port inside the long side of a node `H` in a connector of `N1` is either excluded from the
tail of `H` (positive span) or a group anchor (zero span):

* `cells_iv_of_cover` (premise (a), generic form): the interval argument inside `QRL6V2C2.cellIv_of_GC`, for any
  set of leaf sites.  It shows what the per-part statement needs: an interval `iv` of sites, the leaf sites of the
  part inside `iv`, and the cover of `iv` by the part's leaf cells.
* `union_not_part` (premise (a), negative): an interval of cells for the union (what `cellIv_of_GC` gives) does not
  give an interval for the principal alone.
* `nested_grade_lt` (premise (c)): a row strictly inside another node (`NodeIn`) has strictly smaller grade, for
  non-root entries (`QRL6D.chainClockR`, `QRL6A.sow_of_tag`, monotonicity of `a`).
* `host_mass_floor` (premises (b) + (c)): the grade of a node inside the node at `q₁` is `< 2 · msub (q₁ ++ [0])`;
  no density or `Z` hypothesis is used.
* `gMass_below_sub` (premise (d)): `gMass` of the leaf set under a position is `msub` of the position.
* `mem_maxZ_of_host` (anchor claim): a zero-span host principal with a cell, inside which sits a node of positive
  projected length, is a maximal zero-span position `∈ maxZ`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPBXW QPT2Cat QPT2Cover QPT2Code QPBXT
  QPBXTC QPBXTCStop QXFinal3

namespace QFClsHP

open PP PX.FH CLEx QUCovWeight QPBXTCSel QPBXTCCert QPBXTCCertB QPBXTCCertP QPBXTCCertY QPBXTCCertYC
  QUY2Erase QPBXTCCls QPClsWin QRL6 QRM7 QFClsW9

/-! ## (a) intervals: what the per-part statement needs -/

/-- **Generic form of the interval argument of `QRL6V2C2.cellIv_of_GC`.**  If `iv` is an interval of sites,
`lv ⊆ iv` is a set of leaf sites and every site of `iv` lies in a root cell of a leaf site of `lv`, then the root
cells of `lv` form an interval (`QRL6V2C.IsIv`).  Applied with `lv = lsites pr` and `iv = sitesN book` it gives the
principal's cell interval (`QFClsMg.prin_cover` supplies the cover and containment); applied to a connector atom it
needs `I1RPShell.Book` (`pos`), `NGood.atom`, `CGood.atom`. -/
theorem cells_iv_of_cover {L : ℕ} (X : State L) {iv lv : Finset ℕ}
    (hint : ∀ a ∈ iv, ∀ b ∈ iv, ∀ x, a ≤ x → x ≤ b → x ∈ iv) (hsub : lv ⊆ iv)
    (hL : ∀ s ∈ iv, s < L)
    (hcell : ∀ s ∈ iv, QUY1Tree.rootCell X s ∈ lv.image (QUY1Tree.rootCell X)) :
    QRL6V2C.IsIv (· ∈ lv.image (QUY1Tree.rootCell X)) := by
  intro c₁ c₂ c h1 h2 hc1 hc2
  obtain ⟨l₁, hl₁, rfl⟩ := Finset.mem_image.1 h1
  obtain ⟨l₂, hl₂, rfl⟩ := Finset.mem_image.1 h2
  have i₁ := hsub hl₁
  have i₂ := hsub hl₂
  have L₁ := hL _ i₁
  have L₂ := hL _ i₂
  rcases eq_or_lt_of_le hc1 with e | hlt1
  · rw [← e]; exact h1
  rcases eq_or_lt_of_le hc2 with e | hlt2
  · rw [e]; exact h2
  have hcn : c < X.part.n := by
    have : QUY1Tree.rootCell X l₂ < X.part.n := by
      simp only [QUY1Tree.rootCell, L₂, ↓reduceDIte]; exact Fin.isLt _
    omega
  obtain ⟨z, hz⟩ := X.part.cell_nonempty ⟨c, hcn⟩
  have hz' : QUY1Tree.rootCell X z = c := by
    simp only [QUY1Tree.rootCell, z.isLt, ↓reduceDIte, Fin.eta]
    rw [X.part.cellOf_eq hz]
  have lt1 : l₁ < z := by
    have := X.part.cell_lt (j := X.part.cellOf ⟨l₁, L₁⟩) (j' := ⟨c, hcn⟩)
      (by simp only [QUY1Tree.rootCell, L₁, ↓reduceDIte] at hlt1; exact Fin.lt_def.2 hlt1)
      (X.part.mem_cellOf _) hz
    exact this
  have lt2 : z < l₂ := by
    have := X.part.cell_lt (j := ⟨c, hcn⟩) (j' := X.part.cellOf ⟨l₂, L₂⟩)
      (by simp only [QUY1Tree.rootCell, L₂, ↓reduceDIte] at hlt2; exact Fin.lt_def.2 hlt2)
      hz (X.part.mem_cellOf _)
    exact this
  have hzi : (z : ℕ) ∈ iv := hint _ i₁ _ i₂ _ (le_of_lt lt1) (le_of_lt lt2)
  rw [← hz']
  exact hcell _ hzi

/-- **The union does not give the parts** (premise (a), negative).  Two parts whose cell sets are `{0, 2}` and
`{1}` have the interval `{0, 1, 2}` as union, but the first is not an interval.  So `GC`/`cellIv_of_GC` (which is a
statement about `lsites pr ∪ lsites cs`) does not by itself give the cells of the principal as an interval; the
per-part clause has to be added to `GC` (or derived from the state invariants). -/
theorem union_not_part :
    QRL6V2C.IsIv (· ∈ ({0, 2} ∪ {1} : Finset ℕ)) ∧ ¬ QRL6V2C.IsIv (· ∈ ({0, 2} : Finset ℕ)) := by
  refine ⟨?_, ?_⟩
  · intro c₁ c₂ c h1 h2 hc1 hc2
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
    omega
  · intro h
    have := h 0 2 1 (by simp) (by simp) (by omega) (by omega)
    simp at this

/-! ## (d) mass of a leaf set -/

section Mass
variable (F : RuleFam) (γ : ℝ)

/-- **(d)**: `gMass` of the leaves under a valid position is `msub` of the position. -/
theorem gMass_below_sub {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx} {p : List ℕ} {y : QUBxTree.AT}
    (hy : QUY1Tree.sub (QPBXY.rootT F γ L ω j i) p = some y) :
    gMass F γ L ω j i (QUY1Tree.below (QPBXY.rootT F γ L ω j i) p) =
      QUY1Tree.msub (QPBXY.rootT F γ L ω j i) p := by
  unfold gMass
  exact (QUY1Tree.msub_eq_sum hy).symm

end Mass

/-! ## (c) and (b): grade order and the principal mass floor of a host -/

section Grade
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)

theorem a_mono : Monotone QPConstEx.aT := by
  apply monotone_nat_of_le_succ
  intro n
  have := (QPConstEx.aT_ratio_nat n).1
  omega

/-- **(c)**: a non-root tagged entry strictly inside the node of another non-root entry has a strictly smaller
grade.  Clocks: `QRL6D.chainClockR`; brackets: `QRL6A.sow_of_tag`; then
`grade e₂ < a (c₂ + 2) ≤ a (c₁ + 1) ≤ grade e₁`. -/
theorem nested_grade_lt {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P QUConst.qStar) γ ω L j).ord.idx}
    {t : ShellIx (St (F3g Crec P QUConst.qStar) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P QUConst.qStar) γ L ω j i t) {τ : CLEx L}
    (hτ : τ ∈ ltYCx (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) L ω j i t)
    (hne : lEvalC τ ≠ 0) {e₁ e₂ : List ℕ × SInfo L × KRow}
    (h₁ : e₁ ∈ tagPF (F3g Crec P QUConst.qStar) γ ω τ) (h₂ : e₂ ∈ tagPF (F3g Crec P QUConst.qStar) γ ω τ)
    (hr₁ : rootInfo τ ≠ some e₁.2.1) (hr₂ : rootInfo τ ≠ some e₂.2.1) (hin : NodeIn e₁.1 e₂.1) :
    e₂.2.1.grade < e₁.2.1.grade := by
  have hleg := QXFinal.legal_X P.densityBound hγ
  have hP : ((F3g Crec P QUConst.qStar).Pr γ ω).Valid :=
    SH.withRq_valid (F3g Crec P QUConst.qStar).bp hleg.valid
  have hC := QPBXBitsInv.F3_Cphg (Crec := Crec) (P := P) (q := QUConst.qStar) γ ω
  have hmap : (tagPF (F3g Crec P QUConst.qStar) γ ω τ).map Prod.snd =
      tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ := QRL6F.pfTagP_map_snd _ _ τ []
  have hx₁ : e₁.2 ∈ tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ := hmap ▸ List.mem_map_of_mem (f := Prod.snd) h₁
  have hx₂ : e₂.2 ∈ tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ := hmap ▸ List.mem_map_of_mem (f := Prod.snd) h₂
  have s₁ := QRL6A.sow_of_tag hleg hf.1 hP hC hτ hx₁ hr₁
  have s₂ := QRL6A.sow_of_tag hleg hf.1 hP hC hτ hx₂ hr₂
  have hclk := ((QRL6D.chainClockR (F3g Crec P QUConst.qStar) γ _) L ω j i t hf τ hτ hne).2 e₁ h₁ e₂ h₂ hin
  have hm := a_mono (show e₂.2.1.clock + 2 ≤ e₁.2.1.clock + 1 by omega)
  obtain ⟨lo₁, -, -⟩ := s₁
  obtain ⟨-, hi₂, -⟩ := s₂
  exact lt_of_lt_of_le hi₂ (le_trans hm lo₁)

/-- **(b) + (c)**: for entries `e₁` (a host node at `[0,0] ++ q₁`) and `e₂` strictly inside it, if the host's
principal position has a leaf, then `grade e₂ < 2 · msub (q₁ ++ [0])`: the principal mass floor of the host,
with no density or `Z` hypothesis. -/
theorem host_mass_floor {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P QUConst.qStar) γ ω L j).ord.idx}
    {t : ShellIx (St (F3g Crec P QUConst.qStar) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P QUConst.qStar) γ L ω j i t) {τ : CLEx L}
    (hτ : τ ∈ ltYCx (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) L ω j i t)
    (hne : lEvalC τ ≠ 0) {e₁ e₂ : List ℕ × SInfo L × KRow}
    (h₁ : e₁ ∈ tagPF (F3g Crec P QUConst.qStar) γ ω τ) (h₂ : e₂ ∈ tagPF (F3g Crec P QUConst.qStar) γ ω τ)
    (hr₁ : rootInfo τ ≠ some e₁.2.1) (hr₂ : rootInfo τ ≠ some e₂.2.1) (hin : NodeIn e₁.1 e₂.1)
    {q₁ : List ℕ} (hq₁ : e₁.1 = [0, 0] ++ q₁)
    (hleaf : (QUY1Tree.below (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) (q₁ ++ [0])).Nonempty) :
    (∃ y, QUY1Tree.sub (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) (q₁ ++ [0]) = some y) ∧
      e₂.2.1.grade < 2 * QUY1Tree.msub (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) (q₁ ++ [0]) := by
  have hlt := nested_grade_lt (Crec := Crec) P hγ hf hτ hne h₁ h₂ hr₁ hr₂ hin
  have hmap : (tagPF (F3g Crec P QUConst.qStar) γ ω τ).map Prod.snd =
      tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ := QRL6F.pfTagP_map_snd _ _ τ []
  have hx₁ : e₁.2 ∈ tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ := hmap ▸ List.mem_map_of_mem (f := Prod.snd) h₁
  obtain ⟨q, hq, hsh⟩ := QRL6G.tagPF_shO hτ h₁ hr₁
  have hqq : q = q₁ := List.append_cancel_left (hq.symm.trans hq₁)
  subst hqq
  obtain ⟨hv, hgr⟩ := QFClsB1.w6p_mass2 (Crec := Crec) P hγ hf hτ hx₁ hr₁ hsh hleaf
  have hgr' : e₁.2.1.grade ≤ 2 * QUY1Tree.msub (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) (q ++ [0]) := hgr
  exact ⟨hv, by omega⟩

end Grade

/-! ## The anchor claim: a zero-span host principal is a maximal zero-span position -/

section Anchor
variable (F : RuleFam) (γ : ℝ)

theorem below_mono_prefix (t : QUBxTree.AT) {p p' : List ℕ} (h : p <+: p') :
    QUY1Tree.below t p' ⊆ QUY1Tree.below t p := by
  intro l hl
  simp only [QUY1Tree.below, Finset.mem_filter] at hl ⊢
  exact ⟨hl.1, h.trans hl.2⟩

theorem zpl_mono {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx} {p p' : List ℕ}
    (h : p <+: p') : zpl F γ L ω j i p' ≤ zpl F γ L ω j i p := by
  unfold zpl QUY1Frontier.plen
  apply Finset.card_le_card
  apply Finset.sdiff_subset_sdiff _ (le_refl _)
  exact Finset.biUnion_subset_biUnion_of_subset_left _ (below_mono_prefix _ h)

/-- **A zero-span host principal is in `maxZ`.**  Let the host be at `q₁` and `qH` be the position of a node
inside its connectors (`qH = q₁ ++ 1 :: r`), whose principal position `qH ++ [0]` has positive projected length.
If the host's principal position `q₁ ++ [0]` is a prefix of a leaf, has projected length `0` and a cell, it is a
maximal zero-span position: every proper prefix of it contains the leaves under `qH ++ [0]`. -/
theorem mem_maxZ_of_host {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx} {q₁ r : List ℕ}
    (hleaf : ∃ l ∈ QUY1Tree.lpos (QPBXY.rootT F γ L ω j i), (q₁ ++ [0]) <+: l)
    (hz : zpl F γ L ω j i (q₁ ++ [0]) = 0) (hc : (zcells F γ L ω j i (q₁ ++ [0])).Nonempty)
    (hH : 0 < zpl F γ L ω j i (q₁ ++ 1 :: r ++ [0])) :
    (q₁ ++ [0]) ∈ maxZ F γ L ω j i := by
  rw [mem_maxZ]
  refine ⟨hleaf, hz, hc, ?_⟩
  intro p' hp' hne
  have hlen : p'.length ≤ q₁.length := by
    have h1 := hp'.length_le
    have h2 : p'.length ≠ (q₁ ++ [0]).length := fun h => hne (hp'.eq_of_length h)
    simp at h1 h2
    omega
  have hp1 : p' <+: q₁ := List.prefix_of_prefix_length_le hp' (List.prefix_append _ _) hlen
  have hp2 : p' <+: (q₁ ++ 1 :: r ++ [0]) := by
    refine hp1.trans ?_
    exact ⟨1 :: r ++ [0], by simp⟩
  exact lt_of_lt_of_le hH (zpl_mono F γ hp2)

end Anchor

end QFClsHP
