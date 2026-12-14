import imbrie.QRM7W6b
import imbrie.QRM7LL
import imbrie.QRM7W7K
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QXFinal3
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QRL6

/-! # QRM7W6P · M7 W6 leaf `ProjWideR` at `F3g` (proved, no new leaf)

New file; no existing file edited. See `QR_M7_PROJWIDE_log.md`.

Argument for a non-root node `x` of `tagF` with `¬ zsQ₀ x.1` and `144 < grade`:
1. `x` sits at an occurrence `q` of `rootE` (`tagPF_shO`); `¬ zsQ₀` means no occurrence of `x.1` has a stop principal,
   in particular `¬ StopAt (q ++ [0])`, so the principal is not `2/3`-dense: `plen > Σ_{below} leafMass`
   (`s = 3`, `ml = 3 · leafMass`).
2. `below (q ++ [0])` nonempty (else dense), hence the principal sits inside the tree (the "inside a crowd leaf"
   case of W7 is excluded by `¬ StopAt`: empty `below` is dense) and `grade ≤ 4 · msub (q ++ [0])`
   (split: `= grade`, `w7g_split_of_concl`; crowd leaf: `w7k_crowdK_F3g`'s computation).
   With `msub = Σ_{below} leafMass` (`msub_eq_sum`), `plen ≥ 38`.
3. The `plen` non-repeated cells are `ρ y` for window sites `y` (`ll_leafIv_foot`); non-repeated cells are
   counted by `projC`, so min and max differ by `≥ plen - 1 ≥ 37 ≥ 2s + 1 = 7`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPBXM QPT2Cat QPT2Cover QPBXT
  QPBXTC QPBXTCStop QXFinal3

namespace QRM7

open PX.FH QPBXTCCertYC QPBXTCCls QPClsWin QRL6

/-! ## 1. Projected spread of non-repeated cells -/

theorem projC_spread (O : Finset ℕ) (S : Finset ℕ) (hS : ∀ n ∈ S, n ∉ O) (hne : S.Nonempty) :
    projC O (S.min' hne) + (S.card - 1) ≤ projC O (S.max' hne) := by
  set m := S.min' hne with hm
  set M := S.max' hne with hM
  have hMS : M ∈ S := S.max'_mem hne
  have hdisj : Disjoint ((Finset.range m).filter fun c => c ∉ O) (S.erase M) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have h1 := (Finset.mem_range.1 (Finset.mem_filter.1 ha).1)
    have h2 : m ≤ a := S.min'_le a (Finset.mem_of_mem_erase hb)
    omega
  have hsub : ((Finset.range m).filter fun c => c ∉ O) ∪ S.erase M ⊆
      (Finset.range M).filter fun c => c ∉ O := by
    intro a ha
    rcases Finset.mem_union.1 ha with h | h
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
      have : m ≤ M := S.min'_le M hMS
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := Finset.mem_range.1 h1; omega), h2⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_erase.1 h
      have : a ≤ M := S.le_max' a h2
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hS a h2⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hMS] at this
  unfold projC
  exact this

/-- Wide spread from a set of distinct non-repeated cells, each the cell of a footprint site. -/
theorem wide_of_cells {L : ℕ} {σ : SInfo L} (ρ : ℕ → ℕ) (O : Finset ℕ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ∉ O) (hy : ∀ n ∈ S, ∃ y : ℕ, ρ y = n ∧ FootN σ (y : ℤ)) (d : ℕ)
    (hc : d + 1 ≤ S.card) :
    ∃ z₁ z₂ : ℤ, FootN σ z₁ ∧ FootN σ z₂ ∧ piS ρ O z₁ + d ≤ piS ρ O z₂ := by
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨y₁, h1, f1⟩ := hy _ (S.min'_mem hne)
  obtain ⟨y₂, h2, f2⟩ := hy _ (S.max'_mem hne)
  refine ⟨y₁, y₂, f1, f2, ?_⟩
  have := projC_spread O S hS hne
  unfold piS
  simp only [Int.toNat_natCast]
  rw [h1, h2]
  omega

/-! ## 2. The mass link at an occurrence -/

section Main
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)

theorem s_F3g (γ : ℝ) : ((QXFinal3.F3g Crec P QUConst.qStar).P γ).s = 3 := by
  rw [(QUY1F3.P_F3g (Crec := Crec))]
  rfl

/-- **The principal of an occurrence that is not a stop sits in the tree and carries a quarter of the grade.** -/
theorem w6p_mass {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P QUConst.qStar) γ ω L j).ord.idx}
    {t : ShellIx (St (F3g Crec P QUConst.qStar) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P QUConst.qStar) γ L ω j i t) {τ : CLEx L}
    (hτ : τ ∈ ltYCx (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) L ω j i t)
    {q : List ℕ} {σ : SInfo L} {κ : KRow}
    (hx : (σ, κ) ∈ tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ)
    (hr : rootInfo τ ≠ some σ)
    (hsh : ShO (QPBXTCLink.rootE (F3g Crec P QUConst.qStar) γ L ω j i) [] q σ)
    (hne : (QUY1Tree.below (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) (q ++ [0])).Nonempty) :
    (∃ y, QUY1Tree.sub (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) (q ++ [0]) = some y) ∧
      σ.grade ≤ 4 * QUY1Tree.msub (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) (q ++ [0]) := by
  have hleg := QXFinal.legal_X P.densityBound hγ
  by_cases hs : W7Split (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) q
  · have hc := QRL6V2CLink.shO_rootT hleg hf.1 hsh
    obtain ⟨hv, hm⟩ := w7g_split_of_concl hc hs
    exact ⟨hv, by rw [hm]; omega⟩
  · have hc := w7k_shO_rootT hleg hf.1 hsh
    rcases hc with ⟨d, iv, x, pr, csT, r, hq', m, hm, hk, hpl⟩ | ⟨p', hp, hlt, k, ms, c, iv, hp'⟩
    · rcases hpl with ⟨y, b, hpr, -⟩ | ⟨ms, hpr, -⟩
      · exact absurd ⟨d, iv, x, y, csT, r, by rw [hq', hpr]⟩ hs
      · subst hpr
        have hleaf : QUY1Tree.sub (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) (q ++ [0]) =
            some (.leaf .crowd ms m.k (QPBXY.natSites m.sites)) := QRL6V2CLink.sub_snoc hq' rfl
        refine ⟨⟨_, hleaf⟩, ?_⟩
        have hmsub : QUY1Tree.msub (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) (q ++ [0]) = ms := by
          unfold QUY1Tree.msub; rw [hleaf]; rfl
        rw [hmsub]
        have hms := w7k_rootT_crowd (F3g Crec P QUConst.qStar) γ L ω j i hleaf
        have hP : ((F3g Crec P QUConst.qStar).Pr γ ω).Valid :=
          SH.withRq_valid (F3g Crec P QUConst.qStar).bp hleg.valid
        have hC := QPBXBitsInv.F3_Cphg (Crec := Crec) (P := P) (q := QUConst.qStar) γ ω
        obtain ⟨-, h2, -⟩ := QRL6A.sow_of_tag hleg hf.1 hP hC hτ hx hr
        have hc1 : 1 ≤ m.k := by omega
        have hash : ((F3g Crec P QUConst.qStar).Pr γ ω).ashell m.k =
            ⌊(39 / 40 : ℝ) * (QPConstEx.aT m.k : ℝ)⌋₊ := by
          have hkc : ((F3g Crec P QUConst.qStar).Pr γ ω).kc ≤ (m.k : ℕ∞) := by
            show (1 : ℕ∞) ≤ _
            exact_mod_cast hc1
          unfold Params.ashell
          simp only [hkc, ↓reduceIte]
          rfl
        rw [hash] at hms
        have h2' : σ.grade < QPConstEx.aT (m.k + 1) := by
          have : m.k + 1 = σ.clock + 2 := by omega
          rw [this]; exact h2
        exact w7k_grade_le m.k σ.grade ms hc1 h2' hms
    · exfalso
      have he : QUY1Tree.below (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) (q ++ [0]) = ∅ := by
        have : p'.length < (q ++ [0]).length := by simp; omega
        exact QRL6V2CLink.below_empty_of_leaf hp' (hp.trans (List.prefix_append _ _)) this
      rw [he] at hne
      exact Finset.not_nonempty_empty hne

/-! ## 3. `ProjWideR` -/

theorem projWideR_F3g {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) :
    ProjWideR (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QRL6V2.zsQ₀ Crec P γ) := by
  intro L ω j i t hf τ hτ hne x hx hr hnz hg
  have hleg := QXFinal.legal_X P.densityBound hγ
  have hmap : (tagPF (F3g Crec P QUConst.qStar) γ ω τ).map Prod.snd =
      tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ := QRL6F.pfTagP_map_snd _ _ τ []
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 (hmap ▸ hx)
  obtain ⟨q, -, hsh⟩ := QRL6G.tagPF_shO hτ he hr
  have hns : ¬ QPBXY.StopAt (F3g Crec P QUConst.qStar) γ (2 / 3) L ω j i (q ++ [0]) :=
    fun hs => hnz ⟨q, hsh, hs⟩
  have hnd : ¬ QUY1Frontier.Dense (QUY1Tree.lpos (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i))
      (QUY1Tree.leafCells (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i)
        (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j)))
      (fun l => ((F3g Crec P QUConst.qStar).P γ).s *
        QUY1Tree.leafMass (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) l) (2 / 3)
      (QUY1Tree.below (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) (q ++ [0])) :=
    fun hd => hns (Or.inr (Or.inr hd))
  set T := QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i with hT
  set G := QUY1Tree.below T (q ++ [0]) with hG
  set ρ := QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j) with hρ
  have hs3 := s_F3g (Crec := Crec) P γ
  -- plen > Σ leafMass
  have hplen : ∑ l ∈ G, QUY1Tree.leafMass T l < QUY1Frontier.plen (QUY1Tree.lpos T) (QUY1Tree.leafCells T ρ) G := by
    unfold QUY1Frontier.Dense at hnd
    rw [not_le] at hnd
    simp only [hs3] at hnd
    rw [← Finset.mul_sum] at hnd
    push_cast at hnd
    by_contra hcon
    rw [not_lt] at hcon
    have : (QUY1Frontier.plen (QUY1Tree.lpos T) (QUY1Tree.leafCells T ρ) G : ℝ) ≤
        ∑ l ∈ G, (QUY1Tree.leafMass T l : ℝ) := by exact_mod_cast hcon
    linarith
  have hGne : G.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    rw [hE] at hplen
    simp [QUY1Frontier.plen] at hplen
  obtain ⟨hv, hgr⟩ := w6p_mass (Crec := Crec) P hγ hf hτ hx hr hsh hGne
  obtain ⟨y0, hy0⟩ := hv
  have hmsum : QUY1Tree.msub T (q ++ [0]) = ∑ l ∈ G, QUY1Tree.leafMass T l := QUY1Tree.msub_eq_sum hy0
  -- the set of non-repeated cells
  set S := G.biUnion (QUY1Tree.leafCells T ρ) \ QUY1Frontier.rep (QUY1Tree.lpos T) (QUY1Tree.leafCells T ρ) with hS
  have hcard : S.card = QUY1Frontier.plen (QUY1Tree.lpos T) (QUY1Tree.leafCells T ρ) G := rfl
  refine wide_of_cells (σ := e.2.1) ρ (repF (F3g Crec P QUConst.qStar) γ L ω j i) S
    (fun n hn => (Finset.mem_sdiff.1 hn).2) (fun n hn => ?_) (2 * ((F3g Crec P QUConst.qStar).P γ).s + 1) ?_
  · obtain ⟨hn1, -⟩ := Finset.mem_sdiff.1 hn
    obtain ⟨l, hl, hl'⟩ := Finset.mem_biUnion.1 hn1
    simp only [QUY1Tree.leafCells, Finset.mem_image] at hl'
    obtain ⟨y, hy, rfl⟩ := hl'
    exact ⟨y, rfl, QRM7.ll_leafIv_foot hleg hf.1 hsh l hl y hy⟩
  · have hgr' : e.2.1.grade ≤ 4 * QUY1Tree.msub T (q ++ [0]) := hgr
    have hg' : 144 < e.2.1.grade := hg
    rw [hcard, hs3]
    omega

end Main

end QRM7
