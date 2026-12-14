import imbrie.QFClsW9
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCCls
import imbrie.QPBXTCStopRule
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPClsWin
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QRL6
import imbrie.QRM7
import imbrie.QRM7LL
import imbrie.QRM7W6P
import imbrie.QRM7W7G
import imbrie.QRM7W7K
import imbrie.QRM7W9G
import imbrie.QXFinal3

/-! # QFClsB1 · sub-leaf B1 (`NodeSpan2Stmt`) at `F3g` with `Z = zsQ₀`

New file; no existing file edited. The factor-2 variant of `QRM7.w6p_mass` (crowd case through the factor-2
paid-mass bound `grade_lt_two_mul_paid`), then `NodeSpan2Stmt` as in `QRM7.projWideR_F3g`, with the min and max
non-repeated cell of the principal's cells.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX QPT2Cat QPT2Cover QPBXT QPBXTC QPBXTCStop QXFinal3

namespace QFClsB1

open QPBXTCCertYC QPBXTCCls QPClsWin QRL6 QRM7

/-- **Factor-2 grade bound**: `n < a_{c+1}` and `ms ≥ ⌊(39/40) a_c⌋` give `n < 2 ms`. -/
theorem grade_lt_two_mul_paid (c n ms : ℕ) (hc : 1 ≤ c) (hn : n < QPConstEx.aT (c + 1))
    (hms : ⌊(39 / 40 : ℝ) * (QPConstEx.aT c : ℝ)⌋₊ ≤ ms) : n < 2 * ms := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have h40 := QPConstEx.aT_ge c'
  have h2 := (QPConstEx.aT_ratio_nat (c' + 1)).2
  have hl := Nat.lt_floor_add_one ((39 / 40 : ℝ) * (QPConstEx.aT (c' + 1) : ℝ))
  have h1 : 39 * QPConstEx.aT (c' + 1) < 40 * (⌊(39 / 40 : ℝ) * (QPConstEx.aT (c' + 1) : ℝ)⌋₊ + 1) := by
    have : (39 * QPConstEx.aT (c' + 1) : ℝ) <
        40 * ((⌊(39 / 40 : ℝ) * (QPConstEx.aT (c' + 1) : ℝ)⌋₊ : ℝ) + 1) := by linarith
    exact_mod_cast this
  omega

section Main
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)

/-- **Factor-2 version of `QRM7.w6p_mass`.** -/
theorem w6p_mass2 {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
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
      σ.grade ≤ 2 * QUY1Tree.msub (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) (q ++ [0]) := by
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
        have := grade_lt_two_mul_paid m.k σ.grade ms hc1 h2' hms
        omega
    · exfalso
      have he : QUY1Tree.below (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) (q ++ [0]) = ∅ := by
        have : p'.length < (q ++ [0]).length := by simp; omega
        exact QRL6V2CLink.below_empty_of_leaf hp' (hp.trans (List.prefix_append _ _)) this
      rw [he] at hne
      exact Finset.not_nonempty_empty hne

/-- **B1 at `F3g`, `Z = zsQ₀`.** -/
theorem nodeSpan2_F3g {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) :
    QFClsW9.NodeSpan2Stmt (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (QRL6V2.zsQ₀ Crec P γ) := by
  intro L ω j i t hf τ hτ x hx hr hnz hg q hsh
  obtain ⟨σ, κ⟩ := x
  simp only at hr hnz hg hsh ⊢
  have hleg := QXFinal.legal_X P.densityBound hγ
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
  have hplen : ∑ l ∈ G, QUY1Tree.leafMass T l <
      QUY1Frontier.plen (QUY1Tree.lpos T) (QUY1Tree.leafCells T ρ) G := by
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
  obtain ⟨hv, hgr⟩ := w6p_mass2 (Crec := Crec) P hγ hf hτ hx hr hsh hGne
  obtain ⟨y0, hy0⟩ := hv
  have hmsum : QUY1Tree.msub T (q ++ [0]) = ∑ l ∈ G, QUY1Tree.leafMass T l :=
    QUY1Tree.msub_eq_sum hy0
  set S := G.biUnion (QUY1Tree.leafCells T ρ) \
    QUY1Frontier.rep (QUY1Tree.lpos T) (QUY1Tree.leafCells T ρ) with hS
  have hcard : S.card = QUY1Frontier.plen (QUY1Tree.lpos T) (QUY1Tree.leafCells T ρ) G := rfl
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hy : ∀ n ∈ S, ∃ y : ℕ, ρ y = n ∧ FootN σ (y : ℤ) := by
    intro n hn
    obtain ⟨hn1, -⟩ := Finset.mem_sdiff.1 hn
    obtain ⟨l, hl, hl'⟩ := Finset.mem_biUnion.1 hn1
    simp only [QUY1Tree.leafCells, Finset.mem_image] at hl'
    obtain ⟨y, hy, rfl⟩ := hl'
    exact ⟨y, rfl, QRM7.ll_leafIv_foot hleg hf.1 hsh l hl y hy⟩
  have hnrep : ∀ n ∈ S, n ∉ repF (F3g Crec P QUConst.qStar) γ L ω j i :=
    fun n hn => (Finset.mem_sdiff.1 hn).2
  have hzc : ∀ n ∈ S, n ∈ zcells (F3g Crec P QUConst.qStar) γ L ω j i (q ++ [0]) :=
    fun n hn => (Finset.mem_sdiff.1 hn).1
  have hhull : ∀ n ∈ S, ProjHull ρ (repF (F3g Crec P QUConst.qStar) γ L ω j i) σ
      (projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) n) := by
    intro n hn
    obtain ⟨y, hyn, hfy⟩ := hy n hn
    refine ⟨(y : ℤ), (y : ℤ), hfy, hfy, ?_, ?_⟩ <;>
      · unfold piS; simp only [Int.toNat_natCast]; rw [hyn]
  have hspread := projC_spread (repF (F3g Crec P QUConst.qStar) γ L ω j i) S hnrep hSne
  refine ⟨S.min' hSne, hzc _ (S.min'_mem hSne), S.max' hSne, hzc _ (S.max'_mem hSne),
    hnrep _ (S.min'_mem hSne), hnrep _ (S.max'_mem hSne), S.min'_le _ (S.max'_mem hSne),
    hhull _ (S.min'_mem hSne), hhull _ (S.max'_mem hSne), ?_⟩
  have hgr' : σ.grade ≤ 2 * QUY1Tree.msub T (q ++ [0]) := hgr
  have hm1 : QUY1Tree.msub T (q ++ [0]) < S.card := by rw [hmsum, hcard]; exact hplen
  have hg' : 144 < σ.grade := hg
  omega

end Main

end QFClsB1
