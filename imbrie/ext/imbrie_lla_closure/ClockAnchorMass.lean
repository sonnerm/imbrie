import imbrie.QFClsB1
import imbrie.Model
import imbrie.PXWeak
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCCls
import imbrie.QPBXTCStopRule
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPClsWin
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QRL6
import imbrie.QRL6V2C
import imbrie.QRM7
import imbrie.QRM7LL
import imbrie.QRM7W7TA
import imbrie.QRM7W9G
import imbrie.QUY1Tree
import imbrie.QXFinal3

/-! At one clock the distinct reached principal trees have disjoint leaf
occurrences, so one anchor per principal costs at most twice the root mass. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX QPT2Cat QPT2Cover QPBXT QPBXTC
  QPBXTCCls QPBXTCStop QPBXTCCertYC QRM7 QRL6 QXFinal3 QPClsWin QRL6V2C QUY1Tree

namespace ImbrieClosure.ClockGapCover

private theorem anchor_union {A B : Finset (ℕ × ℕ)} :
    (∑ a ∈ A ∪ B, a.2) ≤ (∑ a ∈ A, a.2) + ∑ a ∈ B, a.2 := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := Prod.snd)
  omega

/-- All actual qualifying rows of a fixed clock admit a common family
costing at most twice the root grade. Multiple occurrences at one principal
address share its anchor and its charge. -/
theorem mass_anchors_at_clock {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)
    {γ : ℝ} (range : (F3g Crec P QUConst.qStar).InRange γ)
    {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P QUConst.qStar) γ ω L j).ord.idx}
    {t : ShellIx (St (F3g Crec P QUConst.qStar) γ ω L j).aIdx}
    (cap : CapFail (F3g Crec P QUConst.qStar) γ L ω j i t) {τ : CLEx L}
    (term : τ ∈ ltYCx (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) L ω j i t) (clock : ℕ) :
    let F := F3g Crec P QUConst.qStar
    let O := repF F γ L ω j i
    let ρ := rootCell (St F γ ω L j)
    ∃ A : Finset (ℕ × ℕ), (∑ a ∈ A, a.2) ≤ 2 * grade F γ ω L j i ∧
      ∀ x ∈ tagF (F := F) (γ := γ) ω τ, rootInfo τ ≠ some x.1 →
        ¬ QRL6V2.zsQ₀ Crec P γ L ω j i t τ x.1 → 144 < x.1.grade → x.1.clock = clock →
        ∃ a ∈ A, ProjHull ρ O x.1 a.1 ∧ x.1.grade ≤ a.2 := by
  let F := F3g Crec P QUConst.qStar
  let ρ := rootCell (St F γ ω L j)
  let O := repF F γ L ω j i
  let T := QPBXY.rootT F γ L ω j i
  let E := QPBXTCLink.rootE F γ L ω j i
  let tags := tagPF F γ ω τ
  let path (e : List ℕ × SInfo L × KRow) := e.1.drop 2
  let rows := tags.toFinset.filter fun e => rootInfo τ ≠ some e.2.1 ∧ e.2.1.clock = clock
  let positions := rows.image path
  let U (q : List ℕ) := zcells F γ L ω j i (q ++ [0])
  let leaves (q : List ℕ) := below T (q ++ [0])
  let A (q : List ℕ) := (projC O (if h : (U q).Nonempty then (U q).min' h else 0),
    2 * ∑ l ∈ leaves q, leafMass T l)
  have legal := QUDRFin.legal_F3g P QUConst.qStar range
  have occ {e : List ℕ × SInfo L × KRow} (he : e ∈ tags) (hr : rootInfo τ ≠ some e.2.1) :
      ShO E [] (path e) e.2.1 := by
    obtain ⟨q, hq, h⟩ := QRL6G.tagPF_shO term he hr
    change ShO E [] (e.1.drop 2) _
    simpa only [hq, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero] using h
  have label {q : List ℕ} (hq : q ∈ positions) : ∃ σ, ShO E [] q σ ∧ σ.clock = clock := by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨he, hr, clk⟩ := Finset.mem_filter.mp he
    exact ⟨e.2.1, occ (List.mem_toFinset.mp he) hr, clk⟩
  have dis : (positions : Set (List ℕ)).PairwiseDisjoint leaves := by
    intro q hq q' hq' ne
    obtain ⟨σ, occur, c⟩ := label hq
    obtain ⟨σ', occur', c'⟩ := label hq'
    have inv : QRL6D.Inv j (QPBXTC.texCAt F γ ω L j) := QRL6D.inv_texCW _ _ _ _ _ _ j
    have n₁ : ¬ NodeIn q q' := fun hn => (ne_of_lt (w7t_nest_clock (inv.ord i) occur occur' hn)) (c'.trans c.symm)
    have n₂ : ¬ NodeIn q' q := fun hn => (ne_of_lt (w7t_nest_clock (inv.ord i) occur' occur hn)) (c.trans c'.symm)
    exact Finset.disjoint_left.mpr fun _ hl hl' => nodeLv_disj T ne n₁ n₂
      (Finset.mem_union_left _ hl) (Finset.mem_union_left _ hl')
  refine ⟨positions.image A, ?_, ?_⟩
  · have hImg : (∑ a ∈ positions.image A, a.2) ≤ (∑ q ∈ positions, (A q).2) :=
      Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    have subs : positions.biUnion leaves ⊆ lpos T := Finset.biUnion_subset.mpr fun q _ => below_sub T (q ++ [0])
    have total : (∑ q ∈ positions, ∑ l ∈ leaves q, leafMass T l) ≤ T.mass := by
      rw [← Finset.sum_biUnion dis, mass_eq_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg subs (fun _ _ _ => Nat.zero_le _)
    have identity : T.mass = grade F γ ω L j i := (QUBxTreeRun.good_runTrees legal cap.1 L j).mord i
    apply hImg.trans
    change (∑ q ∈ positions, 2 * ∑ l ∈ leaves q, leafMass T l) ≤ 2 * grade F γ ω L j i
    rw [← Finset.mul_sum, ← identity]
    exact Nat.mul_le_mul_left 2 total
  · intro x hx hr hnz hg clk
    have hmap : tags.map Prod.snd = tagF (F := F) (γ := γ) ω τ := QRL6F.pfTagP_map_snd _ _ τ []
    obtain ⟨e, he, eq⟩ := List.mem_map.mp (hmap ▸ hx)
    have occur : ShO E [] (path e) x.1 := eq ▸ occ he (eq ▸ hr)
    obtain ⟨a, ha, _⟩ := QFClsB1.nodeSpan2_F3g P range L ω j i t cap τ term x hx hr hnz hg (path e) occur
    have ne : (U (path e)).Nonempty := ⟨a, ha⟩
    obtain ⟨_, hl, _⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨⟨v, sub⟩, price⟩ := QFClsB1.w6p_mass2 P range cap term hx hr occur ⟨_,hl⟩
    have hpos : path e ∈ positions := Finset.mem_image_of_mem path (Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr he, eq ▸ hr, eq ▸ clk⟩)
    refine ⟨A (path e), Finset.mem_image_of_mem A hpos, ?_, ?_⟩
    · obtain ⟨l, hl', hc⟩ := Finset.mem_biUnion.mp ((U (path e)).min'_mem ne)
      obtain ⟨y, hy, ey⟩ := Finset.mem_image.mp hc
      have hfoot : FootN x.1 (y : ℤ) := ll_leafIv_foot legal cap.1 occur l hl' y hy
      simp only [A, ne, ↓reduceDIte]
      have ey' : piS ρ O (y : ℤ) = projC O ((U (path e)).min' ne) :=
        congrArg (projC O) (show ρ y = _ from ey)
      exact ⟨y, y, hfoot, hfoot, ey'.le, ey'.ge⟩
    · change _ ≤ 2 * ∑ l ∈ below T (path e ++ [0]), leafMass T l
      exact (msub_eq_sum sub) ▸ price

/-- Summing disjoint principal charges within each participating clock costs
at most two root grades per distinct clock. -/
theorem mass_anchors_for_clocks {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)
    {γ : ℝ} (range : (F3g Crec P QUConst.qStar).InRange γ)
    {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P QUConst.qStar) γ ω L j).ord.idx}
    {t : ShellIx (St (F3g Crec P QUConst.qStar) γ ω L j).aIdx}
    (cap : CapFail (F3g Crec P QUConst.qStar) γ L ω j i t) {τ : CLEx L}
    (term : τ ∈ ltYCx (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) L ω j i t) (D : Finset ℕ) :
    let F := F3g Crec P QUConst.qStar
    let O := repF F γ L ω j i
    let ρ := rootCell (St F γ ω L j)
    ∃ A : Finset (ℕ × ℕ), (∑ a ∈ A, a.2) ≤ 2 * D.card * grade F γ ω L j i ∧
      ∀ x ∈ tagF (F := F) (γ := γ) ω τ, rootInfo τ ≠ some x.1 →
        ¬ QRL6V2.zsQ₀ Crec P γ L ω j i t τ x.1 → 144 < x.1.grade → x.1.clock ∈ D →
        ∃ a ∈ A, ProjHull ρ O x.1 a.1 ∧ x.1.grade ≤ a.2 := by
  let F := F3g Crec P QUConst.qStar
  induction D using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert c D fresh ih =>
    obtain ⟨A, budget, prev⟩ := ih
    obtain ⟨B, price, curr⟩ := mass_anchors_at_clock P range cap term c
    refine ⟨A ∪ B, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem fresh, Nat.mul_add, Nat.add_mul]
      exact anchor_union.trans (by simpa only [Nat.mul_one] using Nat.add_le_add budget price)
    · intro x hx hr hnz hg hc
      rcases Finset.mem_insert.mp hc with new | used
      · obtain ⟨b, hb, foot, gr⟩ := curr x hx hr hnz hg new
        exact ⟨b, Finset.mem_union_right _ hb, foot, gr⟩
      · obtain ⟨a, ha, foot, gr⟩ := prev x hx hr hnz hg used
        exact ⟨a, Finset.mem_union_left _ ha, foot, gr⟩

/-- Uniform in volume, final root clock and realization. At all grades below
the concrete schedule value at clock 24, and also at all grades of roots
through clock 23, the required thin anchors cost at most 42 root grades. -/
theorem anchors_through_grade {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)
    {γ : ℝ} (range : (F3g Crec P QUConst.qStar).InRange γ)
    {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P QUConst.qStar) γ ω L j).ord.idx}
    {t : ShellIx (St (F3g Crec P QUConst.qStar) γ ω L j).aIdx}
    (cap : CapFail (F3g Crec P QUConst.qStar) γ L ω j i t) {τ : CLEx L}
    (term : τ ∈ ltYCx (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) L ω j i t) :
    let F := F3g Crec P QUConst.qStar
    let O := repF F γ L ω j i
    let ρ := rootCell (St F γ ω L j)
    ∃ A : Finset (ℕ × ℕ), (∑ a ∈ A, (a.2 : ℝ)) ≤ 42 * grade F γ ω L j i ∧
      ∀ x ∈ tagF (F := F) (γ := γ) ω τ, rootInfo τ ≠ some x.1 →
        ¬ QRL6V2.zsQ₀ Crec P γ L ω j i t τ x.1 → 144 < x.1.grade →
        (x.1.grade < 29506458 ∨ j ≤ 23) →
        ∃ a ∈ A, ProjHull ρ O x.1 a.1 ∧ x.1.grade ≤ a.2 := by
  let F := F3g Crec P QUConst.qStar
  let D := Finset.Ico 2 23
  have legal := QUDRFin.legal_F3g P QUConst.qStar range
  have valid : (F.Pr γ ω).Valid := PX.SH.withRq_valid F.bp legal.valid
  obtain ⟨A, cost, cover⟩ := mass_anchors_for_clocks P range cap term D
  have card : D.card = 21 := by decide
  refine ⟨A, ?_, ?_⟩
  · rw [card] at cost
    exact_mod_cast cost
  · intro x hx hr hnz hg band
    apply cover x hx hr hnz hg
    have sched := QRL6A.sow_of_tag legal cap.1 valid
      (QPBXBitsInv.F3_Cphg (Crec := Crec) (P := P) (q := QUConst.qStar) γ ω) term hx hr
    have lower : QPConstEx.aT (x.1.clock + 1) ≤ x.1.grade := sched.1
    have upper : x.1.grade < QPConstEx.aT (x.1.clock + 2) := sched.2.1
    have first : 2 ≤ x.1.clock := by
      by_contra! small
      have h := QPConstEx.aT_strictMono.monotone (show x.1.clock + 2 ≤ 3 by omega)
      have val : QPConstEx.aT 3 = 129 := by decide
      omega
    apply Finset.mem_Ico.mpr
    refine ⟨first, ?_⟩
    rcases band with small | early
    · by_contra! late
      have h := QPConstEx.aT_strictMono.monotone (show 24 ≤ x.1.clock + 1 by omega)
      have val : QPConstEx.aT 24 = 29506458 := by decide
      omega
    · have hmap : (tagPF F γ ω τ).map Prod.snd = tagF (F := F) (γ := γ) ω τ := QRL6F.pfTagP_map_snd _ _ τ []
      obtain ⟨e, he, eq⟩ := List.mem_map.mp (hmap ▸ hx)
      obtain ⟨q, _, occ⟩ := QRL6G.tagPF_shO term he (show rootInfo τ ≠ some e.2.1 from eq ▸ hr)
      have inv : QRL6D.Inv j (QPBXTC.texCAt F γ ω L j) := QRL6D.inv_texCW _ _ _ _ _ _ j
      have bound : e.2.1.clock < j := w7t_clock occ (inv.ord i)
      rw [eq] at bound
      omega

end ImbrieClosure.ClockGapCover
