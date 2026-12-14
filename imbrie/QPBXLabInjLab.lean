import imbrie.QPBXLabInjDec
import imbrie.QPBXWO
import imbrie.QPT2CatCode
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXTermsC
import imbrie.QPBXLabEnc
import imbrie.QPBXTCFiber

/-! # QPBXLabInjLab · pass 1 is injective on the labelings of one monomial

For two labelings `τ, τ'` of the same monomial `e` under one plan (`labelingsC pl e`), and any two row
selectors, `flO (toL τ) c r` and `flO (toL τ') c r` agreeing in pass 1 force `τ = τ'`
(`flO_inj_labelings`), and the anchors of `toL τ`, `toL τ'` agree (`anch_labelingsC`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPBXW QPT2Cat QPBXT
open QPBXTC CLEx QPBXLab QPBXTCFiber

namespace QPBXLabInj

variable {L : ℕ}

/-! ## 1. Unpacking labelings -/

theorem mem_slotItems {β : Type} {S : Finset (Fin L)} {l : List β}
    {x : (Finset (Fin L) × Config L × Config L) × β} :
    x ∈ (pairs S).flatMap (fun w => l.map fun a => ((S, w), a)) ↔
      x.1.1 = S ∧ x.1.2 ∈ pairs S ∧ x.2 ∈ l := by
  obtain ⟨⟨S', w⟩, a⟩ := x
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨w', hw', a', ha', ⟨rfl, rfl⟩, rfl⟩
    exact ⟨rfl, hw', ha'⟩
  · rintro ⟨rfl, hw, ha⟩
    exact ⟨w, hw, a, ha, ⟨rfl, rfl⟩, rfl⟩

theorem mem_unItems {k : UKind L} {S : Finset (Fin L)} {l : List (CLEx L)} {τ : CLEx L}
    (h : τ ∈ (pairs S).flatMap fun w => l.map fun a => CLEx.un k S w.1 w.2 a) :
    ∃ w ∈ pairs S, ∃ a ∈ l, τ = CLEx.un k S w.1 w.2 a := by
  simp only [List.mem_flatMap, List.mem_map] at h
  obtain ⟨w, hw, a, ha, rfl⟩ := h
  exact ⟨w, hw, a, ha, rfl⟩

/-- Unpacking a labeling of a word. -/
theorem mem_labelingsC_word {pl : PlanC L} {c : ℝ} {s : CEx L} {m : ℕ} {sh : Fin m → CEx L}
    {τ : CLEx L} (h : τ ∈ labelingsC pl (.word c s m sh)) :
    ∃ (w0 : Config L × Config L) (a0 : CLEx L) (z z' : Fin m → Config L) (as : Fin m → CLEx L),
      w0 ∈ pairs (pl.kidSites (.word c s m sh) 0) ∧ a0 ∈ labelingsC pl s ∧
      (∀ k, (z k, z' k) ∈ pairs (pl.kidSites (.word c s m sh) (k.val + 1))) ∧
      (∀ k, as k ∈ labelingsC pl (sh k)) ∧
      τ = CLEx.word c (pl.kidSites (.word c s m sh) 0) w0.1 w0.2 a0 m
        (fun k => pl.kidSites (.word c s m sh) (k.val + 1)) z z' as := by
  simp only [labelingsC, List.mem_flatMap, List.mem_map] at h
  obtain ⟨w0, hw0, a0, ha0, f, hf, rfl⟩ := h
  have hk : ∀ k, (f k).1.1 = pl.kidSites (.word c s m sh) (k.val + 1) ∧
      (f k).1.2 ∈ pairs (pl.kidSites (.word c s m sh) (k.val + 1)) ∧ (f k).2 ∈ labelingsC pl (sh k) :=
    fun k => mem_slotItems.1 (QPBXT.mem_choices_iff hf k)
  refine ⟨w0, a0, fun k => (f k).1.2.1, fun k => (f k).1.2.2, fun k => (f k).2, hw0, ha0,
    fun k => (hk k).2.1, fun k => (hk k).2.2, ?_⟩
  have : (fun k => (f k).1.1) = fun k => pl.kidSites (.word c s m sh) (k.val + 1) :=
    funext fun k => (hk k).1
  rw [this]

/-- Unpacking a labeling of a shell. -/
theorem mem_labelingsC_shell {pl : PlanC L} {σ : SInfo L} {c : ℝ} {κ0 : Config L → Config L → ℝ}
    {p : CEx L} {n : ℕ} {nums : Fin n → NumD L} {cs : Fin n → CEx L}
    {τ : CLEx L} (h : τ ∈ labelingsC pl (.shell σ c κ0 p n nums cs)) :
    ∃ (w0 : Config L × Config L) (a0 : CLEx L) (z z' : Fin n → Config L) (as : Fin n → CLEx L),
      w0 ∈ pairs (pl.kidSites (.shell σ c κ0 p n nums cs) 0) ∧ a0 ∈ labelingsC pl p ∧
      (∀ k, (z k, z' k) ∈ pairs (pl.kidSites (.shell σ c κ0 p n nums cs) (k.val + 1))) ∧
      (∀ k, as k ∈ labelingsC pl (cs k)) ∧
      τ = CLEx.shell σ c κ0 (pl.kidSites (.shell σ c κ0 p n nums cs) 0) w0.1 w0.2 a0 n nums
        (fun k => pl.kidSites (.shell σ c κ0 p n nums cs) (k.val + 1)) z z' as := by
  simp only [labelingsC, List.mem_flatMap, List.mem_map] at h
  obtain ⟨w0, hw0, a0, ha0, f, hf, rfl⟩ := h
  have hk : ∀ k, (f k).1.1 = pl.kidSites (.shell σ c κ0 p n nums cs) (k.val + 1) ∧
      (f k).1.2 ∈ pairs (pl.kidSites (.shell σ c κ0 p n nums cs) (k.val + 1)) ∧
      (f k).2 ∈ labelingsC pl (cs k) :=
    fun k => mem_slotItems.1 (QPBXT.mem_choices_iff hf k)
  refine ⟨w0, a0, fun k => (f k).1.2.1, fun k => (f k).1.2.2, fun k => (f k).2, hw0, ha0,
    fun k => (hk k).2.1, fun k => (hk k).2.2, ?_⟩
  have : (fun k => (f k).1.1) = fun k => pl.kidSites (.shell σ c κ0 p n nums cs) (k.val + 1) :=
    funext fun k => (hk k).1
  rw [this]

/-! ## 2. Anchors -/

theorem anch_un_case (k : UKind L) (S : Finset (Fin L)) (l : List (CLEx L))
    (IH : ∀ a ∈ l, ∀ a' ∈ l, QPBXW3.anch (toL a) = QPBXW3.anch (toL a')) :
    ∀ τ ∈ (pairs S).flatMap (fun w => l.map fun a => CLEx.un k S w.1 w.2 a),
      ∀ τ' ∈ (pairs S).flatMap (fun w => l.map fun a => CLEx.un k S w.1 w.2 a),
        QPBXW3.anch (toL τ) = QPBXW3.anch (toL τ') := by
  intro τ hτ τ' hτ'
  obtain ⟨w, _, a, ha, rfl⟩ := mem_unItems hτ
  obtain ⟨w', _, a', ha', rfl⟩ := mem_unItems hτ'
  simp only [toL, QPBXW3.anch]
  rw [IH a ha a' ha']

theorem anch_labelingsC (pl : PlanC L) : ∀ (e : CEx L), ∀ τ ∈ labelingsC pl e,
    ∀ τ' ∈ labelingsC pl e, QPBXW3.anch (toL τ) = QPBXW3.anch (toL τ')
  | .tex e => by
      intro τ hτ τ' hτ'
      simp only [labelingsC, List.mem_singleton] at hτ hτ'
      rw [hτ, hτ']
  | .leaf k X => by
      intro τ hτ τ' hτ'
      simp only [labelingsC, List.mem_singleton] at hτ hτ'
      rw [hτ, hτ']
  | .res lg e n sh D => by
      intro τ hτ τ' hτ'
      simp only [labelingsC, List.mem_singleton] at hτ hτ'
      rw [hτ, hτ']
  | .pinch e => by
      simp only [labelingsC]
      exact anch_un_case _ _ _ (anch_labelingsC pl e)
  | .offd e => by
      simp only [labelingsC]
      exact anch_un_case _ _ _ (anch_labelingsC pl e)
  | .conj T e => by
      simp only [labelingsC]
      exact anch_un_case _ _ _ (anch_labelingsC pl e)
  | .note m e => by
      simp only [labelingsC]
      split_ifs
      · intro τ hτ τ' hτ'
        simp only [List.mem_singleton] at hτ hτ'
        rw [hτ, hτ']
      · exact anch_un_case _ _ _ (anch_labelingsC pl e)
  | .word c s m sh => by
      intro τ hτ τ' hτ'
      obtain ⟨w0, a0, z, z', as, _, ha0, _, _, rfl⟩ := mem_labelingsC_word hτ
      obtain ⟨v0, b0, u, u', bs, _, hb0, _, _, rfl⟩ := mem_labelingsC_word hτ'
      simp only [toL, QPBXW3.anch]
      rw [anch_labelingsC pl s a0 ha0 b0 hb0]
  | .shell σ c κ0 p n nums cs => by
      intro τ hτ τ' hτ'
      obtain ⟨w0, a0, z, z', as, _, ha0, _, _, rfl⟩ := mem_labelingsC_shell hτ
      obtain ⟨v0, b0, u, u', bs, _, hb0, _, _, rfl⟩ := mem_labelingsC_shell hτ'
      simp only [toL, QPBXW3.anch, img]
      rw [anch_labelingsC pl p a0 ha0 b0 hb0]

/-! ## 3. Pass 1 is injective -/

section Inj
variable (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep keep' : SInfo L → KRow → Bool)

theorem un_case_inj (k : UKind L) (S : Finset (Fin L)) (l : List (CLEx L))
    (IH : ∀ a ∈ l, ∀ a' ∈ l, ∀ c r,
      (flO plusAt val keep (toL a) c r).1 = (flO plusAt val keep' (toL a') c r).1 → a = a') :
    ∀ τ ∈ (pairs S).flatMap (fun w => l.map fun a => CLEx.un k S w.1 w.2 a),
      ∀ τ' ∈ (pairs S).flatMap (fun w => l.map fun a => CLEx.un k S w.1 w.2 a),
        ∀ c r, (flO plusAt val keep (toL τ) c r).1 = (flO plusAt val keep' (toL τ') c r).1 →
          τ = τ' := by
  intro τ hτ τ' hτ' c r h
  obtain ⟨w, hw, a, ha, rfl⟩ := mem_unItems hτ
  obtain ⟨w', hw', a', ha', rfl⟩ := mem_unItems hτ'
  simp only [toL] at h
  obtain ⟨e1, e2, hQ, -⟩ := flO_un_inj plusAt val keep keep' k S w.1 w.2 w'.1 w'.2 (toL a) (toL a')
    (a = a') (mem_pairs_labs hw).1 (mem_pairs_labs hw).2 (mem_pairs_labs hw').1
    (mem_pairs_labs hw').2
    (fun c r hh => by
      have e := IH a ha a' ha' c r hh
      subst e
      exact ⟨rfl, flO_run_keep plusAt val keep keep' _ c r⟩) c r h
  have : w = w' := Prod.ext e1 e2
  subst this
  subst hQ
  rfl

theorem flO_inj_labelings (pl : PlanC L) : ∀ (e : CEx L), ∀ τ ∈ labelingsC pl e,
    ∀ τ' ∈ labelingsC pl e, ∀ c r,
      (flO plusAt val keep (toL τ) c r).1 = (flO plusAt val keep' (toL τ') c r).1 → τ = τ'
  | .tex e => by
      intro τ hτ τ' hτ' _ _ _
      simp only [labelingsC, List.mem_singleton] at hτ hτ'
      rw [hτ, hτ']
  | .leaf k X => by
      intro τ hτ τ' hτ' _ _ _
      simp only [labelingsC, List.mem_singleton] at hτ hτ'
      rw [hτ, hτ']
  | .res lg e n sh D => by
      intro τ hτ τ' hτ' _ _ _
      simp only [labelingsC, List.mem_singleton] at hτ hτ'
      rw [hτ, hτ']
  | .pinch e => by
      simp only [labelingsC]
      exact un_case_inj plusAt val keep keep' _ _ _ (flO_inj_labelings pl e)
  | .offd e => by
      simp only [labelingsC]
      exact un_case_inj plusAt val keep keep' _ _ _ (flO_inj_labelings pl e)
  | .conj T e => by
      simp only [labelingsC]
      exact un_case_inj plusAt val keep keep' _ _ _ (flO_inj_labelings pl e)
  | .note m e => by
      simp only [labelingsC]
      split_ifs
      · intro τ hτ τ' hτ' _ _ _
        simp only [List.mem_singleton] at hτ hτ'
        rw [hτ, hτ']
      · exact un_case_inj plusAt val keep keep' _ _ _ (flO_inj_labelings pl e)
  | .word c s m sh => by
      intro τ hτ τ' hτ' c0 r h
      obtain ⟨w0, a0, z, z', as, hw0, ha0, hk, has, rfl⟩ := mem_labelingsC_word hτ
      obtain ⟨v0, b0, u, u', bs, hv0, hb0, hk', hbs, rfl⟩ := mem_labelingsC_word hτ'
      simp only [toL] at h
      obtain ⟨e0, e0', hQ0, ez, ez', hQk⟩ := flO_word_inj plusAt val keep keep' c _ _ _ _ _
        (toL a0) (toL b0) m _ z z' u u' (fun k => toL (as k)) (fun k => toL (bs k)) (a0 = b0)
        (fun k => as k = bs k) (mem_pairs_labs hw0).1 (mem_pairs_labs hw0).2
        (mem_pairs_labs hv0).1 (mem_pairs_labs hv0).2 (fun k => (mem_pairs_labs (hk k)).1)
        (fun k => (mem_pairs_labs (hk k)).2) (fun k => (mem_pairs_labs (hk' k)).1)
        (fun k => (mem_pairs_labs (hk' k)).2)
        (fun k => anch_labelingsC pl (sh k) _ (has k) _ (hbs k))
        (fun c r hh => by
          have e := flO_inj_labelings pl s a0 ha0 b0 hb0 c r hh
          subst e
          exact ⟨rfl, flO_run_keep plusAt val keep keep' _ c r⟩)
        (fun k c r hh => by
          have e := flO_inj_labelings pl (sh k) _ (has k) _ (hbs k) c r hh
          rw [← e]
          exact ⟨rfl, flO_run_keep plusAt val keep keep' _ c r⟩) c0 r h
      have e : w0 = v0 := Prod.ext e0 e0'
      subst e
      subst hQ0
      subst ez ez'
      have e' : as = bs := funext hQk
      subst e'
      rfl
  | .shell σ c κ0 p n nums cs => by
      intro τ hτ τ' hτ' c0 r h
      obtain ⟨w0, a0, z, z', as, hw0, ha0, hk, has, rfl⟩ := mem_labelingsC_shell hτ
      obtain ⟨v0, b0, u, u', bs, hv0, hb0, hk', hbs, rfl⟩ := mem_labelingsC_shell hτ'
      simp only [toL] at h
      have h0 : (0 : Config L) ∈ labs (∅ : Finset (Fin L)) := by simp [labs]
      obtain ⟨-, -, hQ0, ez, ez', hQk⟩ := flO_word_inj plusAt val keep keep' 1 ∅ 0 0 0 0
        (.un (.shell σ c κ0 0 fun k => k.elim0) _ w0.1 w0.2 (toL a0))
        (.un (.shell σ c κ0 0 fun k => k.elim0) _ v0.1 v0.2 (toL b0)) n _ z z' u u'
        (fun k => toL (as k)) (fun k => toL (bs k))
        (w0.1 = v0.1 ∧ w0.2 = v0.2 ∧ a0 = b0)
        (fun k => as k = bs k) h0 h0 h0 h0 (fun k => (mem_pairs_labs (hk k)).1)
        (fun k => (mem_pairs_labs (hk k)).2) (fun k => (mem_pairs_labs (hk' k)).1)
        (fun k => (mem_pairs_labs (hk' k)).2)
        (fun k => anch_labelingsC pl (cs k) _ (has k) _ (hbs k))
        (fun c r hh => by
          obtain ⟨e1, e2, hQ, hr⟩ := flO_un_inj plusAt val keep keep' _ _ w0.1 w0.2 v0.1 v0.2
            (toL a0) (toL b0) (a0 = b0) (mem_pairs_labs hw0).1 (mem_pairs_labs hw0).2
            (mem_pairs_labs hv0).1 (mem_pairs_labs hv0).2
            (fun c r hh => by
              have e := flO_inj_labelings pl p a0 ha0 b0 hb0 c r hh
              subst e
              exact ⟨rfl, flO_run_keep plusAt val keep keep' _ c r⟩) c r hh
          exact ⟨⟨e1, e2, hQ⟩, hr⟩)
        (fun k c r hh => by
          have e := flO_inj_labelings pl (cs k) _ (has k) _ (hbs k) c r hh
          rw [← e]
          exact ⟨rfl, flO_run_keep plusAt val keep keep' _ c r⟩) c0 r h
      obtain ⟨e0, e0', hab⟩ := hQ0
      have e : w0 = v0 := Prod.ext e0 e0'
      subst e
      subst hab
      subst ez ez'
      have e' : as = bs := funext hQk
      subst e'
      rfl

end Inj

end QPBXLabInj
