import imbrie.QPBXEncFInjDec
import imbrie.QPBXEncFAsm
import imbrie.QPBXLabInj
import imbrie.QPRun
import imbrie.QPBXWO
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTCFiber

/-! # QPBXEncFInj · CODE-INJ-F proved: the charge-flow code is injective on the root's labelings

Round of 2026-12-08, package **CODE-INJ-F**; design `BX_workorder11_enccf.md` §2.2, decoder in
`QPBXEncFInjDec`. No existing file is edited.

* **Label-free skeleton** (§1): at one root, the tracked sites `usubF` and the reaches `reachF` of
  all labelings agree (`usubF_labelingsC`, `reachF_labelingsC`; the anchors are
  `QPBXLabInj.anch_labelingsC`). So the encoder runs on the same `U`, and every word visits its
  factors in the same order once the side bits agree.
* **Pass 1 is injective across guides** (§2, `flF_inj_labelings`): for two labelings of one
  monomial and ANY two guides, equal pass 1 from a common cursor and running label forces equal
  labelings and equal outgoing running labels.
* **CODE-INJ-F** (§3, `codeInjF`): the frozen `QPBXEncF.CodeInjFStmt Y`, for every rule family and
  every `Y`, as stated (no added hypotheses). Each labeling is encoded along its own minimizing
  guide `gOpt`; the decoder never uses it. Pass 1 is cut off the code `pass1 ++ revL pass2` by
  length (`flF_len`).
* **FIBER-LEN-F** (`fiberLenF`): `FiberLenFStmt Y 0`, by `QPBXEncF.fiberLenF_of_inj`.
  `codeInjF_F3` is the `hFS` argument of `QPBXEncF.bx_nowF` / the `CodeInjFStmt` conjunct of
  `bx_F3_F`'s `hW`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXW QPT2Cat QPT2Cover QPT2Code QPBXT
open QPBXTC CLEx QPBXTCFiber QPBXEncF

namespace QPBXEncFInj

variable {L : ℕ}

/-! ## 1. The skeleton is label-free -/

section Skel

theorem usubF_un_case (k : UKind L) (S : Finset (Fin L)) (l : List (CLEx L))
    (IH : ∀ a ∈ l, ∀ a' ∈ l, usubF (toL a) = usubF (toL a')) :
    ∀ τ ∈ (pairs S).flatMap (fun w => l.map fun a => CLEx.un k S w.1 w.2 a),
      ∀ τ' ∈ (pairs S).flatMap (fun w => l.map fun a => CLEx.un k S w.1 w.2 a),
        usubF (toL τ) = usubF (toL τ') := by
  intro τ hτ τ' hτ'
  obtain ⟨w, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
  obtain ⟨w', _, a', ha', rfl⟩ := QPBXLabInj.mem_unItems hτ'
  simp only [toL, usubF]
  rw [IH a ha a' ha']

/-- **The tracked sites do not depend on the labels.** -/
theorem usubF_labelingsC (pl : PlanC L) : ∀ (e : CEx L), ∀ τ ∈ labelingsC pl e,
    ∀ τ' ∈ labelingsC pl e, usubF (toL τ) = usubF (toL τ')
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
      exact usubF_un_case _ _ _ (usubF_labelingsC pl e)
  | .offd e => by
      simp only [labelingsC]
      exact usubF_un_case _ _ _ (usubF_labelingsC pl e)
  | .conj T e => by
      simp only [labelingsC]
      exact usubF_un_case _ _ _ (usubF_labelingsC pl e)
  | .note m e => by
      simp only [labelingsC]
      split_ifs
      · intro τ hτ τ' hτ'
        simp only [List.mem_singleton] at hτ hτ'
        rw [hτ, hτ']
      · exact usubF_un_case _ _ _ (usubF_labelingsC pl e)
  | .word c s m sh => by
      intro τ hτ τ' hτ'
      obtain ⟨w0, a0, z, z', as, _, ha0, _, has, rfl⟩ := QPBXLabInj.mem_labelingsC_word hτ
      obtain ⟨v0, b0, u, u', bs, _, hb0, _, hbs, rfl⟩ := QPBXLabInj.mem_labelingsC_word hτ'
      have hk : ∀ k, usubF (toL (as k)) = usubF (toL (bs k)) := fun k =>
        usubF_labelingsC pl (sh k) _ (has k) _ (hbs k)
      simp only [toL, usubF, hk, usubF_labelingsC pl s a0 ha0 b0 hb0]
  | .shell σ c κ0 p n nums cs => by
      intro τ hτ τ' hτ'
      obtain ⟨w0, a0, z, z', as, _, ha0, _, has, rfl⟩ := QPBXLabInj.mem_labelingsC_shell hτ
      obtain ⟨v0, b0, u, u', bs, _, hb0, _, hbs, rfl⟩ := QPBXLabInj.mem_labelingsC_shell hτ'
      have hk : ∀ k, usubF (toL (as k)) = usubF (toL (bs k)) := fun k =>
        usubF_labelingsC pl (cs k) _ (has k) _ (hbs k)
      simp only [toL, usubF, hk, usubF_labelingsC pl p a0 ha0 b0 hb0]

theorem reachF_un_case (U : Finset ℤ) (k : UKind L) (S : Finset (Fin L)) (l : List (CLEx L))
    (IH : ∀ a ∈ l, ∀ a' ∈ l, reachF U (toL a) = reachF U (toL a')) :
    ∀ τ ∈ (pairs S).flatMap (fun w => l.map fun a => CLEx.un k S w.1 w.2 a),
      ∀ τ' ∈ (pairs S).flatMap (fun w => l.map fun a => CLEx.un k S w.1 w.2 a),
        reachF U (toL τ) = reachF U (toL τ') := by
  intro τ hτ τ' hτ'
  obtain ⟨w, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
  obtain ⟨w', _, a', ha', rfl⟩ := QPBXLabInj.mem_unItems hτ'
  simp only [toL, reachF]
  rw [IH a ha a' ha']

/-- **The reaches do not depend on the labels.** -/
theorem reachF_labelingsC (pl : PlanC L) (U : Finset ℤ) : ∀ (e : CEx L), ∀ τ ∈ labelingsC pl e,
    ∀ τ' ∈ labelingsC pl e, reachF U (toL τ) = reachF U (toL τ')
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
      exact reachF_un_case U _ _ _ (reachF_labelingsC pl U e)
  | .offd e => by
      simp only [labelingsC]
      exact reachF_un_case U _ _ _ (reachF_labelingsC pl U e)
  | .conj T e => by
      simp only [labelingsC]
      exact reachF_un_case U _ _ _ (reachF_labelingsC pl U e)
  | .note m e => by
      simp only [labelingsC]
      split_ifs
      · intro τ hτ τ' hτ'
        simp only [List.mem_singleton] at hτ hτ'
        rw [hτ, hτ']
      · exact reachF_un_case U _ _ _ (reachF_labelingsC pl U e)
  | .word c s m sh => by
      intro τ hτ τ' hτ'
      obtain ⟨w0, a0, z, z', as, _, ha0, _, has, rfl⟩ := QPBXLabInj.mem_labelingsC_word hτ
      obtain ⟨v0, b0, u, u', bs, _, hb0, _, hbs, rfl⟩ := QPBXLabInj.mem_labelingsC_word hτ'
      have hk : ∀ k, reachF U (toL (as k)) = reachF U (toL (bs k)) := fun k =>
        reachF_labelingsC pl U (sh k) _ (has k) _ (hbs k)
      simp only [toL, reachF, hk, reachF_labelingsC pl U s a0 ha0 b0 hb0]
  | .shell σ c κ0 p n nums cs => by
      intro τ hτ τ' hτ'
      obtain ⟨w0, a0, z, z', as, _, ha0, _, has, rfl⟩ := QPBXLabInj.mem_labelingsC_shell hτ
      obtain ⟨v0, b0, u, u', bs, _, hb0, _, hbs, rfl⟩ := QPBXLabInj.mem_labelingsC_shell hτ'
      have hk : ∀ k, reachF U (toL (as k)) = reachF U (toL (bs k)) := fun k =>
        reachF_labelingsC pl U (cs k) _ (has k) _ (hbs k)
      simp only [toL, reachF, hk, reachF_labelingsC pl U p a0 ha0 b0 hb0]

end Skel

/-! ## 2. Pass 1 is injective on the labelings of one monomial, across guides -/

section Inj
variable (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep keep' : SInfo L → KRow → Bool)

/-- An opaque leaf: its port gives its charge, hence the outgoing label. -/
theorem opq_run (U : Finset ℤ) (g g' : Gd) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool) (e : TEx L)
    (h : (flF plusAt val keep U g (.opq e) pos c r).1 = (flF plusAt val keep' U g' (.opq e) pos c r).1) :
    (flF plusAt val keep U g (.opq e) pos c r).2.2 = (flF plusAt val keep' U g' (.opq e) pos c r).2.2 := by
  rw [flF, flF] at h ⊢
  simp only [List.cons.injEq, and_true] at h
  simp only
  rw [portOf_inj c h]

theorem un_case_injF (U : Finset ℤ) (k : UKind L) (S : Finset (Fin L)) (l : List (CLEx L))
    (IH : ∀ a ∈ l, ∀ a' ∈ l, ∀ (g g' : Gd) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      (flF plusAt val keep U g (toL a) pos c r).1 = (flF plusAt val keep' U g' (toL a') pos c r).1 →
        a = a' ∧ (flF plusAt val keep U g (toL a) pos c r).2.2 =
          (flF plusAt val keep' U g' (toL a') pos c r).2.2) :
    ∀ τ ∈ (pairs S).flatMap (fun w => l.map fun a => CLEx.un k S w.1 w.2 a),
      ∀ τ' ∈ (pairs S).flatMap (fun w => l.map fun a => CLEx.un k S w.1 w.2 a),
        ∀ (g g' : Gd) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
          (flF plusAt val keep U g (toL τ) pos c r).1 = (flF plusAt val keep' U g' (toL τ') pos c r).1 →
            τ = τ' ∧ (flF plusAt val keep U g (toL τ) pos c r).2.2 =
              (flF plusAt val keep' U g' (toL τ') pos c r).2.2 := by
  intro τ hτ τ' hτ' g g' pos c r h
  obtain ⟨w, hw, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
  obtain ⟨w', hw', a', ha', rfl⟩ := QPBXLabInj.mem_unItems hτ'
  simp only [toL] at h ⊢
  obtain ⟨e1, e2, hQ, hr⟩ := flF_un_inj plusAt val keep keep' U g g' pos k S w.1 w.2 w'.1 w'.2
    (toL a) (toL a') (a = a') (mem_pairs_labs hw).1 (mem_pairs_labs hw).2 (mem_pairs_labs hw').1
    (mem_pairs_labs hw').2 (fun c r hh => IH a ha a' ha' g g' (pos ++ [0]) c r hh) c r h
  refine ⟨?_, hr⟩
  have : w = w' := Prod.ext e1 e2
  subst this
  subst hQ
  rfl

/-- **Pass 1 is injective on the labelings of one monomial, whatever the two guides.** -/
theorem flF_inj_labelings (pl : PlanC L) (U : Finset ℤ) : ∀ (e : CEx L), ∀ τ ∈ labelingsC pl e,
    ∀ τ' ∈ labelingsC pl e, ∀ (g g' : Gd) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      (flF plusAt val keep U g (toL τ) pos c r).1 = (flF plusAt val keep' U g' (toL τ') pos c r).1 →
        τ = τ' ∧ (flF plusAt val keep U g (toL τ) pos c r).2.2 =
          (flF plusAt val keep' U g' (toL τ') pos c r).2.2
  | .tex e => by
      intro τ hτ τ' hτ' g g' pos c r h
      simp only [labelingsC, List.mem_singleton] at hτ hτ'
      subst hτ hτ'
      exact ⟨rfl, opq_run plusAt val keep keep' U g g' pos c r _ h⟩
  | .leaf k X => by
      intro τ hτ τ' hτ' g g' pos c r h
      simp only [labelingsC, List.mem_singleton] at hτ hτ'
      subst hτ hτ'
      exact ⟨rfl, opq_run plusAt val keep keep' U g g' pos c r _ h⟩
  | .res lg e n sh D => by
      intro τ hτ τ' hτ' g g' pos c r h
      simp only [labelingsC, List.mem_singleton] at hτ hτ'
      subst hτ hτ'
      exact ⟨rfl, opq_run plusAt val keep keep' U g g' pos c r _ h⟩
  | .pinch e => by
      simp only [labelingsC]
      exact un_case_injF plusAt val keep keep' U _ _ _ (flF_inj_labelings pl U e)
  | .offd e => by
      simp only [labelingsC]
      exact un_case_injF plusAt val keep keep' U _ _ _ (flF_inj_labelings pl U e)
  | .conj T e => by
      simp only [labelingsC]
      exact un_case_injF plusAt val keep keep' U _ _ _ (flF_inj_labelings pl U e)
  | .note m e => by
      simp only [labelingsC]
      split_ifs
      · intro τ hτ τ' hτ' g g' pos c r h
        simp only [List.mem_singleton] at hτ hτ'
        subst hτ hτ'
        exact ⟨rfl, opq_run plusAt val keep keep' U g g' pos c r _ h⟩
      · exact un_case_injF plusAt val keep keep' U _ _ _ (flF_inj_labelings pl U e)
  | .word c s m sh => by
      intro τ hτ τ' hτ' g g' pos c0 r h
      obtain ⟨w0, a0, z, z', as, hw0, ha0, hk, has, rfl⟩ := QPBXLabInj.mem_labelingsC_word hτ
      obtain ⟨v0, b0, u, u', bs, hv0, hb0, hk', hbs, rfl⟩ := QPBXLabInj.mem_labelingsC_word hτ'
      simp only [toL] at h ⊢
      obtain ⟨e0, e0', hQ0, ez, ez', hQk, hr⟩ := flF_word_inj plusAt val keep keep' U g g' pos c _
        _ _ _ _ (toL a0) (toL b0) m _ z z' u u' (fun k => toL (as k)) (fun k => toL (bs k))
        (a0 = b0) (fun k => as k = bs k) (mem_pairs_labs hw0).1 (mem_pairs_labs hw0).2
        (mem_pairs_labs hv0).1 (mem_pairs_labs hv0).2 (fun k => (mem_pairs_labs (hk k)).1)
        (fun k => (mem_pairs_labs (hk k)).2) (fun k => (mem_pairs_labs (hk' k)).1)
        (fun k => (mem_pairs_labs (hk' k)).2)
        (QPBXLabInj.anch_labelingsC pl s _ ha0 _ hb0)
        (fun k => QPBXLabInj.anch_labelingsC pl (sh k) _ (has k) _ (hbs k))
        (reachF_labelingsC pl U s _ ha0 _ hb0)
        (fun k => reachF_labelingsC pl U (sh k) _ (has k) _ (hbs k))
        (fun c r hh => flF_inj_labelings pl U s a0 ha0 b0 hb0 g g' _ c r hh)
        (fun k c r hh => flF_inj_labelings pl U (sh k) _ (has k) _ (hbs k) g g' _ c r hh) c0 r h
      refine ⟨?_, hr⟩
      have e : w0 = v0 := Prod.ext e0 e0'
      subst e
      subst hQ0
      subst ez ez'
      have e' : as = bs := funext hQk
      subst e'
      rfl
  | .shell σ c κ0 p n nums cs => by
      intro τ hτ τ' hτ' g g' pos c0 r h
      obtain ⟨w0, a0, z, z', as, hw0, ha0, hk, has, rfl⟩ := QPBXLabInj.mem_labelingsC_shell hτ
      obtain ⟨v0, b0, u, u', bs, hv0, hb0, hk', hbs, rfl⟩ := QPBXLabInj.mem_labelingsC_shell hτ'
      simp only [toL] at h ⊢
      have h0 : (0 : Config L) ∈ labs (∅ : Finset (Fin L)) := by simp [labs]
      obtain ⟨-, -, hQ0, ez, ez', hQk, hr⟩ := flF_word_inj plusAt val keep keep' U g g' pos 1 ∅ 0 0 0 0
        (.un (.shell σ c κ0 0 fun k => k.elim0) _ w0.1 w0.2 (toL a0))
        (.un (.shell σ c κ0 0 fun k => k.elim0) _ v0.1 v0.2 (toL b0)) n _ z z' u u'
        (fun k => toL (as k)) (fun k => toL (bs k))
        (w0.1 = v0.1 ∧ w0.2 = v0.2 ∧ a0 = b0)
        (fun k => as k = bs k) h0 h0 h0 h0 (fun k => (mem_pairs_labs (hk k)).1)
        (fun k => (mem_pairs_labs (hk k)).2) (fun k => (mem_pairs_labs (hk' k)).1)
        (fun k => (mem_pairs_labs (hk' k)).2)
        (by simp only [QPBXW3.anch]; rw [QPBXLabInj.anch_labelingsC pl p _ ha0 _ hb0])
        (fun k => QPBXLabInj.anch_labelingsC pl (cs k) _ (has k) _ (hbs k))
        (by simp only [reachF]; rw [reachF_labelingsC pl U p _ ha0 _ hb0])
        (fun k => reachF_labelingsC pl U (cs k) _ (has k) _ (hbs k))
        (fun c r hh => by
          obtain ⟨e1, e2, hQ, hr⟩ := flF_un_inj plusAt val keep keep' U g g' _ _ _ w0.1 w0.2 v0.1
            v0.2 (toL a0) (toL b0) (a0 = b0) (mem_pairs_labs hw0).1 (mem_pairs_labs hw0).2
            (mem_pairs_labs hv0).1 (mem_pairs_labs hv0).2
            (fun c r hh => flF_inj_labelings pl U p a0 ha0 b0 hb0 g g' _ c r hh) c r hh
          exact ⟨⟨e1, e2, hQ⟩, hr⟩)
        (fun k c r hh => flF_inj_labelings pl U (cs k) _ (has k) _ (hbs k) g g' _ c r hh) c0 r h
      refine ⟨?_, hr⟩
      obtain ⟨e0, e0', hab⟩ := hQ0
      have e : w0 = v0 := Prod.ext e0 e0'
      subst e
      subst hab
      subst ez ez'
      have e' : as = bs := funext hQk
      subst e'
      rfl

end Inj

/-! ## 3. CODE-INJ-F and FIBER-LEN-F -/

section Code

/-- **CODE-INJ-F (proved, as frozen).** At a capped shell the labelings of the root are pairwise
distinct and the charge-flow code `toTermF` is injective on them, although each labeling is encoded
along its own minimizing guide `gOpt` (every rule family, every `Y`). -/
theorem codeInjF {F : RuleFam} {γ : ℝ} (Y : YRuleC F γ) : QPBXEncF.CodeInjFStmt Y := by
  intro L ω j i t _
  refine ⟨QPBXLabInj.nodup_labelingsC _ _, ?_⟩
  intro τ hτ τ' hτ' h
  have hτ1 : τ ∈ labelingsC (stdPlanC (Y.cut L ω j i t)) (texShellAtC F γ ω L j i t) := hτ
  have hτ1' : τ' ∈ labelingsC (stdPlanC (Y.cut L ω j i t)) (texShellAtC F γ ω L j i t) := hτ'
  have h1 := congrArg Term.flow h
  simp only [toLExpF, toTermF] at h1
  have h2 := (Flow.node.inj h1).2.2.1
  have hU : usubF (toL τ') = usubF (toL τ) := usubF_labelingsC _ _ τ' hτ1' τ hτ1
  rw [hU] at h2
  set plusAt := plusRun F γ ω L
  set val := QPT2RL.actRow F γ L ω
  set q := CD.lo (key F γ ω L j i) + 1
  set keep : SInfo L → KRow → Bool := fun σ _ => Y.keep L ω j i t τ σ
  set keep' : SInfo L → KRow → Bool := fun σ _ => Y.keep L ω j i t τ' σ
  set g := gOpt plusAt val keep q (toL τ)
  set g' := gOpt plusAt val keep' q (toL τ')
  have hl := congrArg List.length h2
  simp only [List.length_append, QPBXLabInj.length_revL] at hl
  have l1 := flF_len plusAt val keep (usubF (toL τ)) g (toL τ) [] q (fun _ => false)
  have l2 := flF_len plusAt val keep' (usubF (toL τ)) g' (toL τ') [] q (fun _ => false)
  have hP : (flF plusAt val keep (usubF (toL τ)) g (toL τ) [] q fun _ => false).1.length =
      (flF plusAt val keep' (usubF (toL τ)) g' (toL τ') [] q fun _ => false).1.length := by omega
  obtain ⟨hP1, -⟩ := List.append_inj h2 hP
  exact (flF_inj_labelings plusAt val keep keep' _ (usubF (toL τ)) _ τ hτ1 τ' hτ1' g g' [] q
    (fun _ => false) hP1).1

/-- **FIBER-LEN-F at `C_f = 0`** (every `Y`). -/
theorem fiberLenF {F : RuleFam} {γ : ℝ} (Y : YRuleC F γ) : QPBXEncF.FiberLenFStmt Y 0 :=
  QPBXEncF.fiberLenF_of_inj (codeInjF Y)

/-- The `hFS` argument of `QPBXEncF.bx_nowF` (and the `CodeInjFStmt` conjunct of the `hW`
argument of `QPBXEncF.bx_F3_F`), discharged. -/
theorem codeInjF_F3 {P : DisorderLaw} {q : QXFinal3.Par} :
    ∀ γ, (QXFinal3.F3 P q).InRange γ →
      QPBXEncF.CodeInjFStmt (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) :=
  fun _ _ => codeInjF _

end Code

end QPBXEncFInj
