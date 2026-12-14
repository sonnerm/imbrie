import imbrie.QREBRotCInj
import imbrie.QPBXWO
import imbrie.QPT2CatCode
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCFiber
import imbrie.QPBXEncF
import imbrie.QREBRot

/-! # QREBRotCInj2 · W1-M: pass 1 is injective on the labelings of a monomial (reach parameter)

Copy of `QREBRotInj` §4. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel QPBXW QPT2Cat QPBXT
open QPBXTC CLEx QPBXTCFiber QPBXEncF

namespace QREBRotC
open QREBRot

variable {L : ℕ}

section Inj
variable (pw : Wr) (rf : List ℕ → LEx L → Finset ℤ) (hW : WrOK pw) (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep keep' : SInfo L → KRow → Bool)

theorem opqPC_run (U : Finset ℤ) (g g' : Gd) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool) (e : TEx L)
    (h : (flPC pw rf plusAt val keep U g (.opq e) pos c r).1 = (flPC pw rf plusAt val keep' U g' (.opq e) pos c r).1) :
    (flPC pw rf plusAt val keep U g (.opq e) pos c r).2.2 = (flPC pw rf plusAt val keep' U g' (.opq e) pos c r).2.2 := by
  rw [flPC, flPC] at h ⊢
  simp only [List.cons.injEq, and_true] at h
  simp only
  rw [portOf_inj c h]

include hW in
theorem un_case_injPC (U : Finset ℤ) (k : UKind L) (S : Finset (Fin L)) (l : List (CLEx L))
    (IH : ∀ a ∈ l, ∀ a' ∈ l, ∀ (g g' : Gd) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      (flPC pw rf plusAt val keep U g (toL a) pos c r).1 = (flPC pw rf plusAt val keep' U g' (toL a') pos c r).1 →
        a = a' ∧ (flPC pw rf plusAt val keep U g (toL a) pos c r).2.2 =
          (flPC pw rf plusAt val keep' U g' (toL a') pos c r).2.2) :
    ∀ τ ∈ (pairs S).flatMap (fun w => l.map fun a => CLEx.un k S w.1 w.2 a),
      ∀ τ' ∈ (pairs S).flatMap (fun w => l.map fun a => CLEx.un k S w.1 w.2 a),
        ∀ (g g' : Gd) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
          (flPC pw rf plusAt val keep U g (toL τ) pos c r).1 = (flPC pw rf plusAt val keep' U g' (toL τ') pos c r).1 →
            τ = τ' ∧ (flPC pw rf plusAt val keep U g (toL τ) pos c r).2.2 =
              (flPC pw rf plusAt val keep' U g' (toL τ') pos c r).2.2 := by
  intro τ hτ τ' hτ' g g' pos c r h
  obtain ⟨w, hw, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
  obtain ⟨w', hw', a', ha', rfl⟩ := QPBXLabInj.mem_unItems hτ'
  simp only [toL] at h ⊢
  obtain ⟨e1, e2, hQ, hr⟩ := flPC_un_inj pw rf hW plusAt val keep keep' U g g' pos k S w.1 w.2 w'.1 w'.2
    (toL a) (toL a') (a = a') (mem_pairs_labs hw).1 (mem_pairs_labs hw).2 (mem_pairs_labs hw').1
    (mem_pairs_labs hw').2 (fun c r hh => IH a ha a' ha' g g' (pos ++ [0]) c r hh) c r h
  refine ⟨?_, hr⟩
  have : w = w' := Prod.ext e1 e2
  subst this
  subst hQ
  rfl

include hW in
/-- **Pass 1 of the gap-chained code is injective on the labelings of one monomial, whatever the
two guides.** -/
theorem flPC_inj_labelings (pl : PlanC L) (U : Finset ℤ) (hrf : RfOK rf) : ∀ (e : CEx L), ∀ τ ∈ labelingsC pl e,
    ∀ τ' ∈ labelingsC pl e, ∀ (g g' : Gd) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      (flPC pw rf plusAt val keep U g (toL τ) pos c r).1 = (flPC pw rf plusAt val keep' U g' (toL τ') pos c r).1 →
        τ = τ' ∧ (flPC pw rf plusAt val keep U g (toL τ) pos c r).2.2 =
          (flPC pw rf plusAt val keep' U g' (toL τ') pos c r).2.2
  | .tex e => by
      intro τ hτ τ' hτ' g g' pos c r h
      simp only [labelingsC, List.mem_singleton] at hτ hτ'
      subst hτ hτ'
      exact ⟨rfl, opqPC_run pw rf plusAt val keep keep' U g g' pos c r _ h⟩
  | .leaf k X => by
      intro τ hτ τ' hτ' g g' pos c r h
      simp only [labelingsC, List.mem_singleton] at hτ hτ'
      subst hτ hτ'
      exact ⟨rfl, opqPC_run pw rf plusAt val keep keep' U g g' pos c r _ h⟩
  | .res lg e n sh D => by
      intro τ hτ τ' hτ' g g' pos c r h
      simp only [labelingsC, List.mem_singleton] at hτ hτ'
      subst hτ hτ'
      exact ⟨rfl, opqPC_run pw rf plusAt val keep keep' U g g' pos c r _ h⟩
  | .pinch e => by
      simp only [labelingsC]
      exact un_case_injPC pw rf hW plusAt val keep keep' U _ _ _ (flPC_inj_labelings pl U hrf e)
  | .offd e => by
      simp only [labelingsC]
      exact un_case_injPC pw rf hW plusAt val keep keep' U _ _ _ (flPC_inj_labelings pl U hrf e)
  | .conj T e => by
      simp only [labelingsC]
      exact un_case_injPC pw rf hW plusAt val keep keep' U _ _ _ (flPC_inj_labelings pl U hrf e)
  | .note m e => by
      simp only [labelingsC]
      split_ifs
      · intro τ hτ τ' hτ' g g' pos c r h
        simp only [List.mem_singleton] at hτ hτ'
        subst hτ hτ'
        exact ⟨rfl, opqPC_run pw rf plusAt val keep keep' U g g' pos c r _ h⟩
      · exact un_case_injPC pw rf hW plusAt val keep keep' U _ _ _ (flPC_inj_labelings pl U hrf e)
  | .word c s m sh => by
      intro τ hτ τ' hτ' g g' pos c0 r h
      obtain ⟨w0, a0, z, z', as, hw0, ha0, hk, has, rfl⟩ := QPBXLabInj.mem_labelingsC_word hτ
      obtain ⟨v0, b0, u, u', bs, hv0, hb0, hk', hbs, rfl⟩ := QPBXLabInj.mem_labelingsC_word hτ'
      simp only [toL] at h ⊢
      obtain ⟨e0, e0', hQ0, ez, ez', hQk, hr⟩ := flPC_word_inj pw rf hW plusAt val keep keep' U g g' pos c _
        _ _ _ _ (toL a0) (toL b0) m _ z z' u u' (fun k => toL (as k)) (fun k => toL (bs k))
        (a0 = b0) (fun k => as k = bs k) (mem_pairs_labs hw0).1 (mem_pairs_labs hw0).2
        (mem_pairs_labs hv0).1 (mem_pairs_labs hv0).2 (fun k => (mem_pairs_labs (hk k)).1)
        (fun k => (mem_pairs_labs (hk k)).2) (fun k => (mem_pairs_labs (hk' k)).1)
        (fun k => (mem_pairs_labs (hk' k)).2)
        (QPBXLabInj.anch_labelingsC pl s _ ha0 _ hb0)
        (fun k => QPBXLabInj.anch_labelingsC pl (sh k) _ (has k) _ (hbs k))
        (hrf.lab pl s _ ha0 _ hb0 (pos ++ [0]))
        (fun k => hrf.lab pl (sh k) _ (has k) _ (hbs k) (pos ++ [k.val + 1]))
        (fun c r hh => flPC_inj_labelings pl U hrf s a0 ha0 b0 hb0 g g' _ c r hh)
        (fun k c r hh => flPC_inj_labelings pl U hrf (sh k) _ (has k) _ (hbs k) g g' _ c r hh) c0 r h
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
      obtain ⟨-, -, hQ0, ez, ez', hQk, hr⟩ := flPC_word_inj pw rf hW plusAt val keep keep' U g g' pos 1 ∅ 0 0 0 0
        (.un (.shell σ c κ0 0 fun k => k.elim0) _ w0.1 w0.2 (toL a0))
        (.un (.shell σ c κ0 0 fun k => k.elim0) _ v0.1 v0.2 (toL b0)) n _ z z' u u'
        (fun k => toL (as k)) (fun k => toL (bs k))
        (w0.1 = v0.1 ∧ w0.2 = v0.2 ∧ a0 = b0)
        (fun k => as k = bs k) h0 h0 h0 h0 (fun k => (mem_pairs_labs (hk k)).1)
        (fun k => (mem_pairs_labs (hk k)).2) (fun k => (mem_pairs_labs (hk' k)).1)
        (fun k => (mem_pairs_labs (hk' k)).2)
        (by simp only [QPBXW3.anch]; rw [QPBXLabInj.anch_labelingsC pl p _ ha0 _ hb0])
        (fun k => QPBXLabInj.anch_labelingsC pl (cs k) _ (has k) _ (hbs k))
        (hrf.shell (pos ++ [0]) _ (fun T h => by cases h) _ _ _ _ _ _ _
          (hrf.lab pl p _ ha0 _ hb0 (pos ++ [0] ++ [0])))
        (fun k => hrf.lab pl (cs k) _ (has k) _ (hbs k) (pos ++ [k.val + 1]))
        (fun c r hh => by
          obtain ⟨e1, e2, hQ, hr⟩ := flPC_un_inj pw rf hW plusAt val keep keep' U g g' _ _ _ w0.1 w0.2 v0.1
            v0.2 (toL a0) (toL b0) (a0 = b0) (mem_pairs_labs hw0).1 (mem_pairs_labs hw0).2
            (mem_pairs_labs hv0).1 (mem_pairs_labs hv0).2
            (fun c r hh => flPC_inj_labelings pl U hrf p a0 ha0 b0 hb0 g g' _ c r hh) c r hh
          exact ⟨⟨e1, e2, hQ⟩, hr⟩)
        (fun k c r hh => flPC_inj_labelings pl U hrf (cs k) _ (has k) _ (hbs k) g g' _ c r hh) c0 r h
      refine ⟨?_, hr⟩
      obtain ⟨e0, e0', hab⟩ := hQ0
      have e : w0 = v0 := Prod.ext e0 e0'
      subst e
      subst hab
      subst ez ez'
      have e' : as = bs := funext hQk
      subst e'
      rfl

include hW in
/-- **CODE-INJ for the gap-chained code**: two labelings of one monomial with equal two-pass codes
along ANY two guides are equal. -/
theorem injPC_any (pl : PlanC L) (hrf : RfOK rf) (e : CEx L) (τ τ' : CLEx L) (hτ : τ ∈ labelingsC pl e)
    (hτ' : τ' ∈ labelingsC pl e) (U : Finset ℤ) (g g' : Gd) (q : ℤ)
    (h2 : (flPC pw rf plusAt val keep U g (toL τ) [] q fun _ => false).1 ++
        QPBXLab.revL (flPC pw rf plusAt val keep U g (toL τ) [] q fun _ => false).2.1 =
      (flPC pw rf plusAt val keep' U g' (toL τ') [] q fun _ => false).1 ++
        QPBXLab.revL (flPC pw rf plusAt val keep' U g' (toL τ') [] q fun _ => false).2.1) : τ = τ' := by
  have hl := congrArg List.length h2
  simp only [List.length_append, QPBXLabInj.length_revL] at hl
  have l1 := flPC_len pw rf plusAt val keep U g (toL τ) [] q (fun _ => false)
  have l2 := flPC_len pw rf plusAt val keep' U g' (toL τ') [] q (fun _ => false)
  have hP : (flPC pw rf plusAt val keep U g (toL τ) [] q fun _ => false).1.length =
      (flPC pw rf plusAt val keep' U g' (toL τ') [] q fun _ => false).1.length := by omega
  obtain ⟨hP1, -⟩ := List.append_inj h2 hP
  exact (flPC_inj_labelings pw rf hW plusAt val keep keep' pl U hrf e τ hτ τ' hτ' g g' [] q
    (fun _ => false) hP1).1

end Inj
end QREBRotC
