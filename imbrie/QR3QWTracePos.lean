import imbrie.QPCodexCellRuleClock
import imbrie.QPBXEncG
import imbrie.QPBXMEx
import imbrie.QPBXTerms
import imbrie.QPBXTermsC

/-! A rotation position identifies its labelled operand and its trace property. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL QPBXM QPBXT QPBXTC CLEx QPBXEncG
namespace QPCodex.CellRule
variable {L : ℕ} {T : ℕ → Op L}

theorem operand_at_rotation (cut : Note L → Bool) (P : ℕ → CEx L → Prop) {b : ℕ} :
    ∀ (e : CEx L) (tr : RotationTrace T b e), RotationTrace.AllAt P e tr →
    ∀ (τ : CLEx L), τ ∈ labelingsC (stdPlanC cut) e →
    ∀ (p : List ℕ) (V : Op L) (S : Finset (Fin L)) (z z' : Config L) (child : LEx L),
      atP τ.toL p = some (.un (.conj V) S z z' child) →
      ∃ s e' τ', clockAt cut e tr p = some s ∧ P s e' ∧
        τ' ∈ labelingsC (stdPlanC cut) e' ∧ child = τ'.toL ∧ S = ∅
  | .tex _, _, _, _, hτ, p, _, _, _, _, _, h
  | .leaf .., _, _, _, hτ, p, _, _, _, _, _, h
  | .res .., _, _, _, hτ, p, _, _, _, _, _, h => by
      simp only [labelingsC, List.mem_singleton] at hτ
      subst_vars
      cases p <;> cases h
  | .pinch e, tr, hp, τ, hτ, p, V, S, z, z', child, h
  | .offd e, tr, hp, τ, hτ, p, V, S, z, z', child, h => by
      obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
      cases p with
      | nil => cases h
      | cons k p =>
        cases k with
        | zero =>
          obtain ⟨s, e', τ', hc, hh, hl, he, hs⟩ := operand_at_rotation cut P e tr hp a ha p V S z z' child h
          exact ⟨s, e', τ', hc, hh, hl, he, hs⟩
        | succ k => cases h
  | .conj U e, ⟨s, ht, tr⟩, hp, τ, hτ, p, V, S, z, z', child, h => by
      obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
      cases p with
      | nil =>
        simp only [toL, atP, Option.some.injEq, LEx.un.injEq] at h
        rcases h with ⟨_, hS, _, _, hc⟩
        exact ⟨s, e, a, rfl, hp.1, ha, hc.symm, hS.symm⟩
      | cons k p =>
        cases k with
        | zero =>
          obtain ⟨s', e', τ', hc, hh, hl, he, hs⟩ := operand_at_rotation cut P e tr hp.2 a ha p V S z z' child h
          exact ⟨s', e', τ', hc, hh, hl, he, hs⟩
        | succ k => cases h
  | .note m e, tr, hp, τ, hτ, p, V, S, z, z', child, h => by
      by_cases hc : cut m
      · simp only [labelingsC, stdPlanC, hc, ↓reduceIte, List.mem_singleton] at hτ
        subst_vars
        cases p <;> cases h
      · simp only [labelingsC, stdPlanC, hc, Bool.false_eq_true, ↓reduceIte] at hτ
        obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
        cases p with
        | nil => cases h
        | cons k p =>
          cases k with
          | zero =>
            obtain ⟨s, e', τ', hh, hp', hl, he, hs⟩ := operand_at_rotation cut P e tr hp a ha p V S z z' child h
            refine ⟨s, e', τ', ?_, hp', hl, he, hs⟩
            simp only [clockAt, hc, Bool.false_eq_true, ↓reduceIte]
            exact hh
          | succ k => cases h
  | .word c e m sh, ⟨tr, trs⟩, hp, τ, hτ, p, V, S, z, z', child, h => by
      obtain ⟨_, a, _, _, as, _, ha, _, has, rfl⟩ := QPBXLabInj.mem_labelingsC_word hτ
      cases p with
      | nil => cases h
      | cons k p =>
        cases k with
        | zero =>
          obtain ⟨s, e', τ', hh, hp', hl, he, hs⟩ := operand_at_rotation cut P e tr hp.1 a ha p V S z z' child h
          exact ⟨s, e', τ', hh, hp', hl, he, hs⟩
        | succ k =>
          simp only [toL, atP] at h
          split at h
          next hk =>
            obtain ⟨s, e', τ', hh, hp', hl, he, hs⟩ := operand_at_rotation cut P (sh ⟨k, hk⟩) (trs ⟨k, hk⟩) (hp.2 ⟨k, hk⟩) (as ⟨k, hk⟩) (has ⟨k, hk⟩) p V S z z' child h
            refine ⟨s, e', τ', ?_, hp', hl, he, hs⟩
            change (if h : k < m then clockAt cut (sh ⟨k, h⟩) (trs ⟨k, h⟩) p else none) = some s
            simp only [hk, ↓reduceDIte]
            exact hh
          next _ => cases h
  | .shell σ c κ e n nums cs, ⟨hb, tr, trs⟩, hp, τ, hτ, p, V, S, z, z', child, h => by
      obtain ⟨_, a, _, _, as, _, ha, _, has, rfl⟩ := QPBXLabInj.mem_labelingsC_shell hτ
      cases p with
      | nil => cases h
      | cons k p =>
        cases k with
        | zero =>
          cases p with
          | nil => cases h
          | cons k p =>
            cases k with
            | zero =>
              obtain ⟨s, e', τ', hh, hp', hl, he, hs⟩ := operand_at_rotation cut P e tr hp.1 a ha p V S z z' child h
              exact ⟨s, e', τ', hh, hp', hl, he, hs⟩
            | succ k => cases h
        | succ k =>
          simp only [toL, atP] at h
          split at h
          next hk =>
            obtain ⟨s, e', τ', hh, hp', hl, he, hs⟩ := operand_at_rotation cut P (cs ⟨k, hk⟩) (trs ⟨k, hk⟩) (hp.2 ⟨k, hk⟩) (as ⟨k, hk⟩) (has ⟨k, hk⟩) p V S z z' child h
            refine ⟨s, e', τ', ?_, hp', hl, he, hs⟩
            change (if h : k < n then clockAt cut (cs ⟨k, h⟩) (trs ⟨k, h⟩) p else none) = some s
            simp only [hk, ↓reduceDIte]
            exact hh
          next _ => cases h

end QPCodex.CellRule
