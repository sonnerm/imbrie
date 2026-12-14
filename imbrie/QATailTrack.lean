import imbrie.QATailGenerator
import imbrie.QATailSpine

/-! # Distinguishing the head shell from the full subtree at a child position -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QATail

variable {L : ℕ} {τ : QPBXTC.CLEx L}

variable {t : QUBxTree.AT} {F : QPRun.RuleFam} {γ : ℝ} {ω : Disorder} {j c m : ℕ} {K : Finset (Fin L)}


def region (T : QUBxTree.AT) (ρ : ℕ → ℕ) (p : List ℕ) : QPBXTC.CEx L → Finset ℕ
  | .shell .. => QRL6V2C.nodeCells T ρ p
  | _ => (QUY1Tree.below T p).biUnion (QUY1Tree.leafCells T ρ)

def track (T : QUBxTree.AT) (ρ : ℕ → ℕ) (p : List ℕ) : QFClsTrS.Frame L → Finset ℕ
  | .wgen .. => QRL6V2C.nodeCells T ρ p
  | _ => (QUY1Tree.below T p).biUnion (QUY1Tree.leafCells T ρ)

variable {y : QUBxTree.AT} {p : List ℕ} {f : QFClsTrS.Frame L} {T : QUBxTree.AT} {ρ : ℕ → ℕ}

theorem simple_region {R : Seed.Rel L} {e : QPBXTC.CEx L} (h : Seed.TF R y e) (hl : Live y) :
    region T ρ p e = (QUY1Tree.below T p).biUnion (QUY1Tree.leafCells T ρ) := by
  cases h with
  | leaf => exact False.elim (leaf_dead hl)
  | _ => rfl

theorem track_child
    (h : Aligned (Seed.Born F γ ω L j c m K) t (QPBXTC.CLEx.lforgetC (f.plug τ)))
    (hl : Live t) (hs : QUY1Tree.sub t (offset f) = some y) (hh : Live y) :
    region T ρ p (QPBXTC.CLEx.lforgetC τ) = track T ρ p f := by
  cases f with
  | un k =>
    cases k <;> simp only [QFClsTrS.Frame.plug, QPBXTC.CLEx.lforgetC] at h <;> rcases h with h|⟨l,h⟩ <;>
      cases h <;> first | exact False.elim (leaf_dead hl) | (cases hs; exact simple_region (by assumption) hh)
  | wseed =>
    simp only [QFClsTrS.Frame.plug, QPBXTC.CLEx.lforgetC] at h
    rcases h with h | ⟨l,h⟩
    · cases h with
      | leaf => exact False.elim (leaf_dead hl)
      | word hp _ _ => cases hs; exact simple_region hp hh
    · cases h
  | wgen _ _ _ _ _ _ _ _ _ _ k =>
    simp only [QFClsTrS.Frame.plug, QPBXTC.CLEx.lforgetC] at h
    rcases h with h | ⟨l,h⟩
    · cases h with
      | leaf => exact False.elim (leaf_dead hl)
      | word _ _ hw =>
        obtain ⟨_,_,_,_,he,_,_⟩ := hw.gens k
        simp only [Function.update_self] at he
        rw [he]
        rfl
    · cases h
  | sprin =>
    simp only [QFClsTrS.Frame.plug, QPBXTC.CLEx.lforgetC] at h
    rcases h with h | ⟨l,h⟩
    · cases h
      exact False.elim (leaf_dead hl)
    · cases h with
      | cons hp _ _ => cases hs; exact simple_region hp hh
  | sconn _ _ _ _ _ _ _ _ _ _ _ _ _ k =>
    simp only [QFClsTrS.Frame.plug, QPBXTC.CLEx.lforgetC] at h
    rcases h with h | ⟨l,h⟩
    · cases h
      exact False.elim (leaf_dead hl)
    · cases h with
      | cons _ hc _ =>
        obtain ⟨z,hz,ha⟩ := connector_at hc k
        simp only [Function.update_self] at ha
        obtain rfl := Option.some.inj (hs.symm.trans hz)
        exact simple_region ha hh

end QATail
