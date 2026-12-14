import imbrie.QCurrentTailFrontier
import imbrie.QATailBranch
import imbrie.QATailChildren
import imbrie.QATailPath

/-! # The actual labeled sibling seed at a word on a generator path -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX

namespace QATail

variable {L : ℕ} {fs : List (QFClsTrS.Frame L)}
open Seed
variable {R : Seed.Rel L} {t : QUBxTree.AT} {p : List ℕ}

theorem in_word {a : ℝ} {s : QPBXTC.CEx L} {b : ℕ} {sh : Fin b → QPBXTC.CEx L}
    (h : Aligned R t (.word a s b sh)) (hl : Live t) :
    ∃ d sk iv x ys gs, t = .word d sk iv x ys gs ∧
      TF R ys s ∧ R (.word d sk iv x ys gs) (.word a s b sh) := by
  rcases h with h|⟨_,h⟩
  · cases h with
    | leaf => exact False.elim (leaf_dead hl)
    | word hs _ hw => exact ⟨_,_,_,_,_,_,rfl,hs,hw⟩
  · cases h

theorem Seed.TF.coef {e : QPBXTC.CEx L} (h : TF R t e) :
    QRM7.QCurrentTail.Coefficient t := by
  induction e generalizing t with
  | pinch _ ih =>
    cases h with
    | leaf => trivial
    | pinch h1 =>
      have ht := ih h1
      exact ht
  | offd _ ih =>
    cases h with
    | leaf => trivial
    | offd h1 =>
      have ht := ih h1
      exact ht
  | conj _ _ ih =>
    cases h with
    | leaf => trivial
    | conj h1 =>
      have ht := ih h1
      exact ht
  | note _ _ ih =>
    cases h with
    | leaf => trivial
    | note h1 =>
      have ht := ih h1
      exact ht
  | _ => cases h <;> trivial

variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {Kc : Count.Consts}
    {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {K : Finset (Fin L)}
    {a : ℝ} {b : ℕ} {s : QPBXTC.CLEx L} {S : Finset (Fin L)} {z w : Config L}
    {T : Fin b → Finset (Fin L)} {u v : Fin b → Config L} {as : Fin b → QPBXTC.CLEx L}
    {r : Fin b} {N : QPBXTC.CLEx L} {after : List (QFClsTrS.Frame L)}
    {c m : ℕ} {cut : QPBXM.Note L → Bool} {X : QUBxTree.AT} {k : ℕ}
local notation "Y" => QPBXY.rootT F γ L ω j i

theorem path_seed
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hω : AJGood.UnitBox ω) (hm : m ≤ (F.Pr γ ω).a (c+1))
    (ht : TF (Born F γ ω L j c m K) Y
      (QPBXTC.CLEx.lforgetC (QFClsTrS.plugAll fs
        (QPBXTC.CLEx.word a S z w s b T u v (Function.update as r (QFClsTrS.plugAll after N))))))
    (hl : QUY1Tree.sub Y (steps fs ++ p ++ [k]) = some X)
    (hv : Valid (QPBXTC.stdPlanC cut)
      (QFClsTrS.plugAll fs
        (QPBXTC.CLEx.word a S z w s b T u v (Function.update as r (QFClsTrS.plugAll after N)))))
    (hc : clock (QPBXTC.CLEx.lforgetC N) = c) :
    QRM7.QCurrentTail.CoefficientAt Y (steps fs ++ [0]) ∧
    (QUY1Tree.msub Y (steps fs ++ [0]) < m → QFClsPin.BlkD K (QPBXTC.CLEx.lEvalC s)) := by
  have ha : Aligned (Born F γ ω L j c m K) Y
      (QPBXTC.CLEx.lforgetC (QFClsTrS.plugAll fs
        (QPBXTC.CLEx.word a S z w s b T u v (Function.update as r (QFClsTrS.plugAll after N))))) :=
    .inl ht
  obtain ⟨y,hy,he,hyL⟩ := ha.path hl
  rw [QPBXTC.CLEx.lforgetC] at he
  obtain ⟨d,sk,iv,x,ys,gs,rfl,hs,hw⟩ := in_word he hyL
  have hp : QUY1Tree.sub Y (steps fs ++ [0]) = some ys := QRL6V2CLink.sub_snoc hy rfl
  refine ⟨⟨ys,hp,hs.coef⟩, fun hsmall => ?_⟩
  have hs' := subs (Valid.path hv)
  rw [QUY1Tree.msub, hp] at hsmall
  have eq : QPBXTC.CLEx.lforgetC (QFClsTrS.plugAll after N) =
      QPBXTC.CLEx.lforgetC (Function.update as r (QFClsTrS.plugAll after N) r) := by
    rw [Function.update_self]
  exact hw.seed_block (r := r) h hω hm eq hc hsmall hs'.1

end QATail
