import imbrie.QATailTrack
import imbrie.QATailBoundary
import imbrie.QATailTransition
import imbrie.QATailKill
import imbrie.QATailWord

/-! # Unary frames preserve the cell set and conjugate by the run rotation -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX

namespace QATail
variable {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ}
  {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {q : List ℕ} {σ : QPBXT.SInfo L}
local notation "T₀" => QPBXY.rootT F γ L ω j i
local notation "ρ₀" => QUY1Tree.rootCell (QPT2Cover.St F γ ω L j)
variable {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} {τ : QPBXTC.CLEx L}
  {cut : QPBXM.Note L → Bool} {fs : List (QFClsTrS.Frame L)} {N : QPBXTC.CLEx L}
  {a b : ℕ} {p : List ℕ}
local notation "Y₀" => QPT2Cover.St F γ ω L j
variable {s : QPBXTC.CLEx L} {S : Finset (Fin L)} {z w : Config L}
    {after : List (QFClsTrS.Frame L)}
local notation "Z₀" => QRM7.zcells F γ L ω j i
local notation "E₀" => QPBXTCLink.rootE F γ L ω j i
variable {y : QUBxTree.AT} {k : QPBXT.UKind L}

theorem split_eq {bit : Bool} (hs : QUY1Tree.sub T₀ p = some (.split bit y)) :
    Z₀ p = Z₀ (p ++ [0]) := by
  have ht : QUY1Tree.sub T₀ (p ++ [0]) = some y := QRL6V2CLink.sub_snoc hs rfl
  rw [QRM7.zcells,QRM7.zcells,QPBXTCCover.below_cells _ _ _ hs,QPBXTCCover.below_cells _ _ _ ht,QUTreeCover.lsites]

theorem unary_region {R : Seed.Rel L} (hs : QUY1Tree.sub T₀ p = some y) (hl : Live y)
    (ht : Aligned R y (QPBXTC.CLEx.lforgetC (.un k S z w s)))
    (hv : Valid (QPBXTC.stdPlanC cut) (.un k S z w s)) :
    region T₀ ρ₀ p (QPBXTC.CLEx.lforgetC (.un k S z w s)) = Z₀ (p ++ QRL6.ukOff k) := by
  cases k with
  | shell => exact False.elim (subs hv)
  | conj | note => simp only [QPBXTC.CLEx.lforgetC,region,QRL6.ukOff,List.append_nil,QRM7.zcells]
  | pinch | offd =>
    rw [QPBXTC.CLEx.lforgetC] at ht
    rcases ht with ht|⟨_,ht⟩ <;> cases ht <;>
      first | exact False.elim (leaf_dead hl) | exact split_eq hs

theorem Boundary.unary (d : Boundary F γ ω L j i t τ σ q a b)
    (hq : q = steps fs ++ (QRL6.ukOff k ++ steps after))
    (hv : QFClsTrS.plugAll fs (.un k S z w (QFClsTrS.plugAll after N)) ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) E₀)
    (hc : clock (QPBXTC.CLEx.lforgetC N) = σ.clock)
    (ih : Pass Y₀ a b (Z₀ (steps fs ++ QRL6.ukOff k)) (QPBXTC.CLEx.lEvalC (QFClsTrS.plugAll after N))) :
    Pass Y₀ a b (region T₀ ρ₀ (steps fs) (QPBXTC.CLEx.lforgetC (.un k S z w (QFClsTrS.plugAll after N))))
      (QPBXTC.CLEx.lEvalC (.un k S z w (QFClsTrS.plugAll after N))) := by
  obtain ⟨_,hy,he,hl⟩ := d.toTrail.aligned hq hv
  rw [unary_region hy hl he (Valid.path (valid hv))]
  have ht : Timed (turn F γ ω L) j
      (QPBXTC.CLEx.lforgetC (QFClsTrS.plugAll (fs ++ QFClsTrS.Frame.un k S z w :: after) N)) := by
    rw [plug_append,QFClsTrS.plugAll,QFClsTrS.Frame.plug,forget _ _ _ hv]
    exact (at_run F γ ω L j).ord i
  exact ih.unary (QATail.unary ht hc (inside_block d.legal d.fail d.nopre d.band_sites)
    (u := k) (s := S) (z := z) (w := w) (by simp))

end QATail
