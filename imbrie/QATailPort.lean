import imbrie.QATailContact
import imbrie.QATailUnions
import imbrie.QATailHost
import imbrie.QATailTransition

/-! # The physical connector occupying each tree port meets a labeled principal change -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX

namespace QATail
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {Kc : Count.Consts} {L : ℕ}
  {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {q : List ℕ} {σ : QPBXT.SInfo L}
local notation "T₀" => QPBXY.rootT F γ L ω j i
local notation "ρ₀" => QUY1Tree.rootCell (QPT2Cover.St F γ ω L j)
local notation "O₀" => QRM7.repF F γ L ω j i
variable {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} {τ : QPBXTC.CLEx L} {K : Finset (Fin L)}
  {cut : QPBXM.Note L → Bool} {fs : List (QFClsTrS.Frame L)} {N : QPBXTC.CLEx L}
variable {a b : ℕ} {p : List ℕ}
local notation "Y₀" => QPT2Cover.St F γ ω L j
local notation "K₀" => strip (QPT2Cover.St F γ ω L j) a b
variable {c : ℝ} {n : ℕ} {s : QPBXTC.CLEx L} {S : Finset (Fin L)} {z w : Config L}
    {T : Fin n → Finset (Fin L)} {u v : Fin n → Config L} {as : Fin n → QPBXTC.CLEx L}
    {r : Fin n} {after : List (QFClsTrS.Frame L)}
local notation "Z₀" => QRM7.zcells F γ L ω j i
local notation "M₀" => QRL6V2C.nodeCells (QPBXY.rootT F γ L ω j i) (QUY1Tree.rootCell (QPT2Cover.St F γ ω L j))
local notation "E₀" => QPBXTCLink.rootE F γ L ω j i

theorem sub_conn {ι : Type} (T' : ι → QUBxTree.AT) (xs : List ι) (k : Fin xs.length) :
    QUY1Tree.sub (QUBxTree.cChain (xs.map T')) (List.replicate k.val 1 ++ [0]) = some (T' (xs.get k)) := by
  induction xs with
  | nil => exact k.elim0
  | cons x xs ih =>
    cases k with
    | mk u h =>
      cases u with
      | zero => rfl
      | succ u =>
        rw [List.replicate_succ,List.cons_append]
        exact ih ⟨u,Nat.lt_of_succ_lt_succ h⟩

def Ports (Y : State L) (tree : QUBxTree.AT) (p : List ℕ) (e : QPBXTC.CEx L) : Prop :=
  match e with
  | .shell ν c κ pr n nums cs =>
    ∀ (cut : QPBXM.Note L → Bool) (s : QPBXTC.CLEx L) (as : Fin n → QPBXTC.CLEx L) (z w : Config L),
      s ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) pr → (∀ k, as k ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) (cs k)) →
      QPBXMono.shellHom c (κ * ∏ k, QPBXTC.numF (nums k) (QPBXTC.CLEx.lEvalC (as k))) (QPBXW.cmp ν.S z w (QPBXTC.CLEx.lEvalC s)) ≠ 0 →
      ∀ k : Fin n, ∃ x ∈ (QUY1Tree.below tree (p ++ [0])).biUnion (QUY1Tree.leafCells tree (QUY1Tree.rootCell Y)),
        x ∈ (QUY1Tree.below tree (port p k.val)).biUnion (QUY1Tree.leafCells tree (QUY1Tree.rootCell Y)) ∧ Change Y ν.S z w x
  | _ => True

theorem Host.ports {y : QUBxTree.AT} {e : QPBXTC.CEx L}
    (ha : Host F γ ω L j y e)
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hω : AJGood.UnitBox ω) (hy : QUY1Tree.sub T₀ p = some y) : Ports Y₀ T₀ p e := by
  obtain ⟨n,hn,g,rfl,r,rfl⟩ := ha
  have hp := QRL6V2CLink.sub_snoc (i := 0) hy rfl
  have hc := QUTreeCover.cGood_runTrees h hω L n
  have hg := QPBXTCCover.nGood_runTrees h hω L n
  have href := QRM7.bc_refines h (ω := ω) (L := L) hn.le
  have hb := QAAlignment.cell_image ((QAAlignment.principal_cover (F.Pr γ ω) _ hc hg g).mono href)
  rw [QPBXTC.cshellEx,QPBXTC.cshEx,QPBXTC.cshExC,Ports,QPBXTCCover.below_cells _ _ _ hp,hb]
  intro cut s as z w hs has hz k
  have ht : QUY1Tree.sub T₀ (port p k.val) =
      some ((QUBxTree.runTrees F γ ω L n).atom (g.1.2.conns.get k)) := by
    rw [port,QUY1Tree.sub_append,hy]
    exact sub_conn _ _ k
  have hv := QRM7.QCurrentTail.actual_positive_atom_position_support h hω hn.le i (g.1.2.conns.get k)
    (QUBxTreeRun.accIx_conn_pos (F.Pr γ ω) g (List.get_mem _ k)) ht
  have principal := ((QRM7.lj2_texCAt h hω L n).1.ord g.1.1).offd cut s hs
  obtain ⟨v,hv',hz',hd⟩ := contact (QPT2Cover.St F γ ω L n) g.1.1 g.1.2
    (φ := fun u => QPBXTC.CLEx.lEvalC (as u)) hz principal (QPBXEncFNest.phys_sub_winS _ _ _ _) k
    (hv cut _ (has k))
  exact ⟨ρ₀ v.val,Finset.mem_image.mpr ⟨v.val,Finset.mem_image.mpr ⟨v,hv',rfl⟩,rfl⟩,
    (Finset.mem_filter.mp hz').2, v, QPBXEncFNest.phys_sub_winS _ _ _ _ hv',rfl,hd⟩

end QATail
