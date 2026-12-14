import imbrie.QATailProvenance
import imbrie.QCurrentTailAnchor

/-! # Support of every word seed on its final coefficient cells -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX QRM7.QCurrentTail

namespace QATail.Seed
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {Kc : Count.Consts} {L : ℕ} {K : Finset (Fin L)}
  {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx}
local notation "T₀" => QPBXY.rootT F γ L ω j i
local notation "ρ₀" => QUY1Tree.rootCell (QPT2Cover.St F γ ω L j)

section Formation

variable {n : ℕ} (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hω : AJGood.UnitBox ω)
local notation "Pr" => F.Pr γ ω
local notation "X" => QPT2Cover.St F γ ω L n
local notation "T" => QUBxTree.runTrees F γ ω L n
local notation "E" => QPBXTC.texCAt F γ ω L n

include h hω

theorem residual_sites (r : (QPT2Cover.St F γ ω L n).ord.idx) (hr : r ∈ Weak.sel Pr X) :
    QRM7.SuppL (cellSites (QPT2Cover.St F γ ω L j)
      ((QUBxTree.sitesN X (Weak.base X r)).image ρ₀)) (QPBXTC.cresEx Pr n E r) := by
  have hs : QRM7.SuppL ((QPT2Cover.St F γ ω L n).part.phys (Weak.base X r)) (QPBXTC.cresEx Pr n E r) := by
    apply QRM7.SuppL.res
    change MFI.SupportedOn _ (QPBXTC.CEx.ceval (QPBXTC.cresEx Pr n E r))
    rw [QRM7.w8d_ceval_cresEx]
    exact PX.WeakB.R_supp (SH.withRq_valid F.bp h.valid) (QPFacts.run_inv h hω L n).1.wf hr
  apply hs.mono
  intro y hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, Finset.mem_image.mpr
    ⟨y.val, Finset.mem_image.mpr ⟨y,hy,rfl⟩,rfl⟩⟩

theorem ordinary_sites (hn : n ≤ j) (r : (QPT2Cover.St F γ ω L n).ord.idx) :
    QRM7.SuppL (treeSites (QPT2Cover.St F γ ω L j) ((QUBxTree.runTrees F γ ω L n).ord r))
      ((QPBXTC.texCAt F γ ω L n).ord r) := by
  have hs := (QRM7.lj2_texCAt h hω L n).1.ord r
  exact hs.mono (booking_sub_treeSites (QRM7.bc_refines h hn) ((QUTreeCover.cGood_runTrees h hω L n).ord r))

theorem seed_sites (hn : n ≤ j) (s : Weak.Seed Pr X) :
    QRM7.SuppL (treeSites (QPT2Cover.St F γ ω L j) (QUBxTree.seedT Pr T s)) (QPBXTC.cseedEx Pr n E s) := by
  obtain ⟨⟨r,k⟩,hv⟩ := s
  cases k
  · exact ordinary_sites h hω hn r
  · exact (ordinary_sites h hω hn r).pinch
  · exact (ordinary_sites h hω hn r).offd
  · exact residual_sites h hω r (Finset.mem_filter.mp hv.1).1
  · exact ordinary_sites h hω hn r

end Formation

def SiteBound (Y : State L) (T : QUBxTree.AT) : QUBxTree.AT → QPBXTC.CEx L → Prop
  | .word _ _ _ _ ys _, .word _ s _ _ =>
    ∀ p, QUY1Tree.sub T p = some ys →
      QRM7.SuppL (cellSites Y ((QUY1Tree.below T p).biUnion (QUY1Tree.leafCells T (QUY1Tree.rootCell Y)))) s
  | _, _ => True

theorem pending_sites {n : ℕ}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hω : AJGood.UnitBox ω) (hn : n < j)
    (w : PW.QWord (F.Pr γ ω) (QPT2Cover.St F γ ω L n)) :
    SiteBound (QPT2Cover.St F γ ω L j) T₀ (QUBxTree.qwordT (F.Pr γ ω) (QUBxTree.runTrees F γ ω L n) w)
      (qExpr (F.Pr γ ω) n (QPBXTC.texCAt F γ ω L n) w) := by
  rw [QUBxTree.qwordT, qExpr, SiteBound]
  intro p hp
  have hv := actual_pending_position_support (s := n) (j := j) (L := L)
    h hω hn.le i w.seed hp
  unfold QRM7.zcells at hv
  exact hv

theorem Born.sites {m c : ℕ} {w : QUBxTree.AT} {a : QPBXTC.CEx L}
    (hw : Born F γ ω L j c m K w a)
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hω : AJGood.UnitBox ω) :
    SiteBound (QPT2Cover.St F γ ω L j) T₀ w a := by
  cases hw with
  | ord hn w =>
    rw [QUBxTree.wordT, QPBXTC.cwordEx, SiteBound]
    intro p hp
    rw [QPBXTCCover.below_cells _ p _ hp]
    exact seed_sites h hω hn.le w.2.1.1
  | pend hn w _ =>
    exact pending_sites (i := i) h hω hn w
  | zero hn z =>
    rw [QUBxTree.zwordT, zExpr, SiteBound]
    intro p hp
    rw [QPBXTCCover.below_cells _ p _ hp]
    exact residual_sites (j := j) h hω z.seed z.seed_sel

end QATail.Seed
