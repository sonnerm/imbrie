import imbrie.QAEncoderFeeLedger
import imbrie.QAEncoderFeePlace

/-! # Physical input to the per-pass induction -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset ImbrieModel PX PX.PW

namespace QAEncoder.Fees
variable {L k m : ℕ} {d : Model L} {Y : GState L} {T : QUBxTree.Trees Y} {e : QPBXTC.CExP Y} {P : Params}

structure Stage (d : Model L) (P : Params) (k m : ℕ) {Y : GState L}
    (T : QUBxTree.Trees Y) (e : QPBXTC.CExP Y) : Prop where
  ord : ∀ i, Place d.f k (e.ord i) (T.ord i).mass
  main : ∀ i, Place d.f k (e.ord i) (QUBxTree.prinT P T i).mass
  res : ∀ i ∈ Weak.sel P Y.st, Place d.f k (QPBXTC.cresEx P k e i) (Y.st.ord.entry i).grade
  pend : ∀ i, Due d.f d.cut k (fun p => Pending d.f k m p Y i) (e.pend i) (T.pend i).mass →
    Normal d.f d.cut k (fun p => Pending d.f k m p Y i) (e.pend i) (T.pend i).mass
  reach : ∀ i a, a ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC d.cut) (e.atom i) → Thread.Slots a →
    (QREBGuide.hullI (QPBXEncF.usubF a.toL)).card ≤ Radius.limit k

theorem Stage.physical {Crec : QRPC.ConstRec} {μ : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    {ω : Disorder} {j : ℕ}
    (hγ : (QXFinal3.F3g Crec μ q).InRange γ) (hω : AJGood.UnitBox ω)
    (hx : d.f.X = QPT2Cover.St (QXFinal3.F3g Crec μ q) γ ω L j) (hk : k ≤ j) :
    let F := QXFinal3.F3g Crec μ q
    let A := F.Pr γ ω
    Stage d A k (A.a (k+1)) (QUBxTree.runTrees F γ ω L k) (QPBXTC.texCAt F γ ω L k) := by
  intro F A
  have ht := QUBxTreeRun.good_runTrees («F» := F) (QXFinal.legal_X μ.densityBound hγ) hω L k
  constructor
  · intro i
    rw [ht.mord]
    exact ordinary hγ hω hx hk i
  · intro i
    rw [QUBxTreeRun.mass_prinT A _ ht.mord]
    exact reduced hγ hω hx hk i
  · exact residual hγ hω
  · intro i
    rw [ht.mpend]
    exact pending hγ hω hx hk i
  · exact fun i _ ha hs => Radius.reach hγ hω k i ha hs

def Contribute (d : Model L) (k : ℕ) (e : QPBXTC.CEx L) (m : ℕ) : Prop :=
  Routed d.f d.cut k e fun p a => Age.Before d.f.τ p k → Connector d.f k p a (1400 * m)

theorem Stage.connector (h : Stage d P k m T e) (i : Y.st.aIdx)
    (hc : Due d.f d.cut k Free (e.atom i) (T.atom i).mass) :
    Contribute d k (e.atom i) (T.atom i).mass := by
  intro a ha p ht hs hh h₁
  refine ⟨⟨h₁,?_⟩,hc a ha p ht hs hh True.intro⟩
  simp only [Launch.jumpHull,Launch.shadow _ _ ht]
  exact (card_le_card (Launch.hull_mono inter_subset_right)).trans (h.reach i a ha hs)

theorem Stage.seed (h : Stage d P k m T e) (s : Weak.Seed P Y.st) :
    Place d.f k (QPBXTC.cseedEx P k e s) (QUBxTree.seedT P T s).mass := by
  obtain ⟨⟨i,κ⟩,hv⟩ := s
  cases κ
  · exact h.ord i
  · exact (h.ord i).pinch
  · exact (h.ord i).offd
  · exact h.res i (WeakA.mem_short_sel P hv.1)
  · exact h.ord i

end QAEncoder.Fees
