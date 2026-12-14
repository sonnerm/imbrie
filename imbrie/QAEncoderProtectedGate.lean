import imbrie.QAEncoderProtectedReady
import imbrie.QAGaugeGateRegion

/-! # The two Type I shell averages agree at fixed operators -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAProtected
namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''}
  {x y : QPT1Price.coords e → ℝ} {j : ℕ}

def ClearOn (a : I1WRun.WSt L) (K : Finset (Fin L)) : Prop :=
  ∀ c ∈ I1WPrim.coreUnits (L := L) a.F a.gt, c.2 ≠ 1 → Disjoint c.1 K

theorem ClearOn.gauge {Ψ : QPGauge.Phase (MBL.Config L)} {a g : I1WRun.WSt L} {K : Finset (Fin L)}
    (h : ClearOn a K) (hg : QPD7.GRelF Ψ a g) : ClearOn g K := by
  unfold ClearOn
  rw [hg.1.2.1, hg.1.2.2]
  exact h

theorem ClearOn.fixed {b : I1WRun.WSt L} {V K : Finset (Fin L)}
    {p : PX.Params} {Y : PX.PW.GState L} (h : ClearOn b K)
    (hr : ∀ z ∈ V, ∀ w : Fin L, w.val ≤ z.val + 617 * QPConstEx.aT (j+1) →
      z.val ≤ w.val + 617 * QPConstEx.aT (j+1) → w ∈ K)
    (hd : I1TCover.RegDisj b.F) (hb : I1RPShell.Book Y)
    (ha : Access Y (617*QPConstEx.aT (j+1)))
    (a : QULocNF.AccN p Y.st (QUNv.lF p Y)) (hv : Y.st.part.phys (QULocNF.tbN p Y.st (QUNv.lF p Y) a) ⊆ V) :
    I1WPrim.shellS p (I1WPrim.coreUnits b.F b.gt) Y.st a.1.1 a.1.2 = PX.Weak.A p Y.st a.1.1 a.1.2 := by
  have hsub := (Y.st.part.phys_mono (QUTreeWord.book_sub_tBook Y.st a.1.1 a.1.2)).trans hv
  refine QURLSmear.shellS_local p (QULocShell.recClos Y a.1.1) _ (QRLE.units_disj b.F b.gt hd) ?_
    Y.st a.1.1 a.1.2 (QULocShell.hA_recClos p Y hb _ (ha.ord _) _ ((I1JNat.mem_accSet p Y.st (QUNv.lF p Y) a.1).1 a.2).2)
  intro c hc hh
  obtain ⟨x, hx⟩ := hh
  obtain ⟨hx, hx'⟩ := Finset.mem_inter.1 hx
  obtain ⟨z, hz, hx1, hx2⟩ := QAGauge.Triangle.rec_reach ha.diam hb hx'
  exact Classical.byContradiction fun h1 => Finset.disjoint_left.mp (h c hc h1) hx (hr _ (hsub hz) x hx1 hx2)

theorem clear_own (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ)
    (hr : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (hx : x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) (j : ℕ) :
    ClearOn (QUP3.runAy (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r x j)
      (QULk.KgT 0 (QULd.pF 833) (QUGSep.gk QPConstEx.parT) QULq.gdB L e
        (QPT1Price.jOf (QPRun.RuleFam.par (QXFinal3.F3g Crec P QUConst.qStar)) e) j) := by
  rw [show QUP3.runAy (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r x j =
      QPRLT1.runL (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 x j from
    QUO2aRun.runR_own (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 x j]
  obtain ⟨ω, m, hW, _, hL⟩ := QFTyIDr.wit_of_rowBaseC hr
  have hm : QPT1Price.jOf (QPRun.RuleFam.par (QXFinal3.F3g Crec P QUConst.qStar)) e = m :=
    QPT1Price.jOf_eq hW.2.2.2.2.1
  subst m
  have ht := QFTyIPC.testsLt_of_testsIn hx.1.1.2.2 j
  have h := QUZi.rowIn_F3B_witg P QUConst.qStar hγ hW hL (cp := 833) (r0 := 0)
    le_rfl (by decide) (by decide)
  exact QFTyIZone.miss_domLt hW h.kg1 h.kgm ht

theorem shell_fixed (hs : QFTyIR3.StripNeedC Crec P)
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ)
    (hr : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (hx : x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    (hy : y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    (hj : j < QPT1Price.jOf (QPRun.RuleFam.par (QXFinal3.F3g Crec P QUConst.qStar)) e)
    (a : QULocNF.AccN (shifted (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y).W.P
      ((shifted (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y).rA j).Y.st
      (QUNv.lF (shifted (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y).W.P
        ((shifted (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y).rA j).Y))
    (hv : ((shifted (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y).rA j).Y.st.part.phys
      (QULocNF.tbN (shifted (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y).W.P
        ((shifted (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y).rA j).Y.st
        (QUNv.lF (shifted (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y).W.P
          ((shifted (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y).rA j).Y) a) ⊆
      Local.windows Crec P L e j) :
    I1WPrim.shellS (shifted (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y).W.P
      (I1WPrim.coreUnits
        ((shifted (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y).rB j).F
        ((shifted (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y).rB j).gt)
      ((shifted (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y).rA j).Y.st a.1.1 a.1.2 =
    I1WPrim.shellS (shifted (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y).W.P
      (I1WPrim.coreUnits
        ((shifted (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y).rA j).F
        ((shifted (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y).rA j).gt)
      ((shifted (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y).rA j).Y.st a.1.1 a.1.2 := by
  obtain ⟨Ψ, hΨ⟩ := gauges hs hγ hr hx hy hj
  have hg := pair_ready hs hγ hr hx hy hj
  have hb := ((shifted_ok hγ hr hx hy).okA j hj).book
  have ha := (both_access hs hγ hr hx hy hj).1
  have hx' := clear_own hγ hr hx j
  have hy' := (clear_own hγ hr hy j).gauge hΨ
  exact (hy'.fixed (reach_inner hj) hg.right.disj hb ha a hv).trans
    (hx'.fixed (reach_inner hj) hg.left.disj hb ha a hv).symm

end Prices
end QAProtected
