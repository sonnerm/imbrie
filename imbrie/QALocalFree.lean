import imbrie.QALocalDifference
import imbrie.QALocalField
import imbrie.QASourceLine

/-! # The field alternative after localizing the sum of promotions and pending charges -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel ImbrieModel.SLPolar

namespace QAProtected.Local
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ} {x y : QPT1Price.coords e → ℝ}

theorem free_pair (hs : QFTyIR3.StripNeedC Crec P) (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ)
    (hr : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    {d : Fin L} (hd : QAChoose.Free (QPT1Price.jOf (QPRun.RuleFam.par (QXFinal3.F3g Crec P QUConst.qStar)) e) r d)
    (hx : x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) (u : ℝ) :
    let c := QUT1Zero.kOf e d (QARadial.changed_pivot hr (Finset.mem_filter.mp hd.1).2).1
    let y := dil {c} u x
    let T := QARoster.pair (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 x y
    y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r →
    Cost T (QUGCbStmt.chg (L := L) (Prod.fst r)) (QPT1Price.jOf (QPRun.RuleFam.par (QXFinal3.F3g Crec P QUConst.qStar)) e)
      (windows Crec P L e) 0 (3 / 16 * |y c - x c|) →
    |(QUO2aRun.FeR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
          (QUO2aRun.ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e y) (fun _ _ => false) y -
        QUPreAe.aOf r.1 d * (y c - x c)) -
      QUO2aRun.FeR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (QUO2aRun.ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x) (fun _ _ => false) x| ≤ 2 / 5 * |y c - x c| := by
  intro c y T hy hp
  have he := (Finset.mem_filter.mp hd.1).2
  have hlo := QFEtAuditR6.locRun_dStar hs hγ hr
  have hu := QAExcess.conditions hs hγ hr hx hy hd.2
  have hsafe : Safe T {d} 0 (QPT1Price.jOf (QPRun.RuleFam.par (QXFinal3.F3g Crec P QUConst.qStar)) e) :=
    ⟨QRS4C.frzTwo_start (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 (fun _ _ => false) (fun _ => 1) x y,
     hu.modes, fun j _ hj τ => Finset.disjoint_singleton_left.mpr (hu.clear j hj τ),
     hu.first, hu.second, QAExcess.actual_diag (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ e r.1 x y (hlo y hy)⟩
  have ho : ∀ z, z ∉ ({c} : Finset (QPT1Price.coords e)) → x z = y z := by
    intro z hz
    exact (ite_eq_right hz).symm
  have ha := initial (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ r.1 d (QARadial.changed_pivot hr he).1 x y ho
    (1 / 80 * |y c - x c|) (QASourceAtoms.radial hγ hr d he hx u) (QUGCbStmt.chg (L := L) (Prod.fst r))
    (QPT1Price.jOf (QPRun.RuleFam.par (QXFinal3.F3g Crec P QUConst.qStar)) e) (windows Crec P L e)
  have h := finish (QAExcess.ok_of_domain hγ hr hx hy) hsafe (region hs hγ hr hx)
    (physical_run (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ e r.1 x (hlo x hx)
      (QPT1Price.jOf (QPRun.RuleFam.par (QXFinal3.F3g Crec P QUConst.qStar)) e) le_rfl)
    (physical_run (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ e r.1 y (hlo y hy)
      (QPT1Price.jOf (QPRun.RuleFam.par (QXFinal3.F3g Crec P QUConst.qStar)) e) le_rfl) (Nat.zero_le _) ha hp
    (QPRLT1.labL r.1.2.2.1) (QPRLT1.labL r.1.2.2.2) (labels r)
  rw [dd_field, sub_right_comm] at h
  exact h.trans_eq (by ring)

private theorem field_arith (X Y a x y : ℝ) :
    |(Y - a*y) - (X - a*x)| = |(Y - a*(y-x)) - X| := by
  congr 1
  ring

theorem free (hs : QFTyIR3.StripNeedC Crec P) (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ)
    (hr : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    {d : Fin L} (hd : QAChoose.Free (QPT1Price.jOf (QPRun.RuleFam.par (QXFinal3.F3g Crec P QUConst.qStar)) e) r d)
    (hp : let c := QUT1Zero.kOf e d (QARadial.changed_pivot hr (Finset.mem_filter.mp hd.1).2).1
          ∀ x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
            ∀ u : ℝ, 0 < u → dil {c} u x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r →
            Cost (QARoster.pair (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 x (dil {c} u x))
              (QUGCbStmt.chg (L := L) (Prod.fst r)) (QPT1Price.jOf (QPRun.RuleFam.par (QXFinal3.F3g Crec P QUConst.qStar)) e)
              (windows Crec P L e) 0 (3 / 16 * |dil {c} u x c - x c|)) :
    Nonempty (QCPair.FreeRowRad e (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
      (QPRLK.Fr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)) := by
  have hd' := (Finset.mem_filter.mp hd.1).2
  let c := QUT1Zero.kOf e d (QARadial.changed_pivot hr hd').1
  let a := QUPreAe.aOf r.1 d
  refine ⟨⟨c, a, (QARadial.changed_pivot hr hd').2, ?_⟩⟩
  intro x hx u hu hy
  let y := dil {c} u x
  have ht : |y c - x c| = |x c| * |u - 1| := by
    have he : y c = u * x c := ite_eq_left (Finset.mem_singleton_self c)
    rw [he, show u * x c - x c = x c * (u - 1) by ring, abs_mul]
  have h := free_pair hs hγ hr hd hx u hy (hp x hx u hu hy)
  have hl := QFTyIDr.locRunOfOp (Crec := Crec) P (QFTyIDr.opOnDr (Crec := Crec) P hs)
  have he (z : QPT1Price.coords e → ℝ) (hz : z ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) :
      QPRLK.Fr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r z =
      QUO2aRun.FeR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (QUO2aRun.ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e z) (fun _ _ => false) z :=
    (QFTyIR3b.extC_of_locRun hl γ hγ L e n r hr z hz.1).trans (QUO2aRun.FeR_own _ _ _ _ _ _ _).symm
  rw [he y hy, he x hx, field_arith]
  exact h.trans_eq (by rw [ht, mul_assoc])

end QAProtected.Local
