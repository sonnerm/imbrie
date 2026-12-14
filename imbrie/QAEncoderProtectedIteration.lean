import imbrie.QAEncoderProtectedPay
import imbrie.QAEncoderProtectedDual
import imbrie.QAEncoderProtectedCanonicalStep

/-! # Strong step at both rates in the shifted run -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAProtected
namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''}
  {x y : QPT1Price.coords e → ℝ} {S : Finset (QPT1Price.coords e)}

theorem funds_mono {W : ℝ} (hw : 0 ≤ W) : Monotone (QAGauge.Triangle.funds W) := by
  refine monotone_nat_of_le_succ fun i => ?_
  have h0 := (div_nonneg hw (by norm_num : (0:ℝ) ≤ 2)).trans (QAGauge.Triangle.fund_bounds hw (i+1)).1
  have ht := (QADual.toll_bounds i).1
  exact (le_add_of_nonneg_right (show 0 ≤ 3 * QAGauge.Triangle.toll i * W by positivity)).trans
    ((le_add_of_nonneg_right (mul_nonneg ht h0)).trans (QADual.low_room hw i))

theorem commit_loop (hs : QFTyIR3.StripNeedC Crec P)
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ)
    (hr : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (hx : x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    (hy : y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    {W : ℝ} (hW : 4 ≤ W) :
    CommitLoop (shifted (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y)
      (QULk.KgT 0 (QULd.pF 833) (QUGSep.gk QPConstEx.parT) QULq.gdB L e
        (QPT1Price.jOf (QPRun.RuleFam.par (QXFinal3.F3g Crec P QUConst.qStar)) e))
      (Local.windows Crec P L e)
      (QPT1Price.jOf (QPRun.RuleFam.par (QXFinal3.F3g Crec P QUConst.qStar)) e)
      W (QPConstEx.epsOf γ) S
      (QAPair.dist 1000000 (L := L) (Q := CD.box e))
      (fun c : QPT1Price.coords e => |x c - y c|) := by
  intro j hj hR E p
  have g := step_inputs hs hγ hr hx hy hj hR
  have ok := shifted_ok hγ hr hx hy
  have hw : 0 ≤ W := by linarith
  have hL (i : ℕ) : 1 ≤ QAGauge.Triangle.funds W i :=
    (show (1:ℝ) ≤ W/2 by linarith).trans (QAGauge.Triangle.fund_bounds hw i).1
  have hl (i : ℕ) := zero_le_one.trans (hL i)
  obtain ⟨hε, he⟩ := QPConstEx.eps_of_inRange (QPConstEx.inRange_of_c hγ)
  have h1 : QPConstEx.epsOf γ ≤ 1 := (he.le.trans (QPConstEx.εb_le_half _)).trans (by norm_num)
  have hH (i : ℕ) : 1 ≤ QADual.reserve W (QPConstEx.epsOf γ) i :=
    (show (1:ℝ) ≤ W by linarith).trans (QADual.reserve_ge hw hε h1 i)
  have hh (i : ℕ) := zero_le_one.trans (hH i)
  have ht := (QADual.toll_bounds j).1
  refine p.advance ok hj hR g ?_ ?_
  · have h0 : 0 ≤ LowAfter W j := add_nonneg (hl j) (by positivity)
    refine g.commit (A := QAGauge.Triangle.funds W) (u := fun _ => 150) ok hj hε h1
      (fun _ => abs_nonneg _) (by norm_num) h0 (hl _) (QADual.low_room hw j) p.low p.major ?_
    intro hm D M M' s m w h hg hD hM
    exact pay_rot (S := S) (A := QAGauge.Triangle.funds W) (u := fun _ => 150) (E := E) (M' := M')
      hs hγ hr hx hy hj (fun i _ => hL _) (funds_mono hw) (by intros; norm_num)
      (fun _ _ _ => le_rfl) (by norm_num) hm h hg hD hM
  · have h0 : 0 ≤ HighAfter W (QPConstEx.epsOf γ) j := div_nonneg (hh _) (by norm_num)
    refine g.commit (A := QADual.reserve W (QPConstEx.epsOf γ)) (u := fun _ => 157) ok hj hε h1
      (fun _ => abs_nonneg _) (by norm_num) h0 (hh _) (QADual.high_room (hh _) j) p.high p.major ?_
    intro hm D M M' s m w h hg hD hM
    exact pay_rot (S := S) (A := QADual.reserve W (QPConstEx.epsOf γ)) (u := fun _ => 157) (E := E) (M' := M')
      hs hγ hr hx hy hj (fun i _ => hH _) (QADual.reserve_mono hw hε h1) (by intros; norm_num)
      (fun _ _ _ => le_rfl) (by norm_num) hm h hg hD hM

end Prices
end QAProtected
