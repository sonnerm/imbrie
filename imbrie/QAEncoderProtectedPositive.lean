import imbrie.QAEncoderProtectedDomains
import imbrie.QATestsPrefix

/-! # Every pending record in the pair has positive grade

A zero grade would come from the prefix at clock zero. -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAProtected
namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {r : QPRLK.RowKey''}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1

variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}
local notation "T₀" => QARoster.pair F₀ p₀ γ L e (Prod.fst r) x y

theorem start_positive (P : PX.Params) (n : Birth.Stage.Numerics) (m : ℤ → Bool)
    (ν : Disorder) (plus : MBL.Config L)
    (i : (PX.FC.startStYm P n m ν 0 L plus).pend.idx) :
    1 ≤ ((PX.FC.startStYm P n m ν 0 L plus).pend.entry i).grade := by
  let v := I1ZDefs.pendRT (PX.FC.sOrigsYm P m 0 L) i.1
  have hs : v.visit.span + 1 ≤ v.deg := QATests.pending_short P n m ν i.1
  exact (Nat.succ_le_succ (Nat.zero_le _)).trans hs

theorem from_start (T : QUNv.TwoRun L) (hg : LaterGrades T 0)
    (h : ∀ s, 1 ≤ (T.Y0.st.pend.entry s).grade) (q : (T.zA j).st.pend.idx) :
    1 ≤ ((T.zA j).st.pend.entry q).grade := by
  by_contra hq
  have hl : ((T.zA j).st.pend.entry q).grade < QPConstEx.aT 0 :=
    lt_of_lt_of_le (Nat.lt_of_not_le hq) (QPConstEx.aT_pos _)
  obtain ⟨s,he,_⟩ := low_trace hg (Nat.zero_le j) q hl
  exact hq ((h s).trans_eq he)

theorem pair_positive (F : QPRun.RuleFam) (p : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (r : QPT1Price.RowKey) (x y : QPT1Price.coords e → ℝ) :
    ∀ s, 1 ≤ ((QARoster.pair F p γ L e r x y).Y0.st.pend.entry s).grade := by
  dsimp only [QARoster.pair,QRS4C.frzTwo,PX.FC.fstartY]
  exact start_positive _ _ _ _ _

theorem pending_positive (hγ : (F₀).InRange γ) (q : ((T₀).zA j).st.pend.idx) :
    1 ≤ (((T₀).zA j).st.pend.entry q).grade :=
  from_start T₀ (grades_here hγ)
    (pair_positive F₀ p₀ γ L e r.1 x y) q

end Prices
end QAProtected
