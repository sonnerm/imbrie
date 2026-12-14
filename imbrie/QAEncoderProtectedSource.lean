import imbrie.QAEncoderProtectedPast
import imbrie.QAGaugeWeightMass

/-! # The cumulative operator costs on the Type I comparison -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX

namespace QAProtected
namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r

variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}
local notation "TG" => shifted F₀ p₀ γ L e n r x y

theorem bare_start (T : QUNv.TwoRun L) (ω₀ : Disorder) {p : PX.Params} {b : Birth.Stage.Numerics}
    {μ : ℤ → Bool} {plus : Config L}
    (h : T.Y0 = FC.fstartY p b μ ω₀ 0 L plus) :
    (∀ i, ¬ ((T.rA 0).Y.st.atom i).IsTable) ∧
      (∀ k, I1RLRun.BareOK ω₀ 0 (T.rA k).Y) ∧
      ∀ k, I1RLRun.BareOK ω₀ 0 (T.zA k) := by
  have hb : ∀ k, I1RLRun.BareOK ω₀ 0 (T.rA k).Y := by
    have h0 : I1RLRun.BareOK ω₀ 0 T.Y0 := by
      rw [h]
      exact QFEgLd.bareOK_fstartY p b μ ω₀ 0 plus
    exact QFEgLd.bareOK_wRunR T.par T.W T.R T.cn T.ω T.o T.Y0 T.F0 T.H h0
  refine ⟨?_, hb, fun k => QFEgLd.bareOK_cpassC T.W.P (T.rA k).Y (T.πA k)
    (I1JPass.IsLongF T.W.P (T.rA k).Y.st) (hb k)⟩
  change ∀ i, ¬ (T.Y0.st.atom i).IsTable
  rw [h]
  rintro (i|a) ⟨_,_,he⟩
  · change AtomKind.bare _ = _ at he; cases he
  · change AtomKind.pos _ _ _ _ = _ at he; cases he

theorem source_run {F : QPRun.RuleFam} {p : I1FRun.Params} {C θ β : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ β K)
    (hx : x ∈ QPRLT1.Dr F p γ L e r.1) :
    QAGauge.Budget.Source (shifted F p γ L e n r x y) (QPT1Price.jOf F.par e) := by
  let T := shifted F p γ L e n r x y
  have hb := bare_start T (QPRLT1.ofBox e x) (p := F.Pr γ (QPRLT1.ofBox e x)) (b := F.n γ)
    (μ := QPRLT1.maskL e r.1) (plus := F.plus L) shifted_start_eq
  refine ⟨QUDRSupp.unitBox_ofBox hx, hb.1, fun k _ => hb.2.1 k, fun k _ => hb.2.2 k, ?_, ?_⟩
  · exact fun k _ => QAExcess.pair_finite (F := F) (L := L) (γ := γ) (par' := p) (r := r.1) hL x y k
  · intro k _ ν _
    exact QRRA.atab_slice_herm T.W.P (T.zA k) (T.reg k) (T.bs k) (T.tA k)
      (before_after_herm (F := F) (p := p) (γ := γ) (L := L) (e := e) (r := r)
        (x := x) (R := T.R) (cn := T.cn) (j := k)).2 ν

theorem source_I (hγ : (F₀).InRange γ) (hx : x ∈ D₀) : QAGauge.Budget.Source TG J₀ :=
  source_run (F := F₀) (γ := γ) (p := p₀) (r := r) (QUDRFin.legal_F3g P QUConst.qStar hγ) hx.1.1

theorem earlier_major {T : QUNv.TwoRun L} {V : ℕ → Finset (Fin L)}
    {W ε : ℝ} {κ : Type} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
    (ha : Past T V W ε S φ dv j) :
    QAGauge.Budget.EarlierMajor T V j := by
  intro i hi
  obtain ⟨_, h⟩ := ha i hi
  exact h.major

end Prices
end QAProtected
