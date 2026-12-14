import imbrie.QAEncoderProtectedSoft
import imbrie.QAEncoderProtectedReady
import imbrie.QAEncoderProtectedSplitHere
import imbrie.QAEncoderProtectedInitialize

/-! # All pass hypotheses except the two costs -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAProtected
namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
variable {τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)}
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r
local notation "ε₀" => QPConstEx.epsOf γ

variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}
local notation "V₀" => Local.windows Crec P L e
local notation "TG" => shifted F₀ p₀ γ L e n r x y
local notation "d₀" => (fun c : QPT1Price.coords e => |x c - y c|)

variable {A u : ℕ → ℝ} {S : Finset (QPT1Price.coords e)} {v : ℝ}
local notation "φ₀" => (QAPair.dist 1000000 (L := L) (Q := CD.box e))
local notation "Z₀" => QULk.KgT 0 (QULd.pF 833) (QUGSep.gk QPConstEx.parT) QULq.gdB L e J₀
local notation "W₀" => ((4:ℝ) / ε₀)

theorem prepare_pair (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (hj : j < J₀) :
    Prepares TG j (Z₀ j) (V₀ j) := by
  obtain ⟨ha,hb⟩ := both_access hs hγ hr hx hy hj
  have hε : (TG).W'.P.ε = ε₀ := rfl
  have hε' : (TG).W.P.ε = ε₀ := rfl
  have hB : (TG).W'.P.B = 162 := rfl
  have hB' : (TG).W.P.B = 162 := rfl
  have hΓ : (TG).W'.P.Γ = (TG).W.P.Γ := by
    change (TG).W'.P.ε ^ ((TG).W'.P.B - 1) = (TG).W.P.ε ^ ((TG).W.P.B - 1)
    rw [hε, hε', hB, hB']
  exact ⟨(grades_here (x := x) (y := y) (r := r) (e := e) (L := L) (i := j) hγ).valid,
    start_nn (x := x) (y := y) (e := e) (L := L) (n := n) (r := r)
      (Crec := Crec) (P := P) (γ := γ),
    hΓ,QFEcSplit.psiPD_fpT,QFEcSplit.fpT_gate,QFEcSplit.psiPD_fpT,QFEcSplit.fpT_gate,
    zone_current hj,ha.zone _,hb.zone _,normal_grades hγ hr hx hy hj,rfl,rfl,small_eps hγ,
    earlier_shell (x := x) (y := y) (L := L) (e := e) (r := r) (n := n) (j := j) hγ,
    crowd_here hγ hr hx hy hj⟩

theorem pass_of_priced (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (hj : j < J₀)
    (E : I1RLDefs.LocIso (QUNear.UL L) ((TG).rA j).Y ((TG).rB j).Y)
    (p : Prior TG Z₀ W₀ ε₀ S φ₀ d₀ j E)
    (g : Priced TG (shifted_ok hγ hr hx hy) j hj E (V₀ j) W₀ S φ₀ d₀) :
    ∃ E', Passed TG V₀ W₀ ε₀ S φ₀ d₀ j E' := by
  have a := prepare_pair hs hγ hr hx hy hj
  have h := (both_access hs hγ hr hx hy hj).1
  obtain ⟨ha,hb⟩ := both_split hs hγ hr hx hy hj
  have hw : 0 ≤ W₀ := (by norm_num : (0:ℝ) ≤ 4).trans (weight_range hγ).1
  exact pass_pair (T := TG) (K := Z₀) (V := V₀) (shifted_ok hγ hr hx hy) hj a hw
    (fun _ => abs_nonneg _) (fun u => split_zero (T := TG) (j := j) h ha hb E ε₀ u S φ₀ d₀) p g

end Prices
end QAProtected
