import imbrie.QAEncoderProtectedCriterion
import imbrie.QAEncoderProtectedIteration
import imbrie.QAEncoderProtectedPrepare

/-! # Keep all earlier post-pass bounds in the comparison induction -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAProtected
namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {L : ℕ}
local notation "p₀" => QUConst.qStar.par1

section Abstract
variable {T : QUNv.TwoRun L} {K V : ℕ → Finset (Fin L)} {W ε : ℝ}
  {κ : Type} {R : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {N : ℕ}

def Past (T : QUNv.TwoRun L) (V : ℕ → Finset (Fin L)) (W ε : ℝ)
    (R : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (j : ℕ) : Prop :=
  ∀ i < j, ∃ E, Passed T V W ε R φ dv i E

theorem pass_past (h0 : ∃ e, Prior T K W ε R φ dv 0 e)
    (hc : CommitLoop T K V N W ε R φ dv)
    (hp : ∀ i < N, Past T V W ε R φ dv i → ∀ e, Prior T K W ε R φ dv i e →
      ∃ E, Passed T V W ε R φ dv i E) :
    PassLoop T K V N W ε R φ dv := by
  have past : ∀ i ≤ N, Past T V W ε R φ dv i ∧ ∃ e, Prior T K W ε R φ dv i e := by
    intro i hi
    induction i with
    | zero => exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,h0⟩
    | succ i ih =>
      obtain ⟨h,e,p⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨E,m⟩ := hp i hi h e p
      refine ⟨?_,hc i hi p.regs E m⟩
      intro k hk
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|h'
      · exact ⟨E,m⟩
      exact h k h'
  exact fun i hi => hp i hi (past i hi.le).1

end Abstract

def Historic (C : QRPC.ConstRec) [QRPC.Adm C] (P : DisorderLaw) : Prop :=
  let F := QXFinal3.F3g C P QUConst.qStar
  ∀ γ (hγ : F.InRange γ) L e n (r : QPRLK.RowKey'')
    (hr : (QPD4.rowBaseC'' F p₀ γ L e n r).Nonempty)
    x (hx : x ∈ QCDom.DStar F p₀ γ L e n r) y (hy : y ∈ QCDom.DStar F p₀ γ L e n r)
    (S : Finset (QPT1Price.coords e)), (∀ c, c ∉ S → x c = y c) →
    let K := QULk.KgT 0 (QULd.pF 833) (QUGSep.gk QPConstEx.parT) QULq.gdB L e (QPT1Price.jOf F.par e)
    let T := shifted F p₀ γ L e n r x y
    let φ := QAPair.dist 1000000 (L := L) (Q := CD.box e)
    let dv := fun c => |x c - y c|
    ∀ (j : ℕ) (hj : j < QPT1Price.jOf F.par e), Past T (Local.windows C P L e) (4/QPConstEx.epsOf γ) (QPConstEx.epsOf γ) S φ dv j →
      ∀ E, Prior T K (4/QPConstEx.epsOf γ) (QPConstEx.epsOf γ) S φ dv j E →
      Priced T (shifted_ok hγ hr hx hy) j hj E (Local.windows C P L e j) (4/QPConstEx.epsOf γ) S φ dv

theorem criterion_of_historic (hs : QFTyIR3.StripNeedC Crec P) (hg : Historic Crec P) :
    Criterion Crec P := by
  intro γ hγ L e n r hr x hx S hc v hv hy
  have hW := weight_range hγ
  have hw := (by norm_num : (0:ℝ) ≤ 4).trans hW.1
  have h0 := initialize_pair hγ hx hc hv hy
  have hc' := commit_loop (S := S) hs hγ hr hx hy hW.1
  refine compare_dual hw hW.2 (fun _ _ => le_rfl) (fun _ hj => zone_current hj)
    h0 (pass_past h0 hc' ?_) hc'
  intro j hj hp E p
  exact pass_of_priced hs hγ hr hx hy hj E p
    (hg γ hγ L e n r hr x hx _ hy S (fun c h => by simp [SLPolar.dil, h]) j hj hp E p)

theorem costs_of_historic (hs : QFTyIR3.StripNeedC Crec P) (hg : Historic Crec P) :
    Local.Costs Crec P :=
  costs_of_comparison hs (criterion_of_historic hs hg)

end Prices
end QAProtected
