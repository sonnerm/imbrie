import imbrie.QALocalWindow
import imbrie.QALocalRun

/-! # The nested region for the actual pair of local runs -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAProtected.Local
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ} {x y : QPT1Price.coords e → ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
local notation "H₀" => QUGCbStmt.chg (L := L) (Prod.fst r)
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r
local notation "T₀" => QARoster.pair F₀ p₀ γ L e (Prod.fst r) x y
local notation "V₀" => windows Crec P L e

omit [QRPC.Adm Crec] in
theorem own (j : ℕ) :
    (T₀).rA j = QPRLT1.runL F₀ p₀ γ L e r.1 x j :=
  QUO2aRun.runR_own F₀ p₀ γ L e r.1 x j

theorem guard (hγ : (F₀).InRange γ) (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hk : k < J₀) :
    QUSv.GuardSepZ (T₀).W.P ((T₀).zA k) ((T₀).bs k) (V₀ k) := by
  obtain ⟨ω, j, hW, _, hL⟩ := QFTyIDr.wit_of_rowBaseC hr
  have hj : J₀ = j := QPT1Price.jOf_eq hW.2.2.2.2.1
  subst j
  have ht := QFTyIPC.testsLt_of_testsIn hx.1.1.2.2 k
  have hg := (QFTyIZone.zone_passD_testsLt P QUConst.qStar hγ hW hL (cp := 833) (r0 := 0)
    le_rfl (by decide) (by decide) (x := x) ht (Nat.lt_succ_of_lt hk)).2
  unfold QUNv.TwoRun.zA
  rw [own, window_step hk]
  exact hg

theorem region (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty) (hx : x ∈ D₀) :
    Region T₀ H₀ J₀ V₀ := by
  refine ⟨fun _ hj => contained hr hx hj, fun _ hj => nested hj,
    fun _ hj => guard hγ hr hx hj, ?_, ?_⟩
  · intro j hj τ
    have hc := (QFEtAuditR6.locRun_dStar hs hγ hr x hx).clock j hj
    unfold QUNv.TwoRun.reg
    rw [own]
    exact I1TAdm.cellS_of hc.reg hc.cells τ
  · rw [own]
    exact last hγ hr hx

end QAProtected.Local
