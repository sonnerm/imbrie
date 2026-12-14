import imbrie.QAGaugeGateCost
import imbrie.QAGaugeGatePost
import imbrie.QALocalWindow
import imbrie.QFEgEn

/-! # Local table charges for the aligned Type I comparison
Only the state before the new rotation enters the birth operator.
The two providers can therefore use different rotations. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.RS

namespace QAProtected.Local

section
variable {L : ℕ} {κ : Type} {T : QUNv.TwoRun L} {m N : ℕ}
  {A r : ℕ → ℝ} {ε : ℝ} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}

theorem posted {V : Finset (Fin L)}
    {e : I1RLDefs.LocIso (QUNear.UL L) (T.zA m) (T.zB m)}
    (he : QAGauge.Monitor V (A (m+1)) ε (r (m+1)) S φ dv ((QAGauge.rateLedger T A r ε φ).z m) e)
    (ok : T.OK N) (hm : m < N)
    (hf : QFEcFrz.AsgFin T.W.P (T.zA m) (T.reg m) (T.bs m) (T.tA m))
    (hs : QFEgEnd.AsgSep T.W.P (T.zA m) (T.bs m))
    (τ : I1OpStep.TIx L (T.bs m))
    (ha : QULe.AsgInM T.W.P (clip L (I1VCompose.tS τ)) (T.zA m) (I1OpStep.tC τ) (I1OpStep.tB τ))
    (hv : clip L (I1VCompose.tS τ) ⊆ V) :
    QAGauge.Triangle.birthDelta T m ((T.bs m).get τ.1) ≤ QAGauge.Triangle.entryCharge T A r ε S φ dv m τ := by
  have ha' : QULe.AsgInM T.W.P V (T.zA m) (I1OpStep.tC τ) (I1OpStep.tB τ) :=
    ⟨fun i hi => (ha.atom i hi).trans hv,fun q hq => ⟨(ha.pend q hq).1.trans hv,(ha.pend q hq).2⟩⟩
  have hne := ok.nePA m hm
  have hne' := ok.nePB m hm
  have hu := he.toObserve.table (T.reg m) (T.bs m) (T.tA m) (T.cnj m) hne hne' τ ha'
  have hb := QUNear.birthOp_sub_le T.hm e hne hne' (I1OpStep.tC τ) (I1OpStep.tB τ) (fun _ => 0)
    (QFEcFrz.stockC T.W.P (T.zA m) (T.reg m) (T.bs m) (T.tA m) τ)
    (fun q hq => QFEcFrz.cover_stockC _ _ _ _ _ hf τ q
      ((QFEgEn.asgQ_iff (R' := T.reg m) (tr := T.tA m) hs τ q).2 hq))
  simp only [Finset.sum_const_zero,sub_zero] at hb
  have ht : ((QUO2aRun.outR (QUO2aRun.stepDataT T.W.P (T.zA m) (T.reg m) (T.bs m) (T.tA m))
      (T.cnj m)).st.atom (.inr τ)).IsTable :=
    ⟨_,_,(QRS4C.out_inr_kind (P := T.W.P) (Z := T.zA m) (R' := T.reg m) (bs := T.bs m)
      (tr := T.tA m) (T.cnj m) τ).1⟩
  simp only [QFEcFrz.aBd_tab ht,QUNv.tabB,QUNv.asgB,mul_zero,ite_self,add_zero] at hu
  rw [← Finset.sum_filter] at hu
  refine hb.trans (le_trans ?_ hu)
  refine add_le_add (le_of_eq (QFEgEn.sumFilterCongr _ _ _ fun i =>
    (QFEgEn.asgA_iff (R' := T.reg m) (tr := T.tA m) hs τ i).symm)) le_rfl

end
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ} {x y : QPT1Price.coords e → ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r
local notation "V₀" => windows Crec P L e

abbrev alignedT (Crec : QRPC.ConstRec) (P : DisorderLaw) (γ : ℝ)
    (L : ℕ) (e : CD.Key) (n : ℕ) (r : QPRLK.RowKey'') (x y : QPT1Price.coords e → ℝ) : QUNv.TwoRun L :=
  { QARoster.pair (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 x y with
    R1 := QUP3.provG (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y }

local notation "T₁" => alignedT Crec P γ L e n r x y

theorem table_asg (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty) (x : QPT1Price.coords e → ℝ) (hk : k < J₀) :
    QULh.AsgMR ((F₀).Pr γ (QPRLT1.ofBox e x)) (QUGCdStmt.passD F₀ p₀ γ L e r.1 ((F₀).D L) x k)
      (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k) (V₀ k) := by
  obtain ⟨ω,j,hW,_,hL⟩ := QFTyIDr.wit_of_rowBaseC hr
  have hj : J₀ = j := QPT1Price.jOf_eq hW.2.2.2.2.1
  subst j
  rw [window_step hk]
  have hi := QUZi.ivmidZ_F3Bg P QUConst.qStar hγ hW hL (cp := 833) (r0 := 0)
    le_rfl (by decide) (by decide)
  have hl := QUDRFin.legal_F3g P QUConst.qStar hγ
  have ha := QUZx.asgMR_witA hl hW (Nat.lt_succ_of_lt hk)
    (hi.2.2.2.1 k (Nat.lt_succ_of_lt hk))
    (QULr.reachAtom_Bg P QUConst.qStar hγ (cp := 833) (r0 := 0) (by norm_num) hW (Nat.lt_succ_of_lt hk))
  exact QUZx.asgMR_any (par' := p₀) (r := r.1) hl (D0 := (F₀).D L)
    (x0 := QPT2Moment.sample (QPT1Price.coords e) ω) ha ((F₀).D L) x

theorem table_sep (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty) (hx : x ∈ D₀) (hk : k < J₀) :
    QFEgEnd.AsgSep (T₁).W.P ((T₁).zA k) ((T₁).bs k) := by
  have hloc := QFEtAuditR6.locRun_dStar hs hγ hr x hx
  have hb := QRRA.own_sep_loc F₀ p₀ γ L e r x hloc hk
  exact QFEgEnd.asgSep_of_birthSep hb

end QAProtected.Local
