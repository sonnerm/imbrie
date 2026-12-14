import imbrie.QAEncoderProtectedWatch

/-! # The isolation window at a local run -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.RS

namespace QAProtected

section Run
variable {L : ℕ} (F : QPRun.RuleFam) (p : I1FRun.Params) (γ : ℝ) (e : CD.Key)
  (r : QPT1Price.RowKey) (x : QPT1Price.coords e → ℝ)

theorem actual_support (hl : QUGCdRun.LocRunHyp F p γ L e r (F.D L) x)
    {j : ℕ} (hj : j < QPT1Price.jOf F.par e) :
    let Z := QCRem.zR F p γ L e r (QUO2aRun.ownAt F γ L e x) (fun _ _ => false) x j
    (∀ q, MFI.SupportedOn (Z.st.part.phys (Z.st.pend.entry q).base) (Z.st.pend.entry q).op) ∧
    (∀ τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1) j),
      MFI.SupportedOn (clip L (I1VCompose.tS τ)) (I1OpStep.sRot (F.Pr γ (QPRLT1.ofBox e x)) (F.D L)
        Z (I1OpStep.tC τ) (I1OpStep.tB τ) : Op L)) := by
  have hh := QUGCdRun.h1_wRunC (par := p) (W := QPT1Def.WT F p γ (QPRLT1.ofBox e x)) (D := F.D L)
    (ω := QPRLT1.ofBox e x) (o := 0) (F0 := I1Geom.reg0) (H := QPRLT1.decH r.1) hl.start rfl
    (QPT1Price.jOf F.par e) hl.clock j hj.le
  have hc := hl.clock j hj
  have hZs := (QUGCdOut.h1_pass hh.1.1 hh.1.2 hc).1
  have ho : QUGCdRun.OpHo (QPT1Def.WT F p γ (QPRLT1.ofBox e x))
      (QUGCdStmt.passD F p γ L e r (F.D L) x j)
      (QPRLT1.runL F p γ L e r x j).F (I1OpRun.birthsAt (QPRLT1.decH r.1) j) :=
    ⟨hc.CB, fun k K ρ hk Pc hPc hcl =>
      GF.SP2.x2_cpassC _ _ _ _ _ hh.1.1.x2 k K ρ hk Pc hPc hcl,
      I1MPass.suppP_of hZs, hc.orig, hc.opIn, hc.one, hc.G4, hc.pendFin⟩
  unfold QCRem.zR
  rw [QUO2aRun.runR_own]
  refine ⟨ho.suppP,fun τ => ?_⟩
  exact I1VFrame.sRot_supp _ _ _ (clip_mono (hc.reg.BS _ (List.get_mem _ _)))
    (QUGCdRun.supp_birthOp_o hc.reg (FC.tabCoh_cpassC _ _ _ hh.1.1.tab) ho τ)

end Run


variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
local notation "H₀" => QPRLT1.decH (Prod.fst (Prod.fst r))
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r


variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}
local notation "T₀" => QARoster.pair F₀ p₀ γ L e (Prod.fst r) x y

variable {i : ℕ} {K : Finset (Fin L)}

theorem watch_here (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (hi : i ≤ j) (hj : j < J₀)
    (hw : ∀ ν : I1OpStep.TIx L (I1OpRun.birthsAt H₀ j), (clip L (I1VCompose.tS ν) ∩ K).Nonempty →
      QUO2a.Tst F₀ γ L e r.1 (j,(I1OpRun.birthsAt H₀ j).get ν.1)) :
    Watch T₀ i j K := by
  have hl := QFEtAuditR6.locRun_dStar hs hγ hr
  obtain ⟨hp,ha⟩ := actual_support F₀ p₀ γ e r.1 x (hl x hx) hj
  have hb := (actual_support F₀ p₀ γ e r.1 y (hl y hy) hj).2
  refine ⟨⟨_,hx.2 j hj,fun ν hn =>
    List.mem_filter.mpr ⟨List.get_mem _ _,decide_eq_true (hw ν hn)⟩⟩,?_,hp,ha,hb⟩
  change QPConstEx.aT i ≤ ((F₀).Pr γ (QPRLT1.ofBox e x)).b
    (QUO2aRun.runR F₀ p₀ γ L e r.1 (QUO2aRun.ownAt F₀ γ L e x) (fun _ _ => false) x j).Y.st.k
  rw [QUO2aRun.runR_own]
  have hk : (QPRLT1.runL F₀ p₀ γ L e r.1 x j).Y.st.k = j+1 :=
    QUGCdPair.runLD_k (F := F₀) (r := r.1) (par' := p₀) (γ := γ) _ x j
  rw [hk]
  exact QPConstEx.aT_strictMono.monotone (show i ≤ j+1+1 by omega)

end QAProtected
