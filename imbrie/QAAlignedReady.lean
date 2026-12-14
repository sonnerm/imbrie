import imbrie.QAEncoderProtectedSplitHere
import imbrie.QAAlignedFloor
import imbrie.QAGaugeAlignedPinch

/-! # Local read and split identities on both runs -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.PW
namespace QAAligned

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {Y : GState L} {V : Finset (Fin L)} {ω : Disorder}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar

variable {e : CD.Key} {k : ℕ}

theorem local_split (par : I1FRun.Params) {a : I1WRun.WSt L}
    (h : QUZ.ZC (QAGauge.preBox L e k) a ∧ QUZ.RegF a ∧ QAProtected.Prices.ClearOn a (inner L e k)) :
    QAProtected.Prices.SplitsOn par a (QAGauge.postBox L e k) := by
  intro i hi M hM
  exact QUZ.splitT_localZ par h.1 h.2.1 _ (hi.trans (QAGauge.post_pre _ _)) hM
    (QUZ.gateOne_of_miss (x := a) h.2.2 post_inner i hi)

theorem ready_provider {ρ : QPFRow.FormalRow} {z : ρ.κ → ℝ} {R : QUO2aRun.Prov ρ.L} {cn : QUO2aRun.TabMode}
    (hr : QFInrRegDef.RowRegII ρ z ρ.clock) (hk : k < ρ.clock)
    (hf : PriceFloor (QPConstEx.τT P.densityBound) (QPFRow.W ρ z).P (QPFRow.runG ρ R cn z k).Y)
    (ha : QAProtected.Prices.Access (QPFRow.runG ρ R cn z k).Y (617 * QPConstEx.aT (k+1)))
    (hb : I1RPShell.Book (QPFRow.runG ρ R cn z k).Y) :
    QAGauge.Ready (inner ρ.L e k) (QAGauge.postBox ρ.L e k) (QPFRow.W ρ z).P (QPFRow.runG ρ R cn z k) := by
  have hh : I1WHerm.HermSt (QPFRow.runG ρ R cn z k).Y.st := (QRRA.hermSt_wRunR_any (QPS3.herm_start ρ z) k).1
  exact ⟨fun i _ => ha.read hh hb i,hh,QAGauge.reg_disjoint hr R cn hk,
    fun i _ => mul_pos ((QPConstEx.τT_pos P.densityBound).trans_le (hf i)) (Real.rpow_pos_of_pos hr.valid.ε_pos _),
    fun _ hv => QAGauge.touching_inside ha.diam QAAligned.reach_inner hv⟩

theorem ready_both {ρ : QPFRow.FormalRow} {x y : ρ.κ → ℝ}
    (hR : ∀ z, QFInrRegDef.RowRegII ρ z ρ.clock) (hk : k < ρ.clock)
    (ha : QAProtected.Prices.Access ((pair ρ x y).rA k).Y (617 * QPConstEx.aT (k+1)))
    (hb : QAProtected.Prices.Access ((pair ρ x y).rB k).Y (617 * QPConstEx.aT (k+1)))
    (fl : PriceFloor (QPConstEx.τT P.densityBound) (pair ρ x y).W.P ((pair ρ x y).rA k).Y)
    (fr : PriceFloor (QPConstEx.τT P.densityBound) (pair ρ x y).W'.P ((pair ρ x y).rB k).Y)
    (hz : ∀ z ∈ ({x,y} : Set (ρ.κ → ℝ)), QUZ.ZC (QAGauge.preBox ρ.L e k) (QRD7.runAG ρ z k) ∧
      QUZ.RegF (QRD7.runAG ρ z k) ∧ QAProtected.Prices.ClearOn (QRD7.runAG ρ z k) (inner ρ.L e k))
    (he : ∃ Ψ, QPD7.GRelF Ψ (QRD7.runAG ρ y k) ((pair ρ x y).rB k))
    (hr' : QAGauge.Triangle.GateRead (pair ρ x y) e k)
    (hag : (pair ρ x y).W.P.a = QPConstEx.aT)
    (hc : (pair ρ x y).W'.P.χ = (pair ρ x y).W.P.χ)
    (hl : AHMultiplier.cost (AHMultiplier.residualBump (pair ρ x y).W.P.χ) ≤ 16 * (pair ρ x y).W.P.Cres) :
    let T := pair ρ x y
    QAGauge.PairReady T k (inner ρ.L e k) (QAGauge.postBox ρ.L e k) ∧
      QAProtected.Prices.SplitsOn T.par (T.rA k) (QAGauge.postBox ρ.L e k) ∧
      QAProtected.Prices.SplitsOn T.par' (T.rB k) (QAGauge.postBox ρ.L e k) := by
  intro T
  have ok := QAAligned.ok (hR x) (hR y)
  obtain ⟨Ψ,hΨ⟩ := he
  refine ⟨⟨ready_provider (R := T.R) (cn := T.cn) (P := P) (hR x) hk fl ha (ok.okA k hk).book,
    ready_provider (R := T.R1) (cn := T.cn) (P := P) (hR y) hk fr hb (ok.okB k hk).book,
    ?_,hc,hl,?_⟩,local_split T.par (hz x (Set.mem_insert _ _)),
    (local_split T.par' (hz y (Set.mem_insert_of_mem _ rfl))).lift hΨ⟩
  · intro i hi u v huv
    unfold QAGauge.localRef QAGauge.refOn
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun a _ => ha.dg a huv
  · intro a
    exact le_trans (by rw [QPConstEx.aT_zero]; norm_num : 2 ≤ QPConstEx.aT 0)
      ((QPConstEx.aT_strictMono.monotone (Nat.zero_le (T.rA k).Y.st.k)).trans (by rw [← hag]; exact hr'.grades.ord a))

theorem ready (hγ : (F₀).InRange γ) (cut : QPBXTCStop.CutFam F₀ γ)
    (hs : QFT2sStepF.CollarStripPtS Crec P QUConst.qStar (T₀).fp γ) :
    QAGauge.Box.Kept F₀ γ cut fun L e _ c => ∀ r ∈ c.rows,
      let ρ := QPFRow.rowII T₀ F₀ γ L e c r
      let D := QAGauge.Box.dom T₀ F₀ γ L e c
      ∀ x ∈ D, ∀ y ∈ D, ∀ k < ρ.clock,
        let T := pair ρ x y
        QAGauge.PairReady T k (inner L e k) (QAGauge.postBox L e k) ∧
          QAProtected.Prices.SplitsOn T.par (T.rA k) (QAGauge.postBox L e k) ∧
          QAProtected.Prices.SplitsOn T.par' (T.rB k) (QAGauge.postBox L e k) := by
  intro L ω j i t hcap u hu hne keep hlt r hr ρ D x hx y hy k hk T
  let pv := fun _ : PX.FH.BirthRec => true
  let e := QPT2Cover.key F₀ γ ω L j i
  let c := QPBXTCCert.recC F₀ γ L ω j i pv keep u
  have hR : ∀ z, QFInrRegDef.RowRegII ρ z ρ.clock := fun z =>
    baseReg <| QFInrRegII.regRecII_F3g P QUConst.qStar hγ L ω j i t hcap pv keep u (fun _ => 0) r z ρ.clock
      (Nat.le_succ_of_le (hlt r hr).le)
  have hz := kept_zone hγ cut L ω j i t hcap u hu hne keep hlt r hr
  have ha := both_access hγ cut hs L ω j i t hcap u hu hne keep hlt r hr x hx y hy k hk
  have hf := floors (T := T₀) (c := c) (e := e) (L := L) (x := x) (y := y) hγ hx.1 hy.1 r k
  refine ready_both (ρ := ρ) (P := P) (x := x) (y := y) (e := e) hR hk ha.1 ha.2 hf.1 hf.2 ?_
    ((kept_rel hγ cut hs L ω j i t hcap u hu hne keep hlt r hr x hx y hy).1 k hk.le)
    (gate_read hγ cut hs L ω j i t hcap u hu hne keep hlt r hr x hx y hy k hk) rfl rfl QAGauge.low_Cres
  intro z hz'
  rcases Set.mem_insert_iff.mp hz' with h | h
  · exact hz z (h.symm ▸ hx) k hk.le
  · have he : z = y := h
    exact hz z (he.symm ▸ hy) k hk.le

end QAAligned
