import imbrie.QAAlignedWeights
import imbrie.QAGaugeAlignedRun
import imbrie.QAEncoderProtectedTight

/-! # Read support and diagonality on both aligned histories -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW QAProtected.Prices
namespace QAAligned

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {Y : GState L} {V : Finset (Fin L)} {ω : Disorder}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar

theorem read_own {ρ : QPFRow.FormalRow} {x : ρ.κ → ℝ} (hl : QRD7.LocRunHypG ρ x)
    {j : ℕ} (hj : j < ρ.clock)
    (hd : QLPass.AllDiam (617 * QPConstEx.aT (j+1)) (QRD7.runAG ρ x j).Y) :
    Access (QRD7.runAG ρ x j).Y (617 * QPConstEx.aT (j+1)) := by
  have hh := (QUGCdRun.h1_wRunC (par := ρ.par') (W := QPFRow.W ρ x) (D := ρ.F.D ρ.L)
    (ω := ρ.emb x) (o := 0) (F0 := I1Geom.reg0) (H := ρ.hist) hl.1 rfl
    ρ.clock hl.2 j hj.le).1
  have ht : QAGauge.Tight (QRD7.runAG ρ x j).Y ∧ BookedTabs (QRD7.runAG ρ x j).Y :=
    tight_tabs (T := pair ρ x x) (QAGauge.Tight.start _ _ _ _ _ _) (tabs_start _ _ _ _ _)
      (fun _ hk => (QRD7.own_supp_loc_gen ρ x hl hk).2.1) hj.le
  refine ⟨?_,?_,?_,?_,?_,ht.1,ht.2,hd⟩
  all_goals rw [QRD7.runAG,QPFRow.runG_own]
  · exact fun i => (hh.1.s.ord i).1
  · exact fun q => (hh.1.s.pend q).1
  · exact QUDRSupp.atomSupp_of hh.1.s hh.2
  · exact hh.1.s.diag
  · exact ⟨fun i s u h _ => hh.1.s.j5o i s u h,fun i s q h _ => hh.1.s.j5p i s q h⟩

theorem both_access (hγ : (F₀).InRange γ) (cut : QPBXTCStop.CutFam F₀ γ)
    (hs : QFT2sStepF.CollarStripPtS Crec P QUConst.qStar (T₀).fp γ) :
    QAGauge.Box.Kept F₀ γ cut fun L e _ c => ∀ r ∈ c.rows,
      let ρ := QPFRow.rowII T₀ F₀ γ L e c r
      let D := QAGauge.Box.dom T₀ F₀ γ L e c
      ∀ x ∈ D, ∀ y ∈ D, ∀ k < ρ.clock,
        Access ((pair ρ x y).rA k).Y (617 * QPConstEx.aT (k+1)) ∧
        Access ((pair ρ x y).rB k).Y (617 * QPConstEx.aT (k+1)) := by
  intro L ω j i t hcap u hu hne keep hlt r hr ρ D x hx y hy k hk
  let pv := fun _ : PX.FH.BirthRec => true
  let e := QPT2Cover.key F₀ γ ω L j i
  let c := QPBXTCCert.recC F₀ γ L ω j i pv keep u
  have hR : ∀ z, QFInrRegDef.RowRegII ρ z ρ.clock := fun z =>
    baseReg <| QFInrRegII.regRecII_F3g P QUConst.qStar hγ L ω j i t hcap pv keep u (fun _ => 0) r z ρ.clock
      (Nat.le_succ_of_le (hlt r hr).le)
  have hl : ∀ z ∈ D, QRD7.LocRunHypG ρ z := fun z h =>
    QFT2sKeyCGeo.locRunHypG_recC_F3gS P QUConst.qStar hγ hs hcap.1 i pv keep u r
      (hlt r hr).le h.1 (QRGC.clsTestsIn_recC_F3g P QUConst.qStar hγ hcap.1 i pv keep u h.1)
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g,hA⟩ := QPBX.adm_rHY hL hcap.1 L j
  have hh : c.hist = FH.Hist.restrict (QPT2Code.QIv e)
      (FC.rHY (F₀).bp ((F₀).P γ) (F₀).par ((F₀).n γ) ω 0 ((F₀).plus L) ((F₀).D L) j) :=
    QUBxRowsRef.recSt_hist F₀ γ L ω j i _

  have ac : ∀ z ∈ D, Access (QRD7.runAG ρ z k).Y (617 * QPConstEx.aT (k+1)) := by
    intro z hz
    apply read_own (hl z hz) hk
    · obtain ⟨E⟩ := QRS5Z.sameRoster_runR (par := ρ.par') (W := QPFRow.W ρ z) (D := ρ.F.D ρ.L)
        (ω := ρ.emb z) (o := 0) (Y0 := QPFRow.start ρ z) (F0 := I1Geom.reg0) (H := ρ.hist)
        (R := QPFRow.ownG ρ z) (cn := fun _ _ => false) (hR z).start.k (hR z).hs (hR z).valid
        (hR z).start.roster.st.pendGF k |>.1
      apply QULk.allDiam_of_rIso E
      change QLPass.AllDiam _ (QPLR.fZ (QPT1Def.WT F₀ (T₀).fp γ (ρ.emb z)) ((F₀).D L) (QPFRow.start ρ z) I1Geom.reg0 c.hist k)
      rw [QRLE.WT_eq_wpar T₀ F₀ γ _ rfl,hh]
      exact QULt.allDiam_formalCg P QUConst.qStar (L := L) hL hA (QPT2Code.QIv e) (ρ.emb z) (QPT2Cat.maskFn (QPT2Cat.Qu e) c) k

  obtain ⟨Ψ,hΨ⟩ := (kept_rel hγ cut hs L ω j i t hcap u hu hne keep hlt r hr x hx y hy).1 k hk.le
  exact ⟨ac x hx,(ac y hy).shift hΨ.2.1 hΨ.1.1⟩

end QAAligned
