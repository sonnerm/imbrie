import imbrie.QFTyIR3
import imbrie.QPConstExGeom
import imbrie.QPRLT1
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QXFinal3

/-! # QFTyIClk · worker C of Type I, round 3: the two step inputs of the T1 chain at ONE witness

Log: `imbrie/QF_TYI_Clk_log.md`. New file; nothing existing is edited.

Headline: **`QFTyIClk.atOfLeaves`** : `QFTyIR3.AtOfLeavesStmt Crec P` (the frozen statement, verbatim).

At one row witness with `KeyBdK`, given `QFTyIR3.StripAt` (the step-form collar strip at that witness) and
`QFTyIR3.FormAt` (the formal collar clause at that witness), the local pass `QFTyIR3.LocPassAt` and the output clause
`QFTyIR3.OutUnderAt` of the T1 chain.

Route (the bodies of the cited proofs, at the one witness):
* `opLocAt`: the bodies of the former `QFT2sAuditR2.opLocUpToQ_of_SQ` / `opInLoc_at_SQ` (removed as unused, now in
  `imbrie_attic/_removed_decls/QFT2sAuditR2.lean`) with `StripAt` for the strip call;
* `opFormAt`: the former `QFTyIAudit2Q.opFormUpToQ_of` (removed as unused, now in the attic) with `FormAt` for the
  formal collar clause;
* `opUnderPremAt`: `QFTyIPCTop.opUnderPrem_of` with `QFTyITest.testsOfPrem`;
* `atOfLeaves`: `QFTyIPass.passOut` at this witness, through the per-witness bridges
  (`QFTyIPC.locPassR_of_prem`, `QFTyIPC.underLocRest_of_prem`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical

namespace QFTyIClk

open ImbrieModel PX.RS QPT1Def QPT1Price QPRLT1 QPConstEx QXFinal3

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **The completed operator clause up to a clock at one witness** (the former `QFT2sAuditR2.opLocUpToQ_of_SQ`, removed
as unused and now in the attic, with the strip at that witness). -/
theorem opLocAt (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) {L : ℕ}
    (hL0 : 0 < L) {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j)
    (hk : QRCSD.KeyB.KeyBdK L e) (hs : QFTyIR3.StripAt Crec P γ L e r ω H μ j) :
    ∀ K ≤ j,
    QFTyIPC.TestsLt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L (ofBox e (QPT2Moment.sample (coords e) ω))
      (maskL e r) (decH r.1) e K →
    ∀ t ≤ K, QUSur.OpInLoc (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
      ((F3g Crec P QUConst.qStar).D L) (QPT2Moment.sample (coords e) ω) t := by
  intro K hK ht
  have hQ : CD.lo e + 1 ≤ CD.hi e := hk.2.1
  have hz := QFTyIZone.zoneLt Crec P
  have hc0 : QUSur.OpInLoc (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
      ((F3g Crec P QUConst.qStar).D L) (QPT2Moment.sample (coords e) ω) 0 := by
    have hC : QUSw.Chain0 (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e ω μ H :=
      QRCol0.chain0_of _ QUConst.qStar.par1 γ L e ω μ H (by show 2 ≤ QPConstEx.aT 1; decide)
        (QRCC0.a12_F3g P QUConst.qStar γ ω)
    exact QRCC0.opInLoc0_F3g_of_chain P QUConst.qStar hγ hW hQ hC ((F3g Crec P QUConst.qStar).D L) _
  have hL := QUDRFin.legal_F3g P QUConst.qStar hγ
  have hCA := QUSur.hCA_F3g (Crec := Crec) P QUConst.qStar γ
  have hε : 0 ≤ ((F3g Crec P QUConst.qStar).P γ).ε := hL.valid.ε_pos.le
  have hst := QUSup.locRun_start (F3g Crec P QUConst.qStar) γ L e r (QPT2Moment.sample (coords e) ω)
  have hJ : jOf (F3g Crec P QUConst.qStar).par e = j := QUSur.jOf_wit hL hW
  have key : ∀ t, t ≤ K → QUSur.OpInLoc (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
      ((F3g Crec P QUConst.qStar).D L) (QPT2Moment.sample (coords e) ω) t := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro htK
      have hbelow : QFT2sStepF.OpBelow Crec P QUConst.qStar QUConst.qStar.par1 γ L e r
          (QPT2Moment.sample (coords e) ω) t := fun s hs' => ih s hs' (by omega)
      have hlow := QUSur.clockLoc_upto hL hCA hW ((F3g Crec P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) hst (M := t) (by omega) hbelow
      have he := QRCLP.edgeReadsAt_low hε QRCLP.compPrimFlipS hW ((F3g Crec P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) (by omega) hlow
      have hy := QFTyIPC.sample_ptDLt hW (ht.mono htK)
      have htJ : t ≤ jOf (F3g Crec P QUConst.qStar).par e := by omega
      rcases Nat.eq_zero_or_pos t with rfl | ht1
      · exact hc0
      have hz' := hz QUConst.qStar QUConst.qStar.par1 γ hγ L e r ω H μ j hW hL0
        (QPT2Moment.sample (coords e) ω) t (by omega) hy.2.2
      intro τ i hi hnt
      by_cases hb : (I1WRun.boxS (F3g Crec P QUConst.qStar).bp ((F3g Crec P QUConst.qStar).P γ) 0 L (t + 1)
          (I1VCompose.tS τ)).sites ⊆ resBox e
      · refine hz'.2 τ ?_ i hi
        have := QUFinP.hSm_Bg (Crec := Crec) P QUConst.qStar γ (cp := 833) (r0 := 0) (by norm_num)
          (by norm_num) L e j (ofBox e (QPT2Moment.sample (coords e) ω)) t (I1VCompose.tS τ) hb
        rw [hJ] at *
        exact this
      · have h1 := (he i hnt).mono
          (Finset.subset_union_right (s₁ := clip L (I1VCompose.tS τ) ∪
            QUFinP.KmBg Crec P QUConst.qStar 833 0 L e j t))
        have hfar := QRCov.supp_of_compl h1
          (hs (QPT2Moment.sample (coords e) ω) t htJ ht1 hy hbelow τ i hb hi hnt)
        exact QRCov.supp_of_compl (hz'.1 τ i hi) hfar
  exact key

/-- **The formal operator clause below a clock at one witness** (the former `QFTyIAudit2Q.opFormUpToQ_of`, removed as
unused and now in the attic, with the formal collar clause at that witness). -/
theorem opFormAt (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) {L : ℕ}
    (hL0 : 0 < L) {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j)
    (hk : QRCSD.KeyB.KeyBdK L e) (hf : QFTyIR3.FormAt Crec P γ L e r ω H μ j) :
    ∀ K ≤ j,
    QFTyIPC.TestsLt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L (ofBox e (QPT2Moment.sample (coords e) ω))
      (maskL e r) (decH r.1) e K →
    ∀ t < K, QUSur.OpInForm (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
      ((F3g Crec P QUConst.qStar).D L) (QPT2Moment.sample (coords e) ω) t := by
  intro K hK ht t htK
  have hQ : CD.lo e + 1 ≤ CD.hi e := hk.2.1
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · have hC : QUSw.Chain0 (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e ω μ H :=
      QRCol0.chain0_of _ QUConst.qStar.par1 γ L e ω μ H (by show 2 ≤ QPConstEx.aT 1; decide)
        (QRCC0.a12_F3g P QUConst.qStar γ ω)
    exact QRCC0.opInForm0_F3g_of_chain P QUConst.qStar hγ hW hQ hC ((F3g Crec P QUConst.qStar).D L) _
  intro τ i hi hnt
  by_cases hb : (I1WRun.boxS (F3g Crec P QUConst.qStar).bp ((F3g Crec P QUConst.qStar).P γ) 0 L (t + 1)
      (I1VCompose.tS τ)).sites ⊆ resBox e
  · have hS := QUFinP.hSm_Bg (Crec := Crec) P QUConst.qStar γ (cp := 833) (r0 := 0) (by norm_num)
      (by norm_num) L e j (QPLR.wL e ω) t (I1VCompose.tS τ) hb
    exact (QFTyIOpZ.opInF_zone_F3Bg P QUConst.qStar hγ hW hL0 (cp := 833) (r0 := 0) le_rfl
      (by norm_num) (by norm_num) (k := t) (by omega)).2.2 τ hS i hi
  · exact hf t (by omega) ht1 (ht.mono (by omega)) τ i hb hi hnt

/-- **The operator clauses under the premises at one witness** (`QFTyIPCTop.opUnderPrem_of` at that witness, with
`QFTyITest.testsOfPrem`). -/
theorem opUnderPremAt (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) {L : ℕ}
    (hL0 : 0 < L) {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j)
    (hk : QRCSD.KeyB.KeyBdK L e) (hs : QFTyIR3.StripAt Crec P γ L e r ω H μ j)
    (hf : QFTyIR3.FormAt Crec P γ L e r ω H μ j) :
    QFTyIR3.OpUnderPremAt Crec P γ L e r ω H μ j := by
  intro k hk' hp
  have ht := QFTyITest.testsOfPrem P γ hγ L e r ω H μ j hW hL0 k hk' hp
  exact ⟨opLocAt P hγ hL0 hW hk hs k (by omega) ht, opFormAt P hγ hL0 hW hk hf k (by omega) ht⟩

/-- **HEADLINE (frozen statement `QFTyIR3.AtOfLeavesStmt`).** At one witness with `KeyBdK`, `StripAt` and `FormAt`
give `LocPassAt` and `OutUnderAt` at the families `KBg`, `KmBg`, `KgBg` (`c_p = 4000`, `r0 = 0`). The body of
`QFTyIPass.passOut` at this witness. -/
theorem atOfLeaves (P : DisorderLaw) : QFTyIR3.AtOfLeavesStmt Crec P := by
  intro γ hγ L e r ω H μ j hW hL0 hk hs hf
  have hOU := opUnderPremAt P hγ hL0 hW hk hs hf
  have hL := QUDRFin.legal_F3g P QUConst.qStar hγ
  have hCA := (QUSur.hCA_F3g (Crec := Crec)) P QUConst.qStar γ
  refine ⟨?_, ?_⟩
  · intro k hk' hw hl hiv hmid
    have hprem : QFTyIPC.PremAt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
        (QUFinP.KBg Crec P QUConst.qStar 4000 0) (QUFinP.KmBg Crec P QUConst.qStar 4000 0) L e r ω H μ j k :=
      ⟨hw, hl, hiv, hmid⟩
    obtain ⟨hopL, hopF⟩ := hOU k hk' hprem
    have hsupp := QFTyIPass.locSuppK_of_opIn hL hCA hW (k := k) (by omega) (fun t ht => hopL t ht.le) hopF
    refine QFTyIPass.passLK hL hW (Kg := (QUFinP.KgBg Crec) P QUConst.qStar 4000 0 L e j)
      (fun k => QULk.KmT_sub_KgT 0 _ _ _ L e j k) (fun k => QULk.KgT_sub_KT 0 _ _ _ L e j k)
      (fun k => QULk.KT_succ_sub_KmT 0 _ _ _ L e j k) (fun k _ => QULk.margin 0 _ _ _ L e j k)
      (fun k => QULk.KgT_succ_sub 0 _ _ _ L e j k)
      ((QULq.gateMargin_F3Bg (Crec := Crec)) P QUConst.qStar γ 0 _ _ L e j)
      ((QUFinP.hSm_Bg (Crec := Crec)) P QUConst.qStar γ (by norm_num) (by norm_num) L e j (QPLR.wL e ω))
      hsupp hk' (D := 617 * aT (k + 1))
      (QULp.allDiam_formalLg P QUConst.qStar hL hW (k := k) (by omega))
      (QULp.allDiam_complLg P QUConst.qStar hL hW (k := k) (by omega)) ?_
      (fun k' hk'' => hw k' (by omega)) hl hmid
    intro x hx y h1 h2
    have hp : 617 * aT (k + 1) ≤ QULd.pF 4000 k := Nat.mul_le_mul_right _ (by norm_num)
    exact QULk.reachMargin 0 _ _ _ L e j k x hx y (by omega) (by omega)
  · intro k hk' hw hl _ hiv hmid
    have hprem : QFTyIPC.PremAt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
        (QUFinP.KBg Crec P QUConst.qStar 4000 0) (QUFinP.KmBg Crec P QUConst.qStar 4000 0) L e r ω H μ j k :=
      ⟨hw, hl, hiv, fun k' hk'' => hmid k' hk''.le⟩
    obtain ⟨hopL, hopF⟩ := hOU k hk' hprem
    exact ⟨QUSup.outF_of_opIn hL hCA hW (k := k) (by omega) hopF _,
      QUSup.outC_of_opIn hL hCA hW (k := k) (by omega) hopL _⟩

end QFTyIClk
