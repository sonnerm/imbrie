import imbrie.QFTyIPC
import imbrie.QPRLT1
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QXFinal3

/-! # QFTyIUpTo · operator clauses up to a clock from the tests below it (W-D, typeI round 2)

`opLocUpTo_of : OpLocUpTo` from `ZoneLtStmt`, `CollarStripPtDLt`, `Clock0Degg`;
`opFormUpTo_of : OpFormUpTo` from `CollarOpInFLt`, `Clock0DegFg`.  Log: `imbrie/QF_TYI_W-D.md`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical NNReal Matrix.Norms.L2Operator
open ImbrieModel PX.RS QPT1Def

namespace QFTyIUpTo
open QPT1Price QPRLT1 QXFinal3

section Clock
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable (P : DisorderLaw) (q : QXFinal3.Par) (par' : I1FRun.Params) {γ : ℝ}

/-- `QFTyIOp.opInLoc_at_ptDg` with `PtDLt t` (tests of the births of clocks `< t`) in place of `PtD`. -/
theorem opInLoc_at_ptDLt (hz : QFTyIPC.ZoneLtStmt Crec P) (hγ : (F3g Crec P q).InRange γ)
    (hs : QFTyIPC.CollarStripPtDLt Crec P q par' γ) {L : ℕ}
    (hL0 : 0 < L) {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) {y : coords e → ℝ} {t : ℕ}
    (hy : QFTyIPC.PtDLt (F3g Crec P q) par' γ L e r y t)
    (hc0 : QUSur.OpInLoc (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y 0)
    (ht : t ≤ jOf (F3g Crec P q).par e)
    (he : QRCLP.EdgeReadsAt (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) :
    QUSur.OpInLoc (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t := by
  have hJ : jOf (F3g Crec P q).par e = j := QUSur.jOf_wit (QUDRFin.legal_F3g P q hγ) hW
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · exact hc0
  have hz' := hz q par' γ hγ L e r ω H μ j hW hL0 y t (by omega) hy.2.2
  intro τ i hi hnt
  by_cases hb : (I1WRun.boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆
      resBox e
  · refine hz'.2 τ ?_ i hi
    have := QUFinP.hSm_Bg (Crec := Crec) P q γ (cp := 833) (r0 := 0) (by norm_num) (by norm_num) L e j
      (ofBox e y) t (I1VCompose.tS τ) hb
    rw [hJ] at *
    exact this
  · have h1 := (he i hnt).mono
      (Finset.subset_union_right (s₁ := clip L (I1VCompose.tS τ) ∪ QUFinP.KmBg Crec P q 833 0 L e j t))
    have hfar := QRCov.supp_of_compl h1 (hs L e r ω H μ j hW y t ht ht1 hy τ i hb hi hnt)
    exact QRCov.supp_of_compl (hz'.1 τ i hi) hfar

end Clock

section Top
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem opLocUpTo_of {P : DisorderLaw} (hz : QFTyIPC.ZoneLtStmt Crec P)
    (hs : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
      QFTyIPC.CollarStripPtDLt Crec P QUConst.qStar QUConst.qStar.par1 γ)
    (h0 : QFTyIOp.Clock0Degg Crec P) : QFTyIPC.OpLocUpTo Crec P := by
  intro γ hγ L e r ω H μ j hW hL0 K hK ht
  have hJ : jOf (F3g Crec P QUConst.qStar).par e = j :=
    QUSur.jOf_wit (QUDRFin.legal_F3g P QUConst.qStar hγ) hW
  have hc0 : QUSur.OpInLoc (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
      ((F3g Crec P QUConst.qStar).D L) (QPT2Moment.sample (coords e) ω) 0 := by
    by_cases hQ : CD.lo e + 1 ≤ CD.hi e
    · have hC : QUSw.Chain0 (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e ω μ H :=
        QRCol0.chain0_of _ QUConst.qStar.par1 γ L e ω μ H (by show 2 ≤ QPConstEx.aT 1; decide)
          (QRCC0.a12_F3g P QUConst.qStar γ ω)
      exact QRCC0.opInLoc0_F3g_of_chain P QUConst.qStar hγ hW hQ hC ((F3g Crec P QUConst.qStar).D L) _
    · exact h0 γ hγ L e r ω H μ j hW hL0 hQ
  have hL := QUDRFin.legal_F3g P QUConst.qStar hγ
  have hCA := QUSur.hCA_F3g (Crec := Crec) P QUConst.qStar γ
  have hε : 0 ≤ ((F3g Crec P QUConst.qStar).P γ).ε := hL.valid.ε_pos.le
  have hst := QUSup.locRun_start (F3g Crec P QUConst.qStar) γ L e r (QPT2Moment.sample (coords e) ω)
  have key : ∀ t, t ≤ K → QUSur.OpInLoc (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
      ((F3g Crec P QUConst.qStar).D L) (QPT2Moment.sample (coords e) ω) t := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro htK
      have hlow := QUSur.clockLoc_upto hL hCA hW ((F3g Crec P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) hst (M := t) (by omega) (fun s hs' => ih s hs' (by omega))
      have he := QRCLP.edgeReadsAt_low hε QRCLP.compPrimFlipS hW ((F3g Crec P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) (by omega) hlow
      have hy := QFTyIPC.sample_ptDLt hW (ht.mono htK)
      exact opInLoc_at_ptDLt P QUConst.qStar QUConst.qStar.par1 hz hγ (hs γ hγ) hL0 hW hy hc0
        (by omega) he
  exact key

theorem opFormUpTo_of {P : DisorderLaw} (hc : QFTyIPC.CollarOpInFLt Crec P)
    (h0F : QFTyIOpF.Clock0DegFg Crec P) : QFTyIPC.OpFormUpTo Crec P := by
  intro γ hγ L e r ω H μ j hW hL0 K hK ht t htK
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · by_cases hQ : CD.lo e + 1 ≤ CD.hi e
    · have hC : QUSw.Chain0 (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e ω μ H :=
        QRCol0.chain0_of _ QUConst.qStar.par1 γ L e ω μ H (by show 2 ≤ QPConstEx.aT 1; decide)
          (QRCC0.a12_F3g P QUConst.qStar γ ω)
      exact QRCC0.opInForm0_F3g_of_chain P QUConst.qStar hγ hW hQ hC ((F3g Crec P QUConst.qStar).D L) _
    · exact h0F γ hγ L e r ω H μ j hW hL0 (by omega) hQ
  intro τ i hi hnt
  by_cases hb : (I1WRun.boxS (F3g Crec P QUConst.qStar).bp ((F3g Crec P QUConst.qStar).P γ) 0 L (t + 1)
      (I1VCompose.tS τ)).sites ⊆ resBox e
  · have hS := QUFinP.hSm_Bg (Crec := Crec) P QUConst.qStar γ (cp := 833) (r0 := 0) (by norm_num)
      (by norm_num) L e j (QPLR.wL e ω) t (I1VCompose.tS τ) hb
    exact (QFTyIOpZ.opInF_zone_F3Bg P QUConst.qStar hγ hW hL0 (cp := 833) (r0 := 0) le_rfl
      (by norm_num) (by norm_num) (k := t) (by omega)).2.2 τ hS i hi
  · exact hc γ hγ L e r ω H μ j hW hL0 t (by omega) ht1 (ht.mono (by omega)) τ i hb hi hnt

end Top

end QFTyIUpTo
