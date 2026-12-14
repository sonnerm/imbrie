import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.QFTyIR3b
import imbrie.QPD4
import imbrie.QPD4Wit
import imbrie.QPRLKey
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QXFinal3

/-! # QFTyIDr · worker D: the local run on `Dr''` from the strip (targets of `QFTyIR3b`)

Log: `imbrie/QF_TYI_Dr_log.md`. New file; nothing existing is edited.

* `wit_of_rowBaseC''`: a point of `rowBaseC''` gives the canonical `RowWit` and the principal (`CanonPrinW`).
* `ptDLt_of_mem_Dr''`: every point of `Dr''` has `PtDLt` at every clock.
* `opInLoc_at_strip`: the former `QFT2sAuditR2.opInLoc_at_SQ` (removed as unused, now in the attic) with the strip
  at the one witness (`QFTyIR3.StripAt`).
* `opOnDrAt`: the strong clock induction at a point `y` of `Dr''`.
* Headlines: `opOnDr`, `locRunOfOp`, `extC_of_strip`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QFTyIDr

open ImbrieModel PX PX.RS QPRun QPT1Def QPT1Price QPRLT1 QPRLK QXFinal3 QPD4 I1OpRun I1OpStep I1WRun

/-! ## 1. The canonical witness of a point of `rowBaseC''` -/

theorem wit_of_rowBaseC {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {r : RowKey''} (hr : (rowBaseC'' F par' γ L e n r).Nonempty) :
    ∃ (ω : Disorder) (j : ℕ), RowWit F par' γ L e r.1 ω (hR F γ ω L j) (SB.mask (F.n γ) ω) j ∧
      QFTyIR3.CanonPrinW F par' γ L e r.1 ω (hR F γ ω L j) (SB.mask (F.n γ) ω) j ∧ 0 < L := by
  obtain ⟨ω, hu, j, hA, hB, hj, hk, hm, i, hi, hg, hlo, hhi, -⟩ := hr
  have hW : RowWit F par' γ L e r.1 ω (hR F γ ω L j) (SB.mask (F.n γ) ω) j :=
    ⟨hu, hA, rfl, hB, hj, hk, hm⟩
  refine ⟨ω, j, hW, ⟨rfl, rfl, n, i, hi, hg, hlo, hhi⟩, ?_⟩
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact (QULcL0.ord_empty_L0 _).elim i
  · exact hL

/-! ## 2. `PtDLt` on `Dr''` -/

theorem ptDLt_of_mem_Dr {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}
    {y : coords e → ℝ} (hy : y ∈ Dr F par' γ L e r) (k : ℕ) : QFTyIPC.PtDLt F par' γ L e r y k :=
  ⟨fun z hz _ => hy.1 z hz, fun z hz hzr => (hy.2.1 z hz).1 hzr, QFTyIPC.testsLt_of_testsIn hy.2.2 k⟩

/-! ## 3. One clock at a point, strip at the witness -/

section Step
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- The former `QFT2sAuditR2.opInLoc_at_SQ` (removed as unused, now in the attic) with the strip at the one witness
(`QFTyIR3.StripAt`). -/
theorem opInLoc_at_strip (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}
    (hz : QFTyIPC.ZoneLtStmt Crec P) (hγ : (F3g Crec P q).InRange γ) {L : ℕ}
    (hL0 : 0 < L) {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j)
    (hs : ∀ y : coords e → ℝ, ∀ t ≤ jOf (F3g Crec P q).par e, 1 ≤ t →
      QFTyIPC.PtDLt (F3g Crec P q) par' γ L e r y t →
      QFT2sStepF.OpBelow Crec P q par' γ L e r y t →
      ∀ (τ : TIx L (birthsAt (decH r.1) t))
        (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.aIdx),
        ¬ (boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QUFinP.KmBg Crec P q 833 0 L e j t) ∪
            QRCov.freeDec (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) e)
          ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).op)
    {y : coords e → ℝ} {t : ℕ}
    (hy : QFTyIPC.PtDLt (F3g Crec P q) par' γ L e r y t)
    (hc0 : QUSur.OpInLoc (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y 0)
    (hlow : QFT2sStepF.OpBelow Crec P q par' γ L e r y t)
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
    have hfar := QRCov.supp_of_compl h1 (hs y t ht ht1 hy hlow τ i hb hi hnt)
    exact QRCov.supp_of_compl (hz'.1 τ i hi) hfar

end Step

/-! ## 4. The clock induction at a point of `Dr''` -/

section Ind
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem opOnDrAt (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) {L : ℕ}
    (hL0 : 0 < L) {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j)
    (hQ : CD.lo e + 1 ≤ CD.hi e) (hs : QFTyIR3.StripAt Crec P γ L e r ω H μ j)
    {y : coords e → ℝ} (hy : ∀ t, QFTyIPC.PtDLt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r y t) :
    ∀ t ≤ jOf (F3g Crec P QUConst.qStar).par e, QUSur.OpInLoc (F3g Crec P QUConst.qStar)
      QUConst.qStar.par1 γ L e r ((F3g Crec P QUConst.qStar).D L) y t := by
  have hc0 : QUSur.OpInLoc (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
      ((F3g Crec P QUConst.qStar).D L) y 0 := by
    have hC : QUSw.Chain0 (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e ω μ H :=
      QRCol0.chain0_of _ QUConst.qStar.par1 γ L e ω μ H (by show 2 ≤ QPConstEx.aT 1; decide)
        (QRCC0.a12_F3g P QUConst.qStar γ ω)
    exact QRCC0.opInLoc0_F3g_of_chain P QUConst.qStar hγ hW hQ hC ((F3g Crec P QUConst.qStar).D L) _
  have hL := QUDRFin.legal_F3g P QUConst.qStar hγ
  have hCA := QUSur.hCA_F3g (Crec := Crec) P QUConst.qStar γ
  have hε : 0 ≤ ((F3g Crec P QUConst.qStar).P γ).ε := hL.valid.ε_pos.le
  have hst := QUSup.locRun_start (F3g Crec P QUConst.qStar) γ L e r y
  have hJ : jOf (F3g Crec P QUConst.qStar).par e = j := QUSur.jOf_wit hL hW
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro htK
    have hbelow : QFT2sStepF.OpBelow Crec P QUConst.qStar QUConst.qStar.par1 γ L e r y t :=
      fun s hs' => ih s hs' (by omega)
    have hlow := QUSur.clockLoc_upto hL hCA hW ((F3g Crec P QUConst.qStar).D L) y hst (M := t)
      (by omega) hbelow
    have he := QRCLP.edgeReadsAt_low hε QRCLP.compPrimFlipS hW ((F3g Crec P QUConst.qStar).D L) y
      (by omega) hlow
    exact opInLoc_at_strip P QUConst.qStar QUConst.qStar.par1 (QFTyIZone.zoneLt Crec P) hγ hL0 hW hs
      (hy t) hc0 hbelow htK he

end Ind

/-! ## 5. The headlines -/

section Head
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem opOnDr (P : DisorderLaw) : QFTyIR3b.OpOnDrOfStripStmt Crec P := by
  intro hs γ hγ L e n r hr y hy t ht
  obtain ⟨ω, j, hW, hc, hL0⟩ := wit_of_rowBaseC hr
  exact opOnDrAt P hγ hL0 hW (QFTyIR3.keyBdK_of_canonPrinW hL0 hc).2.1
    (hs γ hγ L e r.1 ω _ _ j hW hc hL0) (fun k => ptDLt_of_mem_Dr hy.1 k) t ht

theorem locRunOfOp (P : DisorderLaw) : QFTyIR3b.LocRunOfOpStmt Crec P := by
  intro hop γ hγ L e n r hr y hy
  obtain ⟨ω, j, hW, hc, hL0⟩ := wit_of_rowBaseC hr
  exact QUSur.locRunHyp_F3_of_opIng P QUConst.qStar hγ hW ((F3g Crec P QUConst.qStar).D L) y
    (QUSup.locRun_start (F3g Crec P QUConst.qStar) γ L e r.1 y)
    (fun t ht => hop γ hγ L e n r hr y hy t ht.le)

theorem extC_of_strip (P : DisorderLaw) (hs : QFTyIR3.StripNeedC Crec P) : QFTyIR3b.ExtC Crec P :=
  QFTyIR3b.extC_of_targets (opOnDr P) (locRunOfOp P) hs

end Head

end QFTyIDr
