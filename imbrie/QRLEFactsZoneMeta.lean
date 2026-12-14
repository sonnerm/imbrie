import imbrie.QRLEFactsZoneMetaDiam
import imbrie.QRLEFactsInter
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCert
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXTCStopRule
import imbrie.QRM11L
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1WRun

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS QPRun QPT1Def

namespace QRLE
open QPBXTCCertP QPBXTCCert QPT2Cat QPT2Cover QPT2Code QPBXTCStop QRM11L I1OpRun I1OpStep I1WRun

section Core
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ) (e : CD.Key)
  (n : ℕ) (c : T2Class)

/-- The body of `HLFZoneMetaStmt` at a disorder and a clock. -/
def ZMBody (Da Cw Dr : ℕ → ℕ) (b : PX.FH.BirthRec) (ω : Disorder) (j : ℕ) : Prop :=
    (∀ i, (rS T F γ L e c ω j).Y.st.part.IsBooking ((rS T F γ L e c ω j).Y.st.ord.entry i).book) ∧
    I1MSupp.PosIval (rS T F γ L e c ω j).Y.st ∧
    (∀ a, ((rS T F γ L e c ω j).Y.st.atom a).IsTable → ∃ cl, ((rS T F γ L e c ω j).Y.st.atom a).book = {cl}) ∧
    QLPass.AllDiam (Da j) (rS T F γ L e c ω j).Y ∧
    (∀ cl, ∀ y ∈ (rS T F γ L e c ω j).Y.st.part.cell cl, ∀ z ∈ (rS T F γ L e c ω j).Y.st.part.cell cl,
      z.val ≤ y.val + Cw j) ∧
    (∀ i ∈ Weak.sel (WT F T.fp γ ω).P (rS T F γ L e c ω j).Y.st,
      ∀ y ∈ (rS T F γ L e c ω j).Y.st.part.phys ((rS T F γ L e c ω j).Y.st.ord.entry i).book,
      ∀ z ∈ (rS T F γ L e c ω j).Y.st.part.phys ((rS T F γ L e c ω j).Y.st.ord.entry i).book,
        z.val ≤ y.val + Dr j) ∧
    I1TStep.ClockH (rS T F γ L e c ω j).F (birthsAt c.hist j) ∧
    (∀ τ : TIx L (birthsAt c.hist j),
      (sPart L (regN T.fp 0 c.hist (mSide T F γ L e c ω) j)).cell
        (sCell (regN T.fp 0 c.hist (mSide T F γ L e c ω) j) (birthsAt c.hist j) τ) =
          clip L (I1VCompose.tS τ)) ∧
    (∀ τ : TIx L (birthsAt c.hist j), clip L (I1VCompose.tS τ) ⊆ KmR F γ L b j →
      ∀ q, AsgPend (WT F T.fp γ ω).P (zS T F γ L e c ω j) (tC τ) q →
        (zS T F γ L e c ω j).st.part.phys ((zS T F γ L e c ω j).st.pend.entry q).base ⊆ clip L (tB τ)) ∧
    (∀ c0, ∃ c', (zS T F γ L e c ω j).st.part.cell c0 ⊆
      (sPart L (regN T.fp 0 c.hist (mSide T F γ L e c ω) j)).cell c') ∧
    (∀ Pc ∈ (regN T.fp 0 c.hist (mSide T F γ L e c ω) j).cores, (clip L Pc.iv).Nonempty →
      ∃ c', clip L Pc.guard ⊆ (sPart L (regN T.fp 0 c.hist (mSide T F γ L e c ω) j)).cell c') ∧
    (∀ Pc ∈ (regN T.fp 0 c.hist (mSide T F γ L e c ω) j).cores, Pc.iv.Sub Pc.guard)

end Core

section CoreProof
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C' θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : PX.FH.Hist}

/-- **The generic core of ZONEMETA.** The class history is the restriction of an admissible one; the diameters
are named hypotheses (`Da`: atoms, `Dr`: selected records), the cell width is `Cw ≥ cellB F`. -/
theorem zmBody_of (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C' θ0 β' Kc) (hfp : T.fp.ϑ = T.ϑ)
    (hA : PX.FH.Adm (PX.FH.FPar.ofReg F.par) g hard PX.FH.CC.empty H)
    (hamono : Monotone (PX.FH.FPar.ofReg F.par).a) (L : ℕ) (e : CD.Key) (c : T2Class) (Q : PP.Iv)
    (hh : c.hist = PX.FH.Hist.restrict Q H) (Da Cw Dr : ℕ → ℕ) (hCw : ∀ k, QUZi.cellB F k ≤ Cw k)
    (ω' : Disorder) (k : ℕ)
    (hDa : QLPass.AllDiam (Da k) (QPD3.RC T F γ L ω' (maskFn (Qu e) c) c.hist k).Y)
    (hDr : ∀ i ∈ Weak.sel (wpar T F γ ω').P (QPD3.RC T F γ L ω' (maskFn (Qu e) c) c.hist k).Y.st,
      ∀ y ∈ (QPD3.RC T F γ L ω' (maskFn (Qu e) c) c.hist k).Y.st.part.phys
        ((QPD3.RC T F γ L ω' (maskFn (Qu e) c) c.hist k).Y.st.ord.entry i).book,
      ∀ z ∈ (QPD3.RC T F γ L ω' (maskFn (Qu e) c) c.hist k).Y.st.part.phys
        ((QPD3.RC T F γ L ω' (maskFn (Qu e) c) c.hist k).Y.st.ord.entry i).book, z.val ≤ y.val + Dr k)
    (b : PX.FH.BirthRec) :
    ZMBody T F γ L e c Da Cw Dr b ω' k := by
  have hW := WT_eq_wpar T F γ ω' hfp
  have eD : ∀ k, runD T F γ L e c ω' k = QPD3.RC T F γ L ω' (maskFn (Qu e) c) c.hist k := by
    intro k
    unfold runD startD
    rw [hW]
  have eR : ∀ k, rS T F γ L e c ω' k = QPD3.RC T F γ L ω' (maskFn (Qu e) c) c.hist k := fun k => by
    rw [show rS T F γ L e c ω' k = runD T F γ L e c ω' k from run_mSide T F γ L e c ω' k, eD]
  have eZ : zS T F γ L e c ω' k = QPD3.PC T F γ L ω' (maskFn (Qu e) c) c.hist k := by
    rw [zS, zst_mSide, zD, eD, hW]
  have eN : regN T.fp 0 c.hist (mSide T F γ L e c ω') k =
      cc (commitBs (cfg (wpar T F γ ω').par (QPD3.RC T F γ L ω' (maskFn (Qu e) c) c.hist k).Y.st.k)
        (QPD3.RC T F γ L ω' (maskFn (Qu e) c) c.hist k).F (birthsAt c.hist k)) := by
    show cc (commitBs (cfg (WT F T.fp γ ω').par (rS T F γ L e c ω' k).Y.st.k) (rS T F γ L e c ω' k).F
      (birthsAt c.hist k)) = _
    rw [eR k]
    rfl
  unfold ZMBody
  rw [eR k, eZ, eN, hW]
  have fR := QPD3.reg_res T F γ L ω' (maskFn (Qu e) c) Q hA
  have fR' : ∀ t, I1TStep.ClockH (QPD3.RC T F γ L ω' (maskFn (Qu e) c) c.hist t).F (birthsAt c.hist t) := by
    intro t; rw [hh]; exact fR t
  refine ⟨?_, ?_, ?_, hDa, ?_, hDr, fR' k, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hh]
    exact fun i => (zm_roster (T := T) L ω' (maskFn (Qu e) c) Q hL hA k).ordBk i
  · rw [hh]; exact zm_pos (T := T) L ω' (maskFn (Qu e) c) Q hL hA k
  · rw [hh]; exact zm_tab (T := T) L ω' (maskFn (Qu e) c) Q hA k
  · rw [hh]
    intro cl y hy z hz
    exact (zm_cellD (T := T) (γ := γ) L ω' (maskFn (Qu e) c) Q hA hamono k cl y hy z hz).trans
      (by have := hCw k; omega)
  · rw [hh]
    exact fun τ => I1TAdm.cellS_of (QPD3.reg_res T F γ L ω' (maskFn (Qu e) c) Q hA k)
      (QPD3.cellsC_res T F γ L ω' (maskFn (Qu e) c) Q hA k) τ
  · rw [hh]
    exact fun τ _ q hq => QPD3.g4_res T F γ L ω' (maskFn (Qu e) c) Q hL hA k τ q hq
  · rw [hh]
    exact QPD3.coarsen_res T F γ L ω' (maskFn (Qu e) c) Q hA k
  · rw [hh]
    exact zm_gcellN L ω' (maskFn (Qu e) c) Q hA k
  · rw [hh]
    exact fun Pc hPc => (QPD3.reg_res T F γ L ω' (maskFn (Qu e) c) Q hA (k + 1)).K3 Pc hPc

end CoreProof

section AllRecGen
variable (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ)

/-- **`HLFZoneMetaStmt` at every record class, generic in the diameters.** Hypotheses: `LegalRunHyp`,
`T.fp.ϑ = T.ϑ`, monotone `a`, the cell width `Cw ≥ cellB F`, and the atom / selected-record diameters of every
restricted admissible run as named hypotheses (discharged at `F3`/`F3g` below). -/
theorem allRec_hlfZoneMeta_of {F : RuleFam} {γ : ℝ} (cut : CutFam F γ) {C' : _} {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C' θ0 β' Kc) (hfp : T.fp.ϑ = T.ϑ)
    (hamono : Monotone (PX.FH.FPar.ofReg F.par).a) (Da Cw Dr : ℕ → ℕ) (hCw : ∀ k, QUZi.cellB F k ≤ Cw k)
    (hDa : ∀ {L : ℕ} {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : PX.FH.Hist}
      (_ : PX.FH.Adm (PX.FH.FPar.ofReg F.par) g hard PX.FH.CC.empty H) (Q : PP.Iv) (ω' : Disorder)
      (μ' : ℤ → Bool) (k : ℕ),
      QLPass.AllDiam (Da k) (QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) k).Y)
    (hDr : ∀ {L : ℕ} {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : PX.FH.Hist}
      (_ : PX.FH.Adm (PX.FH.FPar.ofReg F.par) g hard PX.FH.CC.empty H) (Q : PP.Iv) (ω' : Disorder)
      (μ' : ℤ → Bool) (k : ℕ),
      ∀ i ∈ Weak.sel (wpar T F γ ω').P (QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) k).Y.st,
      ∀ y ∈ (QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) k).Y.st.part.phys
        ((QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) k).Y.st.ord.entry i).book,
      ∀ z ∈ (QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) k).Y.st.part.phys
        ((QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) k).Y.st.ord.entry i).book, z.val ≤ y.val + Dr k) :
    AllRec F γ cut fun L e n c => HLFZoneMetaStmt T F γ G C dstar L e n c Da Cw Dr := by
  intro L ω j i t hcap pv τ hτ hne keep Pl hPl v bv hcore b hb hlt hsub ω' k hk
  have eH : (recC F γ L ω j i pv keep τ).hist = locHist F γ L ω j (key F γ ω L j i) :=
    QUBxRowsRef.recSt_hist F γ L ω j i _
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hcap.1 L j
  have hh : (recC F γ L ω j i pv keep τ).hist = PX.FH.Hist.restrict (QIv (key F γ ω L j i))
      (FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j) := eH
  have hD := hDa (L := L) hA (QIv (key F γ ω L j i)) ω' (maskFn (Qu (key F γ ω L j i)) (recC F γ L ω j i pv keep τ)) k
  have hR := hDr (L := L) hA (QIv (key F γ ω L j i)) ω' (maskFn (Qu (key F γ ω L j i)) (recC F γ L ω j i pv keep τ)) k
  rw [← hh] at hD hR
  exact zmBody_of hL hfp hA hamono L _ _ _ hh Da Cw Dr hCw ω' k hD hR b

end AllRecGen
end QRLE
