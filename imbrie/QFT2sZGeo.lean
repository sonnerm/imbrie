import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.QFT2sPadGeo
import imbrie.QFT2sPadGeoAbs
import imbrie.QFT2sR3Frz
import imbrie.QPRLT1
import imbrie.QPRLT2
import imbrie.QPT1Price
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Code
import imbrie.QPT2Cover
import imbrie.QXFinal3

/-! # QFT2sZGeo · the class geometric step at the completed state, from the state identity

Task `t2s-r3-zgeo` (Sonnet worker of the t2s lead, round 3). Log: `QF_T2S_ZGEO_log.md`. New file; nothing
existing is edited.

`padGeoC_aux` takes the state identity as a hypothesis `hZ` (another worker proves it). (The wrapper
`clsPadGeoC_of_id : ClsStateIdStmt → ClsPadGeoCStmt` was removed as unused in the restructure of 2026-12-11;
`QFT2sAuditR3.clsPadGeoC` composes `padGeoC_aux` directly.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical

namespace QFT2sZGeo

open ImbrieModel PX.PW PX.RS I1OpRun QXFinal3 QPT2Cat QPT2Cover QPT2Code QPRLT2 I1OpStep QPT1Price QPRLT1
open QFT2sPadGeoAbs QFT2sPadGeo

section Main
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- Transport of a birth index along an equality of birth lists. -/
theorem tix_transport {L : ℕ} {bs bs' : List (PP.Iv × PP.Iv × PP.Iv)} (h : bs = bs') (τ : TIx L bs) :
    ∃ τ' : TIx L bs', tB τ' = tB τ ∧ I1VCompose.tS τ' = I1VCompose.tS τ := by
  subst h
  exact ⟨τ, rfl, rfl⟩

/-- **Auxiliary: the geometric step at a variable state `Z` equal to the point pass state.** -/
theorem padGeoC_aux (s : QRCSD.Side) (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    {L : ℕ} {ω : Disorder} (hu : AJGood.UnitBox ω) {j : ℕ} {i : (St (F3g Crec P q) γ ω L j).ord.idx}
    {c : T2Class} (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c)
    {k : ℕ} (hk : k < j + 1) (τ : TIx L (birthsAt c.hist k))
    (hpad : QRCSD.padBeyond s (key (F3g Crec P q) γ ω L j i) (tB τ))
    (Z : GState L)
    (hZ : Z = QUGCdStmt.passD (F3g Crec P q) (T3g Crec P q).fp γ L (key (F3g Crec P q) γ ω L j i)
      (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)) ((F3g Crec P q).D L)
      (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω) k)
    (a : Z.st.aIdx) (ha : AsgAtom Z (tB τ) a) (hnt : ¬ (Z.st.atom a).IsTable)
    (hPad : QRCSD.PadIn s (key (F3g Crec P q) γ ω L j i) Z (Z.st.atom a).book →
      Z.st.part.phys (Z.st.atom a).book ⊆
        QRCSD.DomSet s (key (F3g Crec P q) γ ω L j i)
            (QFT2sR3Frz.clsW (T3g Crec P q) (F3g Crec P q) γ L ω j k (tB τ)) ∪
          QRCSD.ExtSet s (key (F3g Crec P q) γ ω L j i)) :
    Z.st.part.phys (Z.st.atom a).book ⊆
      clip L (I1VCompose.tS τ) ∪ QRCov.freeDec Z (key (F3g Crec P q) γ ω L j i) := by
  have hleg := QUDRFin.legal_F3g P q hγ
  have hτ : 0 < (F3g Crec P q).bp.τ0 := QPConstEx.τT_pos P.densityBound
  have hW := QPD4.rowWit_canon (par' := (T3g Crec P q).fp) hleg hτ (T3g Crec P q).fp.ϑ_one (L := L) hu j
    (e := key (F3g Crec P q) γ ω L j i) (j := j) rfl ∅ ∅
  have hJ : jOf (F3g Crec P q).par (key (F3g Crec P q) γ ω L j i) = j := QUSur.jOf_wit hleg hW
  have hlh : CD.lo (key (F3g Crec P q) γ ω L j i) + 1 ≤ CD.hi (key (F3g Crec P q) γ ω L j i) :=
    QRCC0.key_lo_le (F := F3g Crec P q) (γ := γ) (ω := ω) (L := L) (j := j) i
  have hmem : (birthsAt c.hist k).get τ.1 ∈ birthsAt c.hist k := List.get_mem _ _
  have hSQ : (I1VCompose.tS τ).lo ≤ CD.hi (key (F3g Crec P q) γ ω L j i) ∧
      CD.lo (key (F3g Crec P q) γ ω L j i) + 1 ≤ (I1VCompose.tS τ).hi :=
    QFT2sCG.cls_birth_Q hc hlh hmem
  have hWsub : QFT2sR3Frz.clsW (T3g Crec P q) (F3g Crec P q) γ L ω j k (tB τ) ⊆ clip L (I1VCompose.tS τ) :=
    QRCLS.wSites_sub_tS_of_mem hW τ (QRCLS.cls_mem_hR hc hmem)
  have hBW : clip L (tB τ) ⊆ QFT2sR3Frz.clsW (T3g Crec P q) (F3g Crec P q) γ L ω j k (tB τ) :=
    QRCSD.clip_sub_wSites _ _ _
  -- births of the class history and of the canonical local history agree at the clock `k ≤ j`
  have hbs : birthsAt c.hist k =
      birthsAt (decH (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)).1) k := by
    have h1 := decH_of_rowWit hW
    rw [hc.1, h1]
    unfold locHist
    exact QRM12ZL.birthsAt_restrict_le hlh _ (Nat.lt_succ_iff.1 hk)
  obtain ⟨τ', hB', hS'⟩ := tix_transport hbs τ
  have hcell := cell_cover hW hlh ((F3g Crec P q).D L) (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω)
    (t := k) (by omega) τ'
  rw [hS'] at hcell
  subst hZ
  have hL0 : 0 < L := by
    obtain ⟨b, -, -⟩ := asg_site ha hnt
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) b.2
  have hkJ : k ≤ jOf (F3g Crec P q).par (key (F3g Crec P q) γ ω L j i) := by omega
  have hbk : (QUGCdStmt.passD (F3g Crec P q) (T3g Crec P q).fp γ L (key (F3g Crec P q) γ ω L j i)
      (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)) ((F3g Crec P q).D L)
      (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω) k).st.part.IsBooking
      ((QUGCdStmt.passD (F3g Crec P q) (T3g Crec P q).fp γ L (key (F3g Crec P q) γ ω L j i)
      (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)) ((F3g Crec P q).D L)
      (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω) k).st.atom a).book := by
    by_cases hp : ((QUGCdStmt.passD (F3g Crec P q) (T3g Crec P q).fp γ L (key (F3g Crec P q) γ ω L j i)
      (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)) ((F3g Crec P q).D L)
      (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω) k).st.atom a).IsPos
    · exact isBooking_passD_pos hleg hW _ _ hkJ a hp
    · exact isBooking_passD hleg hW hL0 _ _ hkJ a hp
  exact padGeo_abs a hpad ha hnt hbk (hBW.trans hWsub) hSQ hWsub hBW hlh hPad hcell

end Main

end QFT2sZGeo
