import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.QFT2sClsBkIn
import imbrie.QFT2sInB
import imbrie.QFT2sPadGeo
import imbrie.QPRLT1
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QXFinal3

/-! # QFT2sAuditR2 · lead's audit of round 2 (t2s / collar strip): consumer checks and the one point strip

Log: `QF_T2S_log_r2F.md` §§7-12 (Fable lead, round 2 audit). New file; nothing existing is edited.

**Part A (consumer check of the round-2 worker results, at the frozen statements of `QFT2sStepF`).**
* `t2s_of_three`: the top field `t2s` from `ClsCoreB` and the two `ClsPadBookB` alone
  (`ClsInBookB` = `QFT2sClsBkIn.clsInBookB_F3g`).

**Part B (decision D-F2, final form: ONE point strip for geo and Type I).** Worker KeyC showed that Type I's
statements quantify over all row witnesses and that `RowWit` gives no `KeyBdK` (`QFT2sKeyCB`); Type I supplies only
`lo e + 1 ≤ hi e`. The statements of `QFT2sStepF` are therefore re-issued with the key hypothesis as a parameter
`K : ℕ → CD.Key → Prop` (`PtSK`, `PadSK`, `CoreSK`, `PadBookSK`; at `K = KeyBdK` they are the frozen statements,
`Iff.rfl`), and the point strip of record is `CollarStripPtSQ = PtSK KQ`, `KQ L e := lo e + 1 ≤ hi e`:
* `collarStripPtS_of_SQ` (geo's form follows);
* `padSK_of_padBook`: the geometric step and "atoms act inside their bookings" at any key predicate that gives
  `lo e + 1 ≤ hi e` (the worker's proofs use nothing else of `KeyBdK`);
* `ptSK_of_three`, `collarStripPtSQ_of_three`: the point strip of record from `CoreSK KQ` and `PadBookSK KQ s`.

The consumer checks `collarStripPtS_of_three`, `geoField_of_three`, `collarStripPtSQ_of_ltQ`, `opInLoc_at_SQ`,
`opLocUpToQ_of_SQ` and the pad-key lemmas `KOut`, `pad_key_L`, `pad_key_R`, `padBookSQ_of_in_out` were removed as
unused and are in `imbrie_attic/_removed_decls/QFT2sAuditR2.lean`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical

namespace QFT2sAuditR2

open ImbrieModel PX PX.RS I1OpRun I1OpStep I1WRun QPT1Def QPT1Price QPRLT1 QXFinal3

/-! ## A. Consumer checks at the frozen statements -/

section A
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **The top field `t2s` from the three open class leaves alone** (`ClsInBookB` is a theorem at `F3g`). -/
theorem t2s_of_three (P : DisorderLaw) (q : Par)
    (hC : ∀ γ, (F3g Crec P q).InRange γ → QFT2sClsBk.ClsCoreB (T3g Crec P q) (F3g Crec P q) γ 0 4000)
    (hL : ∀ γ, (F3g Crec P q).InRange γ → QFT2sClsBk.ClsPadBookB .L (T3g Crec P q) (F3g Crec P q) γ 0 4000)
    (hR : ∀ γ, (F3g Crec P q).InRange γ → QFT2sClsBk.ClsPadBookB .R (T3g Crec P q) (F3g Crec P q) γ 0 4000) :
    ∀ γ, (F3g Crec P q).InRange γ → QULt.ClsStepB (T3g Crec P q) (F3g Crec P q) γ 0 4000 :=
  QFT2sClsBk.t2s_of_book P q (fun γ hγ => QFT2sClsBkIn.clsInBookB_F3g P q hγ) hC hL hR

end A

/-! ## B. The statements with the key hypothesis as a parameter -/

section B
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- The key hypothesis Type I can supply: the row interval is non-degenerate. -/
def KQ (L : ℕ) (e : CD.Key) : Prop := CD.lo e + 1 ≤ CD.hi e

/-- **The point strip in step form at the keys with `K`** (`QFT2sStepF.CollarStripPtS` with `KeyBdK` replaced by
the parameter `K`). -/
def PtSK (K : ℕ → CD.Key → Prop) (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e (r : RowKey) ω H μ j, RowWit (F3g Crec P q) par' γ L e r ω H μ j → K L e →
    ∀ y : coords e → ℝ, ∀ t ≤ jOf (F3g Crec P q).par e, 1 ≤ t →
    QFTyIPC.PtDLt (F3g Crec P q) par' γ L e r y t → QFT2sStepF.OpBelow Crec P q par' γ L e r y t →
      ∀ (τ : TIx L (birthsAt (decH r.1) t))
        (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.aIdx),
        ¬ (boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QUFinP.KmBg Crec P q 833 0 L e j t) ∪
            QRCov.freeDec (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) e)
          ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).op

/-- The pad leaf of side `s` (operator form) at the keys with `K`. -/
def PadSK (K : ℕ → CD.Key → Prop) (s : QRCSD.Side) (P : DisorderLaw) (q : Par) (par' : I1FRun.Params)
    (γ : ℝ) : Prop :=
  ∀ L e (r : RowKey) ω H μ j, RowWit (F3g Crec P q) par' γ L e r ω H μ j → K L e →
    ∀ y : coords e → ℝ, ∀ t ≤ jOf (F3g Crec P q).par e, 1 ≤ t →
    QFTyIPC.PtDLt (F3g Crec P q) par' γ L e r y t → QFT2sStepF.OpBelow Crec P q par' γ L e r y t →
      ∀ (τ : TIx L (birthsAt (decH r.1) t))
        (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.aIdx),
        QRCSD.padBeyond s e (tB τ) →
        ¬ (boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QUFinP.KmBg Crec P q 833 0 L e j t) ∪
            QRCov.freeDec (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) e)
          ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).op

/-- **The core leaf (step form) at the keys with `K`** (OPEN at `K = KQ`). -/
def CoreSK (K : ℕ → CD.Key → Prop) (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e (r : RowKey) ω H μ j, RowWit (F3g Crec P q) par' γ L e r ω H μ j → K L e →
    ∀ y : coords e → ℝ, ∀ t ≤ jOf (F3g Crec P q).par e, 1 ≤ t →
    QFTyIPC.PtDLt (F3g Crec P q) par' γ L e r y t → QFT2sStepF.OpBelow Crec P q par' γ L e r y t →
      ∀ (τ : TIx L (birthsAt (decH r.1) t))
        (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.aIdx),
        ¬ QRCSD.padBeyond .L e (tB τ) → ¬ QRCSD.padBeyond .R e (tB τ) →
        ¬ (boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QUFinP.KmBg Crec P q 833 0 L e j t) ∪
            QRCov.freeDec (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) e)
          ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).op

/-- **The collar comparison at atom level at the keys with `K`** (`QFT2sStepF.PadBookS` with `KeyBdK` replaced by
`K`; OPEN at `K = KQ`). -/
def PadBookSK (K : ℕ → CD.Key → Prop) (s : QRCSD.Side) (P : DisorderLaw) (q : Par) (par' : I1FRun.Params)
    (γ : ℝ) : Prop :=
  ∀ L e (r : RowKey) ω H μ j, RowWit (F3g Crec P q) par' γ L e r ω H μ j → K L e →
    ∀ y : coords e → ℝ, ∀ t ≤ jOf (F3g Crec P q).par e, 1 ≤ t →
    QFTyIPC.PtDLt (F3g Crec P q) par' γ L e r y t → QFT2sStepF.OpBelow Crec P q par' γ L e r y t →
      ∀ (τ : TIx L (birthsAt (decH r.1) t))
        (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.aIdx),
        QRCSD.padBeyond s e (tB τ) →
        ¬ (boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).IsTable →
        ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).op ≠ 0 →
        QRCSD.PadIn s e (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t)
          ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).book →
        (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.part.phys
            ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).book ⊆
          QRCSD.DomSet s e (QRCLS.wSites (FC.wPassC par' (WT (F3g Crec P q) par' γ ω)
            (runT (F3g Crec P q) par' γ L ω μ H t)) (runT (F3g Crec P q) par' γ L ω μ H t).F (tB τ)) ∪
            QRCSD.ExtSet s e

/-- **THE POINT STRIP OF RECORD (D-F2, final).** Step form at every non-degenerate key. -/
def CollarStripPtSQ (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  PtSK Crec KQ P q par' γ

/-! ### B.1 At `K = KeyBdK` these are the frozen statements of `QFT2sStepF` -/

theorem ptSK_keyBdK {P : DisorderLaw} {q : Par} {par' : I1FRun.Params} {γ : ℝ} :
    PtSK Crec QRCSD.KeyB.KeyBdK P q par' γ ↔ QFT2sStepF.CollarStripPtS Crec P q par' γ := Iff.rfl

theorem padSK_keyBdK {s : QRCSD.Side} {P : DisorderLaw} {q : Par} {par' : I1FRun.Params} {γ : ℝ} :
    PadSK Crec QRCSD.KeyB.KeyBdK s P q par' γ ↔ QFT2sStepF.CollarStripPadS Crec s P q par' γ := Iff.rfl

theorem coreSK_keyBdK {P : DisorderLaw} {q : Par} {par' : I1FRun.Params} {γ : ℝ} :
    CoreSK Crec QRCSD.KeyB.KeyBdK P q par' γ ↔ QFT2sStepF.CollarStripCoreS Crec P q par' γ := Iff.rfl

theorem padBookSK_keyBdK {s : QRCSD.Side} {P : DisorderLaw} {q : Par} {par' : I1FRun.Params} {γ : ℝ} :
    PadBookSK Crec QRCSD.KeyB.KeyBdK s P q par' γ ↔ QFT2sStepF.PadBookS Crec s P q par' γ := Iff.rfl

/-! ### B.2 Monotonicity in the key predicate; geo's and Type I's forms -/

theorem ptSK_mono {K K' : ℕ → CD.Key → Prop} (h : ∀ L e, K' L e → K L e) {P : DisorderLaw} {q : Par}
    {par' : I1FRun.Params} {γ : ℝ} (hs : PtSK Crec K P q par' γ) : PtSK Crec K' P q par' γ :=
  fun L e r ω H μ j hW hk => hs L e r ω H μ j hW (h L e hk)

/-- **geo's form follows from the strip of record.** -/
theorem collarStripPtS_of_SQ {P : DisorderLaw} {q : Par} {par' : I1FRun.Params} {γ : ℝ}
    (hs : CollarStripPtSQ Crec P q par' γ) : QFT2sStepF.CollarStripPtS Crec P q par' γ :=
  ptSK_mono Crec (K := KQ) (K' := QRCSD.KeyB.KeyBdK) (fun _ _ hk => hk.2.1) hs

/-! ### B.3 The combination lemma and the two proved ingredients at any key predicate -/

theorem ptSK_of_parts {K : ℕ → CD.Key → Prop} {P : DisorderLaw} {q : Par} {par' : I1FRun.Params} {γ : ℝ}
    (hC : CoreSK Crec K P q par' γ) (hL : PadSK Crec K .L P q par' γ) (hR : PadSK Crec K .R P q par' γ) :
    PtSK Crec K P q par' γ := by
  intro L e r ω H μ j hW hk y t ht ht1 hy hop τ i hb ha hnt
  exact QRCSD.split3 e (tB τ) (fun h => hL L e r ω H μ j hW hk y t ht ht1 hy hop τ i h hb ha hnt)
    (fun h => hR L e r ω H μ j hW hk y t ht ht1 hy hop τ i h hb ha hnt)
    (fun h1 h2 => hC L e r ω H μ j hW hk y t ht ht1 hy hop τ i h1 h2 hb ha hnt)

open QRCSD QFT2sPadGeoAbs in
/-- **The pad leaf (operator form) from the atom-level comparison, at any key predicate that gives
`lo e + 1 ≤ hi e`.** The proof of `QFT2sPadGeo.padGeo` (which uses `KeyBdK` only through `lo e + 1 ≤ hi e` and
`0 < L`; `L = 0` is trivial) followed by `QFT2sInB.inBookS`. -/
theorem padSK_of_padBook {K : ℕ → CD.Key → Prop} (hK : ∀ L e, K L e → CD.lo e + 1 ≤ CD.hi e)
    {s : QRCSD.Side} {P : DisorderLaw} {q : Par} {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) (hbook : PadBookSK Crec K s P q par' γ) : PadSK Crec K s P q par' γ := by
  intro L e r ω H μ j hW hk y t ht ht1 hy hop τ i hpad hb ha hnt
  by_cases h0 : ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).op = 0
  · rw [h0]; exact QPRLV2.supp_zero' _
  refine QRCSD.supp_mono (QFT2sInB.inBookS Crec hγ L e r ω H μ j hW y t ht hop i hnt) ?_
  have hPad := hbook L e r ω H μ j hW hk y t ht ht1 hy hop τ i hpad hb ha hnt h0
  have hL := QUDRFin.legal_F3g (Crec := Crec) P q hγ
  have hJ : jOf (F3g Crec P q).par e = j := QUSur.jOf_wit hL hW
  have hlh : CD.lo e + 1 ≤ CD.hi e := hK L e hk
  have hL0 : 0 < L := by
    obtain ⟨b, -, -⟩ := asg_site ha hnt
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) b.2
  have hbk : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.part.IsBooking
      ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).book := by
    by_cases hp : ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).IsPos
    · exact QFT2sPadGeo.isBooking_passD_pos hL hW _ y ht i hp
    · exact QFT2sPadGeo.isBooking_passD hL hW hL0 _ y ht i hp
  have hBS : clip L (tB τ) ⊆ clip L (I1VCompose.tS τ) :=
    (QRCSD.clip_sub_wSites _ _ _).trans (QRCLS.wSites_sub_tS hW τ)
  have hSQ := QRCSD.Bundle.histQ hW hlh t _
    (List.get_mem (birthsAt (decH r.1) t) τ.1 : (birthsAt (decH r.1) t).get τ.1 ∈ birthsAt (decH r.1) t)
  have hcell := QFT2sPadGeo.cell_cover hW hlh ((F3g Crec P q).D L) y (by omega) τ
  have key := padGeo_abs i hpad ha hnt hbk hBS hSQ (QRCLS.wSites_sub_tS hW τ)
    (QRCSD.clip_sub_wSites _ _ _) hlh hPad hcell
  intro z hz
  have hz' := key hz
  simp only [Finset.mem_union] at hz' ⊢
  tauto

/-- **The point strip at the keys with `K` from the three open leaves alone.** -/
theorem ptSK_of_three {K : ℕ → CD.Key → Prop} (hK : ∀ L e, K L e → CD.lo e + 1 ≤ CD.hi e)
    {P : DisorderLaw} {q : Par} {par' : I1FRun.Params} {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    (hC : CoreSK Crec K P q par' γ) (hL : PadBookSK Crec K .L P q par' γ)
    (hR : PadBookSK Crec K .R P q par' γ) : PtSK Crec K P q par' γ :=
  ptSK_of_parts Crec hC (padSK_of_padBook Crec hK hγ hL) (padSK_of_padBook Crec hK hγ hR)

/-- **The point strip of record from its three open leaves.** -/
theorem collarStripPtSQ_of_three {P : DisorderLaw} {q : Par} {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) (hC : CoreSK Crec KQ P q par' γ)
    (hL : PadBookSK Crec KQ .L P q par' γ) (hR : PadBookSK Crec KQ .R P q par' γ) :
    CollarStripPtSQ Crec P q par' γ :=
  ptSK_of_three Crec (fun _ _ h => h) hγ hC hL hR

end B

end QFT2sAuditR2
