import imbrie.QRColP
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QXFinal3
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPRLT2

/-! # QRCC0 · `ClsCollar0`: the collar operator clause at clock 0 on the class states

Round of 2026-12-09, item `QRCC0`. Log: `QR_CC0_log.md`.

At clock `0` the class states are the local states of a row witness, read at a different name:
* the class sample `ext (QuC e) ω` is `ofBox e x'` for `x' = sample (coords e) (ext (QuC e) ω)`
  (`ofBox_sample_ext`);
* the class mask `maskFn (Qu e) c` is the local mask `maskL e r` of the canonical row of the actual run
  (`maskFn_eq_maskL`, from `LocData`);
* the clock-0 births of `c.hist` and of the canonical local history `decH r.1` are the same list
  (`birthsAt_cls_eq`);
* the pass at clock 0 reads neither the history nor the filter (`runF` at `0` is the start).
So `QRCol0.opInLoc0_F3_of_chain`-style input (`QUSw.opInLoc0_F3_of_chain`, `QUSw.opInForm0_F3_of_chain`) at the
canonical row witness of the actual run (`QPD4.rowWit_canon`) gives both halves of `ClsCollar0`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRCC0

open MBL ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1OpRun I1WRun PX.FC PX.FH PX.GF QPRun QPT1Def QPT1Price
  QPRLT1 QXFinal3 QPT2Cat QPT2Cover QPT2Code QPRLT2

/-! ## 1. The class sample is a local sample -/

/-- **The class sample is `ofBox e x'`** with `x'` its own box coordinates. -/
theorem ofBox_sample_ext (e : CD.Key) (ω : Disorder) :
    ofBox e (QPT2Moment.sample (coords e) (ext (QuC e) ω)) = ext (QuC e) ω := by
  have h1 : ofBox e (QPT2Moment.sample (coords e) (ext (QuC e) ω)) = ext (CD.box e) (ext (QuC e) ω) := rfl
  rw [h1, ext_apply (CD.box e) (ext (QuC e) ω), ext_apply (QuC e) ω]
  have hsub := QuC_subset_box e
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext x <;> by_cases hx : x ∈ CD.box e <;> by_cases hy : x ∈ QuC e <;>
    simp [hx, hy] <;> exact absurd (hsub hy) hx

/-! ## 2. The class mask is the canonical local mask -/

/-- `resBox e = Qu e`. -/
theorem resBox_eq_Qu (e : CD.Key) : resBox e = Qu e := rfl

/-- **The class mask is the local mask of the canonical row** (actual local data). -/
theorem maskFn_eq_maskL {F : RuleFam} {γ : ℝ} {L : ℕ} {ω : Disorder} {j : ℕ} {e : CD.Key} {c : T2Class}
    (hc : LocData F γ L ω j e c) (r : RowKey) (hr : r.2.1 = maskQ e (SB.mask (F.n γ) ω)) :
    maskFn (Qu e) c = maskL e r := by
  funext y
  unfold maskFn maskL
  rw [decide_eq_decide, hr, resBox_eq_Qu]
  by_cases hq : y ∈ Qu e
  · have h1 := QULg.mem_mask_iff hc (x := y)
    simp only [maskQ, resBox_eq_Qu, Finset.mem_filter, hq, true_and, not_true_eq_false, or_false]
    rw [h1]
    simp [hq, SB.mask, Birth.Stage.hardMask]
  · simp [hq]

/-! ## 3. The clock-0 births of the class history and of the canonical local history -/

theorem QIv_eq_Qiv {e : CD.Key} (h : CD.lo e + 1 ≤ CD.hi e) : QIv e = Qiv e := by
  unfold QIv Qiv
  congr 1 <;> omega

/-- **The clock-0 births of the class history are those of the local history of the canonical row** (any
history `H`, `j`; the class history is `H` restricted to `Q`, the local one is `H` restricted to `Q` and cut
before `j + 1`). -/
theorem birthsAt_restrict_eq {e : CD.Key} (h : CD.lo e + 1 ≤ CD.hi e) (H : I1Hist.Hist) (j : ℕ) :
    birthsAt (PX.FH.Hist.restrict (QIv e) H) 0 = birthsAt ((H.restrict (Qiv e)).before (j + 1)) 0 := by
  rw [QIv_eq_Qiv h]
  unfold birthsAt I1Hist.Hist.restrict PX.FH.Hist.before PX.FH.Hist.restrict
  rw [List.filter_filter, List.filter_filter, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro β _
  by_cases hk : β.k = 0
  · simp [hk]
  · simp [hk]

/-! ## 4. The clock-0 class states are local states -/

theorem tix_transport {L : ℕ} {bs bs' : List (PP.Iv × PP.Iv × PP.Iv)} (h : bs = bs') (τ : TIx L bs) :
    ∃ τ' : TIx L bs', tB τ' = tB τ ∧ I1VCompose.tS τ' = I1VCompose.tS τ := by
  subst h
  exact ⟨τ, rfl, rfl⟩

/-- **The first half of `ClsCollar0` from the local clause** (any sample `ω' = ofBox e x`, mask `μ' = maskL e r`,
any history with the local clock-0 births, any filter: the pass at clock `0` reads none of them). -/
theorem halfC_of_loc (P : DisorderLaw) (q : Par) {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}
    (x : coords e → ℝ) (ω' : Disorder) (μ' : ℤ → Bool) (H' : I1Hist.Hist)
    (fl : ℕ → GState L → GState L) (hx : ofBox e x = ω') (hm : maskL e r = μ')
    (hh : birthsAt H' 0 = birthsAt (decH r.1) 0)
    (h : QUSur.OpInLoc F (T3 P q).fp γ L e r (F.D L) x 0) :
    ∀ τ : TIx L (birthsAt H' 0),
      ∀ a : (wPassC (T3 P q).fp (wpar (T3 P q) F γ ω') (QPS6eIv.R2F (T3 P q) F γ L ω' μ' H' fl 0)).st.aIdx,
        AsgAtom (wPassC (T3 P q).fp (wpar (T3 P q) F γ ω') (QPS6eIv.R2F (T3 P q) F γ L ω' μ' H' fl 0))
          (tB τ) a →
        ¬ ((wPassC (T3 P q).fp (wpar (T3 P q) F γ ω') (QPS6eIv.R2F (T3 P q) F γ L ω' μ' H' fl 0)).st.atom
          a).IsTable →
        MFI.SupportedOn (clip L (I1VCompose.tS τ))
          ((wPassC (T3 P q).fp (wpar (T3 P q) F γ ω') (QPS6eIv.R2F (T3 P q) F γ L ω' μ' H' fl 0)).st.atom
            a).op := by
  subst hx hm
  intro τ a ha hnt
  obtain ⟨τ', hB, hS⟩ := tix_transport hh τ
  have h1 := h τ' a (by rw [hB]; exact ha) hnt
  rw [hS] at h1
  exact h1

/-- **The second half of `ClsCollar0` from the formal local clause.** -/
theorem halfF_of_loc (P : DisorderLaw) (q : Par) {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}
    (x : coords e → ℝ) (ω' : Disorder) (μ' : ℤ → Bool) (H' : I1Hist.Hist)
    (hx : ofBox e x = ω') (hm : maskL e r = μ') (hh : birthsAt H' 0 = birthsAt (decH r.1) 0)
    (h : QUSur.OpInForm F (T3 P q).fp γ L e r (F.D L) x 0) :
    ∀ τ : TIx L (birthsAt H' 0),
      ∀ a : (I1JPass.gpassF (wpar (T3 P q) F γ ω').P (QULt.Z2 (T3 P q) F γ L ω' μ' H' 0)).st.aIdx,
        AsgAtom (I1JPass.gpassF (wpar (T3 P q) F γ ω').P (QULt.Z2 (T3 P q) F γ L ω' μ' H' 0)) (tB τ) a →
        ¬ ((I1JPass.gpassF (wpar (T3 P q) F γ ω').P (QULt.Z2 (T3 P q) F γ L ω' μ' H' 0)).st.atom
          a).IsTable →
        MFI.SupportedOn (clip L (I1VCompose.tS τ))
          ((I1JPass.gpassF (wpar (T3 P q) F γ ω').P (QULt.Z2 (T3 P q) F γ L ω' μ' H' 0)).st.atom a).op := by
  subst hx hm
  intro τ a ha hnt
  obtain ⟨τ', hB, hS⟩ := tix_transport hh τ
  have h1 := h τ' a (by rw [hB]; exact ha) hnt
  rw [hS] at h1
  exact h1

/-! ## 5. `ClsCollar0` at `F3` -/

/-- A key of an actual principal has `lo e + 1 ≤ hi e` (its box `Q_g` is an interval). -/
theorem key_lo_le {F : RuleFam} {γ : ℝ} {ω : Disorder} {L j : ℕ} (i : (St F γ ω L j).ord.idx) :
    CD.lo (key F γ ω L j i) + 1 ≤ CD.hi (key F γ ω L j i) := by
  have h : ∀ I : Birth.Geometry.Ival, I.lo ≤ I.hi := fun I => by
    show I.lo ≤ I.lo + (I.span : ℤ)
    omega
  have h := h (boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (St F γ ω L j) i)
  show (boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (St F γ ω L j) i).lo - 1 + 1 ≤
    (boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (St F γ ω L j) i).hi
  omega

/-- **`ClsCollar0` at `F3`**: the collar operator clause at the class clock `0` on both class states, for
`γ` in range, with no further hypothesis. -/
theorem clsCollar0_F3 (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) (r0 cp : ℕ) :
    QRColP.ClsCollar0 (T3 P q) (F3 P q) γ r0 cp := by
  intro L ω j i t hj hf c hcd
  have hleg := QUDRFin.legal_F3 P q hγ
  have hτ : 0 < (F3 P q).bp.τ0 := QPConstEx.τT_pos P.densityBound
  have hQ := key_lo_le (F := F3 P q) (γ := γ) (ω := ω) (L := L) (j := j) i
  have hW := QPD4.rowWit_canon (par' := (T3 P q).fp) hleg hτ (T3 P q).fp.ϑ_one (L := L) hf.1 j
    (e := key (F3 P q) γ ω L j i) (j := j) rfl ∅ ∅
  have hx := ofBox_sample_ext (key (F3 P q) γ ω L j i) ω
  have hm := maskFn_eq_maskL hcd (QPT1PriceCount.locKey (Qiv (key (F3 P q) γ ω L j i)) (j + 1)
      (QPD4.hR (F3 P q) γ ω L j), maskQ (key (F3 P q) γ ω L j i) (SB.mask ((F3 P q).n γ) ω), ∅, ∅) rfl
  have hh : birthsAt c.hist 0 = birthsAt (decH (QPT1PriceCount.locKey (Qiv (key (F3 P q) γ ω L j i)) (j + 1)
      (QPD4.hR (F3 P q) γ ω L j))) 0 := by
    have h1 := decH_of_rowWit hW
    rw [hcd.1]
    unfold locHist
    exact (birthsAt_restrict_eq hQ _ j).trans (by rw [← h1])
  have hC := QRCol0.chain0_F3 P q (T3 P q).fp γ L (key (F3 P q) γ ω L j i) ω
    (SB.mask ((F3 P q).n γ) ω) (QPD4.hR (F3 P q) γ ω L j)
  refine ⟨fun τ _ a ha hnt => ?_, fun τ _ a ha hnt => ?_⟩
  · exact halfC_of_loc P q (QPT2Moment.sample (coords (key (F3 P q) γ ω L j i))
      (ext (QuC (key (F3 P q) γ ω L j i)) ω)) _ _ _ _ hx hm.symm hh
      (QUSw.opInLoc0_F3_of_chain P q hγ hW hQ hC ((F3 P q).D L) _) τ a ha hnt
  · exact halfF_of_loc P q (QPT2Moment.sample (coords (key (F3 P q) γ ω L j i))
      (ext (QuC (key (F3 P q) γ ω L j i)) ω)) _ _ _ hx hm.symm hh
      (QUSw.opInForm0_F3_of_chain P q hγ hW hQ hC ((F3 P q).D L) _) τ a ha hnt

/-- **D3's `ClsStepF` at `F3`** from the class zone bundle and the clocks-`≥ 1` part of the collar clause
(`QRColP.clsStepF_F3_of_split` with `ClsCollar0` discharged). -/
theorem clsStepF_F3' (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    (hcp : 762 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) (hz : QRD3.ClsZone (T3 P q) (F3 P q) γ r0 cp)
    (hp : QRColP.ClsCollarPos (T3 P q) (F3 P q) γ r0 cp) :
    QPS6eIv.ClsStepF (T3 P q) (F3 P q) γ r0 cp :=
  QRColP.clsStepF_F3_of_split P q hγ hcp hcp' hr0 hz (clsCollar0_F3 P q hγ r0 cp) hp

end QRCC0

/-! ## Generic siblings at F3g Crec -/

namespace QRCC0

open MBL ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1OpRun I1WRun PX.FC PX.FH QPRun QPT1Def QPT1Price
  QPRLT1 QXFinal3 QPT2Cat QPT2Cover QPT2Code QPRLT2

section QRD3g
set_option linter.unusedSectionVars false
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

omit [QRPC.Adm Crec] in
/-- `a_1 = 40 < 72 = a_2` at `F3g Crec` (local copy of `QRCL.a12_F3g`). -/
theorem a12_F3g (P : DisorderLaw) (q : Par) (γ : ℝ) (ω : Disorder) :
    ((F3g Crec P q).Pr γ ω).a 1 < ((F3g Crec P q).Pr γ ω).a 2 := by
  show QPConstEx.aT 1 < QPConstEx.aT 2
  decide

/-- The clock-0 clause on the local completed run at `F3g Crec` (sibling of `QUSw.opInLoc0_F3_of_chain`). -/
theorem opInLoc0_F3g_of_chain (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {L : ℕ}
    (hγ : (F3g Crec P q).InRange γ) {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
    {μ : ℤ → Bool} {j : ℕ} (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) (hQ : CD.lo e + 1 ≤ CD.hi e)
    (hC : QUSw.Chain0 (F3g Crec P q) par' γ L e ω μ H) (D : Diag L) (x : coords e → ℝ) :
    QUSur.OpInLoc (F3g Crec P q) par' γ L e r D x 0 :=
  QUSup.opInLoc0_of_cover hW D x (QUSw.cover0_of (QUDRFin.legal_F3g P q hγ) hW hQ hC x)
    (a12_F3g P q γ (ofBox e x)).le

/-- The formal twin (sibling of `QUSw.opInForm0_F3_of_chain`). -/
theorem opInForm0_F3g_of_chain (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {L : ℕ}
    (hγ : (F3g Crec P q).InRange γ) {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
    {μ : ℤ → Bool} {j : ℕ} (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) (hQ : CD.lo e + 1 ≤ CD.hi e)
    (hC : QUSw.Chain0 (F3g Crec P q) par' γ L e ω μ H) (D : Diag L) (x : coords e → ℝ) :
    QUSur.OpInForm (F3g Crec P q) par' γ L e r D x 0 :=
  QUSup.opInForm0_of_cover hW D x (QUSw.cover0_of (QUDRFin.legal_F3g P q hγ) hW hQ hC x)
    (a12_F3g P q γ (ofBox e x)).le

/-- **The first half of `ClsCollar0` from the local clause** (any sample `ω' = ofBox e x`, mask `μ' = maskL e r`,
any history with the local clock-0 births, any filter: the pass at clock `0` reads none of them). -/
theorem halfC_of_locg (P : DisorderLaw) (q : Par) {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}
    (x : coords e → ℝ) (ω' : Disorder) (μ' : ℤ → Bool) (H' : I1Hist.Hist)
    (fl : ℕ → GState L → GState L) (hx : ofBox e x = ω') (hm : maskL e r = μ')
    (hh : birthsAt H' 0 = birthsAt (decH r.1) 0)
    (h : QUSur.OpInLoc F (T3g Crec P q).fp γ L e r (F.D L) x 0) :
    ∀ τ : TIx L (birthsAt H' 0),
      ∀ a : (wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) F γ ω') (QPS6eIv.R2F (T3g Crec P q) F γ L ω' μ' H' fl 0)).st.aIdx,
        AsgAtom (wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) F γ ω') (QPS6eIv.R2F (T3g Crec P q) F γ L ω' μ' H' fl 0))
          (tB τ) a →
        ¬ ((wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) F γ ω') (QPS6eIv.R2F (T3g Crec P q) F γ L ω' μ' H' fl 0)).st.atom
          a).IsTable →
        MFI.SupportedOn (clip L (I1VCompose.tS τ))
          ((wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) F γ ω') (QPS6eIv.R2F (T3g Crec P q) F γ L ω' μ' H' fl 0)).st.atom
            a).op := by
  subst hx hm
  intro τ a ha hnt
  obtain ⟨τ', hB, hS⟩ := tix_transport hh τ
  have h1 := h τ' a (by rw [hB]; exact ha) hnt
  rw [hS] at h1
  exact h1

/-- **The second half of `ClsCollar0` from the formal local clause.** -/
theorem halfF_of_locg (P : DisorderLaw) (q : Par) {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}
    (x : coords e → ℝ) (ω' : Disorder) (μ' : ℤ → Bool) (H' : I1Hist.Hist)
    (hx : ofBox e x = ω') (hm : maskL e r = μ') (hh : birthsAt H' 0 = birthsAt (decH r.1) 0)
    (h : QUSur.OpInForm F (T3g Crec P q).fp γ L e r (F.D L) x 0) :
    ∀ τ : TIx L (birthsAt H' 0),
      ∀ a : (I1JPass.gpassF (wpar (T3g Crec P q) F γ ω').P (QULt.Z2 (T3g Crec P q) F γ L ω' μ' H' 0)).st.aIdx,
        AsgAtom (I1JPass.gpassF (wpar (T3g Crec P q) F γ ω').P (QULt.Z2 (T3g Crec P q) F γ L ω' μ' H' 0)) (tB τ) a →
        ¬ ((I1JPass.gpassF (wpar (T3g Crec P q) F γ ω').P (QULt.Z2 (T3g Crec P q) F γ L ω' μ' H' 0)).st.atom
          a).IsTable →
        MFI.SupportedOn (clip L (I1VCompose.tS τ))
          ((I1JPass.gpassF (wpar (T3g Crec P q) F γ ω').P (QULt.Z2 (T3g Crec P q) F γ L ω' μ' H' 0)).st.atom a).op := by
  subst hx hm
  intro τ a ha hnt
  obtain ⟨τ', hB, hS⟩ := tix_transport hh τ
  have h1 := h τ' a (by rw [hB]; exact ha) hnt
  rw [hS] at h1
  exact h1

/-- **`ClsCollar0` at `F3g Crec`**: the collar operator clause at the class clock `0` on both class states, for
`γ` in range, with no further hypothesis. -/
theorem clsCollar0_F3g (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) (r0 cp : ℕ) :
    QRColP.ClsCollar0 (T3g Crec P q) (F3g Crec P q) γ r0 cp := by
  intro L ω j i t hj hf c hcd
  have hleg := QUDRFin.legal_F3g P q hγ
  have hτ : 0 < (F3g Crec P q).bp.τ0 := QPConstEx.τT_pos P.densityBound
  have hQ := key_lo_le (F := F3g Crec P q) (γ := γ) (ω := ω) (L := L) (j := j) i
  have hW := QPD4.rowWit_canon (par' := (T3g Crec P q).fp) hleg hτ (T3g Crec P q).fp.ϑ_one (L := L) hf.1 j
    (e := key (F3g Crec P q) γ ω L j i) (j := j) rfl ∅ ∅
  have hx := ofBox_sample_ext (key (F3g Crec P q) γ ω L j i) ω
  have hm := maskFn_eq_maskL hcd (QPT1PriceCount.locKey (Qiv (key (F3g Crec P q) γ ω L j i)) (j + 1)
      (QPD4.hR (F3g Crec P q) γ ω L j), maskQ (key (F3g Crec P q) γ ω L j i) (SB.mask ((F3g Crec P q).n γ) ω), ∅, ∅) rfl
  have hh : birthsAt c.hist 0 = birthsAt (decH (QPT1PriceCount.locKey (Qiv (key (F3g Crec P q) γ ω L j i)) (j + 1)
      (QPD4.hR (F3g Crec P q) γ ω L j))) 0 := by
    have h1 := decH_of_rowWit hW
    rw [hcd.1]
    unfold locHist
    exact (birthsAt_restrict_eq hQ _ j).trans (by rw [← h1])
  have hC := QRCol0.chain0_of _ (T3g Crec P q).fp γ L (key (F3g Crec P q) γ ω L j i) ω
    (SB.mask ((F3g Crec P q).n γ) ω) (QPD4.hR (F3g Crec P q) γ ω L j)
    (by show 2 ≤ QPConstEx.aT 1; decide) (a12_F3g (Crec := Crec) P q γ ω)
  refine ⟨fun τ _ a ha hnt => ?_, fun τ _ a ha hnt => ?_⟩
  · exact halfC_of_locg P q (QPT2Moment.sample (coords (key (F3g Crec P q) γ ω L j i))
      (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)) _ _ _ _ hx hm.symm hh
      (opInLoc0_F3g_of_chain P q hγ hW hQ hC ((F3g Crec P q).D L) _) τ a ha hnt
  · exact halfF_of_locg P q (QPT2Moment.sample (coords (key (F3g Crec P q) γ ω L j i))
      (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)) _ _ _ hx hm.symm hh
      (opInForm0_F3g_of_chain P q hγ hW hQ hC ((F3g Crec P q).D L) _) τ a ha hnt

/-- **D3's `ClsStepF` at `F3g Crec`** from the class zone bundle and the clocks-`≥ 1` part of the collar clause
(`ClsCollar0` discharged). -/
theorem clsStepF_F3g' (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ}
    (hcp : 762 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (hz : QRD3.ClsZone (T3g Crec P q) (F3g Crec P q) γ r0 cp)
    (hp : QRColP.ClsCollarPos (T3g Crec P q) (F3g Crec P q) γ r0 cp) :
    QPS6eIv.ClsStepF (T3g Crec P q) (F3g Crec P q) γ r0 cp :=
  QRD3.clsStepF_F3g P q hγ hcp hcp' hr0 hz
    (QRColP.clsCollar_of_split (clsCollar0_F3g P q hγ r0 cp) hp)

end QRD3g

end QRCC0
