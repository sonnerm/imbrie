import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.QPBXTCCert
import imbrie.QPBXTerms
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Code
import imbrie.QPT2Cover
import imbrie.QRM12ZL
import imbrie.QXFinal3

/-! # QRCSP · the collar-strip leaf, narrowed (`CollarStripPtD`)

Log: `QR_CSP_log.md`. New file; nothing existing edited.

`QRM12ZL.CollarStripPt` (the strip shared by Type I and the M12 zone bundle) quantifies over every point that passes
`BirthTestsIn`. The advisor (`QR_ADVISOR.md` §3) asked to add back the two clauses `D_c` supplies anyway. Here:

* `PtD`: the point condition of the narrowed leaf: unit blocks on the in-volume part of the collared box
  (`0 ≤ z`, `z ∈ CD.box e`), hard on the row key's mask (`r.2.1`), and `BirthTestsIn`. It is RL's `Dr` with the mask
  clause weakened from `↔` to `→` and the unit clause restricted to `0 ≤ z` (both weakenings are what `D_c` gives).
* **`CollarStripPtD`**: `CollarStripPt` with `BirthTestsIn` replaced by `PtD`.
* **`collarStripLeg_of_ptD`** (Type I's leaf, through `Dr'' ⊆ PtD`),
  **`locRunHyp_ptD`** (`QRM12ZL.locRunHyp_pt` with the new leaf), `ptD_of_dom` (the M12 point at a
  record class satisfies `PtD` for the canonical row key), **`fields_recC_F3gD`** (`QRM12ZL.fields_recC_F3g` with
  the new leaf, same remaining hypotheses).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRCSP

open ImbrieModel PX.RS I1OpRun I1OpStep I1WRun QPRun QPT1Def QPT1Price QPRLT1 QXFinal3

variable {L : ℕ}

/-! ## 1. The point condition and the narrowed leaf -/

/-- **The point condition of the narrowed strip** at the local run of the row key `r` at `y`: unit blocks at the
in-volume sites of the collared box, hard on the key's mask in `Q`, and the birth tests inside `Q`. -/
def PtD (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (y : coords e → ℝ) :
    Prop :=
  (∀ z ∈ CD.box e, 0 ≤ z → QPCyl.BlockUnit (ofBox e y) z) ∧
    (∀ z ∈ resBox e, z ∈ r.2.1 → (F.n γ).τ0 ≤ |transverse (ofBox e y) z|) ∧
    BirthTestsIn F par' γ L (ofBox e y) (maskL e r) (decH r.1) e

section Strip
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **OPEN. The narrowed collar strip** (`QRM12ZL.CollarStripPt` at points with `PtD`): at every clock
`1 ≤ t ≤ jOf`, every row witness, every point with `PtD`, a local non-table atom assigned to a collar birth `τ`
(box leaving `Q`) acts inside `clip S_τ ∪ KmB t ∪ freeDec`. -/
def CollarStripPtD (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e (r : RowKey) ω H μ j, RowWit (F3g Crec P q) par' γ L e r ω H μ j →
    ∀ y : coords e → ℝ, PtD (F3g Crec P q) par' γ L e r y →
    ∀ t ≤ jOf (F3g Crec P q).par e, 1 ≤ t →
      ∀ (τ : TIx L (birthsAt (decH r.1) t))
        (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.aIdx),
        ¬ (boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QUFinP.KmBg Crec P q 833 0 L e j t) ∪
            QRCov.freeDec (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) e)
          ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).op

/-- RL's `Dr` lies in `PtD`. -/
theorem ptD_of_dr {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {y : coords e → ℝ}
    (hy : y ∈ Dr F par' γ L e r) : PtD F par' γ L e r y := by
  exact ⟨fun z hz _ => hy.1 z hz, fun z hzQ hz => (hy.2.1 z hzQ).1 hz, hy.2.2⟩

/-- **The narrowed strip implies Type I's strip leaf** (`Dr'' ⊆ Dr ⊆ PtD`). -/
theorem collarStripLeg_of_ptD {P : DisorderLaw} {q : Par} {par' : I1FRun.Params} {γ : ℝ}
    (h : CollarStripPtD Crec P q par' γ) : QRCL.CollarStripLeg Crec P q par' γ :=
  fun L e _ r _ ω H μ j hW y hy t ht ht1 τ i hb hi hnt =>
    h L e r.1 ω H μ j hW y (ptD_of_dr hy.1) t ht ht1 τ i hb hi hnt

end Strip

/-! ## 2. `LocRunHyp` of the local run at a point with `PtD` -/

section Joint
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}

/-- **Stage 6 at one clock at a point with `PtD`** (`QRM12ZL.opInLoc_at_pt` with the narrowed leaf). -/
theorem opInLoc_at_ptD (hγ : (F3g Crec P q).InRange γ) (hs : CollarStripPtD Crec P q par' γ) {L : ℕ}
    {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) (hQ : CD.lo e + 1 ≤ CD.hi e) {y : coords e → ℝ}
    (hy : PtD (F3g Crec P q) par' γ L e r y) {t : ℕ} (ht : t ≤ jOf (F3g Crec P q).par e)
    (he : QRCLP.EdgeReadsAt (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) :
    QUSur.OpInLoc (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t := by
  rcases Nat.eq_zero_or_pos L with rfl | hL0
  · intro τ i _ _ j hj
    exact j.elim0
  have hJ : jOf (F3g Crec P q).par e = j := QUSur.jOf_wit (QUDRFin.legal_F3g P q hγ) hW
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · have hC : QUSw.Chain0 (F3g Crec P q) par' γ L e ω μ H :=
      QRCol0.chain0_of _ par' γ L e ω μ H (by show 2 ≤ QPConstEx.aT 1; decide) (QRCC0.a12_F3g P q γ ω)
    exact QRCC0.opInLoc0_F3g_of_chain P q hγ hW hQ hC ((F3g Crec P q).D L) y
  have hz := QRM12ZL.opInLoc_zone_tests P q hγ hW hL0 (cp := 833) (r0 := 0) le_rfl (by norm_num)
    (by norm_num) hy.2.2 (k := t) (by omega)
  intro τ i hi hnt
  by_cases hb : (boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆
      resBox e
  · refine hz.2 τ ?_ i hi
    have := QUFinP.hSm_Bg (Crec := Crec) P q γ (cp := 833) (r0 := 0) (by norm_num) (by norm_num) L e j
      (ofBox e y) t (I1VCompose.tS τ) hb
    rw [hJ] at *
    exact this
  · have h1 := (he i hnt).mono
      (Finset.subset_union_right (s₁ := clip L (I1VCompose.tS τ) ∪ QUFinP.KmBg Crec P q 833 0 L e j t))
    have hfar := QRCov.supp_of_compl h1 (hs L e r ω H μ j hW y hy t ht ht1 τ i hb hi hnt)
    exact QRCov.supp_of_compl (hz.1 τ i hi) hfar

/-- **`QUGCdRun.LocRunHyp` of the local run at a point with `PtD`** (any row witness, rule `F.D L`), from
`CompPrimFlipS` and the narrowed strip (`QRM12ZL.locRunHyp_pt` with `CollarStripPtD`). -/
theorem locRunHyp_ptD (hγ : (F3g Crec P q).InRange γ) (hP : QRCLP.CompPrimFlipS)
    (hs : CollarStripPtD Crec P q par' γ) {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
    {μ : ℤ → Bool} {j : ℕ} (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) (hQ : CD.lo e + 1 ≤ CD.hi e)
    {y : coords e → ℝ} (hy : PtD (F3g Crec P q) par' γ L e r y) :
    QUGCdRun.LocRunHyp (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y :=
  (QRCLP.joint_local (QUDRFin.legal_F3g P q hγ) (QUSur.hCA_F3g (Crec := Crec) P q γ) hP hW
    ((F3g Crec P q).D L) y fun _ ht he => opInLoc_at_ptD P q par' hγ hs hW hQ hy ht.le he).1

end Joint

/-! ## 3. The M12 point satisfies `PtD` -/

section Canon
open QPT2Cat QPT2Cover QPT2Code QPBXTCCert QPBXT
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`D_c` gives `PtD`** for every row key whose local mask is the class mask (unit on `Q` from `D_c`, the block
`(0, 1, 0)` at the in-volume site of `box e ∖ QuC e`; hard on the mask from `D_c`), given the gap tests. -/
theorem ptD_of_dom {T : T2Par} {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {c : T2Class}
    {r : RowKey} (hm : maskFn (Qu e) c = maskL e r) {x : crd (QuC e) → ℝ}
    (hD : ofSample (QuC e) x ∈ Dom T F γ L (Qu e) c)
    (hx : BirthTestsIn F par' γ L (ofSample (QuC e) x) (maskL e r) (decH r.1) e) :
    PtD F par' γ L e r (QPMR2.extB e x) := by
  rw [PtD, QPMR2.ofBox_extB]
  refine ⟨fun z hz hz0 => ?_, fun z hzQ hz => ?_, hx⟩
  · by_cases hq : z ∈ Qu e
    · exact hD.1 z hq
    · have hC : z ∉ QuC e := by
        unfold QuC
        split_ifs with h
        · exfalso
          apply hq
          simp only [CD.box, Finset.mem_Icc] at hz
          simp only [Qu, Finset.mem_Icc]
          omega
        · exact hq
      simp [QPCyl.BlockUnit, ofSample, hC, field, transverse, bond]
  · have h1 : maskFn (Qu e) c z = true := by
      rw [hm]
      unfold maskL
      simp [hz]
    have hzc : z ∈ c.mask := by
      unfold maskFn at h1
      have hzQ' : z ∈ Qu e := hzQ
      simpa [hzQ'] using h1
    exact hD.2.1 z hzc hzQ

/-- **`LocRunHypG` of the Type II row at a record class** (`QRM12ZL.locRunHypG_recC_F3g` with the narrowed leaf), at
every point of `D_c^{gap}` passing `ClsTestsIn`. -/
theorem locRunHypG_recC_F3gD (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) (hP : QRCLP.CompPrimFlipS)
    (hs : CollarStripPtD Crec P q (T3g Crec P q).fp γ) {L : ℕ} {ω : Disorder} (hu : AJGood.UnitBox ω) {j : ℕ}
    (i : (St (F3g Crec P q) γ ω L j).ord.idx) (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool)
    (τ : QPBXTC.CLEx L) (h : KRow) (ht : h.t ≤ j) {x : crd (QuC (key (F3g Crec P q) γ ω L j i)) → ℝ}
    (hxD : x ∈ QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ))
    (hx : QRM12ZL.ClsTestsIn (F3g Crec P q) (T3g Crec P q).fp γ L ω j (key (F3g Crec P q) γ ω L j i) x) :
    QRD7.LocRunHypG (QPFRow.rowII (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
      (recC (F3g Crec P q) γ L ω j i pv keep τ) h) x := by
  have hcd := QRM12ZL.locData_recC (F3g Crec P q) γ L ω j i pv keep τ
  have hleg := QUDRFin.legal_F3g P q hγ
  have hτ : 0 < (F3g Crec P q).bp.τ0 := QPConstEx.τT_pos P.densityBound
  have hQ := QRCC0.key_lo_le (F := F3g Crec P q) (γ := γ) (ω := ω) (L := L) (j := j) i
  have hW := QPD4.rowWit_canon (par' := (T3g Crec P q).fp) hleg hτ (T3g Crec P q).fp.ϑ_one (L := L) hu j
    (e := key (F3g Crec P q) γ ω L j i) (j := j) rfl ∅ ∅
  have hJ : jOf (F3g Crec P q).par (key (F3g Crec P q) γ ω L j i) = j := QUSur.jOf_wit hleg hW
  have hm := QRCC0.maskFn_eq_maskL hcd
    (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)) rfl
  have hy := ptD_of_dom (par' := (T3g Crec P q).fp) hm hxD.1 hx
  have hl := locRunHyp_ptD P q (T3g Crec P q).fp hγ hP hs hW hQ hy
  refine QRM12ZL.locRunHypG_of_local h hm.symm (fun k hk => ?_) (by rw [hJ]; exact ht) hl
  have h1 := decH_of_rowWit hW
  rw [hcd.1, h1]
  unfold locHist
  exact (QRM12ZL.birthsAt_restrict_le hQ _ (hk.trans ht)).symm

end Canon

/-! ## 4. The three `RowData` fields at the record classes, with the narrowed leaf -/

section Fields
open QPT2Cat QPT2Cover QPBXTCCert QPBXT
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`QRM12ZL.fields_recC_F3g` with `CollarStripPtD`** in place of `CollarStripPt`; every other hypothesis
unchanged. -/
theorem fields_recC_F3gD (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) (hP : QRCLP.CompPrimFlipS)
    (hs : CollarStripPtD Crec P q (T3g Crec P q).fp γ) {L : ℕ} {ω : Disorder} (hu : AJGood.UnitBox ω) {j : ℕ}
    (i : (St (F3g Crec P q) γ ω L j).ord.idx) (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool)
    (τ : QPBXTC.CLEx L) (h : KRow) (ht : h.t ≤ j) (h0 : h.t ≠ 0) (Tt : QUGCaRoot.Bix → Prop)
    {Pr : (crd (QuC (key (F3g Crec P q) γ ω L j i)) → ℝ) → (crd (QuC (key (F3g Crec P q) γ ω L j i)) → ℝ) → Prop}
    (hPd : ∀ x y, Pr x y →
      x ∈ QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
          (recC (F3g Crec P q) γ L ω j i pv keep τ) ∧
      y ∈ QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
          (recC (F3g Crec P q) γ L ω j i pv keep τ))
    (hz : QRM12Z.ZoneCtxGOn (QPFRow.rowII (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ) h)
      (QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ)))
    (hx : ∀ x ∈ QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ),
      QRM12ZL.ClsTestsIn (F3g Crec P q) (T3g Crec P q).fp γ L ω j (key (F3g Crec P q) γ ω L j i) x) :
    QPFRowRad.GaugeGR (QRRA.routeAC (QRM12Z.rowT (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ) h Tt))
      (QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ)) Pr ∧
    (∀ x ∈ QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ),
      ∀ b ∈ QPFRow.IxG (QRRA.routeAC (QRM12Z.rowT (T3g Crec P q) (F3g Crec P q) γ L
          (key (F3g Crec P q) γ ω L j i) (recC (F3g Crec P q) γ L ω j i pv keep τ) h Tt)),
        QPFRowGen.SlicesOnGuardG (QRM12Z.rowT (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
          (recC (F3g Crec P q) γ L ω j i pv keep τ) h Tt) x b) ∧
    (∀ x ∈ QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ),
      ∀ k < (QRM12Z.rowT (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
          (recC (F3g Crec P q) γ L ω j i pv keep τ) h Tt).clock,
        QRD7.TabCanonG (QRM12Z.rowT (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
          (recC (F3g Crec P q) γ L ω j i pv keep τ) h Tt)
          (QUO2aRun.modeOf (QRM12Z.rowT (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
            (recC (F3g Crec P q) γ L ω j i pv keep τ) h Tt).tst) x k) := by
  have hloc := fun x hxD => locRunHypG_recC_F3gD P q hγ hP hs hu i pv keep τ h ht hxD (hx x hxD)
  exact ⟨QRM12Z.gaugeGR_rowT rfl rfl h h0 Tt hPd hz hloc, QRM12Z.ctxTc_rowT rfl h Tt hz hloc⟩

end Fields

end QRCSP
