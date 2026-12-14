import imbrie.QRCLP
import imbrie.QRM12Z
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QUZfDefs
import imbrie.QXFinal3
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPRLT2
import imbrie.QPBXTCCert
import imbrie.QPBXTerms

/-! # QRM12ZL · M12 W2: Type I's local-run chain at a point that only passes `BirthTestsIn`

Log: `QR_M12Z_log.md` §§3–4. New file; nothing existing edited.

Type I's `QUGCdRun.LocRunHyp` (all `ClockLoc` clauses of the local run, `opIn` included) is proved in
`QRCLP.joint_F3g` at points of `Dr''`, from `CompPrimFlipS` and the strip `QRCL.CollarStripLeg`. The point enters
only through (i) the zone bundle E1, which reads `x ∈ Dr` solely through `BirthTestsIn` (`QUZx.gateOne_dom` uses
`hx.2.2`), and (ii) the strip leaf, stated over `Dr''`. Here:

* §1 E1 and the zone form of `opIn` at a point with `BirthTestsIn` (copies of `QUZx.clockOpen_dom`,
  `QUZx.zc_run_dom`, `QUZi.zc_run_dom_F3Bg`, `QUZi.zone_passD_F3Bg`, `QUZi.opInLoc_zone_F3Bg` with `Dr` replaced by
  `BirthTestsIn`).
* §2 `CollarStripPt`: the strip at every point with `BirthTestsIn` of every row witness (OPEN; the content of
  `CollarStripLeg` without the principal and the mask clauses of `Dr''`).
* §3 `opInLoc_at_pt`, **`locRunHyp_pt`**: `QUGCdRun.LocRunHyp` at the point, from `CompPrimFlipS`, `CollarStripPt`
  and `BirthTestsIn` at the point (any row witness).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRM12ZL

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP PX.FH I1OpRun I1OpStep I1WRun QPRun QPT1Def QPT1Price
  QPRLT1 QUZ QXFinal3

variable {L : ℕ}

/-! ## 1. E1 at a point with `BirthTestsIn` -/

section Dom
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} {K Km Kg A : ℕ → Finset (Fin L)} {Dk Dq R : ℕ → ℕ} {N : ℕ}

/-- `QUZx.clockOpen_dom` with `x ∈ Dr` replaced by `BirthTestsIn` at `x`. -/
theorem clockOpen_tests {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    (h : QUZx.RowIn F par' γ L e r ω H μ j K Km Kg A Dk Dq R N) {x : coords e → ℝ}
    (hx : BirthTestsIn F par' γ L (ofBox e x) (maskL e r) (decH r.1) e)
    {k : ℕ} (hk : k < N) : QUZi.ClockOpen F par' γ L e r (F.D L) x Km Dk Dq k where
  gs := QUZx.gs_dom hL hW (by have := h.hN; omega) (h.agree k hk) (h.reach k hk) (F.D L) x
  gate := QUZ.gateOne_of_miss (QUZx.miss_dom hW h.kg1 h.kgm hx k) (h.kmg k)
  diam := QUZx.allDiam_any hL (h.diam k hk) (F.D L) x
  recD := QUZx.recD_any hL (h.recD k hk) (F.D L) x

/-- `QUZx.zc_run_dom` with `x ∈ Dr` replaced by `BirthTestsIn` at `x`. -/
theorem zc_run_tests {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    (hamono : Monotone (PX.FH.FPar.ofReg F.par).a) (hL0 : 0 < L)
    (h : QUZx.RowIn F par' γ L e r ω H μ j K Km Kg A Dk Dq R N) {x : coords e → ℝ}
    (hx : BirthTestsIn F par' γ L (ofBox e x) (maskL e r) (decH r.1) e) :
    (∀ k ≤ N, QUZ.ZC (K k) (QUGCbStmt.runLD F par' γ L e r (F.D L) x k)) ∧
      (∀ k < N, QUZ.ZC (Km k) ⟨QUGCdStmt.passD F par' γ L e r (F.D L) x k,
        (QUGCbStmt.runLD F par' γ L e r (F.D L) x k).F,
        (QUGCbStmt.runLD F par' γ L e r (F.D L) x k).gt⟩) :=
  QUZi.zc_run_loc hL hW hamono hL0 (F.D L) x K Km Dk Dq R h.fam h.hN
    (fun _ hk => clockOpen_tests hL hW h hx hk)

end Dom

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}
  {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- `QUZi.zone_passD_F3Bg` at a point with `BirthTestsIn`. -/
theorem zone_passD_tests (hγ : (F3g Crec P q).InRange γ) (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j)
    (hL0 : 0 < L) {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) {x : coords e → ℝ}
    (hx : BirthTestsIn (F3g Crec P q) par' γ L (ofBox e x) (maskL e r) (decH r.1) e) {k : ℕ} (hk : k < j + 1) :
    QUSv.ZInv (QUFinP.KmBg Crec P q cp r0 L e j k)
        (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k).st ∧
      QUSv.GuardSepZ ((F3g Crec P q).Pr γ (ofBox e x))
        (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k) (birthsAt (decH r.1) k)
        (QUFinP.KmBg Crec P q cp r0 L e j k) :=
  ⟨((zc_run_tests (QXFinal.legal_X P.densityBound hγ) hW (I1HistAdm.ofReg_mono _) hL0
      (QUZi.rowIn_F3B_witg P q hγ hW hL0 hcp hcp' hr0) hx).2 k hk).s,
    QUZx.gs_dom (QXFinal.legal_X P.densityBound hγ) hW hk
      ((QUZi.ivmidZ_F3Bg P q hγ hW hL0 hcp hcp' hr0).2.2.2.1 k hk)
      (QULr.reachAtom_Bg P q hγ (by omega) hW hk) ((F3g Crec P q).D L) x⟩

/-- `QUZi.opInLoc_zone_F3Bg` at a point with `BirthTestsIn`: the zone form of `opIn`. -/
theorem opInLoc_zone_tests (hγ : (F3g Crec P q).InRange γ) (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j)
    (hL0 : 0 < L) {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) {x : coords e → ℝ}
    (hx : BirthTestsIn (F3g Crec P q) par' γ L (ofBox e x) (maskL e r) (decH r.1) e) {k : ℕ} (hk : k < j + 1) :
    (∀ (τ : TIx L (birthsAt (decH r.1) k))
      (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k).st.aIdx),
      AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k) (tB τ) i →
      MFI.SupportedOn (clip L (I1VCompose.tS τ) ∪ (QUFinP.KmBg Crec P q cp r0 L e j k)ᶜ)
        ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k).st.atom i).op) ∧
    (∀ (τ : TIx L (birthsAt (decH r.1) k)), clip L (I1VCompose.tS τ) ⊆ (QUFinP.KmBg Crec) P q cp r0 L e j k →
      ∀ (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k).st.aIdx),
      AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k) (tB τ) i →
      MFI.SupportedOn (clip L (I1VCompose.tS τ))
        ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k).st.atom i).op) := by
  obtain ⟨hz, gs⟩ := zone_passD_tests P q hγ hW hL0 hcp hcp' hr0 hx hk
  exact ⟨fun τ i hi => QUZi.opIn_zone_out hz gs τ i hi, fun τ hS i hi => QUZi.opIn_zone_in hz gs τ hS i hi⟩

end F3g

/-! ## 2. The strip at a point (OPEN leaf, shared with Type I) -/

section Strip
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **OPEN. The strip at every clock `1 ≤ t ≤ jOf`, at every point with `BirthTestsIn`, of every row witness**:
`QRCL.CollarStripLeg` with the point condition `y ∈ Dr''` (principal, unit box, mask) weakened to the gap tests
`BirthTestsIn` the zone bundle reads, and the row witness taken for an arbitrary row key. Its content (a local
non-table atom assigned to a birth whose box leaves `Q` acts inside `clip S ∪ KmB t ∪ freeDec`) reads neither the
principal nor the mask clause. -/
def CollarStripPt (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e (r : RowKey) ω H μ j, RowWit (F3g Crec P q) par' γ L e r ω H μ j →
    ∀ y : coords e → ℝ, BirthTestsIn (F3g Crec P q) par' γ L (ofBox e y) (maskL e r) (decH r.1) e →
    ∀ t ≤ jOf (F3g Crec P q).par e, 1 ≤ t →
      ∀ (τ : TIx L (birthsAt (decH r.1) t))
        (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.aIdx),
        ¬ (boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QUFinP.KmBg Crec P q 833 0 L e j t) ∪
            QRCov.freeDec (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) e)
          ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).op

end Strip

/-! ## 3. `LocRunHyp` of the local run at the point -/

section Joint
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}

/-- **Stage 6 at one clock at a point with `BirthTestsIn`** (`QRCLP.opInLoc_at_F3g` with `Dr''` replaced). -/
theorem opInLoc_at_pt (hγ : (F3g Crec P q).InRange γ) (hs : CollarStripPt Crec P q par' γ) {L : ℕ}
    {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) (hQ : CD.lo e + 1 ≤ CD.hi e) {y : coords e → ℝ}
    (hy : BirthTestsIn (F3g Crec P q) par' γ L (ofBox e y) (maskL e r) (decH r.1) e) {t : ℕ}
    (ht : t ≤ jOf (F3g Crec P q).par e)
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
  have hz := opInLoc_zone_tests P q hγ hW hL0 (cp := 833) (r0 := 0) le_rfl (by norm_num)
    (by norm_num) hy (k := t) (by omega)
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

/-- **`QUGCdRun.LocRunHyp` of the local run at a point with `BirthTestsIn`** (any row witness, rule `F.D L`), from
`CompPrimFlipS` and the point strip: the joint clock induction `QRCLP.joint_local`. -/
theorem locRunHyp_pt (hγ : (F3g Crec P q).InRange γ) (hP : QRCLP.CompPrimFlipS)
    (hs : CollarStripPt Crec P q par' γ) {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
    {μ : ℤ → Bool} {j : ℕ} (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) (hQ : CD.lo e + 1 ≤ CD.hi e)
    {y : coords e → ℝ} (hy : BirthTestsIn (F3g Crec P q) par' γ L (ofBox e y) (maskL e r) (decH r.1) e) :
    QUGCdRun.LocRunHyp (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y :=
  (QRCLP.joint_local (QUDRFin.legal_F3g P q hγ) (QUSur.hCA_F3g (Crec := Crec) P q γ) hP hW
    ((F3g Crec P q).D L) y fun _ ht he => opInLoc_at_pt P q par' hγ hs hW hQ hy ht.le he).1

end Joint

/-! ## 4. From the local run at `extB e x` to the class run at `x` -/

section Bridge
variable {par : I1FRun.Params} {W : I1WRun.WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg}

/-- The completed run reads its history only through the births of the earlier clocks. -/
theorem wRunC_births {H H' : I1Hist.Hist} :
    ∀ {j : ℕ}, (∀ k < j, birthsAt H k = birthsAt H' k) →
      FC.wRunC par W D ω o Y0 F0 H j = FC.wRunC par W D ω o Y0 F0 H' j
  | 0, _ => rfl
  | j + 1, h => by
    show FC.wStepC par W D ω o (birthsAt H j) (FC.wRunC par W D ω o Y0 F0 H j) =
      FC.wStepC par W D ω o (birthsAt H' j) (FC.wRunC par W D ω o Y0 F0 H' j)
    rw [h j (Nat.lt_succ_self j), wRunC_births (fun k hk => h k (Nat.lt_succ_of_lt hk))]

/-- **`ClockLoc` reads its history only through the births of the clocks `≤ j`.** -/
theorem clockLoc_births {H H' : I1Hist.Hist} {j : ℕ} (h : ∀ k ≤ j, birthsAt H k = birthsAt H' k)
    (hc : QUGCdRun.ClockLoc par W D ω o Y0 F0 H j) : QUGCdRun.ClockLoc par W D ω o Y0 F0 H' j := by
  have hr := wRunC_births (par := par) (W := W) (D := D) (ω := ω) (o := o) (Y0 := Y0) (F0 := F0)
    (fun k hk => h k hk.le)
  have hb := h j le_rfl
  have hd : PX.GF.SP2.diagC par W D ω o Y0 F0 H' j := by
    have := hc.diag
    unfold PX.GF.SP2.diagC at this ⊢
    rw [← hr]
    exact this
  obtain ⟨reg, cells, pcoh, gcell, -, CB, orig, opIn, one, G4, pendFin⟩ := hc
  rw [hr] at reg cells pcoh gcell orig opIn one G4 pendFin
  rw [hb] at reg cells CB opIn one G4 pendFin
  exact ⟨reg, cells, pcoh, gcell, hd, CB, orig, opIn, one, G4, pendFin⟩

end Bridge

section RowII
variable {T : QPT2Cat.T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {c : QPT2Cat.T2Class}

/-- **The bridge**: `LocRunHypG` of the Type II row at `x` from QUGCd's `LocRunHyp` of the local run of a row key
`r` at `extB e x`, when the row key's mask is the class mask, its history has the class's births at every clock
`≤ h.t`, and the row's clock is at most the local run's horizon. -/
theorem locRunHypG_of_local (h : QPT2Cat.KRow) {r : RowKey} {x : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ}
    (hm : maskL e r = QPT2Cat.maskFn (QPT2Cat.Qu e) c)
    (hb : ∀ k ≤ h.t, birthsAt (decH r.1) k = birthsAt c.hist k) (ht : h.t ≤ jOf F.par e)
    (hl : QUGCdRun.LocRunHyp F T.fp γ L e r (F.D L) (QPMR2.extB e x)) :
    QRD7.LocRunHypG (QPFRow.rowII T F γ L e c h) x := by
  have hx := QPMR2.ofBox_extB e x
  obtain ⟨hs, hc⟩ := hl
  rw [hm, hx] at hs
  refine ⟨hs, fun j hj => ?_⟩
  have h1 := hc j (lt_of_lt_of_le hj ht)
  rw [hm, hx] at h1
  exact clockLoc_births (fun k hk => hb k (hk.trans hj.le)) h1

end RowII

/-! ## 5. At the class of a record: the canonical row key -/

section Canon
open PX.FC QPT2Cat QPT2Cover QPT2Code QPRLT2 QPBXTCCert QPBXT
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **The canonical row key** of the principal of key `e` at step `j` (Q's local history of the rule's run cut
before `j + 1`, the actual hard mask on `Q`, empty labels). -/
abbrev rKey (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) (e : CD.Key) : RowKey :=
  (QPT1PriceCount.locKey (Qiv e) (j + 1) (QPD4.hR F γ ω L j), maskQ e (SB.mask (F.n γ) ω), ∅, ∅)

/-- The births of the class history and of the canonical local history agree at every clock `k ≤ j`
(`QRCC0.birthsAt_restrict_eq` at every clock). -/
theorem birthsAt_restrict_le {e : CD.Key} (h : CD.lo e + 1 ≤ CD.hi e) (H : I1Hist.Hist) {j k : ℕ} (hk : k ≤ j) :
    birthsAt (PX.FH.Hist.restrict (QIv e) H) k = birthsAt ((H.restrict (Qiv e)).before (j + 1)) k := by
  rw [QRCC0.QIv_eq_Qiv h]
  unfold birthsAt I1Hist.Hist.restrict PX.FH.Hist.before PX.FH.Hist.restrict
  rw [List.filter_filter, List.filter_filter, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro β _
  by_cases hβ : β.k = k
  · simp [hβ, hk]
  · simp [hβ]

/-- **OPEN (Z5). The gap tests of the canonical local run at the class point `x`**: `BirthTestsIn` at
`ofSample (QuC e) x` for the canonical row key. `D_c^{gap}` tests the gap only at the class's pivots; this asks it
at every birth of `c.hist` whose box lies in `Q` (decision (a)/(b)/(c) of `QR_M12Z_log.md` §2). -/
def ClsTestsIn (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (e : CD.Key)
    (x : crd (QuC e) → ℝ) : Prop :=
  BirthTestsIn F par' γ L (ofSample (QuC e) x) (maskL e (rKey F γ ω L j e)) (decH (rKey F γ ω L j e).1) e

/-- **`LocRunHypG` of the Type II row at a class with the actual local data**, at `F3g`, at every point that
passes `ClsTestsIn`, for every kept row with `h.t ≤ j`; from `CompPrimFlipS` and the point strip. -/
theorem locRunHypG_locData_F3g (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) (hP : QRCLP.CompPrimFlipS)
    (hs : CollarStripPt Crec P q (T3g Crec P q).fp γ) {L : ℕ} {ω : Disorder} (hu : AJGood.UnitBox ω) {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {c : T2Class}
    (hcd : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) (h : KRow) (ht : h.t ≤ j)
    {x : crd (QuC (key (F3g Crec P q) γ ω L j i)) → ℝ}
    (hx : ClsTestsIn (F3g Crec P q) (T3g Crec P q).fp γ L ω j (key (F3g Crec P q) γ ω L j i) x) :
    QRD7.LocRunHypG (QPFRow.rowII (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i) c h) x := by
  have hleg := QUDRFin.legal_F3g P q hγ
  have hτ : 0 < (F3g Crec P q).bp.τ0 := QPConstEx.τT_pos P.densityBound
  have hQ := QRCC0.key_lo_le (F := F3g Crec P q) (γ := γ) (ω := ω) (L := L) (j := j) i
  have hW := QPD4.rowWit_canon (par' := (T3g Crec P q).fp) hleg hτ (T3g Crec P q).fp.ϑ_one (L := L) hu j
    (e := key (F3g Crec P q) γ ω L j i) (j := j) rfl ∅ ∅
  have hJ : jOf (F3g Crec P q).par (key (F3g Crec P q) γ ω L j i) = j := QUSur.jOf_wit hleg hW
  have hm := QRCC0.maskFn_eq_maskL hcd (rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)) rfl
  have hy : BirthTestsIn (F3g Crec P q) (T3g Crec P q).fp γ L
      (ofBox (key (F3g Crec P q) γ ω L j i) (QPMR2.extB (key (F3g Crec P q) γ ω L j i) x))
      (maskL (key (F3g Crec P q) γ ω L j i) (rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)))
      (decH (rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)).1) (key (F3g Crec P q) γ ω L j i) := by
    rw [QPMR2.ofBox_extB]
    exact hx
  have hl := locRunHyp_pt P q (T3g Crec P q).fp hγ hP hs hW hQ hy
  refine locRunHypG_of_local h hm.symm (fun k hk => ?_) (by rw [hJ]; exact ht) hl
  have h1 := decH_of_rowWit hW
  rw [hcd.1, h1]
  unfold locHist
  exact (birthsAt_restrict_le hQ _ (hk.trans ht)).symm

/-- **The record classes have the actual local data** (`QUBxRowsRef.recSt_hist`, `recSt_mask`). -/
theorem locData_recC (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool) (τ : QPBXTC.CLEx L) :
    LocData F γ L ω j (key F γ ω L j i) (recC F γ L ω j i pv keep τ) :=
  ⟨QUBxRowsRef.recSt_hist F γ L ω j i _, QUBxRowsRef.recSt_mask F γ L ω j i _⟩

/-- **Headline (W2 `LocRunHypG` at the record classes)**: at `F3g`, at every record class `recC … pv keep τ`
(every `pv`), every kept row with `h.t ≤ j`, every point passing `ClsTestsIn`. -/
theorem locRunHypG_recC_F3g (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) (hP : QRCLP.CompPrimFlipS)
    (hs : CollarStripPt Crec P q (T3g Crec P q).fp γ) {L : ℕ} {ω : Disorder} (hu : AJGood.UnitBox ω) {j : ℕ}
    (i : (St (F3g Crec P q) γ ω L j).ord.idx) (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool)
    (τ : QPBXTC.CLEx L) (h : KRow) (ht : h.t ≤ j) {x : crd (QuC (key (F3g Crec P q) γ ω L j i)) → ℝ}
    (hx : ClsTestsIn (F3g Crec P q) (T3g Crec P q).fp γ L ω j (key (F3g Crec P q) γ ω L j i) x) :
    QRD7.LocRunHypG (QPFRow.rowII (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
      (recC (F3g Crec P q) γ L ω j i pv keep τ) h) x :=
  locRunHypG_locData_F3g P q hγ hP hs hu (locData_recC _ γ L ω j i pv keep τ) h ht hx

end Canon

/-! ## 6. The three `RowData` fields at the record classes, on `D_c^{gap}` -/

section Fields
open QPT2Cat QPT2Cover QPBXTCCert QPBXT
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **W2 + W3 at the record classes (any demotion `Tt`)**: `gauge` (any pair set inside `D_c^{gap}`), `ctx` and
`tc` on `D_c^{gap}` at the demoted Type II row of every record class (every `pv`), at `F3g`, from
`CompPrimFlipS`, the point strip, the zone context on `D_c^{gap}` and `ClsTestsIn` on `D_c^{gap}`
(`h.t ≤ j`; `h.t ≠ 0` for the gauge only). -/
theorem fields_recC_F3g (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) (hP : QRCLP.CompPrimFlipS)
    (hs : CollarStripPt Crec P q (T3g Crec P q).fp γ) {L : ℕ} {ω : Disorder} (hu : AJGood.UnitBox ω) {j : ℕ}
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
      ClsTestsIn (F3g Crec P q) (T3g Crec P q).fp γ L ω j (key (F3g Crec P q) γ ω L j i) x) :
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
  have hloc := fun x hxD => locRunHypG_recC_F3g P q hγ hP hs hu i pv keep τ h ht (hx x hxD)
  exact ⟨QRM12Z.gaugeGR_rowT rfl rfl h h0 Tt hPd hz hloc, QRM12Z.ctxTc_rowT rfl h Tt hz hloc⟩

end Fields

end QRM12ZL
