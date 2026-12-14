import imbrie.QRD4S
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QXFinal3
import imbrie.QXFinal2
import imbrie.QPT1PriceRow
import imbrie.QPD4Wit
import imbrie.QPBXTCLinkF3
import imbrie.QPBXEncGRun
import imbrie.QPBXEncGNowB
import imbrie.QPBXTCCertPL
import imbrie.QPMergeBX
import imbrie.QPT2CatCode
import imbrie.QPSpineSel
import imbrie.QPPiv9bClose

/-! # QRD4W · `CollarOpIn` against the restricted Dan field `OpInW`

Two gaps between `QRD4S.OpInW` and `QRD7.CollarOpIn` (see `QR_D4W_log.md`).

**Gap 2 (clock `j`)**: `QUSup.outC_of_opIn` reads the clause at `t = j = jOf`. The zone route
(`QUZi.opInLoc_zone_F3B`) is stated for `k < j + 1`, so it covers clock `j` too and gives the plain clause at
the tested births. The births of clock `j` whose box leaves `Q` are NOT trivial (a birth of clock `j` inside `Q`
has `S = Q`, whose padded box leaves `Q`): the extra clause is the named Prop `CollarOpInJ`
(`CollarOpIn`'s clause at `t = jOf`, with no `jOf ≠ 0` premise: at `jOf = 0` it is the only clause).

**Gap 1 (points)**: `CollarOpIn` is stated on `Dr''`; a witness of a `rowBase''` row has its sample in `Dr''` only
by `QCCert.mem_window_of`, i.e. from `PrinLocT1''` and the tests: the output of the step. That is the named Prop
`SampleInDr`. The clause at the witnesses that are NOT witnesses of a `rowBase''` row (`GoodWit` fails) is the
named residual `OpInWOff`: dropping it needs `T1ResBA`, `t1RunsKLp_BA`, `t1LocWRc_KB`, `GateLocT1`,
`QPRLVGate.tests_of`, `QCCert.mem_window_of` etc. restated on `rowBase''` witnesses (not done, see the log).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QRD4W

section Clause

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1OpRun I1WRun
  PX.FC PX.GF QPRun QPT1Def QPT1Price QPRLT1 QPRLK QXFinal3

/-- **The collar residual at the clock of the row itself**: `QRD7.CollarOpIn`'s clause at `t = jOf` (every
bare or positive atom assigned to a birth of clock `jOf` whose box leaves `Q` acts inside the clip of the
guard). No `jOf ≠ 0` premise. -/
def CollarOpInJ (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty →
    ∀ y ∈ Dr'' (F3 P q) par' γ L e n r,
      ∀ (τ : TIx L (birthsAt (decH r.1.1) (jOf (F3 P q).par e)))
        (i : (QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y (jOf (F3 P q).par e)).st.aIdx),
        ¬ (boxS (F3 P q).bp ((F3 P q).P γ) 0 L (jOf (F3 P q).par e + 1) (I1VCompose.tS τ)).sites ⊆
          resBox e →
        AsgAtom (QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y (jOf (F3 P q).par e)) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y (jOf (F3 P q).par e)).st.atom i).IsTable →
        MFI.SupportedOn (clip L (I1VCompose.tS τ))
          ((QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y (jOf (F3 P q).par e)).st.atom i).op

/-- **`QRD7.opInLoc_F3` for every clock `t ≤ jOf`**: the clock `jOf` from `CollarOpInJ`. -/
theorem opInLoc_F3_le (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3 P q).InRange γ) (hcol : QRD7.CollarOpIn P q par' γ) (hJ : CollarOpInJ P q par' γ)
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hr : (rowBase'' (F3 P q) par' γ L e n r).Nonempty)
    {y : coords e → ℝ} (hy : y ∈ Dr'' (F3 P q) par' γ L e n r) {t : ℕ} (ht : t ≤ jOf (F3 P q).par e) :
    QUSur.OpInLoc (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t := by
  rcases Nat.lt_or_ge t (jOf (F3 P q).par e) with hlt | hge
  · exact QRD7.opInLoc_F3 P q hγ hcol hr (by omega) hy hlt
  have hte : t = jOf (F3 P q).par e := le_antisymm ht hge
  rcases Nat.eq_zero_or_pos L with rfl | hL0
  · intro τ i _ _ j hj
    exact j.elim0
  obtain ⟨ω, H, μ, j, hW⟩ := QPD7.rowWit_of_base hr
  have hjo : jOf (F3 P q).par e = j := QUSur.jOf_wit (QUDRFin.legal_F3 P q hγ) hW
  have hz := (QUZi.opInLoc_zone_F3B P q hγ hW hL0 (cp := 833) (r0 := 0) le_rfl (by norm_num)
    (by norm_num) hy.1 (k := t) (by omega)).2
  intro τ i hi hnt
  by_cases hb : (boxS (F3 P q).bp ((F3 P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e
  · refine hz τ ?_ i hi
    have := QUFinP.hSm_B P q γ (cp := 833) (r0 := 0) (by norm_num) (by norm_num) L e j (ofBox e y) t
      (I1VCompose.tS τ) hb
    rw [hjo] at *
    exact this
  · subst hte
    exact hJ L e n r hr y hy τ i hb hi hnt

end Clause

section Spine

open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def QXFinal2
open QPT1Price QPT1PriceRow QPRLT1 QPRLK QXFinal3 QPD4 QRD4S

/-- **A witness of a `rowBase''` row**: the row key of the witness is the key of a row `(n, r'')` whose base
contains `ω`. These are the only witnesses at which the consumers (`QCCert.mem_window_of`) read `prin`/`tests`. -/
def GoodWit (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) : Prop :=
  ∃ (n : ℕ) (r'' : RowKey''), r''.1 = r ∧
    ω ∈ rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r''

/-- **The sample of a `rowBase''` witness lies in `Dr''`.** `QCCert.mem_window_of` derives it from
`PrinLocT1''` and the local tests, i.e. from the conclusion of the step this clause feeds; so it is a
consequence of `prin ∧ gate`, named here as the residual of gap 1 (points). -/
def SampleInDr (P : DisorderLaw) (γ : ℝ) : Prop :=
  ∀ L e n (r : RowKey'') (ω : Disorder),
    ω ∈ rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r →
      QPT2Moment.sample (coords e) ω ∈ Dr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r

/-- **`OpInW` restricted to witnesses of `rowBase''` rows.** -/
def OpInWG (P : DisorderLaw) : Prop :=
  ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L →
    GoodWit P γ L e r ω → ∀ t < j + 1,
      QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t

/-- **The residual of the clause off the witnesses of `rowBase''` rows** (the part of `OpInW` that
`CollarOpIn` cannot reach: needs the restated `T1ResBA` chain to drop). -/
def OpInWOff (P : DisorderLaw) : Prop :=
  ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L →
    ¬ GoodWit P γ L e r ω → ∀ t < j + 1,
      QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t

/-- **`opInW_of_collar`: the restricted Dan field from `CollarOpIn`, `CollarOpInJ` and `SampleInDr`**, at the
witnesses of `rowBase''` rows, all clocks `t < j + 1`. -/
theorem opInW_of_collar {P : DisorderLaw}
    (hcol : ∀ γ, (F3 P QUConst.qStar).InRange γ → QRD7.CollarOpIn P QUConst.qStar QUConst.qStar.par1 γ)
    (hJ : ∀ γ, (F3 P QUConst.qStar).InRange γ → CollarOpInJ P QUConst.qStar QUConst.qStar.par1 γ)
    (hDr : ∀ γ, (F3 P QUConst.qStar).InRange γ → SampleInDr P γ) : OpInWG P := by
  intro γ hγ L e r ω H μ j hW hL0 hg t ht
  obtain ⟨n, r'', hrr, hω⟩ := hg
  subst hrr
  have hjo : jOf (F3 P QUConst.qStar).par e = j := QUSur.jOf_wit (QUDRFin.legal_F3 P QUConst.qStar hγ) hW
  exact opInLoc_F3_le P QUConst.qStar hγ (hcol γ hγ) (hJ γ hγ) ⟨ω, hω⟩ (hDr γ hγ L e n r'' ω hω)
    (by omega)

/-- `OpInW` from its restriction and the off-witness residual. -/
theorem opInW_of_good_off {P : DisorderLaw} (hG : OpInWG P) (hO : OpInWOff P) : OpInW P := by
  intro γ hγ L e r ω H μ j hW hL0 t ht
  by_cases hg : GoodWit P γ L e r ω
  · exact hG γ hγ L e r ω H μ j hW hL0 hg t ht
  · exact hO γ hγ L e r ω H μ j hW hL0 hg t ht

/-! ## The spine with `opIn` replaced by `CollarOpIn`, `CollarOpInJ`, `SampleInDr`, `OpInWOff` -/

/-- `DanFieldsCR` without `opIn`. -/
structure DanFieldsCRn (P : DisorderLaw) : Prop where
  opInF : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
      QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t
  t2s : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QULt.ClsStepB (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ 0 4000
  rows_late : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e n (r : RowKey''),
    (rowBaseC'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
    jOf (F3 P QUConst.qStar).par e ≠ 0 →
    Nonempty (RowCert (coords e) (rowEvC'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
      (tI (F3 P QUConst.qStar) γ n) (slopeI (F3 P QUConst.qStar) K1 γ n))

/-- `DanFieldsQCCR` without `opIn`. -/
structure DanFieldsQCCRn (P : DisorderLaw) : Prop where
  opInF : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
      QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t
  t2s : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QULt.ClsStepB (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ 0 4000
  chart : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L,
    QUMRun.StartHyp (F3 P QUConst.qStar) γ L ∧
      QUMRun.ClockHyp (F3 P QUConst.qStar) QUConst.qStar.par1 γ L
  radD : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e n (r : RowKey''),
    (rowBaseC'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
    jOf (F3 P QUConst.qStar).par e ≠ 0 →
    Nonempty (QCPair.FreeRowRad e
        (QCDom.DStar (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
        (Fr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)) ∨
      Nonempty (QCPair.CoreRowRad (F3 P QUConst.qStar) γ e n
        (QCDom.DStar (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
        (Fr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r))

/-- The four residual facts that stand in for `opIn`. -/
structure OpInSrc (P : DisorderLaw) : Prop where
  collar : ∀ γ, (F3 P QUConst.qStar).InRange γ → QRD7.CollarOpIn P QUConst.qStar QUConst.qStar.par1 γ
  collarJ : ∀ γ, (F3 P QUConst.qStar).InRange γ → CollarOpInJ P QUConst.qStar QUConst.qStar.par1 γ
  sample : ∀ γ, (F3 P QUConst.qStar).InRange γ → SampleInDr P γ
  off : OpInWOff P

theorem opInW_of_src {P : DisorderLaw} (h : OpInSrc P) : OpInW P :=
  opInW_of_good_off (opInW_of_collar h.collar h.collarJ h.sample) h.off

theorem danFieldsCR_of_W {P : DisorderLaw} (s : OpInSrc P) (h : DanFieldsCRn P) : DanFieldsCR P :=
  ⟨opInW_of_src s, h.opInF, h.t2s, h.rows_late⟩

theorem danFieldsQCCR_of_W {P : DisorderLaw} (s : OpInSrc P) (h : DanFieldsQCCRn P) :
    DanFieldsQCCR P :=
  ⟨opInW_of_src s, h.opInF, h.t2s, h.chart, h.radD⟩

open QPBXTCLink QPBXEncGRun QPBXEncGNowB QPBXTCCertP QPMerge QPT2Cat QPSpine QPPiv9b

theorem qaStatement_spineIRCW (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    {Kc Kf Kw : ℝ} (hKc : Kc ≤ 19245 / 8) (hKf : Kf ≤ 49849 / 2) (hKw : Kw ≤ 35000)
    (hCS : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ConjSum2Stmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kc)
    (hBR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      BitsRunGStmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kf)
    (hLR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      LabRunAllF2 (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) Kw)
    (hCls : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ClsInputsR P γ (geoI (F3 P QUConst.qStar) γ (ι γ)))
    (hI : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      YInertR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
        (geoI (F3 P QUConst.qStar) γ (ι γ)))
    (hGeo : ∀ γ (hγ : (F3 P QUConst.qStar).InRange γ),
      GeoOpenR P (geoI (F3 P QUConst.qStar) γ (ι γ)) hγ (ledSp P γ))
    (hD : DanFieldsCRn P) (hS : OpInSrc P) : ImbrieModel.QAStatement P :=
  qaStatement_spineIRCR P ι hKc hKf hKw hCS hBR hLR hCls hI hGeo (danFieldsCR_of_W hS hD)

theorem qaStatement_spineRCW (P : DisorderLaw) {Kc Kf Kw : ℝ}
    (hKc : Kc ≤ 19245 / 8) (hKf : Kf ≤ 49849 / 2) (hKw : Kw ≤ 35000)
    (hCS : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ConjSum2Stmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kc)
    (hBR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      BitsRunGStmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kf)
    (hLR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      LabRunAllF2 (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) Kw)
    (hCls : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ClsInputsR P γ (geoSp (F3 P QUConst.qStar) γ))
    (hI : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      YInertR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
        (geoSp (F3 P QUConst.qStar) γ))
    (hGeo : ∀ γ (hγ : (F3 P QUConst.qStar).InRange γ),
      GeoOpenR P (geoSp (F3 P QUConst.qStar) γ) hγ (ledSp P γ))
    (hD : DanFieldsCRn P) (hS : OpInSrc P) : ImbrieModel.QAStatement P :=
  qaStatement_spineRCR P hKc hKf hKw hCS hBR hLR hCls hI hGeo (danFieldsCR_of_W hS hD)

theorem qaStatement_spineQCRCW (P : DisorderLaw) {Kc Kf Kw : ℝ}
    (hKc : Kc ≤ 19245 / 8) (hKf : Kf ≤ 49849 / 2) (hKw : Kw ≤ 35000)
    (hCS : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ConjSum2Stmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kc)
    (hBR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      BitsRunGStmt (YRuleF3CO (P := P) (q := QUConst.qStar) γ) Kf)
    (hLR : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      LabRunAllF2 (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3)) Kw)
    (hCls : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ClsInputsR P γ (geoSp (F3 P QUConst.qStar) γ))
    (hI : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      YInertR (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
        (geoSp (F3 P QUConst.qStar) γ))
    (hGeo : ∀ γ (hγ : (F3 P QUConst.qStar).InRange γ),
      GeoOpenR P (geoSp (F3 P QUConst.qStar) γ) hγ (ledSp P γ))
    (hD : DanFieldsQCCRn P) (hS : OpInSrc P) : ImbrieModel.QAStatement P :=
  qaStatement_spineQCRCR P hKc hKf hKw hCS hBR hLR hCls hI hGeo (danFieldsQCCR_of_W hS hD)

end Spine

end QRD4W
