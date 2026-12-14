import imbrie.QPExtHull
import imbrie.QUZkB

/-! # QFTyIWit · `QPD4.WitAgreeC` at `F3g Crec P qStar` (QA workflow, task W1-wit)

Log: `imbrie/QF_TYI_W1-wit.md`. New file; nothing existing is edited. Port of `QPD4.witAgreeC_F3`
(`QPD4Close.lean`) = `QUZi.witAgreeC_qStar'` (`QUZkOp.lean`) + `QPExt.canonLowC_F3` (`QPExtHull.lean`)
from `F3 P qStar` (`QPD4.F3s P`) to `F3g Crec P qStar`. Only the cut `εX3g Crec` differs; the ported
declarations carry the suffix `g`.

Chain ported: `CanonWitg`, `legal3g`, `tau3g`, `r1_canong`, `CanonLowCg`, `canonLowCg_of_R3` (QPD4);
`clip_testedg`, `interOK_zOwng`, `k_zOwng`, `LowDiamCg`, `lowPendIn_canong`, `canonLowCg_of_lowDiam` (QPD5);
`pendIv_zOwng`, `LowVolCg`, `lowDiamCg_of_lowVol`, `canonLowCg_of_lowVol` (QPD5Word);
`lowVol_zOwng`, `lowVolCg_F3g`, `canonLowCg_F3g` (QPExtHull); `midLoc_F3Bg`, `witAgreeC_qStar'g` (QUZkOp). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

/-! ## 1. QPD4: canonical witnesses, `CanonLowC` -/

namespace QFTyIWit
section D4
open scoped Classical NNReal
open ImbrieModel PX PX.RS QPRaise
open QPT1Price QPRLT1 QPRLK QLRun QXFinal3

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}

/-- **A canonical witness** at `F3g`: a row witness whose history is the rule's own. -/
def CanonWitg (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (r : RowKey) (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool) (j : ℕ) : Prop :=
  RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j ∧
    ∃ N, j ≤ N ∧ H = QPD4.hR (F3g Crec P QUConst.qStar) γ ω L N

theorem legal3g (hγ : (F3g Crec P QUConst.qStar).InRange γ) :
    FC.LegalRunHyp ((F3g Crec P QUConst.qStar).P γ) (F3g Crec P QUConst.qStar).par
      ((F3g Crec P QUConst.qStar).n γ) 1 QPConstEx.θT (19 / 20) QPConstEx.KT :=
  QXFinal.legal_X P.densityBound hγ

theorem tau3g (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) :
    0 < (F3g Crec P QUConst.qStar).bp.τ0 :=
  (QXFinal.consts_X _ (εX3g_pos (C := Crec) P QUConst.qStar (QUConst.condQ_qStar P).S_pos) P
    le_rfl).tau_pos

/-- **(R1) at every canonical witness** (every agreement set): the stage is `j' = k`. -/
theorem r1_canong (hγ : (F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key} {r : RowKey''}
    {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hc : CanonWitg Crec P γ L e r.1 ω H μ j) {k : ℕ} (hk : k < j) (A : Finset (Fin L)) :
    QPD4.R1At (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r A ω μ H k := by
  obtain ⟨hW, N, hjN, rfl⟩ := hc
  have hμ : μ = SB.mask ((F3g Crec P QUConst.qStar).n γ) ω := hW.2.2.1.symm
  subst hμ
  exact ⟨k, QPD4.tested_mem_log_canon hW (lt_of_lt_of_le hk hjN),
    QPD4.locEq_canon_pass (legal3g hγ) (tau3g Crec P) QUConst.qStar.par1.ϑ_one hW.1
      (lt_of_lt_of_le hk hjN) A⟩

/-- **`CanonLowC` at `F3g`** (same body as `QPD4.CanonLowC`). -/
def CanonLowCg (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (r : RowKey'') : Prop :=
  ∀ (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool) (j : ℕ),
    CanonWitg Crec P γ L e r.1 ω H μ j → ∀ k < j, ∃ j' : ℕ,
      (∀ b ∈ QCDom.testedAt (F3g Crec P QUConst.qStar) γ L e r k,
        b ∈ births ((F3g Crec P QUConst.qStar).logAt γ ω L (j' + 1))) ∧
      LocEq (QUFinP.KmBg Crec P QUConst.qStar 4000 0 L e j k)
        (passZ (F3g Crec P QUConst.qStar) γ ω L j')
        (QPD4.witSt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L ω μ H k) ∧
      QUDom.LowPendIn ((F3g Crec P QUConst.qStar).Pr γ (ofBox e (QPT2Moment.sample (coords e) ω)))
        (QCDom.zOwn (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
          (QPT2Moment.sample (coords e) ω) k)
        (QCDom.testedAt (F3g Crec P QUConst.qStar) γ L e r k)
        (QUFinP.KmBg Crec P QUConst.qStar 4000 0 L e j k)

/-- `CanonLowCg` from (R3) at canonical witnesses (the `←` half of `QPD4.canonLowC_iff_R3`). -/
theorem canonLowCg_of_R3 (hγ : (F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key}
    {r : RowKey''}
    (h3 : ∀ (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool) (j : ℕ),
      CanonWitg Crec P γ L e r.1 ω H μ j → ∀ k < j,
        QUDom.LowPendIn ((F3g Crec P QUConst.qStar).Pr γ (ofBox e (QPT2Moment.sample (coords e) ω)))
          (QCDom.zOwn (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
            (QPT2Moment.sample (coords e) ω) k)
          (QCDom.testedAt (F3g Crec P QUConst.qStar) γ L e r k)
          (QUFinP.KmBg Crec P QUConst.qStar 4000 0 L e j k)) :
    CanonLowCg Crec P γ L e r := by
  intro ω H μ j hw k hk
  obtain ⟨j', h1, h2⟩ := r1_canong hγ hw hk (QUFinP.KmBg Crec P QUConst.qStar 4000 0 L e j k)
  exact ⟨j', h1, h2, h3 ω H μ j hw k hk⟩

end D4

/-! ## 2. QPD5 / QPD5Word: from a diameter or volume bound to `CanonLowCg` -/

section D5
open scoped Classical NNReal
open ImbrieModel PX PX.RS QPT1Def
open QPT1Price QPRLT1 QPRLK QUO2aRun QUO2a QXFinal3

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}

/-- **A tested guard of clock `k` lies `7700 a_{k+1}` sites inside `Km k`** (port of `QPD5.clip_tested`). -/
theorem clip_testedg {L : ℕ} {e : CD.Key} {r : RowKey''} {k : ℕ} {b : Trip}
    (hb : b ∈ QCDom.testedAt (F3g Crec P QUConst.qStar) γ L e r k) :
    clip L b.2.2 ⊆ QULd.inner L (resBox e)
      (QULk.dKm 0 (QULd.pF 4000) (QUGSep.gk (F3g Crec P QUConst.qStar).par) QULq.gdB k +
        7700 * QPConstEx.aT (k + 1)) := by
  have hT : Tst (F3g Crec P QUConst.qStar) γ L e r.1 (k, b) :=
    of_decide_eq_true (List.mem_filter.1 hb).2
  exact (QULd.clip_inner_of_boxS hT.2.2).trans
    (QULd.inner_anti (QPD5.margin_D5 P.densityBound (QPConstEx.epsOf γ) k))

/-- **(P2) and `book ⊆ base` on the own local state** (port of `QPD5.interOK_zOwn`). -/
theorem interOK_zOwng (hγ : (F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key}
    {r : RowKey''} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j k : ℕ}
    (hW : RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 ω H μ j) (hk : k < j + 1) :
    I1RLRun.InterOK
      (QCDom.zOwn (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
        (QPT2Moment.sample (coords e) ω) k) := by
  rw [QUDom.zOwn_eq]
  exact QULh.interC_loc (legal3g hγ) hW hk

/-- **The clock of the own local state after the pass of clock `k` is `k + 1`** (port of `QPD5.k_zOwn`). -/
theorem k_zOwng (hγ : (F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key} {r : RowKey''}
    {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j k : ℕ}
    (hW : RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 ω H μ j) (hk : k < j + 1) :
    (QCDom.zOwn (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
      (QPT2Moment.sample (coords e) ω) k).st.k = k + 1 := by
  rw [QUDom.zOwn_eq]
  exact (QUSur.runM_loc (legal3g hγ) hW ((F3g Crec P QUConst.qStar).D L)
    (QPT2Moment.sample (coords e) ω) k (by omega)).k

/-- **`LowDiamC` at `F3g`** (port of `QPD5.LowDiamC`). -/
def LowDiamCg (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (r : RowKey'') : Prop :=
  ∀ (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool) (j : ℕ),
    CanonWitg Crec P γ L e r.1 ω H μ j → ∀ k < j,
      QPD5.LowDiam ((F3g Crec P QUConst.qStar).Pr γ (ofBox e (QPT2Moment.sample (coords e) ω)))
        (QCDom.zOwn (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
          (QPT2Moment.sample (coords e) ω) k)
        (4000 * ((F3g Crec P QUConst.qStar).Pr γ (ofBox e (QPT2Moment.sample (coords e) ω))).b
          (QCDom.zOwn (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
            (QPT2Moment.sample (coords e) ω) k).st.k)

/-- **(R3) at a canonical witness from the diameter bound** (port of `QPD5.lowPendIn_canon`). -/
theorem lowPendIn_canong (hγ : (F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key}
    {r : RowKey''} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j k : ℕ}
    (hW : RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 ω H μ j) (hk : k < j)
    {δ : ℕ} (hδ : δ ≤ 7700 * QPConstEx.aT (k + 1))
    (hD : QPD5.LowDiam ((F3g Crec P QUConst.qStar).Pr γ (ofBox e (QPT2Moment.sample (coords e) ω)))
      (QCDom.zOwn (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
        (QPT2Moment.sample (coords e) ω) k) δ) :
    QUDom.LowPendIn ((F3g Crec P QUConst.qStar).Pr γ (ofBox e (QPT2Moment.sample (coords e) ω)))
      (QCDom.zOwn (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
        (QPT2Moment.sample (coords e) ω) k)
      (QCDom.testedAt (F3g Crec P QUConst.qStar) γ L e r k)
      (QUFinP.KmBg Crec P QUConst.qStar 4000 0 L e j k) :=
  QPD5.lowPendIn_of_diam (interOK_zOwng hγ hW (Nat.lt_succ_of_lt hk)) (hD.mono hδ)
    fun _ hb => clip_testedg hb

/-- **D5 reduced: `CanonLowCg` from the diameter bound `LowDiamCg`.** -/
theorem canonLowCg_of_lowDiam (hγ : (F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key}
    {r : RowKey''} (h : LowDiamCg Crec P γ L e r) : CanonLowCg Crec P γ L e r := by
  refine canonLowCg_of_R3 hγ fun ω H μ j hw k hk => ?_
  have hD := h ω H μ j hw k hk
  rw [k_zOwng hγ hw.1 (Nat.lt_succ_of_lt hk)] at hD
  exact lowPendIn_canong hγ hw.1 hk (QPD5.b_le_margin k) hD

/-- **The pending extents of the own local state are intervals** (port of `QPD5.pendIv_zOwn`). -/
theorem pendIv_zOwng (hγ : (F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key}
    {r : RowKey''} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j k : ℕ}
    (hW : RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 ω H μ j) (hk : k < j + 1) :
    ∀ q, PKOutputs.IsInterval
      ((QCDom.zOwn (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
          (QPT2Moment.sample (coords e) ω) k).st.part.phys
        ((QCDom.zOwn (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
          (QPT2Moment.sample (coords e) ω) k).st.pend.entry q).base) := by
  rw [QUDom.zOwn_eq]
  have hM := QUSur.runM_loc (legal3g hγ) hW ((F3g Crec P QUConst.qStar).D L)
    (QPT2Moment.sample (coords e) ω) k (by omega)
  exact fun q => Partition.phys_interval _ (hM.rosterZ.st.pendBk q)

/-- **`LowVolC` at `F3g`** (port of `QPD5.LowVolC`). -/
def LowVolCg (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (r : RowKey'') : Prop :=
  ∀ (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool) (j : ℕ),
    CanonWitg Crec P γ L e r.1 ω H μ j → ∀ k < j,
      QPD5.LowVol ((F3g Crec P QUConst.qStar).Pr γ (ofBox e (QPT2Moment.sample (coords e) ω)))
        (QCDom.zOwn (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
          (QPT2Moment.sample (coords e) ω) k)
        (4000 * ((F3g Crec P QUConst.qStar).Pr γ (ofBox e (QPT2Moment.sample (coords e) ω))).b
          (QCDom.zOwn (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
            (QPT2Moment.sample (coords e) ω) k).st.k)

theorem lowDiamCg_of_lowVol (hγ : (F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key}
    {r : RowKey''} (h : LowVolCg Crec P γ L e r) : LowDiamCg Crec P γ L e r :=
  fun ω H μ j hw k hk =>
    QPD5.lowDiam_of_vol (pendIv_zOwng hγ hw.1 (Nat.lt_succ_of_lt hk)) (h ω H μ j hw k hk)

/-- **D5 reduced to a volume bound: `CanonLowCg` from `LowVolCg`.** -/
theorem canonLowCg_of_lowVol (hγ : (F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key}
    {r : RowKey''} (h : LowVolCg Crec P γ L e r) : CanonLowCg Crec P γ L e r :=
  canonLowCg_of_lowDiam hγ (lowDiamCg_of_lowVol hγ h)

end D5

/-! ## 3. QPExtHull: the volume bound at `F3g` -/

section Ext
open scoped Classical
open ImbrieModel PX
open PX.FC
open QPT1Def QPT1Price QPRLT1 QPRLK QPConstEx QXFinal3

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}

/-- **The low pending extents of the own local state at `F3g`** (clock `k ≤ j`) have at most
`40 a_{k+2} + 170 a_{k+1}` sites (port of `QPExt.lowVol_zOwn`). -/
theorem lowVol_zOwng (hγ : (F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key}
    {r : RowKey''} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j k : ℕ}
    (hW : RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 ω H μ j) (hk : k ≤ j) :
    QPD5.LowVol ((F3g Crec P QUConst.qStar).Pr γ (ofBox e (QPT2Moment.sample (coords e) ω)))
      (QCDom.zOwn (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
        (QPT2Moment.sample (coords e) ω) k)
      (40 * aT (k + 2) + 170 * aT (k + 1)) := by
  have hL := legal3g hγ
  set x := QPT2Moment.sample (coords e) ω
  have hM := QUSur.runM_loc hL hW ((F3g Crec P QUConst.qStar).D L) x k (by omega)
  have hH := QPExt.hullB_loc hL hW ((F3g Crec P QUConst.qStar).D L) x (t := k) (by omega)
  rw [QUDom.zOwn_eq]
  intro q hq _
  have hc := QPExt.card_le_of_hullB hH q
  have hk1 : (wPassC QUConst.qStar.par1 (WT (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (ofBox e x))
      (wRunC QUConst.qStar.par1 (WT (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (ofBox e x))
        ((F3g Crec P QUConst.qStar).D L)
        (ofBox e x) 0 (FC.fstartY ((F3g Crec P QUConst.qStar).Pr γ (ofBox e x))
          ((F3g Crec P QUConst.qStar).n γ) (maskL e r.1) (ofBox e x)
          0 L ((F3g Crec P QUConst.qStar).plus L)) I1Geom.reg0 (decH r.1.1) k)).st.k = k + 1 := hM.k
  rw [hk1] at hq
  have hb : ((F3g Crec P QUConst.qStar).Pr γ (ofBox e x)).b (k + 1) = aT (k + 2) := rfl
  rw [hb] at hq
  have hs : ((F3g Crec P QUConst.qStar).Pr γ (ofBox e x)).s = 3 := hL.sched.s
  have hG : (F3g Crec P QUConst.qStar).par.G = 216 := rfl
  have hqm : (F3g Crec P QUConst.qStar).par.qm = 17 / 10 := rfl
  have ha : (F3g Crec P QUConst.qStar).par.a (k + 1) = aT (k + 1) := rfl
  unfold QPExt.hullF at hc
  rw [hs, hG, hqm, ha] at hc
  have hq' : (((wPassC QUConst.qStar.par1 (WT (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (ofBox e x))
      (wRunC QUConst.qStar.par1 (WT (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (ofBox e x))
        ((F3g Crec P QUConst.qStar).D L)
        (ofBox e x) 0 (FC.fstartY ((F3g Crec P QUConst.qStar).Pr γ (ofBox e x))
          ((F3g Crec P QUConst.qStar).n γ) (maskL e r.1) (ofBox e x)
          0 L ((F3g Crec P QUConst.qStar).plus L)) I1Geom.reg0 (decH r.1.1) k)).st.pend.entry q).grade : ℝ) ≤
      aT (k + 2) := by exact_mod_cast hq.le
  have h0 : (0 : ℝ) ≤ aT (k + 1) := Nat.cast_nonneg _
  have : ((((wPassC QUConst.qStar.par1 (WT (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (ofBox e x))
      (wRunC QUConst.qStar.par1 (WT (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (ofBox e x))
        ((F3g Crec P QUConst.qStar).D L)
        (ofBox e x) 0 (FC.fstartY ((F3g Crec P QUConst.qStar).Pr γ (ofBox e x))
          ((F3g Crec P QUConst.qStar).n γ) (maskL e r.1) (ofBox e x)
          0 L ((F3g Crec P QUConst.qStar).plus L)) I1Geom.reg0 (decH r.1.1) k)).st.part.phys
      ((wPassC QUConst.qStar.par1 (WT (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (ofBox e x))
      (wRunC QUConst.qStar.par1 (WT (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (ofBox e x))
        ((F3g Crec P QUConst.qStar).D L)
        (ofBox e x) 0 (FC.fstartY ((F3g Crec P QUConst.qStar).Pr γ (ofBox e x))
          ((F3g Crec P QUConst.qStar).n γ) (maskL e r.1) (ofBox e x)
          0 L ((F3g Crec P QUConst.qStar).plus L)) I1Geom.reg0 (decH r.1.1) k)).st.pend.entry q).base).card : ℕ) : ℝ) ≤
      ((40 * aT (k + 2) + 170 * aT (k + 1) : ℕ) : ℝ) := by
    push_cast
    push_cast at hc
    nlinarith
  exact_mod_cast this

/-- **`LowVolCg`** at `F3g` (`4000 b`, `b = a_{k+2}`; port of `QPExt.lowVolC_F3`). -/
theorem lowVolCg_F3g (hγ : (F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key}
    {r : RowKey''} : LowVolCg Crec P γ L e r := by
  intro ω H μ j hw k hk
  have hL := legal3g hγ
  have h := lowVol_zOwng hγ hw.1 hk.le
  have hM := QUSur.runM_loc hL hw.1 ((F3g Crec P QUConst.qStar).D L) (QPT2Moment.sample (coords e) ω) k
    (by omega)
  have hk1 : (QCDom.zOwn (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
      (QPT2Moment.sample (coords e) ω) k).st.k = k + 1 := by
    rw [QUDom.zOwn_eq]; exact hM.k
  have hb : ((F3g Crec P QUConst.qStar).Pr γ (ofBox e (QPT2Moment.sample (coords e) ω))).b
      (QCDom.zOwn (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
        (QPT2Moment.sample (coords e) ω) k).st.k = aT (k + 2) := by rw [hk1]; rfl
  rw [hb]
  intro q hq h0
  refine (h q hq h0).trans ?_
  have := (aT_ratio_nat (k + 1)).1
  have e2 : aT (k + 1 + 1) = aT (k + 2) := rfl
  omega

/-- **D5 closed at `F3g`: `CanonLowCg`** (port of `QPExt.canonLowC_F3`). -/
theorem canonLowCg_F3g (hγ : (F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key}
    {r : RowKey''} : CanonLowCg Crec P γ L e r :=
  canonLowCg_of_lowVol hγ (lowVolCg_F3g hγ)

end Ext

/-! ## 4. QUZkOp: the completed runs agree on `KmBg`, and `WitAgreeC` -/

section Star
open scoped BigOperators Classical
open ImbrieModel PX QPT1Def QPT1Price QPRLT1 QLRun QXFinal3 QUZi

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {L : ℕ}
variable (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}
  {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **The two COMPLETED runs agree on `KmBg k` after the pass of every clock `k < j + 1`** (port of
`QUZi.midLoc_F3B`). -/
theorem midLoc_F3Bg (hγ : (F3g Crec P q).InRange γ) (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j)
    (hL0 : 0 < L) {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) {k : ℕ}
    (hk : k < j + 1) :
    LocEq (QUFinP.KmBg Crec P q cp r0 L e j k)
      (FC.wPassC par' (WT (F3g Crec P q) par' γ ω)
        (FC.wRunC par' (WT (F3g Crec P q) par' γ ω) ((F3g Crec P q).D L) ω 0
          (FC.fstartY ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).n γ) μ ω 0 L ((F3g Crec P q).plus L))
          I1Geom.reg0 H k))
      (FC.wPassC par' (WT (F3g Crec P q) par' γ (QPLR.wL e ω))
        (FC.wRunC par' (WT (F3g Crec P q) par' γ (QPLR.wL e ω)) ((F3g Crec P q).D L) (QPLR.wL e ω) 0
          (FC.fstartY ((F3g Crec P q).Pr γ (QPLR.wL e ω)) ((F3g Crec P q).n γ) (maskL e r)
            (QPLR.wL e ω) 0 L ((F3g Crec P q).plus L)) I1Geom.reg0 (decH r.1) k)) := by
  have hLg := QXFinal.legal_X P.densityBound hγ
  have hI := ivmidZ_F3Bg (Crec := Crec) P q hγ hW hL0 hcp hcp' hr0
  have hc : QULb.CRunCFR par' (WT (F3g Crec P q) par' γ ω) ((F3g Crec P q).D L) ω 0
      (FC.fstartY ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).n γ) μ ω 0 L ((F3g Crec P q).plus L)) H
      (QUFinP.KBg Crec P q cp r0 L e j) (QUFinP.KmBg Crec P q cp r0 L e j) (j + 1) :=
    ⟨QULk.KmT_sub_KT r0 _ _ _ L e j, QULk.KT_succ_sub_KmT r0 _ _ _ L e j,
      QULk.w_F3gg (Crec := Crec) P q (by omega) hLg r0 (QULq.gd_le_gdBg (Crec := Crec) P q γ)
        L e r ω H μ j hW⟩
  have hcW := QULb.CRunR.ofC rfl (QPLR.wit_hist hW).1 (QPLR.wit_hist hW).2
    (QULb.crunCR_wit hW (QULb.cRunCGR_wit hLg hW hc) (fun k _ => QULk.margin r0 _ _ _ L e j k))
  have hcL := locRunZ hW (QULk.KmT_sub_KT r0 _ _ _ L e j) (QULk.KT_succ_sub_KmT r0 _ _ _ L e j)
    (fun k _ => QULk.margin r0 _ _ _ L e j k) le_rfl hI.2.2.1
  exact QPLR.locEq_trans (QULb.midCR _ _ _ _ _ _ _ _ hcW k hk)
    (QPLR.locEq_trans (hI.2.1 k hk) (QUZ.C.midCZ _ _ _ _ _ _ _ _ hcL k hk).symm)

end Star

section Star2
open scoped Classical
open ImbrieModel PX
open QPT1Price QPRLT1 QPRLK QXFinal3

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}

/-- **`QPD4.WitAgreeC` at `F3g Crec P qStar` from `CanonLowCg` alone** (port of `QUZi.witAgreeC_qStar'`). -/
theorem witAgreeC_qStar'g (hγ : (F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key} {n : ℕ}
    {r : RowKey''} (hL : 0 < L) (hc : CanonLowCg Crec P γ L e r) :
    QPD4.WitAgreeC (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r := by
  refine ⟨fun ω hω k hk => ?_⟩
  obtain ⟨hu, j, hA, hB, hj, hkey, hm, -⟩ := hω
  have hW : RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 ω
      (QPD4.hR (F3g Crec P QUConst.qStar) γ ω L j) (SB.mask ((F3g Crec P QUConst.qStar).n γ) ω) j :=
    ⟨hu, hA, rfl, hB, hj, hkey, hm⟩
  have hjo : jOf (F3g Crec P QUConst.qStar).par e = j :=
    QUSur.jOf_wit (QXFinal.legal_X P.densityBound hγ) hW
  have hkj : k < j := by rw [← hjo]; exact hk
  obtain ⟨j', hsub, hcan, hlow⟩ := hc ω _ _ j ⟨hW, j, le_rfl, rfl⟩ k hkj
  have hloc := midLoc_F3Bg (Crec := Crec) P QUConst.qStar hγ hW hL (cp := 4000) (r0 := 0)
    (by norm_num) le_rfl (by norm_num) (Nat.lt_succ_of_lt hkj)
  have hag := QUDom.locEq_canon_own (r := r) hcan hloc
  refine ⟨j', hsub, ?_, QUDom.pendAgree_of_locEq hag hlow⟩
  obtain ⟨e', -⟩ := hag
  exact e'.k_eq

end Star2

open ImbrieModel in
/-- **HEADLINE: `QPD4.WitAgreeC` at `F3g Crec P qStar`, no hypothesis beyond the `γ` range and `0 < L`**
(port of `QPD4.witAgreeC_F3`). -/
theorem witAgreeC_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : ImbrieModel.DisorderLaw} {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key} {n : ℕ}
    {r : QPRLK.RowKey''} (hL : 0 < L) :
    QPD4.WitAgreeC (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r :=
  witAgreeC_qStar'g hγ hL (canonLowCg_F3g hγ)

end QFTyIWit
