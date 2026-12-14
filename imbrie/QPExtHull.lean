import imbrie.QPExtReg
import imbrie.QUSwWit
import imbrie.QPD5Word
import imbrie.QPS6eRunZ
import imbrie.QPRun
import imbrie.I1WRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QPConstExGeom

/-! # QPExtHull · extent against grade on the local run, the filtered runs, and the three consumers

Log: `QP_EXT_log.md`.

**The invariant** (`HullB Y f`): every pending record `q` of `Y` has its extent `phys (base q)` inside an
integer interval `I` with `|I| ≤ f (grade q)`. With `f p = (4/3)(10 s p + G a_{t+1}/q₋)` (`hullF`) it holds

* along the LOCAL run of a row witness (restricted history, free mask), every clock `t ≤ j + 1`, every sample
  and rule (`hullB_loc`): `QCHull.hull_pend` with `QUSw.wfReg_restrict` (well-formed restricted register),
  GF's roster (`QUSur.runM_loc`) and `QPExt.regBound_loc`;
* along ANY skeleton zero-filtered completed run `QPS6eIv.runF` (identity included), at the pass state and the
  filtered state `zS`, whenever it holds at the pass state of the unfiltered run (`hullB_runF`): `HullB` is
  roster data (`hullB_of_rIso`), and both runs have the roster of the formal run (`QULe.sameRoster_run`,
  `QPS6eRun.sameRoster_runF`, `QPS6eRun.sameRoster_zS`); `hullB_loc_runF` for the local runs.

At `F3` (`s = 3`, `G = 216`, `q₋ = 17/10`, `a = aT`): `|ext| ≤ 40 p + (8640/51) a_{t+1} ≤ 40 p + 170 a_{t+1}`.

**Consumers.**
* D5: **`lowVol_zOwn`** (volume `≤ 40 a_{k+2} + 170 a_{k+1}` for grade `< b = a_{k+2}`), **`lowVolC_F3`**
  (`QPD5.LowVolC`, `4000 b`), hence **`canonLowC_F3`** (`QPD4.CanonLowC`, no hypothesis left).
* Dan's `hext` for the local run (`hext_loc`, in `QCHull.hull_low`'s form), and the corresponding hull
  bound on the filtered local run (`hullB_loc_runF`).
* D8: `PendSpanLow` (low pending extents span `< ℓ` cells of any partition; `pendSpanLow_of_hullB`),
  `RingZoneSepLow`, `ringZoneSepLow_of_span`. `PendSpan` for ALL grades is not provable from a grade-linear
  bound (log §4). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun

namespace QPExt

open I1WRun PX.FC PX.GF

variable {L : ℕ}

/-! ## 1. The invariant, and its transfer along renamings of rosters -/

/-- **Extent against grade**: every pending extent lies in an integer interval of length `≤ f (grade)`. -/
def HullB (Y : GState L) (f : ℕ → ℝ) : Prop :=
  ∀ q : Y.st.pend.idx, ∃ I : PP.Iv, Y.st.part.phys (Y.st.pend.entry q).base ⊆ clip L I ∧
    (I.len : ℝ) ≤ f (Y.st.pend.entry q).grade

/-- The bound of `QCHull.hull_pend`: `(4/3)(10 s p + G a_{t+1}/q₋)`. -/
def hullF (s : ℕ) (par : PP.RegParams) (t : ℕ) (p : ℕ) : ℝ :=
  4 / 3 * (10 * s * (p : ℝ) + par.G * par.a (t + 1) / par.qm)

/-- **`HullB` is roster data.** -/
theorem hullB_of_rIso {Y Y' : GState L} (e : I1QRel.RIso Y Y') {f : ℕ → ℝ} (h : HullB Y' f) :
    HullB Y f := by
  intro q
  obtain ⟨I, hI, hl⟩ := h (e.ep q)
  rw [(I1RLDefs.rPendBook e q).2] at hI
  rw [(e.pend_meta q).1] at hl
  exact ⟨I, hI, hl⟩

theorem hullB_of_same {Y Y' : GState L} (h : I1QRel.SameRoster Y Y') {f : ℕ → ℝ} (h' : HullB Y' f) :
    HullB Y f :=
  let ⟨e⟩ := h; hullB_of_rIso e h'

/-- A hull bound gives a volume bound. -/
theorem card_le_of_hullB {Y : GState L} {f : ℕ → ℝ} (h : HullB Y f) (q : Y.st.pend.idx) :
    ((Y.st.part.phys (Y.st.pend.entry q).base).card : ℝ) ≤ f (Y.st.pend.entry q).grade := by
  obtain ⟨I, hI, hl⟩ := h q
  have h1 := (Finset.card_le_card hI).trans (QULk.card_clip_le I)
  have h1' : ((Y.st.part.phys (Y.st.pend.entry q).base).card : ℝ) ≤ I.len := by exact_mod_cast h1
  linarith

/-- **`QCHull.hull_pend` in `HullB` form.** -/
theorem hullB_of_hull {par : PP.RegParams} {t : ℕ} {R : PP.Reg} {P : Params} {Y : GState L}
    (hWF : PP.WFReg par t R) (hPC : PCoh Y.st R)
    (hbk : ∀ q, Y.st.part.IsBooking (Y.st.pend.entry q).base) (h3 : P3 P Y) (hreg : RegBound P Y) :
    HullB Y (hullF P.s par t) := fun q => by
  obtain ⟨I, -, hI, hl⟩ := QCHull.hull_pend hWF hPC hbk h3 hreg q
  exact ⟨I, hI, hl⟩

/-! ## 2. The local run of a row witness -/

section Loc
open QPT1Def QPT1Price QPRLT1 QPRLK
variable {F : RuleFam} {par' : I1FRun.Params} {γ C θ0 β' : ℝ} {K : Count.Consts}
  {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **The invariant on the local run** (pass state of clock `t ≤ j + 1`, every sample `x` and rule `D`):
every pending extent lies in an interval of at most `(4/3)(10 s p + G a_{t+1}/q₋)` sites. -/
theorem hullB_loc (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ) {t : ℕ} (ht : t ≤ j + 1) :
    HullB (wPassC par' (WT F par' γ (ofBox e x)) (wRunC par' (WT F par' γ (ofBox e x)) D (ofBox e x) 0
        (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) t))
      (hullF (F.Pr γ (ofBox e x)).s F.par t) := by
  have hM := QUSur.runM_loc hL hW D x t ht
  have hWF : PP.WFReg F.par t (wRunC par' (WT F par' γ (ofBox e x)) D (ofBox e x) 0
      (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) t).F := by
    have hF : (wRunC par' (WT F par' γ (ofBox e x)) D (ofBox e x) 0
        (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) t).F = I1Geom.fReg F.par (decH r.1) t := hM.F
    rw [hF, QUGCdReg.fReg_decH hW ht]
    exact QUSw.wfReg_restrict (QUGSep.admG_wit hW) (Qiv e) t
  exact hullB_of_hull hWF ⟨hM.pcoh.stored, hM.pcoh.free⟩ hM.rosterZ.st.pendBk hM.rosterZ.p3
    (regBound_loc hL hW D x t ht).2

/-- **Dan's `hext` on the local run** (the form `QCHull.hull_low` produces and `QCZone.ringZoneSepZ_of_len`
reads): with `s = 3`, every pending record of grade `< b` has its extent in an interval of `≤ ℓ` sites as
soon as `40 b + (4/3) G a_{t+1}/q₋ ≤ ℓ`. -/
theorem hext_loc (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ) {t : ℕ} (ht : t ≤ j + 1)
    {b ℓ : ℕ} (hℓ : 40 * (b : ℝ) + 4 / 3 * (F.par.G * F.par.a (t + 1) / F.par.qm) ≤ ℓ) :
    ∀ q : (wPassC par' (WT F par' γ (ofBox e x)) (wRunC par' (WT F par' γ (ofBox e x)) D (ofBox e x) 0
        (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) t)).st.pend.idx,
      ((wPassC par' (WT F par' γ (ofBox e x)) (wRunC par' (WT F par' γ (ofBox e x)) D (ofBox e x) 0
        (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) t)).st.pend.entry q).grade < b →
      ∃ I : PP.Iv, (wPassC par' (WT F par' γ (ofBox e x)) (wRunC par' (WT F par' γ (ofBox e x)) D
          (ofBox e x) 0 (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L))
          I1Geom.reg0 (decH r.1) t)).st.part.phys
          ((wPassC par' (WT F par' γ (ofBox e x)) (wRunC par' (WT F par' γ (ofBox e x)) D (ofBox e x) 0
            (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
            (decH r.1) t)).st.pend.entry q).base ⊆ clip L I ∧ I.len ≤ ℓ := by
  intro q hq
  obtain ⟨I, hI, hl⟩ := hullB_loc hL hW D x ht q
  refine ⟨I, hI, ?_⟩
  have hs : ((F.Pr γ (ofBox e x)).s : ℝ) = 3 := by exact_mod_cast hL.sched.s
  generalize ((wPassC par' (WT F par' γ (ofBox e x)) (wRunC par' (WT F par' γ (ofBox e x)) D (ofBox e x) 0
        (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) t)).st.pend.entry q).grade = p at hq hl
  have hq' : (p : ℝ) ≤ b := by exact_mod_cast hq.le
  unfold hullF at hl
  rw [hs] at hl
  have : (I.len : ℝ) ≤ ℓ := by linarith
  exact_mod_cast this

end Loc

/-! ## 3. Zero-filtered runs -/

section Filt
variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist} {fl : ℕ → GState L → GState L}

/-- **The invariant passes to every skeleton zero-filtered run** (`QPS6eIv.runF`, identity included): at the
pass state and at the filtered state `zS` of clock `j`, from the pass state of the unfiltered run. -/
theorem hullB_runF (hfl : QPS6eRun.ZeroFilter fl) (hk : Y0.st.k = 1)
    (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (hP : W.P.Valid) (hgf : I1QPass.PendGF Y0.st) (j : ℕ)
    {f : ℕ → ℝ} (h : HullB (wPassC par W (wRunC par W D ω o Y0 F0 H j)) f) :
    HullB (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H fl j)) f ∧
      HullB (QPS6eIv.zS par W D ω o Y0 F0 H fl j) f := by
  have hA := (QULe.sameRoster_run (par := par) (W := W) (D := D) (ω := ω) (o := o) (Y0 := Y0) (F0 := F0)
    (H := H) hk hs hP hgf j).2
  have hB := (QPS6eRun.sameRoster_runF (par := par) (W := W) (D := D) (ω := ω) (o := o) (Y0 := Y0)
    (F0 := F0) (H := H) hfl hk hs hP hgf j).2
  have hZ := QPS6eRun.sameRoster_zS (par := par) (W := W) (D := D) (ω := ω) (o := o) (Y0 := Y0) (F0 := F0)
    (H := H) hfl hk hs hP hgf j
  have hA' := I1QRel.sameRoster_equivalence.symm hA
  exact ⟨hullB_of_same (I1QRel.sameRoster_equivalence.trans hB hA') h,
    hullB_of_same (I1QRel.sameRoster_equivalence.trans hZ hA') h⟩

end Filt

section LocF
open QPT1Def QPT1Price QPRLT1 QPRLK
variable {F : RuleFam} {par' : I1FRun.Params} {γ C θ0 β' : ℝ} {K : Count.Consts}
  {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **The invariant on every zero-filtered local run** (ghost option (e) included), pass state and
filtered state `zS`, every clock `t ≤ j + 1`, sample and rule. -/
theorem hullB_loc_runF (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ) {t : ℕ} (ht : t ≤ j + 1)
    {fl : ℕ → GState L → GState L} (hfl : QPS6eRun.ZeroFilter fl) :
    HullB (wPassC par' (WT F par' γ (ofBox e x)) (QPS6eIv.runF par' (WT F par' γ (ofBox e x)) D (ofBox e x) 0
        (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) fl t)) (hullF (F.Pr γ (ofBox e x)).s F.par t) ∧
      HullB (QPS6eIv.zS par' (WT F par' γ (ofBox e x)) D (ofBox e x) 0
        (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) fl t) (hullF (F.Pr γ (ofBox e x)).s F.par t) := by
  have hs0 := QUSur.startM_free hL (ofBox e x) (maskL e r) (ofBox e x) 0 (F.plus L)
  exact hullB_runF hfl hs0.k (decH_sorted r.1) (PX.SJ.withRq_valid F.bp (F.P γ) (ofBox e x) 0 hL.valid)
    hs0.roster.st.pendGF t (hullB_loc hL hW D x ht)

end LocF

/-! ## 4. D5 at `F3`: `LowVolC`, hence `CanonLowC` -/

section D5
open QPT1Def QPT1Price QPRLT1 QPRLK QPConstEx
variable {P : DisorderLaw} {γ : ℝ}

/-- **The low pending extents of the own local state at `F3`** (clock `k ≤ j`) have at most
`40 a_{k+2} + 170 a_{k+1}` sites (every low record, zero or not). -/
theorem lowVol_zOwn (hγ : (QPD4.F3s P).InRange γ) {L : ℕ} {e : CD.Key} {r : RowKey''} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j k : ℕ}
    (hW : RowWit (QPD4.F3s P) QUConst.qStar.par1 γ L e r.1 ω H μ j) (hk : k ≤ j) :
    QPD5.LowVol ((QPD4.F3s P).Pr γ (ofBox e (QPT2Moment.sample (coords e) ω)))
      (QCDom.zOwn (QPD4.F3s P) QUConst.qStar.par1 γ L e r (QPT2Moment.sample (coords e) ω) k)
      (40 * aT (k + 2) + 170 * aT (k + 1)) := by
  have hL := QPD4.legal3 hγ
  set x := QPT2Moment.sample (coords e) ω
  have hM := QUSur.runM_loc hL hW ((QPD4.F3s P).D L) x k (by omega)
  have hH := hullB_loc hL hW ((QPD4.F3s P).D L) x (t := k) (by omega)
  rw [QUDom.zOwn_eq]
  intro q hq _
  have hc := card_le_of_hullB hH q
  have hk1 : (wPassC QUConst.qStar.par1 (WT (QPD4.F3s P) QUConst.qStar.par1 γ (ofBox e x))
      (wRunC QUConst.qStar.par1 (WT (QPD4.F3s P) QUConst.qStar.par1 γ (ofBox e x)) ((QPD4.F3s P).D L)
        (ofBox e x) 0 (FC.fstartY ((QPD4.F3s P).Pr γ (ofBox e x)) ((QPD4.F3s P).n γ) (maskL e r.1) (ofBox e x)
          0 L ((QPD4.F3s P).plus L)) I1Geom.reg0 (decH r.1.1) k)).st.k = k + 1 := hM.k
  rw [hk1] at hq
  have hb : ((QPD4.F3s P).Pr γ (ofBox e x)).b (k + 1) = aT (k + 2) := rfl
  rw [hb] at hq
  have hs : ((QPD4.F3s P).Pr γ (ofBox e x)).s = 3 := hL.sched.s
  have hG : (QPD4.F3s P).par.G = 216 := rfl
  have hqm : (QPD4.F3s P).par.qm = 17 / 10 := rfl
  have ha : (QPD4.F3s P).par.a (k + 1) = aT (k + 1) := rfl
  unfold hullF at hc
  rw [hs, hG, hqm, ha] at hc
  have hq' : (((wPassC QUConst.qStar.par1 (WT (QPD4.F3s P) QUConst.qStar.par1 γ (ofBox e x))
      (wRunC QUConst.qStar.par1 (WT (QPD4.F3s P) QUConst.qStar.par1 γ (ofBox e x)) ((QPD4.F3s P).D L)
        (ofBox e x) 0 (FC.fstartY ((QPD4.F3s P).Pr γ (ofBox e x)) ((QPD4.F3s P).n γ) (maskL e r.1) (ofBox e x)
          0 L ((QPD4.F3s P).plus L)) I1Geom.reg0 (decH r.1.1) k)).st.pend.entry q).grade : ℝ) ≤
      aT (k + 2) := by exact_mod_cast hq.le
  have h0 : (0 : ℝ) ≤ aT (k + 1) := Nat.cast_nonneg _
  have : ((((wPassC QUConst.qStar.par1 (WT (QPD4.F3s P) QUConst.qStar.par1 γ (ofBox e x))
      (wRunC QUConst.qStar.par1 (WT (QPD4.F3s P) QUConst.qStar.par1 γ (ofBox e x)) ((QPD4.F3s P).D L)
        (ofBox e x) 0 (FC.fstartY ((QPD4.F3s P).Pr γ (ofBox e x)) ((QPD4.F3s P).n γ) (maskL e r.1) (ofBox e x)
          0 L ((QPD4.F3s P).plus L)) I1Geom.reg0 (decH r.1.1) k)).st.part.phys
      ((wPassC QUConst.qStar.par1 (WT (QPD4.F3s P) QUConst.qStar.par1 γ (ofBox e x))
      (wRunC QUConst.qStar.par1 (WT (QPD4.F3s P) QUConst.qStar.par1 γ (ofBox e x)) ((QPD4.F3s P).D L)
        (ofBox e x) 0 (FC.fstartY ((QPD4.F3s P).Pr γ (ofBox e x)) ((QPD4.F3s P).n γ) (maskL e r.1) (ofBox e x)
          0 L ((QPD4.F3s P).plus L)) I1Geom.reg0 (decH r.1.1) k)).st.pend.entry q).base).card : ℕ) : ℝ) ≤
      ((40 * aT (k + 2) + 170 * aT (k + 1) : ℕ) : ℝ) := by
    push_cast
    push_cast at hc
    nlinarith
  exact_mod_cast this

/-- **`QPD5.LowVolC` at `F3`** (`4000 b`, `b = a_{k+2}`): `40 a_{k+2} + 170 a_{k+1} ≤ 210 a_{k+2}`. -/
theorem lowVolC_F3 (hγ : (QPD4.F3s P).InRange γ) {L : ℕ} {e : CD.Key} {r : RowKey''} :
    QPD5.LowVolC P γ L e r := by
  intro ω H μ j hw k hk
  have hL := QPD4.legal3 hγ
  have h := lowVol_zOwn hγ hw.1 hk.le
  have hM := QUSur.runM_loc hL hw.1 ((QPD4.F3s P).D L) (QPT2Moment.sample (coords e) ω) k (by omega)
  have hk1 : (QCDom.zOwn (QPD4.F3s P) QUConst.qStar.par1 γ L e r (QPT2Moment.sample (coords e) ω) k).st.k =
      k + 1 := by
    rw [QUDom.zOwn_eq]; exact hM.k
  have hb : ((QPD4.F3s P).Pr γ (ofBox e (QPT2Moment.sample (coords e) ω))).b
      (QCDom.zOwn (QPD4.F3s P) QUConst.qStar.par1 γ L e r (QPT2Moment.sample (coords e) ω) k).st.k =
      aT (k + 2) := by rw [hk1]; rfl
  rw [hb]
  intro q hq h0
  refine (h q hq h0).trans ?_
  have := (aT_ratio_nat (k + 1)).1
  have e2 : aT (k + 1 + 1) = aT (k + 2) := rfl
  omega

/-- **D5 closed at `F3`: `QPD4.CanonLowC`** (with `QPD5.canonLowC_of_lowVol`). -/
theorem canonLowC_F3 (hγ : (QPD4.F3s P).InRange γ) {L : ℕ} {e : CD.Key} {r : RowKey''} :
    QPD4.CanonLowC P γ L e r :=
  QPD5.canonLowC_of_lowVol hγ (lowVolC_F3 hγ)

end D5

/-! ## 5. D8: the span of the low pending extents -/

section D8

/-- One site to the right moves the cell index by at most one; by induction, `d` sites by at most `d`. -/
theorem cellOf_le_add (PF : Partition L) :
    ∀ d (y z : Fin L), z.val = y.val + d → (PF.cellOf z).val ≤ (PF.cellOf y).val + d := by
  intro d
  induction d with
  | zero =>
    intro y z h
    have : z = y := Fin.ext (by omega)
    rw [this]; omega
  | succ d ih =>
    intro y z h
    have hm : y.val + d < L := by have := z.isLt; omega
    have h1 := ih y ⟨y.val + d, hm⟩ rfl
    have hz : z = ⟨(⟨y.val + d, hm⟩ : Fin L).val + 1, by have := z.isLt; simp only; omega⟩ :=
      Fin.ext (by simp only; omega)
    have h2 := I1RPCell.cellOf_succ PF ⟨y.val + d, hm⟩ (by have := z.isLt; simp only; omega)
    rw [hz, h2]
    split_ifs <;> omega

/-- Two sites of an interval of `≤ ℓ` sites lie in cells of `PF` at index distance `< ℓ`. -/
theorem dist_cellOf_lt (PF : Partition L) {I : PP.Iv} {ℓ : ℕ} (hI : I.len ≤ ℓ) {y z : Fin L}
    (hy : y ∈ clip L I) (hz : z ∈ clip L I) : Nat.dist (PF.cellOf y : ℕ) (PF.cellOf z : ℕ) < ℓ := by
  have hy' := mem_clip.1 hy
  have hz' := mem_clip.1 hz
  have e1 := QCZone.len_eq I
  have key : ∀ a b : Fin L, a ∈ clip L I → b ∈ clip L I → a ≤ b →
      Nat.dist (PF.cellOf a : ℕ) (PF.cellOf b : ℕ) < ℓ := by
    intro a b ha hb hab
    have ha' := mem_clip.1 ha
    have hb' := mem_clip.1 hb
    have hab' : a.val ≤ b.val := hab
    have h1 := cellOf_le_add PF (b.val - a.val) a b (by omega)
    have h2 : (PF.cellOf a).val ≤ (PF.cellOf b).val := I1RPCell.cellOf_mono PF hab
    unfold Nat.dist
    omega
  rcases le_total y z with h | h
  · exact key y z hy hz h
  · rw [Nat.dist_comm]; exact key z y hz hy h

/-- **The low pending extents span fewer than `w` cells of `PF`** (`QPD8b.PendSpan` restricted to grade
`< b`). -/
def PendSpanLow (PF : Partition L) (Z : GState L) (b w : ℕ) : Prop :=
  ∀ q : Z.st.pend.idx, (Z.st.pend.entry q).grade < b → QUGCeZone.SpanLt PF (QPD8.ext Z q) w

/-- **`PendSpanLow` from the hull bound**: with `f p ≤ ℓ` for `p < b`, the low extents span `< ℓ` cells of
ANY partition. -/
theorem pendSpanLow_of_hullB (PF : Partition L) {Z : GState L} {f : ℕ → ℝ} (h : HullB Z f) {b ℓ : ℕ}
    (hf : ∀ p < b, f p ≤ ℓ) : PendSpanLow PF Z b ℓ := by
  intro q hq y hy z hz
  obtain ⟨I, hI, hl⟩ := h q
  have hl' : I.len ≤ ℓ := by have := hl.trans (hf _ hq); exact_mod_cast this
  exact dist_cellOf_lt PF hl' (hI hy) (hI hz)

/-- **`RingZoneSepR` for the low records**: a pending record of grade `< b` whose extent meets a ring guard
misses the zone box of radius `ρ ≥ w − 1`. -/
def RingZoneSepLow (Z : GState L) (b : ℕ) (ringG : Finset (Fin L) → Prop) (Zn : Finset (Fin L)) : Prop :=
  ∀ q : Z.st.pend.idx, (Z.st.pend.entry q).grade < b →
    (∃ G, ringG G ∧ ¬ Disjoint (QPD8.ext Z q) G) → Disjoint (QPD8.ext Z q) Zn

theorem ringZoneSepLow_of_span {PF : Partition L} {RC : Finset (Fin PF.n)} {Z : GState L}
    {ringG : Finset (Fin L) → Prop} {b w ρ : ℕ}
    (hG : ∀ G, ringG G → ∀ y ∈ G, PF.cellOf y ∈ RC) (hs : PendSpanLow PF Z b w) (hw : w ≤ ρ + 1) :
    RingZoneSepLow Z b ringG (QUGCeZone.boxZ PF RC ρ) := by
  rintro q hq ⟨G, hG', hm⟩
  obtain ⟨y, hyE, hyG⟩ := Finset.not_disjoint_iff.1 hm
  rw [Finset.disjoint_left]
  intro z hzE hzB
  have h1 := QUGCeZone.mem_boxZ.1 hzB _ (hG G hG' y hyG)
  have h2 := hs q hq y hyE z hzE
  rw [Nat.dist_comm] at h2
  omega

end D8

end QPExt
