import imbrie.QUZjGate
import imbrie.QUZiForm
import imbrie.QUZiPass
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.I1RLDefs
import imbrie.QUZfDefs
import imbrie.QPConstExGeom
import imbrie.QXFinal3

/-! # QUZjForm · `ClockF` on the local formal run; the local pass with the gate as input (block `QUZj`)

Log `imbrie/QU_ZJ_log.md` §3.

* `fZL`: the local formal run; `bareF_fZL`: the bare clause `BareF` along it (start, `bareF_gpassF`,
  `bareF_step` through `QULe.fZ_succ_st`);
* `recD_fZL_F3`: the selected-record diameter `≤ 348 aT(k+1)` on the local FORMAL state (roster identity
  with the completed state `QULh.sameRoster_loc`, then Lemma N on the completed state's register);
* `cellD_fZL`: the cell diameter `cellB` on the local formal state (same partition, `QULfVal.part_eq`);
* `ClockFIn` (the three per-clock facts of the formal state NOT derived here: Hermiticity after the pass,
  (G4) at the formal intermediate state, tables inside one cell) and **`clockF_F3`** (item 3): QUZi's
  `ClockF` at clock `k ≤ j` of the local formal run, `F3`, QULk's final families, from `ClockFIn`, the
  metadata assignment clauses `QULh.AsgMR` of the formal intermediate state at `Km k`, and sources;
* `regF_loc`: QUZf's `RegF` along the local completed run (`regF_run` with `QUGCdReg`'s register facts);
* **`passZ_locZ`**: QUZi's `passZ_loc` with the gate input `miss` (cores of gate `≠ 1` miss `Kg k`) in
  place of QULi's global local clocks (whose only use there was `QULp.miss_loc`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZi

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP PX.FH I1OpRun I1OpStep I1WRun QPRun QPT1Def QPT1Price
  QPRLT1 I1RLDefs QUZ

variable {L : ℕ}

/-- The local formal run of a row (`QPLR.fZ` at the local sample, mask and history). -/
abbrev fZL (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder)
    (k : ℕ) : GState L :=
  QPLR.fZ (WT F par' γ (QPLR.wL e ω)) (F.D L)
    (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
    (decH r.1) k

section Loc
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **`BareF` along the local formal run** (every clock). -/
theorem bareF_fZL (k : ℕ) : BareF (fZL F par' γ L e r ω k).st := by
  induction k with
  | zero =>
    have h0 := QUSup.startS_fstartY_any (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L
      (F.plus L)
    exact fun j src hk => ⟨h0.s.diag j, h0.s.bare j src hk⟩
  | succ k ih =>
    rw [QULe.fZ_succ_st (par := par') (ω := QPLR.wL e ω) (o := 0) rfl (decH_sorted r.1) k]
    exact bareF_step _ _ _ (bareF_gpassF _ ih)

/-- Cell bounds are carried by an equality of partitions. -/
theorem cellD_congr {Pt Pt' : Partition L} (h : Pt = Pt') {C : ℕ}
    (hc : ∀ c, ∀ a ∈ Pt.cell c, ∀ b ∈ Pt.cell c, b.val ≤ a.val + C) :
    ∀ c, ∀ a ∈ Pt'.cell c, ∀ b ∈ Pt'.cell c, b.val ≤ a.val + C := by
  subst h
  exact hc

/-- Tables inside one cell are carried by an equality of partitions. -/
theorem cell_congr {Pt Pt' : Partition L} (h : Pt = Pt') {S : Finset (Fin L)} (hc : ∃ c, S ⊆ Pt.cell c) :
    ∃ c, S ⊆ Pt'.cell c := by
  subst h
  exact hc

/-- **The cells of the local formal state at clock `t ≤ j + 1` span at most `cellB F t` sites.** -/
theorem cellD_fZL (hW : RowWit F par' γ L e r ω H μ j) (hamono : Monotone (PX.FH.FPar.ofReg F.par).a)
    {t : ℕ} (ht : t ≤ j + 1) :
    ∀ c, ∀ a ∈ (fZL F par' γ L e r ω t).st.part.cell c, ∀ b ∈ (fZL F par' γ L e r ω t).st.part.cell c,
      b.val ≤ a.val + cellB F t :=
  cellD_congr (QULfVal.part_eq par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0 _ I1Geom.reg0
    (decH r.1) rfl (decH_sorted r.1) t)
    (cellD_locB hW hamono (F.D L) (QPT2Moment.sample (coords e) ω) ht)

/-- **`RegF` along the local completed run** (every clock `k ≤ j`, any input, any rule). -/
theorem regF_loc (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ) {k : ℕ}
    (hk : k < j + 1) : RegF (QUGCbStmt.runLD F par' γ L e r D x k) := by
  have h0 : PX.GF.StartS (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) :=
    QUSup.startS_fstartY_any _ (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)
  have hfb : I1VFrame.FBf (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L
      (F.plus L)).st (cc I1Geom.reg0) := by
    intro c i _
    show Commute (((1 : unitaryGroup (Config L) ℂ)) : Op L) (I1FTens.Zs i)
    rw [OneMemClass.coe_one]
    exact Commute.one_left _
  exact regF_run par' (WT F par' γ (ofBox e x)) D (ofBox e x) 0 _ I1Geom.reg0 (decH r.1) (j + 1) h0.herm
    hfb rfl rfl h0.notab (fun k hk => QUGCdReg.reg_runLD hW D x (by omega))
    (fun k hk => QUGCdReg.cells_runLD hW D x (by omega))
    (fun k hk => QUGCdReg2.gcell_runLD hW D x (by omega)) k hk

/-- **QUZi's `passZ_loc` with the gate as input** (`hmiss`: every core of the local run of gate `≠ 1` misses
`Kg k`; QUZi's version derived it from QULi's global local clocks through `QULp.miss_loc`). -/
theorem passZ_locZ {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    {K Kg Km : ℕ → Finset (Fin L)} (hmg : ∀ k, Km k ⊆ Kg k) (hgK : ∀ k, Kg k ⊆ K k)
    {k : ℕ} (hk : k < j + 1) {D : ℕ}
    (hdF : QLPass.AllDiam D (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r)
      (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))
    (hdC : QLPass.AllDiam D (QULfLoc.runLoc F par' γ L e r ω k).Y)
    (hreach : ∀ x ∈ Km k, ∀ y : Fin L, y.val ≤ x.val + D → x.val ≤ y.val + D → y ∈ Kg k)
    (hmiss : ∀ c ∈ I1WPrim.coreUnits (L := L) (QULfLoc.runLoc F par' γ L e r ω k).F
        (QULfLoc.runLoc F par' γ L e r ω k).gt, c.2 ≠ 1 → Disjoint c.1 (Kg k))
    (hzc : ZC (K k) (QULfLoc.runLoc F par' γ L e r ω k)) (hreg : RegF (QULfLoc.runLoc F par' γ L e r ω k))
    {Zn' : Finset (Fin L)} (hzF : QUSv.ZInv Zn' (fZL F par' γ L e r ω k).st) (hKmF : Km k ⊆ Zn') :
    QUZ.C.PassCZ par' (WT F par' γ (QPLR.wL e ω)) (K k) (Km k) (K k) Zn'
      (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k)
      (fZL F par' γ L e r ω k) := by
  have hmK : Km k ⊆ K k := (hmg k).trans (hgK k)
  have hcl : QLShell.AllClos (Km k) (Kg k) (QULfLoc.runLoc F par' γ L e r ω k).Y :=
    QLPass.allClos_of_diam hdC hreach
  have hclK := QULfAsm.allClos_mono hcl (hgK k)
  have hreachK : ∀ x ∈ Km k, ∀ y : Fin L, y.val ≤ x.val + D → x.val ≤ y.val + D → y ∈ K k :=
    fun x hx y h1 h2 => hgK k (hreach x hx y h1 h2)
  obtain ⟨e'⟩ := (QULh.sameRoster_loc (L := L) (par' := par') (e := e) (r := r) (ω := ω) hL k).1
  have hM := (QULh.minv_runL hL hW k (by omega)).1
  have h0 := QULh.minv_start hL (QPLR.wL e ω) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
  have hgf := QULj.gf_wRunC (par := par') (W := WT F par' γ (QPLR.wL e ω)) (D := F.D L)
    (ω := QPLR.wL e ω) (o := 0) (F0 := I1Geom.reg0) (H := decH r.1) rfl (decH_sorted r.1)
    (PX.SJ.withRq_valid F.bp (F.P γ) (QPLR.wL e ω) 0 hL.valid) h0.pendGF h0.gf k
  have hb := QULp.book_of_rIso e' hM.book
  have hA := QUGSep.admG_wit hW
  have hd := QUGSep.coreUnits_disjoint (cpar := par') (W := WT F par' γ (QPLR.wL e ω)) (D := F.D L)
    (ω := QPLR.wL e ω) (o := 0)
    (Y0 := FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L))
    rfl hA (decH_sorted r.1) (QUGSep.sep_loc hW)
    (fun β hβ => (hA.2.2 β ((QUGSep.mem_loc hW).1 hβ).1).BS) (fun β hβ => ((QUGSep.mem_loc hW).1 hβ).1) k
  have h1 : GateOne (Km k) (QULfLoc.runLoc F par' γ L e r ω k) := gateOne_of_miss hmiss (hmg k)
  have hsup : ∀ i, (QULfLoc.runLoc F par' γ L e r ω k).Y.st.part.phys
      ((QULfLoc.runLoc F par' γ L e r ω k).Y.st.ord.entry i).book ⊆ Km k →
      MFI.SupportedOn ((QULfLoc.runLoc F par' γ L e r ω k).Y.st.part.phys
        ((QULfLoc.runLoc F par' γ L e r ω k).Y.st.ord.entry i).book)
        ((QULfLoc.runLoc F par' γ L e r ω k).Y.st.ord.entry i).op :=
    fun i hi => hzc.s.ordIn i (hi.trans hmK)
  refine ⟨QULfLG.lg_recClosS par' (WT F par' γ (QPLR.wL e ω)) _ (Km k)
      (locSplitZ par' hzc hreg hmK h1) hd hb hsup (QULfGate.hg_of_miss hmiss hcl hb (hmg k)),
    QULfVal.nearOK_of hgf hb (QULp.bb_of_rIso e' hM.bb) hclK,
    I1RPRun.NearOK.of hM.nearInv
      (I1RPRun.posClos_of_diam (QULk.posDiam_of_allDiam hdF) hreachK),
    ⟨QLShell.SameVal.refl _, hzc.s, hzF, hmK, hKmF, hclK, QLPass.allClos_of_diam hdF hreachK,
      QULfVal.rq_of_part _ (QULfVal.part_eq par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0 _
        I1Geom.reg0 (decH r.1) rfl (decH_sorted r.1) k)⟩⟩

end Loc

/-! ## Item 3 at `F3` -/

section F3
open QPConstEx QXFinal3

variable (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
  {Kc : Count.Consts} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
  {μ : ℤ → Bool} {j : ℕ}

/-- **The selected-record diameter on the local FORMAL state at `F3`**: `b ≤ a + 348 aT(t+1)`. -/
theorem recD_fZL_F3 (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) {t : ℕ} (ht : t ≤ j + 1) :
    ∀ i ∈ Weak.sel ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω t).st,
    ∀ a ∈ (fZL (F3 P q) par' γ L e r ω t).st.part.phys ((fZL (F3 P q) par' γ L e r ω t).st.ord.entry i).book,
      ∀ b ∈ (fZL (F3 P q) par' γ L e r ω t).st.part.phys
        ((fZL (F3 P q) par' γ L e r ω t).st.ord.entry i).book,
      b.val ≤ a.val + 348 * aT (t + 1) := by
  intro i' hi' a ha b hb
  obtain ⟨e'⟩ := (QULh.sameRoster_loc (L := L) (par' := par') (e := e) (r := r) (ω := ω) hL t).1
  set i := e'.eo.symm i' with hidef
  have hii : e'.eo i = i' := by simp [hidef]
  rw [← hii, I1RLDefs.rOrdBook e' i] at ha hb
  have hgr : ((fZL (F3 P q) par' γ L e r ω t).st.ord.entry i').grade =
      ((runT (F3 P q) par' γ L (QPLR.wL e ω) (maskL e r) (decH r.1) t).Y.st.ord.entry i).grade := by
    rw [← hii]; exact (I1QRel.RIso.ord_meta e' i).1
  have hkk : (fZL (F3 P q) par' γ L e r ω t).st.k =
      (runT (F3 P q) par' γ L (QPLR.wL e ω) (maskL e r) (decH r.1) t).Y.st.k := I1QRel.RIso.k_eq e'
  have hM := QUSur.runM_loc hL hW ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) t ht
  have hk1 : (runT (F3 P q) par' γ L (QPLR.wL e ω) (maskL e r) (decH r.1) t).Y.st.k = t + 1 := hM.k
  have hWF : PP.WFReg (F3 P q).par t (runT (F3 P q) par' γ L (QPLR.wL e ω) (maskL e r) (decH r.1) t).F := by
    have hF : (runT (F3 P q) par' γ L (QPLR.wL e ω) (maskL e r) (decH r.1) t).F =
        I1Geom.fReg (F3 P q).par (decH r.1) t := hM.F
    rw [hF, QUGCdReg.fReg_decH hW ht]
    exact QUSw.wfReg_restrict (QUGSep.admG_wit hW) (Qiv e) t
  obtain ⟨hs1, hs2⟩ := WeakA.mem_selSet_of_mem_sel _ hi'
  rw [hgr, hkk, hk1] at hs1 hs2
  have hlo : (F3 P q).par.a (t + 1) ≤
      ((runT (F3 P q) par' γ L (QPLR.wL e ω) (maskL e r) (decH r.1) t).Y.st.ord.entry i).grade := by
    have e1 : ((F3 P q).Pr γ (QPLR.wL e ω)).a (t + 1) = (F3 P q).par.a (t + 1) := hL.sched.a (t + 1)
    rw [e1] at hs1
    exact hs1
  have hhi : ((runT (F3 P q) par' γ L (QPLR.wL e ω) (maskL e r) (decH r.1) t).Y.st.ord.entry i).grade <
      aT (t + 2) := by
    have e2 : ((F3 P q).Pr γ (QPLR.wL e ω)).b (t + 1) = (F3 P q).par.a (t + 2) := hL.sched.a (t + 2)
    rw [e2] at hs2
    exact hs2
  have hd := book_diam hWF hM.pcoh (8844 / 51) (cph_F3 P q).le _ (hM.roster.st.ordBk i) _ hlo
    (hL.sched.s ▸ hM.roster.st.ordJ3 i) a ha b hb
  have h9 : 5 * aT (t + 2) ≤ 9 * aT (t + 1) := by
    rw [aT_succ_succ]
    omega
  have hgR : (((runT (F3 P q) par' γ L (QPLR.wL e ω) (maskL e r) (decH r.1) t).Y.st.ord.entry i).grade : ℝ)
      + 1 ≤ aT (t + 2) := by exact_mod_cast hhi
  have h9R : 5 * (aT (t + 2) : ℝ) ≤ 9 * aT (t + 1) := by exact_mod_cast h9
  have hgr0 : (0 : ℝ) ≤
      ((runT (F3 P q) par' γ L (QPLR.wL e ω) (maskL e r) (decH r.1) t).Y.st.ord.entry i).grade :=
    Nat.cast_nonneg _
  have ha0 : (0 : ℝ) ≤ aT (t + 1) := Nat.cast_nonneg _
  have hR : (b.val : ℝ) ≤ a.val + 348 * aT (t + 1) := by nlinarith
  exact_mod_cast hR

/-- **The facts of the local formal state at clock `k` that `clockF_F3` does not derive** (named
residuals): Hermiticity after the formal pass, (G4) at the births of clock `k` whose guard lies in `Km k`,
tables inside one cell. -/
structure ClockFIn (cp r0 : ℕ) (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (j k : ℕ) : Prop where
  herm : I1WHerm.HermSt (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω k)).st
  g4 : ∀ τ : TIx L (birthsAt (decH r.1) k), clip L (I1VCompose.tS τ) ⊆ KmA P q cp r0 L e j k →
    ∀ q', AsgPend ((F3 P q).Pr γ (QPLR.wL e ω))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω k)) (tC τ) q' →
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω k)).st.part.phys
        ((I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω k)).st.pend.entry q').base
        ⊆ clip L (tB τ)
  table : ∀ j', ((fZL (F3 P q) par' γ L e r ω k).st.atom j').IsTable →
    ∃ c, (fZL (F3 P q) par' γ L e r ω k).st.part.phys ((fZL (F3 P q) par' γ L e r ω k).st.atom j').book ⊆
      (fZL (F3 P q) par' γ L e r ω k).st.part.cell c

/-- **Item 3: QUZi's `ClockF` at clock `k ≤ j` of the local formal run** (`F3`, QULk's final families,
`833 ≤ c_p`), from the named facts `ClockFIn` and the metadata assignment clauses of the formal
intermediate state at `Km k` (`QULh.AsgMR`, the input of `gs_loc`). Derived: `FormalMeta` (bookings and
`PosIval` from QULh's `minv_runL`, `BareF` from `bareF_fZL`), the pass zone (`box_sub_zonePassR` with the
formal diameters: atoms `allDiam_formalL`, cells `cellD_fZL`, selected records `recD_fZL_F3`), `StepZ`
(register from `QUGCdReg`, `GuardSepZ` from `AsgMR`), the next zone. -/
theorem clockF_F3 (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) {cp r0 : ℕ} (hcp : 833 ≤ cp) {k : ℕ} (hk : k < j + 1)
    (hasg : QULh.AsgMR ((F3 P q).Pr γ (QPLR.wL e ω))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω k))
      (birthsAt (decH r.1) k) (KmA P q cp r0 L e j k))
    (hin : ClockFIn P q (par' := par') (γ := γ) cp r0 L e r ω j k) :
    ClockF par' (WT (F3 P q) par' γ (QPLR.wL e ω)) ((F3 P q).D L) (QPLR.wL e ω) 0
      (FC.fstartY ((F3 P q).Pr γ (QPLR.wL e ω)) ((F3 P q).n γ) (maskL e r) (QPLR.wL e ω) 0 L
        ((F3 P q).plus L)) I1Geom.reg0 (decH r.1) (KA P q cp r0 L e j) (KmA P q cp r0 L e j) k where
  fm := by
    have hM := (QULh.minv_runL hL hW k (by omega)).1
    exact ⟨cellInt_idem _ _, hM.book.ord, fun j' hj => (hM.book.pos j' hj).2, bareF_fZL k, hin.table⟩
  pass := by
    have hf := famZ_F3 P q QULk.gdA hcp L e j (Dr := fun k => 348 * aT (k + 1)) (r0 := r0)
      (fun _ => le_rfl)
    exact box_sub_zonePassR _ (QULp.allDiam_formalL P q hL hW (by omega))
      (cellD_fZL hW (I1HistAdm.ofReg_mono _) (by omega)) (recD_fZL_F3 P q hL hW (by omega))
      (hf.hR1 k) (hf.hR2 k) (hf.reach k)
  step := stepZ_of (QUGCdReg.reg_runLD hW ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) (by omega))
    (QUGCdReg.cells_runLD hW ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) (by omega))
    (QUSv.GuardSepZ.of_asgMR hasg
      (QUGCdReg.reg_runLD hW ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) (by omega)))
    hin.herm (bareF_gpassF _ (bareF_fZL k)) hin.g4
  next := QUSv.box_sub_zoneStep (QULk.KT_succ_sub_KmT r0 _ _ _ L e j k) (QULk.margin r0 _ _ _ L e j k)
    (glen_loc hW k)

end F3

end QUZi

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QUZi
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP PX.FH I1OpRun I1OpStep I1WRun QPRun QPT1Def QPT1Price
  QPRLT1 I1RLDefs QUZ
variable {L : ℕ}
open QPConstEx QXFinal3
variable (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
  {Kc : Count.Consts} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
  {μ : ℤ → Bool} {j : ℕ}

theorem recD_fZL_F3g (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) {t : ℕ} (ht : t ≤ j + 1) :
    ∀ i ∈ Weak.sel ((F3g Crec P q).Pr γ (QPLR.wL e ω)) (fZL (F3g Crec P q) par' γ L e r ω t).st,
    ∀ a ∈ (fZL (F3g Crec P q) par' γ L e r ω t).st.part.phys ((fZL (F3g Crec P q) par' γ L e r ω t).st.ord.entry i).book,
      ∀ b ∈ (fZL (F3g Crec P q) par' γ L e r ω t).st.part.phys
        ((fZL (F3g Crec P q) par' γ L e r ω t).st.ord.entry i).book,
      b.val ≤ a.val + 348 * aT (t + 1) := by
  intro i' hi' a ha b hb
  obtain ⟨e'⟩ := (QULh.sameRoster_loc (L := L) (par' := par') (e := e) (r := r) (ω := ω) hL t).1
  set i := e'.eo.symm i' with hidef
  have hii : e'.eo i = i' := by simp [hidef]
  rw [← hii, I1RLDefs.rOrdBook e' i] at ha hb
  have hgr : ((fZL (F3g Crec P q) par' γ L e r ω t).st.ord.entry i').grade =
      ((runT (F3g Crec P q) par' γ L (QPLR.wL e ω) (maskL e r) (decH r.1) t).Y.st.ord.entry i).grade := by
    rw [← hii]; exact (I1QRel.RIso.ord_meta e' i).1
  have hkk : (fZL (F3g Crec P q) par' γ L e r ω t).st.k =
      (runT (F3g Crec P q) par' γ L (QPLR.wL e ω) (maskL e r) (decH r.1) t).Y.st.k := I1QRel.RIso.k_eq e'
  have hM := QUSur.runM_loc hL hW ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) t ht
  have hk1 : (runT (F3g Crec P q) par' γ L (QPLR.wL e ω) (maskL e r) (decH r.1) t).Y.st.k = t + 1 := hM.k
  have hWF : PP.WFReg (F3g Crec P q).par t (runT (F3g Crec P q) par' γ L (QPLR.wL e ω) (maskL e r) (decH r.1) t).F := by
    have hF : (runT (F3g Crec P q) par' γ L (QPLR.wL e ω) (maskL e r) (decH r.1) t).F =
        I1Geom.fReg (F3g Crec P q).par (decH r.1) t := hM.F
    rw [hF, QUGCdReg.fReg_decH hW ht]
    exact QUSw.wfReg_restrict (QUGSep.admG_wit hW) (Qiv e) t
  obtain ⟨hs1, hs2⟩ := WeakA.mem_selSet_of_mem_sel _ hi'
  rw [hgr, hkk, hk1] at hs1 hs2
  have hlo : (F3g Crec P q).par.a (t + 1) ≤
      ((runT (F3g Crec P q) par' γ L (QPLR.wL e ω) (maskL e r) (decH r.1) t).Y.st.ord.entry i).grade := by
    have e1 : ((F3g Crec P q).Pr γ (QPLR.wL e ω)).a (t + 1) = (F3g Crec P q).par.a (t + 1) := hL.sched.a (t + 1)
    rw [e1] at hs1
    exact hs1
  have hhi : ((runT (F3g Crec P q) par' γ L (QPLR.wL e ω) (maskL e r) (decH r.1) t).Y.st.ord.entry i).grade <
      aT (t + 2) := by
    have e2 : ((F3g Crec P q).Pr γ (QPLR.wL e ω)).b (t + 1) = (F3g Crec P q).par.a (t + 2) := hL.sched.a (t + 2)
    rw [e2] at hs2
    exact hs2
  have hd := book_diam hWF hM.pcoh (8844 / 51) (cph_F3g (Crec := Crec) P q).le _ (hM.roster.st.ordBk i) _ hlo
    (hL.sched.s ▸ hM.roster.st.ordJ3 i) a ha b hb
  have h9 : 5 * aT (t + 2) ≤ 9 * aT (t + 1) := by
    rw [aT_succ_succ]
    omega
  have hgR : (((runT (F3g Crec P q) par' γ L (QPLR.wL e ω) (maskL e r) (decH r.1) t).Y.st.ord.entry i).grade : ℝ)
      + 1 ≤ aT (t + 2) := by exact_mod_cast hhi
  have h9R : 5 * (aT (t + 2) : ℝ) ≤ 9 * aT (t + 1) := by exact_mod_cast h9
  have hgr0 : (0 : ℝ) ≤
      ((runT (F3g Crec P q) par' γ L (QPLR.wL e ω) (maskL e r) (decH r.1) t).Y.st.ord.entry i).grade :=
    Nat.cast_nonneg _
  have ha0 : (0 : ℝ) ≤ aT (t + 1) := Nat.cast_nonneg _
  have hR : (b.val : ℝ) ≤ a.val + 348 * aT (t + 1) := by nlinarith
  exact_mod_cast hR

end QUZi
