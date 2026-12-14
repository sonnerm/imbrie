import imbrie.QLRun
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QRS5Bridge
import imbrie.QRS5W5
import imbrie.QRS5Zinv
import imbrie.QUGCeRun
import imbrie.QUGCeZone
import imbrie.QUGCfStep
import imbrie.QUO2aRun
import imbrie.QUZfDefs
import imbrie.QUZp1Out
import imbrie.QUZp2Pass
import imbrie.QUZsStep

/-! # QRS5W5Zone · W5a: `ZoneNStmt` (the horizon-`N` zone bundle of the pair own / `ringFrz`)

Horizon copies of `QRS5V.zc_rowP` (via `QRS5Z.zc_runP … N`), `QRS5Z.lg_of_zc`, `QRS5Z.zpass_of_zc`,
`QRS5.zone_of_run` for the `ringFrz` side (each reads only its own clock `k < N`); the own side is the
full-horizon `ProvResid` (`QRS5V.provIn_own'`, `QRS5Z.provResid_of_in`). Assembly as
`QRS5.zoneInTR_of_run`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RS

namespace QRS5W5

open QLRun PX.FC QUO2aRun QUGCfStep QRS5
open QPRun QPT1Def QPT1Price QPRLT1 QUGCeRun QUGCeZone QUZ

variable {L : ℕ}

section ZN
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}

/-- `QRS5Z.ZCRun` at the horizon `N`. -/
structure zn_ZCRun (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) (R : Prov L) (cn : TabMode) (N : ℕ) : Prop where
  zc : ∀ k < N, ZC (Kz F par' γ L e r y k) (runR F par' γ L e r R cn y k)
  reg : ∀ k < N, RegF (runR F par' γ L e r R cn y k)
  pass : ∀ k < N, Kz F par' γ L e r y (k + 1) ⊆
    zonePassR (WT F par' γ (ofBox e y)).P
      (cellInt (Kz F par' γ L e r y k) (runR F par' γ L e r R cn y k).Y.st)
      (runR F par' γ L e r R cn y k).Y
  hg : ∀ k < N, ∀ i, (runR F par' γ L e r R cn y k).Y.st.part.phys
      ((runR F par' γ L e r R cn y k).Y.st.ord.entry i).book ⊆ Kz F par' γ L e r y (k + 1) →
    ∀ c ∈ I1WPrim.coreUnits (L := L) (runR F par' γ L e r R cn y k).F (runR F par' γ L e r R cn y k).gt,
      (c.1 ∩ QULocShell.recClos (runR F par' γ L e r R cn y k).Y i).Nonempty → c.2 = 1

variable {r : RowKey} {y : coords e → ℝ} {R : Prov L} {cn : TabMode}

theorem zn_gateOne {N : ℕ} (Z : zn_ZCRun F par' γ L e r y R cn N) {k : ℕ} (hk : k < N) :
    GateOne (Kz F par' γ L e r y (k + 1)) (runR F par' γ L e r R cn y k) :=
  fun i hi c hc hne => Z.hg k hk i hi c hc
    (hne.mono (Finset.inter_subset_inter (Finset.Subset.refl _) (QULocShell.book_sub_recClos _ i)))

/-- `QRS5Z.zpass_of_zc` at the horizon `N`. -/
theorem zn_zpass {N : ℕ} (hN : N ≤ jOf F.par e) (RR : QRS5P.RowReg F par' γ L e r y)
    (Z : zn_ZCRun F par' γ L e r y R cn N) :
    ∀ k < N, QUSv.ZInv (Kz F par' γ L e r y k) (runR F par' γ L e r R cn y k).Y.st →
      QUSv.ZInv (Kz F par' γ L e r y (k + 1))
        (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R cn y k)).st := by
  intro k hk _
  have hkO : k < jOf F.par e := lt_of_lt_of_le hk hN
  have hb : BareF (startL F par' γ L e r y).st := fun j src hk' =>
    ⟨(QUSup.startS_fstartY_any (WT F par' γ (ofBox e y)).P (F.n γ) (maskL e r) (ofBox e y) 0 L
      (F.plus L)).s.diag j, (QUSup.startS_fstartY_any (WT F par' γ (ofBox e y)).P (F.n γ) (maskL e r)
      (ofBox e y) 0 L (F.plus L)).s.bare j src hk'⟩
  have hbk := (QRS5Z.bareF_runR par' (WT F par' γ (ofBox e y)) R cn (ofBox e y) 0
    (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) hb k).1
  have hpm := QUZi.passMeta_of (Z.reg k hk) (QRS5P.provMR RR R cn k hkO.le).roster.st hbk RR.hL
    (Kz F par' γ L e r y k)
  exact (zc_pass par' (WT F par' γ (ofBox e y)) (Z.zc k hk).cellInt hpm hbk (Z.pass k hk)
    (zn_gateOne Z hk)).s

/-- `QRS5Z.lg_of_zc` at the horizon `N`. -/
theorem zn_lg {N : ℕ} (hN : N ≤ jOf F.par e) {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) (RR : QRS5P.RowReg F par' γ L e r y)
    (Z : zn_ZCRun F par' γ L e r y R cn N) {k : ℕ} (hk : k < N) :
    LocEq (Kz F par' γ L e r y (k + 1))
      (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R cn y k))
      (I1JPass.gpassF (WT F par' γ (ofBox e y)).P (runR F par' γ L e r R cn y k).Y) := by
  have hkO : k < jOf F.par e := lt_of_lt_of_le hk hN
  have hA := QUGSep.admG_wit hW
  have hd0 := QUGSep.coreUnits_disjoint (cpar := par') (W := WT F par' γ (ofBox e y)) (D := F.D L)
    (ω := ofBox e y) (o := 0) (Y0 := startL F par' γ L e r y) RR.start.k hA (decH_sorted r.1)
    (QUGSep.sep_loc hW) (fun β hβ => (hA.2.2 β ((QUGSep.mem_loc hW).1 hβ).1).BS)
    (fun β hβ => ((QUGSep.mem_loc hW).1 hβ).1) k
  have hF := (QUGCfRun.wRunR_FK par' (WT F par' γ (ofBox e y)) (ofBox e y) 0 (startL F par' γ L e r y)
    I1Geom.reg0 (decH r.1) R cn (F.D L) k).1
  have hd : (I1WPrim.coreUnits (L := L) (runR F par' γ L e r R cn y k).F
      (runR F par' γ L e r R cn y k).gt).Pairwise (fun c c' => Disjoint c.1 c'.1) := by
    unfold I1WPrim.coreUnits at hd0 ⊢
    rw [List.pairwise_map] at hd0 ⊢
    have hF' : (runR F par' γ L e r R cn y k).F.cores =
        (wRunC par' (WT F par' γ (ofBox e y)) (F.D L) (ofBox e y) 0 (startL F par' γ L e r y)
          I1Geom.reg0 (decH r.1) k).F.cores := congrArg PP.Reg.cores hF
    rw [hF']
    exact hd0
  have hZm : Kz F par' γ L e r y (k + 1) ⊆ Kz F par' γ L e r y k := Kz_succ_sub k
  exact QULfLG.lg_recClosS par' (WT F par' γ (ofBox e y)) _ (Kz F par' γ L e r y (k + 1))
    (QUZi.locSplitZ par' (Z.zc k hk) (Z.reg k hk) hZm (zn_gateOne Z hk)) hd
    (QRS5P.prov_book RR R cn k hkO.le)
    (fun i hi => (Z.zc k hk).s.ordIn i (hi.trans hZm)) (Z.hg k hk)

/-- `QRS5.zone_of_run` at the horizon `N`. -/
theorem zn_zone {N : ℕ} (hN : N ≤ jOf F.par e)
    (gsR : ∀ k < N, QUSv.GuardSepZ (WT F par' γ (ofBox e y)).P
      (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R cn y k)) ((decH r.1).trips k)
      (Kz F par' γ L e r y (k + 1)))
    (rotR : ∀ k < N, RotSupp
      (fun c => R k c (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R cn y k)))
      ((decH r.1).trips k) (Kz F par' γ L e r y (k + 1)))
    (hg : ∀ j < jOf F.par e, ∀ c ∈ (decH r.1).trips j, ∃ f, clip L c.2.2 ⊆ (partF F par' γ L e r y).cell f)
    (hp : ∀ k < N, QUSv.ZInv (Kz F par' γ L e r y k) (runR F par' γ L e r R cn y k).Y.st →
      QUSv.ZInv (Kz F par' γ L e r y (k + 1))
        (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R cn y k)).st)
    (hc : QRS5.CellsR F par' γ L e r y R cn) :
    (∀ k ≤ N, QUSv.ZInv (Kz F par' γ L e r y k) (runR F par' γ L e r R cn y k).Y.st) ∧
      (∀ k < N, QUSv.ZInv (Kz F par' γ L e r y (k + 1))
        (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R cn y k)).st) := by
  have h0s := QUSup.startS_fstartY_any (WT F par' γ (ofBox e y)).P (F.n γ) (maskL e r) (ofBox e y) 0 L
    (F.plus L)
  have hex := QUSv.exact_start (par := par') (W := WT F par' γ (ofBox e y)) (D := F.D L)
    (ω := ofBox e y) (o := 0) (F0 := I1Geom.reg0) (H := decH r.1) h0s
  exact zinv_runR par' (WT F par' γ (ofBox e y)) R cn (ofBox e y) 0 (startL F par' γ L e r y)
    I1Geom.reg0 (decH r.1) (F.D L) (Kz F par' γ L e r y) (fun k => Kz F par' γ L e r y (k + 1))
    N (QUSv.ZInv.of_exact hex.1 hex.2 _) hp gsR rotR
    (fun k hk => hc k (lt_of_lt_of_le hk hN))
    (fun k hk => kz_sub_zoneStep _ (hg k (lt_of_lt_of_le hk hN)))

/-- `QRS5V.zc_rowP` at the horizon `N` (the `ZC` part). -/
theorem zn_zc_row {N : ℕ} (hN : N ≤ jOf F.par e) (RR : QRS5P.RowReg F par' γ L e r y) (R : Prov L)
    (hreg : ∀ k < N, RegF (runR F par' γ L e r R (fun _ _ => false) y k))
    (hpass : ∀ k < N, Kz F par' γ L e r y (k + 1) ⊆
      zonePassR (WT F par' γ (ofBox e y)).P
        (cellInt (Kz F par' γ L e r y k) (runR F par' γ L e r R (fun _ _ => false) y k).Y.st)
        (runR F par' γ L e r R (fun _ _ => false) y k).Y)
    (hhg : ∀ k < N, ∀ i, (runR F par' γ L e r R (fun _ _ => false) y k).Y.st.part.phys
        ((runR F par' γ L e r R (fun _ _ => false) y k).Y.st.ord.entry i).book ⊆
          Kz F par' γ L e r y (k + 1) →
      ∀ c ∈ I1WPrim.coreUnits (L := L) (runR F par' γ L e r R (fun _ _ => false) y k).F
          (runR F par' γ L e r R (fun _ _ => false) y k).gt,
        (c.1 ∩ QULocShell.recClos (runR F par' γ L e r R (fun _ _ => false) y k).Y i).Nonempty → c.2 = 1)
    (hst : ∀ k < N, QRS5Z.ZCStepP par' (WT F par' γ (ofBox e y)) R (fun _ _ => false)
      (ofBox e y) 0 (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) (Kz F par' γ L e r y (k + 1)) k) :
    (∀ k ≤ N, ZC (Kz F par' γ L e r y k) (runR F par' γ L e r R (fun _ _ => false) y k)) ∧
      ∀ k < N, ZC (Kz F par' γ L e r y (k + 1))
        ⟨wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R (fun _ _ => false) y k),
          (runR F par' γ L e r R (fun _ _ => false) y k).F,
          (runR F par' γ L e r R (fun _ _ => false) y k).gt⟩ := by
  have h0 := QUSup.startS_fstartY_any (WT F par' γ (ofBox e y)).P (F.n γ) (maskL e r) (ofBox e y) 0 L
    (F.plus L)
  have hb : BareF (startL F par' γ L e r y).st := fun j src hk' => ⟨h0.s.diag j, h0.s.bare j src hk'⟩
  have hz0 : ZC (Kz F par' γ L e r y 0) (runR F par' γ L e r R (fun _ _ => false) y 0) :=
    QUZ.F.zc_wRunC_zero par' (WT F par' γ (ofBox e y)) (F.D L) (ofBox e y) 0 _ I1Geom.reg0 (decH r.1) h0
      (fun c => ⟨_, Partition.single_cell c⟩) rfl _
  refine QRS5Z.zc_runP par' (WT F par' γ (ofBox e y)) R (fun _ _ => false) (ofBox e y) 0
    (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) (Kz F par' γ L e r y)
    (fun k => Kz F par' γ L e r y (k + 1)) N hz0 hb (fun k hk => ?_)
  have hkO : k < jOf F.par e := lt_of_lt_of_le hk hN
  have hbk := (QRS5Z.bareF_runR par' (WT F par' γ (ofBox e y)) R (fun _ _ => false) (ofBox e y) 0
    (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) hb k).1
  exact
    { pm := QUZi.passMeta_of (hreg k hk) (QRS5P.provMR RR R (fun _ _ => false) k hkO.le).roster.st hbk
        RR.hL _
      pass := hpass k hk
      gate := fun i hi c hc hne => hhg k hk i hi c hc
        (hne.mono (Finset.inter_subset_inter (Finset.Subset.refl _) (QULocShell.book_sub_recClos _ i)))
      step := hst k hk
      next := kz_sub_zoneStep _ ((QRS5P.local_clauses RR).1 k hkO) }

/-- **W5a: the horizon-`N` zone bundle of the pair (own, `ringFrz`), for every family.** -/
theorem zoneN_proved : ZoneNStmt F par' γ L e := by
  intro Cc θ0 β' Kc hL n r hne x y hy T hTT hfo S hP G hreg N hN hgN
  obtain ⟨ω, H, μ, j0, hW⟩ := QPD7.rowWit_of_base hne
  have RR := QRS5P.rowReg hL hne hy
  set Rf := QPD8b.ringFrz F par' γ L e r.1 T (ownAt F γ L e) (fun _ _ => false) x y with hRf
  -- own side, full horizon
  have P1 : QRS5P.ProvResid F par' γ L e r.1 y (ownAt F γ L e y) (fun _ _ => false) :=
    QRS5Z.provResid_of_in hW RR (QRS5V.provIn_own' hL hW RR S (QRS5V.provRest'_of RR hP G))
  obtain ⟨z1, q1⟩ := QRS5.zone_of_run (fun k hk => P1.gs k hk) (fun k hk => P1.rot k hk)
    (QRS5P.local_clauses RR).1 P1.zpass (QRS5P.prov_cells RR _ _)
  -- ringFrz side, horizon N
  have hpass := QRS5V.pass_prov RR Rf (fun _ _ => false) hP
  have hhg : ∀ k < N, ∀ i, (runR F par' γ L e r.1 Rf (fun _ _ => false) y k).Y.st.part.phys
        ((runR F par' γ L e r.1 Rf (fun _ _ => false) y k).Y.st.ord.entry i).book ⊆
          Kz F par' γ L e r.1 y (k + 1) →
      ∀ c ∈ I1WPrim.coreUnits (L := L) (runR F par' γ L e r.1 Rf (fun _ _ => false) y k).F
          (runR F par' γ L e r.1 Rf (fun _ _ => false) y k).gt,
        (c.1 ∩ QULocShell.recClos (runR F par' γ L e r.1 Rf (fun _ _ => false) y k).Y i).Nonempty →
          c.2 = 1 := fun k hk => hgN k hk
  have hZC := zn_zc_row hN RR Rf (fun k hk => hreg k (lt_of_lt_of_le hk hN))
    (fun k hk => hpass k (lt_of_lt_of_le hk hN)) hhg
    (fun k hk => QRS5V.zcStepP_ringFrz' hL hW RR T hTT hfo (lt_of_lt_of_le hk hN)
      (S.asg k (lt_of_lt_of_le hk hN)))
  have Zr : zn_ZCRun F par' γ L e r.1 y Rf (fun _ _ => false) N :=
    ⟨fun k hk => hZC.1 k hk.le, fun k hk => hreg k (lt_of_lt_of_le hk hN),
      fun k hk => hpass k (lt_of_lt_of_le hk hN), hhg⟩
  have gs2 := fun k (hk : k < N) => QRS5Z.gs_prov RR Rf (fun _ _ => false) (lt_of_lt_of_le hk hN)
    (S.asg k (lt_of_lt_of_le hk hN))
  have rot2 : ∀ k < N, RotSupp
      (fun c => Rf k c (wPassC par' (WT F par' γ (ofBox e y))
        (runR F par' γ L e r.1 Rf (fun _ _ => false) y k)))
      ((decH r.1.1).trips k) (Kz F par' γ L e r.1 y (k + 1)) := fun k hk =>
    QRS5V.rotSupp_ringFrz_pass RR T hTT hfo (lt_of_lt_of_le hk hN) (S.asg k (lt_of_lt_of_le hk hN))
      (hZC.2 k hk).s
  obtain ⟨z2, q2⟩ := zn_zone hN gs2 rot2 (QRS5P.local_clauses RR).1 (zn_zpass hN RR Zr)
    (QRS5P.prov_cells RR _ _)
  refine
    { hN := hN
      clock := fun j hj => ?_
      span := fun j hj => ⟨QRS5Z.span_prov RR _ _ (S.span0 j (by omega)),
        QRS5Z.span_prov RR _ _ (S.span0 j (by omega))⟩
      guards := (QRS5P.local_clauses RR).1
      hA := RR.hA }
  have hjO : j < jOf F.par e := lt_of_lt_of_le hj hN
  exact
    { lg := P1.lg j hjO
      lg' := zn_lg hN hW RR Zr hj
      selFin := QRS5P.prov_selFin RR _ _ j hjO.le
      selFin' := QRS5P.prov_selFin RR _ _ j hjO.le
      book := QRS5P.prov_book RR _ _ j hjO.le
      book' := QRS5P.prov_book RR _ _ j hjO.le
      bb := QRS5P.prov_bb _ _ j
      bb' := QRS5P.prov_bb _ _ j
      z := (z1 j hjO.le).anti (Kz_succ_sub j)
      z' := (z2 j hj.le).anti (Kz_succ_sub j)
      inter := QRS5P.prov_inter RR _ _ j hjO.le
      inter' := QRS5P.prov_inter RR _ _ j hjO.le
      zq := q1 j hjO
      zq' := q2 j hj
      gs := P1.gs j hjO
      gs' := gs2 j hj
      inj := RR.inj j hjO
      rot := P1.rot j hjO
      rot' := rot2 j hj }

end ZN

end QRS5W5
