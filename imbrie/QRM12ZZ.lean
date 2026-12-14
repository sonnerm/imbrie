import imbrie.QRM12ZL
import imbrie.QPS3bCollar
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QXFinal3
import imbrie.QPT2Cover
import imbrie.QPT2CatDef
import imbrie.QPBXTCCert
import imbrie.QPBXTerms

/-! # QRM12ZZ · M12: the zone bundle `ZoneCtxGOn (rowII …) D_c^{gap}` from `ClsTestsIn` (port of `QUZx.asgIn_tst`)

Log: `QR_M12ZZ_log.md`. New file; nothing existing edited.

At a record class `c = recC … pv keep τ` the tested births are the pivots `c.piv`, all of box inside `Q`
(`QPS3b.mem_piv_recC_any`). The row's post-pass state at `x` is the post-pass state of the local run of the
canonical row key `rKey` at `extB e x` (`zG_eq_passD`), so Type I's zone chain at a point with `BirthTestsIn`
(`QRM12ZL.zone_passD_tests`: E1 + E3) gives `ZInv (KmBg …)` and `GuardSepZ`, whence `AsgIn (clip S)` at each
tested birth (`QUZx.asgIn_tst`'s `GuardSepZ.asg`, with `hSm` from `QUFinP.hSm_Bg` and the nonempty `B ∩ Λ`
from `QULj.bvol_in`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRM12ZZ

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP PX.FH I1OpRun I1WRun QPRun QPT1Def QPT1Price
  QPRLT1 QXFinal3

/-! ## 1. A key of an actual record lies inside `Λ` -/

section Key
variable {F : RuleFam} {γ : ℝ} {L : ℕ}

/-- `QULj.qiv_in_of_prin` from the two box equations of `IsPrin` only (no selection, no grade). -/
theorem qiv_in_of_box (hL : 0 < L) {e : CD.Key} {ω : Disorder} {X : State L} {Fr : PP.Reg} {i : X.ord.idx}
    (h1 : (boxG F.bp (F.Pr γ ω) 0 Fr X i).lo = CD.lo e + 1)
    (h2 : (boxG F.bp (F.Pr γ ω) 0 Fr X i).hi = CD.hi e) :
    0 ≤ (Qiv e).lo ∧ (Qiv e).hi < L := by
  have hbox : CD.lo e + 1 = max ((ctxG (F.Pr γ ω) Fr X i).lo - (reach F.bp (F.Pr γ ω) X.k + 1 : ℕ)) 0 ∧
      CD.hi e = max (CD.lo e + 1)
        (min ((ctxG (F.Pr γ ω) Fr X i).hi + (reach F.bp (F.Pr γ ω) X.k + 1 : ℕ)) ((L : ℤ) - 1)) := by
    unfold boxG at h1 h2
    rw [QULj.boxOf_lo_eq] at h1
    rw [QULj.boxOf_hi_eq] at h2
    refine ⟨h1.symm, ?_⟩
    rw [← h2, ← h1]
  obtain ⟨hl, hh⟩ := hbox
  have hJ : (ctxG (F.Pr γ ω) Fr X i).lo ≤ (L : ℤ) - 1 := by
    unfold ctxG
    obtain ⟨hp1, -⟩ := QULj.preimage_le Fr.cells (ivOf (X.part.phys (X.ord.entry i).book))
      (12 * (F.Pr γ ω).a X.k)
    obtain ⟨hs1, -⟩ := QULj.snap_le Fr.cells (ivOf (X.part.phys (X.ord.entry i).book))
    have := QULj.ivOf_lo_le hL (X.part.phys (X.ord.entry i).book)
    omega
  have h0 : 0 ≤ CD.lo e + 1 := by rw [hl]; exact le_max_right _ _
  have hle : CD.lo e + 1 ≤ CD.hi e := by rw [hh]; exact le_max_left _ _
  have hlt : CD.hi e < L := by
    rw [hh]
    refine max_lt ?_ (lt_of_le_of_lt (min_le_right _ _) (by omega))
    rw [hl]
    refine max_lt (by omega) (by omega)
  have eQ : (Qiv e).lo = CD.lo e + 1 := min_eq_left hle
  exact ⟨by rw [eQ]; exact h0, hlt⟩

open QPT2Cover in
/-- **The key of an actual record lies inside `Λ`** (positive volume). -/
theorem qiv_in_key (hL : 0 < L) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) :
    0 ≤ (Qiv (key F γ ω L j i)).lo ∧ (Qiv (key F γ ω L j i)).hi < L :=
  qiv_in_of_box (F := F) (γ := γ) hL (ω := ω) (X := St F γ ω L j) (Fr := (F.runAt γ ω L j).2) (i := i)
    (by show (boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (St F γ ω L j) i).lo = (boxG F.bp (F.Pr γ ω) 0
          (F.runAt γ ω L j).2 (St F γ ω L j) i).lo - 1 + 1
        omega)
    rfl

end Key

/-! ## 2. The row's state is the local run's -/

section Bridge
variable {T : QPT2Cat.T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {c : QPT2Cat.T2Class}

/-- **The post-pass state of the Type II row at `x` is the post-pass state of the local run of a row key `r`
at `extB e x`** (mask `maskFn (Qu e) c`, equal births at the clocks before `k`). -/
theorem zG_eq_passD (hϑ : T.ϑ = T.fp.ϑ) (h : QPT2Cat.KRow) {r : RowKey} {x : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ}
    (hm : maskL e r = QPT2Cat.maskFn (QPT2Cat.Qu e) c) {k : ℕ}
    (hb : ∀ k' < k, birthsAt (decH r.1) k' = birthsAt c.hist k') :
    QPFRow.zG (QPFRow.rowII T F γ L e c h) x k = QUGCdStmt.passD F T.fp γ L e r (F.D L) (QPMR2.extB e x) k := by
  rw [QPGateL.zG_rowII_eq hϑ h x k, QPGateL.wpar_eq hϑ]
  unfold QUGCdStmt.passD QUGCbStmt.runLD QPT2Cat.frun
  rw [QPMR2.ofBox_extB, hm, QPGateL.wpar_eq hϑ]
  congr 1
  unfold FC.wRunPC
  exact QRM12ZL.wRunC_births (fun k' hk' => (hb k' hk').symm)

end Bridge

/-! ## 3. The zone bundle at the record classes -/

section Main
open QPT2Cat QPT2Cover QPBXTCCert QPBXT
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`ZoneCtxGOn (rowII …) D_c^{gap}` at every record class** (port of `QUZx.asgIn_tst`), at `F3g`, every
pivot rule `pv`, from `ClsTestsIn` at the points of `D_c^{gap}`, positive volume, `h.t ≤ j`, `γ` in range and the
unit box. At a tested birth (a pivot, box inside `Q`) at a point `x`: the zone is Type I's `KmBg` of the local
run of the canonical row key at `extB e x` (E1/E3 at a point with `BirthTestsIn`, `QRM12ZL.zone_passD_tests`),
the guard lies in it by `QUFinP.hSm_Bg`, `B ∩ Λ ≠ ∅` by `QULj.bvol_in`, and `GuardSepZ.asg` is the booking. -/
theorem zoneCtxGOn_recC_F3g (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) {L : ℕ} (hL0 : 0 < L) {ω : Disorder} (hu : AJGood.UnitBox ω) {j : ℕ}
    (i : (St (F3g Crec P q) γ ω L j).ord.idx) (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool)
    (τ : QPBXTC.CLEx L) (h : KRow) (ht : h.t ≤ j)
    (hx : ∀ x ∈ QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ),
      QRM12ZL.ClsTestsIn (F3g Crec P q) (T3g Crec P q).fp γ L ω j (key (F3g Crec P q) γ ω L j i) x) :
    QRM12Z.ZoneCtxGOn (QPFRow.rowII (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ) h)
      (QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ)) := by
  intro x hxD b hb
  have hbm := Finset.mem_filter.1 hb
  have hb' := (QPFRow.mem_bixG _).1 hbm.1
  have hpiv : QPFRow.bixRec b ∈ (recC (F3g Crec P q) γ L ω j i pv keep τ).piv := hbm.2
  have hcd := QRM12ZL.locData_recC (F3g Crec P q) γ L ω j i pv keep τ
  have hleg := QUDRFin.legal_F3g P q hγ
  have hτ : 0 < (F3g Crec P q).bp.τ0 := QPConstEx.τT_pos P.densityBound
  have hQ := QRCC0.key_lo_le (F := F3g Crec P q) (γ := γ) (ω := ω) (L := L) (j := j) i
  have hW := QPD4.rowWit_canon (par' := (T3g Crec P q).fp) hleg hτ (T3g Crec P q).fp.ϑ_one (L := L) hu j
    (e := key (F3g Crec P q) γ ω L j i) (j := j) rfl ∅ ∅
  have hm := QRCC0.maskFn_eq_maskL hcd (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)) rfl
  have hbirth : ∀ k ≤ h.t, birthsAt (decH (QRM12ZL.rKey (F3g Crec P q) γ ω L j
      (key (F3g Crec P q) γ ω L j i)).1) k = birthsAt (recC (F3g Crec P q) γ L ω j i pv keep τ).hist k := by
    intro k hk
    have h1 := decH_of_rowWit hW
    rw [hcd.1, h1]
    unfold QPT2Code.locHist
    exact (QRM12ZL.birthsAt_restrict_le hQ _ (hk.trans ht)).symm
  have hy : BirthTestsIn (F3g Crec P q) (T3g Crec P q).fp γ L
      (ofBox (key (F3g Crec P q) γ ω L j i) (QPMR2.extB (key (F3g Crec P q) γ ω L j i) x))
      (maskL (key (F3g Crec P q) γ ω L j i) (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)))
      (decH (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)).1)
      (key (F3g Crec P q) γ ω L j i) := by
    rw [QPMR2.ofBox_extB]
    exact hx x hxD
  have hz := QRM12ZL.zone_passD_tests P q hγ hW hL0 (cp := 833) (r0 := 0) le_rfl (by norm_num) (by norm_num) hy (k := b.1) (by have : b.1 < h.t := hb'.1; omega)
  obtain ⟨hZ, hGS⟩ := hz
  rw [QPMR2.ofBox_extB] at hGS
  have hb1 : b.1 < h.t := hb'.1
  have hzg := zG_eq_passD (T := T3g Crec P q) (F := F3g Crec P q) (γ := γ) (L := L)
    (c := recC (F3g Crec P q) γ L ω j i pv keep τ) (e := key (F3g Crec P q) γ ω L j i) rfl h
    (r := QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)) (x := x) hm.symm (k := b.1)
    (fun k' hk' => hbirth k' (by omega))
  have hbq : b.2 ∈ birthsAt (decH (QRM12ZL.rKey (F3g Crec P q) γ ω L j
      (key (F3g Crec P q) γ ω L j i)).1) b.1 := by
    rw [hbirth b.1 (by omega)]
    exact hb'.2
  have hbox := (QPS3b.mem_piv_recC_any hpiv).2
  have hmem : b.2 ∈ birthsAt (QPT2Code.locHist (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i)) b.1 := by
    rw [← hcd.1]
    exact hb'.2
  have hsub : (boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (b.1 + 1) b.2.2.2).sites ⊆
      resBox (key (F3g Crec P q) γ ω L j i) := hbox b.2 hmem rfl
  have hSm := QUFinP.hSm_Bg (Crec := Crec) P q γ (cp := 833) (r0 := 0) (by norm_num) (by norm_num) L
    (key (F3g Crec P q) γ ω L j i) j (ofBox (key (F3g Crec P q) γ ω L j i)
      (QPMR2.extB (key (F3g Crec P q) γ ω L j i) x)) b.1 b.2.2.2 hsub
  have hne : (clip L b.2.2.1).Nonempty := by
    obtain ⟨hl0, hhL⟩ := qiv_in_key (F := F3g Crec P q) (γ := γ) hL0 ω j i
    obtain ⟨β, hβ, hβk, hq⟩ := I1TAdm.mem_birthsAt.mp hbq
    have hβ' := hβ
    rw [decH_of_rowWit hW] at hβ'
    have hS : b.2.2.2 = β.S := by rw [hq]
    have hB : b.2.2.1 = β.B := by rw [hq]
    rw [hS, ← hβk] at hsub
    rw [hB]
    exact QULj.bvol_in (F := F3g Crec P q) (par' := (T3g Crec P q).fp) L _ _ ω _ _ j hW hl0 hhL β hβ' hsub
  refine ⟨QUFinP.KmBg Crec P q 833 0 L (key (F3g Crec P q) γ ω L j i) j b.1, ?_, hSm, ?_⟩
  · rw [← hzg] at hZ
    exact hZ
  · have hA := hGS.asg b.2 hbq hne hSm
    rw [← hzg] at hA
    exact hA

/-- **W2 + W3 at the record classes with the zone bundle discharged** (`QRM12ZL.fields_recC_F3g` with
`ZoneCtxGOn … D_c^{gap}` replaced by `zoneCtxGOn_recC_F3g`): `gauge`, `ctx`, `tc` of `RowData` on `D_c^{gap}` from
`CompPrimFlipS`, the point strip `CollarStripPt`, `ClsTestsIn` on `D_c^{gap}`, `UnitBox ω`, `0 < L`, `h.t ≤ j`,
`h.t ≠ 0` (gauge). -/
theorem fields_recC_F3g'' (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) (hP : QRCLP.CompPrimFlipS)
    (hs : QRM12ZL.CollarStripPt Crec P q (T3g Crec P q).fp γ) {L : ℕ} (hL0 : 0 < L) {ω : Disorder} (hu : AJGood.UnitBox ω) {j : ℕ}
    (i : (St (F3g Crec P q) γ ω L j).ord.idx) (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool)
    (τ : QPBXTC.CLEx L) (h : KRow) (ht : h.t ≤ j) (h0 : h.t ≠ 0) (Tt : QUGCaRoot.Bix → Prop)
    {Pr : (crd (QuC (key (F3g Crec P q) γ ω L j i)) → ℝ) → (crd (QuC (key (F3g Crec P q) γ ω L j i)) → ℝ) → Prop}
    (hPd : ∀ x y, Pr x y →
      x ∈ QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
          (recC (F3g Crec P q) γ L ω j i pv keep τ) ∧
      y ∈ QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
          (recC (F3g Crec P q) γ L ω j i pv keep τ))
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
            (recC (F3g Crec P q) γ L ω j i pv keep τ) h Tt).tst) x k) :=
  QRM12ZL.fields_recC_F3g P q hγ hP hs hu i pv keep τ h ht h0 Tt hPd
    (zoneCtxGOn_recC_F3g P q hγ hL0 hu i pv keep τ h ht hx) hx

end Main

end QRM12ZZ
