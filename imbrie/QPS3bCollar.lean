import imbrie.QPFRowGenEnd
import imbrie.QPD4Wit
import imbrie.QPBXTCCls
import imbrie.QUExtAdm
import imbrie.QPRun
import imbrie.QUO2aStmt
import imbrie.QPFRow
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QPT1Def
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXTCCert
import imbrie.QPBXTerms

/-! # QPS3bCollar · S3: tested collar births do not occur (Type I at every witnessed row, Type II at the
actual record classes)

Roadmap item S3, log `imbrie/QP_S3B_log.md`. Follow-up of `QPS3Fail` (`not_asgIn_zG0`, `not_zoneCtx_rowI/II`):
those theorems need a TESTED birth `(C, B, S)` with `B.lo ≤ lo e + 1 ≤ B.hi` and `lo e ≤ S.lo`. This file
shows that no tested birth has `B.lo ≤ lo e + 1`, at any clock.

§1 **The box of a tested birth lies in `Q = [lo e + 1, hi e]`, so its guard starts at `lo e + 4` or later**
(`lo_guard_of_box`): `boxS … S` is `S` padded by `K_cmp a_k + h_{k−1} + C_inv a_k + 3 ≥ 3` sites, clipped to
`Λ`; if `0 ≤ lo e` the clip at `0` cannot help. On the right: `S.hi + 3 ≤ hi e` or `Q` reaches the right end
of `Λ` (`hi_guard_of_box`).

§2 **Type I** (`rowI`, tested set `QUO2a.Tst`): at every row with a witness in `rowBase''` (the hypothesis
under which `QUO2b.endStmt_P6` asks `hctx`; canonical witnesses `QPD4.rowBaseC''` a fortiori), every birth of
the local history `decH r.1.1` is a birth of an `AdmC` history, so `B ⊆ S`; hence every tested birth has
`lo e + 4 ≤ B.lo` (`tst_B_lo`) and the collar hypotheses of `QPS3.not_zoneCtx_rowI` are never met
(`not_collar_rowI`, `not_collar_rowI_canon`).

§3 **Type II** (`rowII`, tested set: births of `c.hist` recorded in `c.piv`): the same holds as soon as every
pivot has its birth box in `Qu e` (`QUBxRowsRef.BoxOK`, the field `QPBX.Spec.piv_ok`) and `B ⊆ S`
(`not_collar_rowII_of`); both are PROVED at the actual record classes `recC … pv keep τ`, every pivot rule
`pv` (`mem_piv_recC_any`: `QPBXY.pivOf` restricts every rule to box-admissible births of the actual local
history; `QPBX.rec_facts`: `B ⊆ S` under `LegalRunHyp` on the unit box): `not_collar_rowII_recC`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QUO2a QPFRow QPFRowGen
open QPRLT1 QPRLK QPT1Def QPT2Cat QPT2Cover QPT2Code

namespace QPS3b

/-! ## 1. A box inside `Q` forces the guard away from the collar -/

section Box

/-- **The guard of a birth whose box lies in `Q` starts at `lo e + 4` or later** (`0 ≤ lo e`; any clock,
any parameters). -/
theorem lo_guard_of_box (bp : BoxPar) (P : PX.Params) (L k : ℕ) (S : PP.Iv) {e : CD.Key}
    (he : 0 ≤ CD.lo e) (h : (I1WRun.boxS bp P 0 L k S).sites ⊆ resBox e) : CD.lo e + 4 ≤ S.lo := by
  unfold I1WRun.boxS at h
  set r := bp.Kcmp * P.a k + (reach bp P k + bp.Cinv * P.a k + 3) with hr
  have hr3 : 3 ≤ r := by omega
  have hmem : (boxOf 0 L S r).lo ∈ (boxOf 0 L S r).sites := by
    simp only [Birth.Geometry.Ival.sites, Birth.Geometry.Ival.hi, Finset.mem_Icc]
    omega
  have h1 := h hmem
  simp only [resBox, Finset.mem_Icc] at h1
  rw [QPKeys.boxOf_lo] at h1
  have : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr3
  omega

/-- **The right end**: `S.hi + 3 ≤ hi e`, or `Q` reaches the right end of `Λ`. -/
theorem hi_guard_of_box (bp : BoxPar) (P : PX.Params) (L k : ℕ) (S : PP.Iv) {e : CD.Key}
    (h : (I1WRun.boxS bp P 0 L k S).sites ⊆ resBox e) : S.hi + 3 ≤ CD.hi e ∨ (L : ℤ) - 1 ≤ CD.hi e := by
  unfold I1WRun.boxS at h
  set r := bp.Kcmp * P.a k + (reach bp P k + bp.Cinv * P.a k + 3) with hr
  have hr3 : 3 ≤ r := by omega
  have hmem : (boxOf 0 L S r).hi ∈ (boxOf 0 L S r).sites := by
    simp only [Birth.Geometry.Ival.sites, Birth.Geometry.Ival.hi, Finset.mem_Icc]
    omega
  have h1 := h hmem
  simp only [resBox, Finset.mem_Icc] at h1
  rw [QPKeys.boxOf_hi] at h1
  have : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr3
  omega

/-- With `B ⊆ S`: the quantum interval of such a birth starts at `lo e + 4` or later. -/
theorem lo_B_of_box (bp : BoxPar) (P : PX.Params) (L k : ℕ) {B S : PP.Iv} {e : CD.Key}
    (he : 0 ≤ CD.lo e) (h : (I1WRun.boxS bp P 0 L k S).sites ⊆ resBox e) (hBS : B.Sub S) :
    CD.lo e + 4 ≤ B.lo :=
  (lo_guard_of_box bp P L k S he h).trans hBS.1

end Box

/-! ## 2. Type I -/

section TypeI
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}

/-- **At a witnessed row every birth of the local history has `B ⊆ S`** (it is a birth of the witness's
`AdmC` history). -/
theorem BS_of_base (hne : (rowBase'' F par' γ L e n r).Nonempty) {k : ℕ}
    {q : PP.Iv × PP.Iv × PP.Iv} (hq : q ∈ I1OpRun.birthsAt (decH r.1.1) k) : q.2.1.Sub q.2.2 := by
  obtain ⟨ω, hω⟩ := hne
  obtain ⟨H, μ, j, hW⟩ := QUExt.rowWit_of_mem hω
  obtain ⟨β, hβ, -, rfl⟩ := I1TAdm.mem_birthsAt.1 hq
  rw [decH_of_rowWit hW] at hβ
  have hβH : β ∈ H := List.mem_of_mem_filter (List.mem_of_mem_filter hβ)
  exact ((GF.adm_of_admC hW.2.1).1.2.2 β hβH).BS

/-- **Every tested birth of a witnessed Type I row has its quantum interval at `lo e + 4` or later** (every
clock). -/
theorem tst_B_lo (hne : (rowBase'' F par' γ L e n r).Nonempty) (he : 0 ≤ CD.lo e) {b : QUGCaRoot.Bix}
    (hb : Tst F γ L e r.1 b) : CD.lo e + 4 ≤ b.2.2.1.lo :=
  lo_B_of_box F.bp (F.P γ) L (b.1 + 1) he hb.2.2 (BS_of_base hne hb.1)

/-- **No tested collar birth at a witnessed Type I row**: the hypothesis `B.lo ≤ lo e + 1` of
`QPS3.not_zoneCtx_rowI` fails for every frozen birth of `routeARTG (rowI …)`, at every clock. -/
theorem not_collar_rowI (hne : (rowBase'' F par' γ L e n r).Nonempty) (he : 0 ≤ CD.lo e)
    {q : QUGCaRoot.Bix} (hb : q ∈ IxG (routeARTG (rowI F par' γ L e n r))) :
    ¬ q.2.2.1.lo ≤ CD.lo e + 1 := by
  have hT : Tst F γ L e r.1 q := (Finset.mem_filter.1 hb).2
  have := tst_B_lo hne he hT
  omega

/-- The same at a row with a canonical witness (`QPD4.rowBaseC''`, the D4 repair). -/
theorem not_collar_rowI_canon (hne : (QPD4.rowBaseC'' F par' γ L e n r).Nonempty) (he : 0 ≤ CD.lo e)
    {q : QUGCaRoot.Bix} (hb : q ∈ IxG (routeARTG (rowI F par' γ L e n r))) :
    ¬ q.2.2.1.lo ≤ CD.lo e + 1 :=
  not_collar_rowI (hne.mono (QPD4.rowBaseC_sub F par' γ L e n r)) he hb

end TypeI

/-! ## 3. Type II -/

section TypeII
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {c : T2Class} {h : KRow}

/-- **No tested collar birth at a Type II row whose pivots are box-admissible with `B ⊆ S`** (the field
`QPBX.Spec.piv_ok` is `BoxOK` of every pivot). -/
theorem not_collar_rowII_of (he : 0 ≤ CD.lo e)
    (hbox : ∀ p ∈ c.piv, ∀ q ∈ I1OpRun.birthsAt c.hist p.k, q.2.1 = p.B →
      QUBxRowsRef.bbox F γ L p.k q.2.2 ⊆ Qu e)
    (hBS : ∀ p ∈ c.piv, p.B.Sub p.S)
    {q : QUGCaRoot.Bix} (hb : q ∈ IxG (routeARTG (rowII T F γ L e c h))) :
    ¬ q.2.2.1.lo ≤ CD.lo e + 1 := by
  obtain ⟨hq, hT⟩ := Finset.mem_filter.1 hb
  have hq' := (mem_bixG _).1 hq
  have hp : bixRec q ∈ c.piv := hT
  have hB := hbox _ hp q.2 hq'.2 rfl
  have hl := lo_B_of_box F.bp (F.P γ) L (q.1 + 1) he (S := q.2.2.2) (B := q.2.2.1) hB (hBS _ hp)
  omega

open QPBXTCCls QPBXTCCert QPBXT in
/-- **The recorded pivots of an actual record class, under EVERY pivot rule `pv`**, are box-admissible
births of the actual local history (`QPBXY.pivOf` restricts every rule to `BoxOK`; `mem_piv_recC` is the
case `pv = true`). -/
theorem mem_piv_recC_any {j : ℕ} {ω : Disorder} {i : (St F γ ω L j).ord.idx}
    {pv : PX.FH.BirthRec → Bool} {keep : SInfo L → Bool} {τ : QPBXTC.CLEx L} {b : PX.FH.BirthRec}
    (hb : b ∈ (recC F γ L ω j i pv keep τ).piv) :
    b ∈ histF F γ L ω j i ∧ QUBxRowsRef.BoxOK F γ L ω j (key F γ ω L j i) b := by
  have hp := QUBxRowsRef.recSt_piv F γ L ω j i (QPBXTC.codeOfC F γ L ω j i pv keep τ)
  change b ∈ (QPBX.recSt F γ L ω j i (QPBXTC.codeOfC F γ L ω j i pv keep τ)).piv at hb
  rw [hp] at hb
  change b ∈ (locHist F γ L ω j (key F γ ω L j i)).filter (QPBXY.pivOf F γ L ω j i pv) at hb
  simp only [QPBXY.pivOf, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hb
  exact ⟨hb.1, hb.2.2⟩

open QPBXTCCls QPBXTCCert QPBXT in
/-- **No tested collar birth at the Type II row of an actual record class** `recC … pv keep τ`, for EVERY
pivot rule `pv` (the classes `QPBXTCCertP.AllRec` quantifies over), under `LegalRunHyp` on the unit box. -/
theorem not_collar_rowII_recC {Cc θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' K) {ω : Disorder} (hω : AJGood.UnitBox ω)
    {j : ℕ} {i : (St F γ ω L j).ord.idx} {pv : PX.FH.BirthRec → Bool} {keep : SInfo L → Bool}
    {τ : QPBXTC.CLEx L} (he : 0 ≤ CD.lo (key F γ ω L j i))
    {q : QUGCaRoot.Bix}
    (hb : q ∈ IxG (routeARTG (rowII T F γ L (key F γ ω L j i) (recC F γ L ω j i pv keep τ) h))) :
    ¬ q.2.2.1.lo ≤ CD.lo (key F γ ω L j i) + 1 := by
  refine not_collar_rowII_of he (fun p hp => ?_) (fun p hp => ?_) hb
  · have h1 := (mem_piv_recC_any hp).2
    intro q' hq' hB
    have hh : (recC F γ L ω j i pv keep τ).hist = histF F γ L ω j i :=
      QUBxRowsRef.recSt_hist F γ L ω j i _
    rw [hh] at hq'
    exact h1 q' hq' hB
  · exact (QPBX.rec_facts hL hω L j _ p (mem_piv_recC_any hp).1).2.2.1

end TypeII

end QPS3b
