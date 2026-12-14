import imbrie.QFGeoExpMax
import imbrie.QFInrAudit
import imbrie.QFEgEnd
import imbrie.QFEgNeed
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPFRow
import imbrie.QPFRowII
import imbrie.QPFRowGenEnd
import imbrie.QUO2aRun
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertPL
import imbrie.QXFinal3

/-! # QFEgTh · W4 `RelModGC` as W7 consumes it: the lower bound of `gLG`, the decay of `θ`, the profile

QA workflow, round four, track `enggeo`, task `eg-th` (truth check). Log: `imbrie/QF_EG_eg-th.md` is NOT written
(the worker's report is its return message). New file; no existing file edited.

**§1 (risk R1 of `QF_EG_scope_r4.md` §6).** `QRRA.RelModGC` divides by `gLG ρ x b = r_{Q_b}(x) ε^{κ_B a} / 2`
and its modulus `θ` has no sample argument, so it needs `inf_x gLG ρ x b > 0` on the domain.
* `BoxHard F γ L e c b` (NAMED hypothesis): the box of the birth `b` contains a site outside the sample box
  `QuC e` (there the class sample has `Γ = 1`) or a site of `c.mask ∩ Qu e` (there `D_c` asks `|Γ| ≥ τ_0`).
* `gLG_lower`: under `BoxHard`, at every point of `D_c`, `g0 F γ b ≤ gLG (rowC …) x b`, with
  `g0 F γ b = min(τ_0, 1) ε^{κ_B a_{b.1+1}} / 2` (no sample argument; `g0_pos`).
* The producer of `BoxHard`: `hardSite_cls` (a birth of a class with the actual local data has a hard site of
  the ACTUAL sample in its box: the mask clause `RP.hardB` of the rule's gate, through `PX.GF.admC_rule`),
  `boxHard_of_hardSite` (if the box lies in `Qu e` that site is a mask site), `boxHard_recC` (every pivot of a
  record class of `F3g`), **`gLG_lower_recC`** (the lower bound at every record class of `F3g`, every point of
  `D_c`, every tested birth of the row of record: no hypothesis left).
  For a class that is not a record class nothing gives `BoxHard`: the gate of the class's formal run
  (`I1WRun.birthGate`) has no mask clause, so the bound is a fact about record classes (which is all that
  `QFGeoAuditR3Top.RowRecP` asks).
* `EntryBd` / `entryUnif_of_lower`: consumer check into `QFEgEnd.EntryUnif`: a uniform bound `E b c` of the
  canonical entries gives `EntryUnif` at `θS b c = E b c / g0 b`.

**§2 (what W7 needs of `θ`).** `up_exp_tag`, `up_prod_max_tag` (the variant of `QFGeoExpMax.up_prod_max`
with a tag-proportional prefactor `A₁ A₂ ≤ A ε^{−a − a₁ P}`), `w7_point` (the pointwise product
`J b y · Mθ ρ 2 θ b y k ≤ ε^{δ dq} · wProd Ld (tagB ρ b) φ`).

**§3 (the profile).** `ProfNeed`, `env_le_of_profNeed`, `profNeed_phiDist`, `MassNeed`, `entry_le_gTheta`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace QFEgTh

/-! ## 1. R1: the gap scale of a frozen birth is bounded below on `D_c` -/

section R1
open ImbrieModel PX PX.RP
open QPRun QPT2Cat
open QPFRow QPFRowGen QUO2aRun QPBXTCCertP

variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {c : T2Class}

/-- **NAMED hypothesis: the box of the birth `b` is hard for the class.** It contains a site outside the
sample box `QuC e` (where the class sample `ofSample (QuC e) x` has `Γ = 1`), or a site of the class's mask
inside `Qu e` (where `QPT2Cat.Dom` asks `τ_0 ≤ |Γ|`). -/
def BoxHard (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) (b : Bix) : Prop :=
  ∃ z ∈ QUBxRowsRef.bbox F γ L b.1 b.2.2.2, z ∉ QuC e ∨ (z ∈ c.mask ∧ z ∈ Qu e)

/-- **The lower bound of the gap scale**: `min(τ_0, 1) · ε^{κ_B a_{b.1+1}} / 2`. No sample argument. -/
def g0 (F : RuleFam) (γ : ℝ) (b : Bix) : ℝ :=
  min (F.n γ).τ0 1 * (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (b.1 + 1) : ℝ)) / 2

theorem g0_pos (hε : 0 < (F.P γ).ε) (hτ : 0 < (F.n γ).τ0) (b : Bix) : 0 < g0 F γ b := by
  unfold g0
  have h1 := Real.rpow_pos_of_pos hε (F.bp.κB * ((F.P γ).a (b.1 + 1) : ℝ))
  have h2 : 0 < min (F.n γ).τ0 1 := lt_min hτ one_pos
  positivity

/-- **The radius of a hard box is at least `min(τ_0, 1)` at every point of `D_c`.** -/
theorem rad_lower (hτ : 0 ≤ (F.n γ).τ0) {x : crd (QuC e) → ℝ} (hx : x ∈ domR T F γ L e c) {b : Bix}
    (hb : BoxHard F γ L e c b) :
    min (F.n γ).τ0 1 ≤
      rad (ofSample (QuC e) x) (I1WRun.boxS F.bp (F.P γ) 0 L (b.1 + 1) b.2.2.2) := by
  obtain ⟨z, hz, hcase⟩ := hb
  refine RP.radius_ge_of_hard (le_min hτ zero_le_one) hz ?_
  rcases hcase with hout | ⟨hm, hQ⟩
  · have e1 : transverse (ofSample (QuC e) x) z = 1 := by
      simp only [ofSample, transverse, hout, ↓reduceDIte]
    rw [e1, abs_one]
    exact min_le_right _ _
  · exact (min_le_left _ _).trans (hx.2.1 z hm hQ)

/-- **R1, the lower bound under `BoxHard`.** At the cone-demoted row of record, at every point of `D_c` (in
particular of `D_c^{gap}`), the gap scale of a hard-boxed birth is at least `g0 F γ b`. -/
theorem gLG_lower (sp : ℕ → ℝ) (h : KRow) (hε : 0 ≤ (F.P γ).ε) (hτ : 0 ≤ (F.n γ).τ0)
    {x : crd (QuC e) → ℝ} (hx : x ∈ domR T F γ L e c) {b : Bix} (hb : BoxHard F γ L e c b) :
    g0 F γ b ≤ gLG (QRM12N.rowC T F γ sp L e c h) x b := by
  have hk' : (zG (rowII T F γ L e c h) x b.1).st.k = b.1 + 1 := QPFRowA8.zG_k_rowII h x b.1
  have hr := rad_lower (T := T) hτ hx hb
  have he : 0 ≤ (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (b.1 + 1) : ℝ)) := Real.rpow_nonneg hε _
  show g0 F γ b ≤ I1WRun.gB (W (rowII T F γ L e c h) x) (ofSample (QuC e) x) 0 L
    (zG (rowII T F γ L e c h) x b.1).st.k b.2.2.2
  unfold I1WRun.gB g0
  rw [hk']
  show min (F.n γ).τ0 1 * (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (b.1 + 1) : ℝ)) / 2 ≤
    rad (ofSample (QuC e) x) (I1WRun.boxS F.bp (F.Pr γ (ofSample (QuC e) x)) 0 L (b.1 + 1) b.2.2.2) *
      (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (b.1 + 1) : ℝ)) / 2
  have hr' : min (F.n γ).τ0 1 ≤ rad (ofSample (QuC e) x)
      (I1WRun.boxS F.bp (F.Pr γ (ofSample (QuC e) x)) 0 L (b.1 + 1) b.2.2.2) := hr
  have := mul_le_mul_of_nonneg_right hr' he
  linarith

/-- **A hard site of the actual sample in a box inside `Qu e` is a mask site of the class** (actual local
data: the class's mask is the actual hard mask on `Qu e`). -/
theorem boxHard_of_hardSite {ω : Disorder} {j : ℕ} (hc : QPRLT2.LocData F γ L ω j e c) {b : Bix}
    (hbox : QUBxRowsRef.bbox F γ L b.1 b.2.2.2 ⊆ Qu e)
    (hh : ∃ z ∈ QUBxRowsRef.bbox F γ L b.1 b.2.2.2, (F.n γ).τ0 ≤ |transverse ω z|) :
    BoxHard F γ L e c b := by
  obtain ⟨z, hz, hzh⟩ := hh
  have hQ := hbox hz
  refine ⟨z, hz, Or.inr ⟨?_, hQ⟩⟩
  rw [hc.2]
  have h12 := Finset.mem_Icc.1 hQ
  exact (QULcH0.mem_sitesOf_iff _ ω e h12.1 h12.2).2 hzh

/-- **Every birth of a class with the actual local data has a hard site of the actual sample in its box**
(the mask clause of the rule's gate; `PX.GF.admC_rule`, as in `QPD3.gapOK_cls`). -/
theorem hardSite_cls {C θ0 β' : ℝ} {K : Count.Consts} (T : T2Par)
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder} (hu : AJGood.UnitBox ω)
    {j : ℕ} (hc : QPRLT2.LocData F γ L ω j e c) {k : ℕ} {q : PP.Iv × PP.Iv × PP.Iv}
    (hq : q ∈ I1OpRun.birthsAt c.hist k) :
    ∃ z ∈ QUBxRowsRef.bbox F γ L k q.2.2, F.bp.τ0 ≤ |transverse ω z| := by
  obtain ⟨β, hβ, hβk, hqβ⟩ := QURLGate.mem_full_of_loc hc hq
  have hNR : ∀ i' < j, I1JPass.NoRef (RT.withRq F.bp (F.P γ) ω 0)
      (FC.rXY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) i').1.st :=
    fun i' hi' => FC.noRefRun_of h F.bp ω hu (F.plus L) (F.D L) j i' hi'
  have hAdm := PX.GF.admC_rule F.bp (F.plus L) (F.D L) θ0 K (h.hypY hu) h.small_θ h.compat j T.ϑ
    hϑ hτ h.valid.ε_pos T.fp hNR
  have hhard := (hAdm.recs β hβ).hard
  have e1 : (1 : ℕ) + β.k = k + 1 := by omega
  have h2 := hhard
  simp only [FH.hardRule, decide_eq_true_eq, e1] at h2
  have hq22 : q.2.2 = β.S := by rw [hqβ]
  rw [hq22]
  exact h2

end R1

/-! ### At the record classes of `F3g` -/

section Rec
open ImbrieModel QPT2Cat QPT2Cover
open QPBXTCCert QPBXTCCertP QXFinal3
open QPFRow QPFRowGen QUO2aRun

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **Every recorded pivot of a record class of `F3g` has a hard box** (`BoxOK`: its box lies in `Qu e`; the
rule's mask clause: the box has a hard site of the actual sample; the class's mask is the actual hard mask;
`bp.τ0 = (n γ).τ0` at `F3g` by `rfl`). -/
theorem boxHard_recC (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    {L : ℕ} {ω : Disorder} (hu : AJGood.UnitBox ω) {j : ℕ}
    (i : (St (F3g Crec P q) γ ω L j).ord.idx) (pv : PX.FH.BirthRec → Bool) (keep : QPBXT.SInfo L → Bool)
    (τ : QPBXTC.CLEx L) {b : Bix}
    (hb : bixRec b ∈ (recC (F3g Crec P q) γ L ω j i pv keep τ).piv) :
    BoxHard (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
      (recC (F3g Crec P q) γ L ω j i pv keep τ) b := by
  have hcd := QRM12ZL.locData_recC (F3g Crec P q) γ L ω j i pv keep τ
  obtain ⟨hH, hbox⟩ := QFInrAudit.mem_locHist_boxOK_of_mem_piv hb
  have hq : b.2 ∈ I1OpRun.birthsAt (QPT2Code.locHist (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i)) b.1 :=
    I1TAdm.mem_birthsAt.2 ⟨bixRec b, hH, rfl, rfl⟩
  have hsub : QUBxRowsRef.bbox (F3g Crec P q) γ L b.1 b.2.2.2 ⊆ Qu (key (F3g Crec P q) γ ω L j i) :=
    hbox b.2 hq rfl
  have hq' : b.2 ∈ I1OpRun.birthsAt (recC (F3g Crec P q) γ L ω j i pv keep τ).hist b.1 := by
    rw [hcd.1]
    exact hq
  have hh := hardSite_cls (T3g Crec P q) (QUDRFin.legal_F3g P q hγ)
    (QPConstEx.T2ofg_ϑ_one Crec P.densityBound q.par1 (EencOf q)) (QPConstEx.τT_pos P.densityBound) hu hcd hq'
  exact boxHard_of_hardSite hcd hsub hh

/-- **R1 at the record classes of `F3g`: YES.** At every record class, every kept row, every cone spread, every
point of `D_c` (in particular of `D_c^{gap}`), the gap scale of every tested birth of the row of record is at
least `g0`, which does not depend on the point. -/
theorem gLG_lower_recC (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    {L : ℕ} {ω : Disorder} (hu : AJGood.UnitBox ω) {j : ℕ}
    (i : (St (F3g Crec P q) γ ω L j).ord.idx) (pv : PX.FH.BirthRec → Bool) (keep : QPBXT.SInfo L → Bool)
    (τ : QPBXTC.CLEx L) (sp : ℕ → ℝ) (h : KRow)
    {x : crd (QuC (key (F3g Crec P q) γ ω L j i)) → ℝ}
    (hx : x ∈ domR (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
      (recC (F3g Crec P q) γ L ω j i pv keep τ)) {b : Bix}
    (hb : (QRM12N.rowC (T3g Crec P q) (F3g Crec P q) γ sp L (key (F3g Crec P q) γ ω L j i)
      (recC (F3g Crec P q) γ L ω j i pv keep τ) h).tst b) :
    0 < g0 (F3g Crec P q) γ b ∧
      g0 (F3g Crec P q) γ b ≤
        gLG (QRM12N.rowC (T3g Crec P q) (F3g Crec P q) γ sp L (key (F3g Crec P q) γ ω L j i)
          (recC (F3g Crec P q) γ L ω j i pv keep τ) h) x b := by
  have hleg := QUDRFin.legal_F3g P q hγ
  have hε : 0 < ((F3g Crec P q).P γ).ε := hleg.valid.ε_pos
  have hτ : 0 < ((F3g Crec P q).n γ).τ0 := QPConstEx.τT_pos P.densityBound
  exact ⟨g0_pos hε hτ b,
    gLG_lower sp h hε.le hτ.le hx (boxHard_recC P q hγ hu i pv keep τ hb.1)⟩

/-- **The same in the shape of `QFGeoAuditR3Top.RowRecP`**: at every record class of `F3g` (`AllRec`), every
kept row and spread, every point of `D_c^{gap}` and every frozen birth of the route of record. -/
theorem allRec_gLG_lower (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    (cut : QPBXTCStop.CutFam (F3g Crec P q) γ) (sp : ℕ → ℝ) :
    AllRec (F3g Crec P q) γ cut fun L e _ c => ∀ (h : KRow) (x : crd (QuC e) → ℝ),
      x ∈ QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L e c →
      ∀ b ∈ IxG (QRRA.routeAC (QRM12N.rowC (T3g Crec P q) (F3g Crec P q) γ sp L e c h)),
        0 < g0 (F3g Crec P q) γ b ∧
          g0 (F3g Crec P q) γ b ≤ gLG (QRM12N.rowC (T3g Crec P q) (F3g Crec P q) γ sp L e c h) x b := by
  intro L ω j i t hcap pv τ _ _ keep h x hx b hb
  exact gLG_lower_recC P q hγ hcap.1 i pv keep τ sp h
    (QPGateL.domRGap_sub _ _ _ _ _ _ hx) (Finset.mem_filter.1 hb).2

end Rec

/-! ### Consumer check: a uniform entry bound and the lower bound give `QFEgEnd.EntryUnif` -/

section Entry
open QUO2aRun QPFRow QPFRowGen QFEgNeed

variable (ρ : FormalRow)

/-- **A uniform bound of the canonical entries of the frozen births** (`QFEgEnd.EntryUnif` with the right-hand
side `gLG ρ x b · θS b c` replaced by a bound `E b c` that has no sample argument). -/
def EntryBd (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ) (Wc ε us : ℝ)
    (φ : ρ.κ → Fin ρ.L → ℝ) (E : Bix → ρ.κ → ℝ) : Prop :=
  ∀ x y, Pr x y → ∀ j, j < ρ.clock →
    ∀ τ : I1OpStep.TIx ρ.L ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).bs j),
      ρ.tst (j, ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).bs j).get τ.1) →
      ∀ c ∈ S,
        QFEcFrz.ledgNext (QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).W.P
            ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).zA j)
            ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).reg j)
            ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).bs j)
            ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).tA j)
            ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).cnj j) Wc ε us φ
            (QFEcFrz.stockC (QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).W.P
              ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).zA j)
              ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).reg j)
              ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).bs j)
              ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).tA j))
            ((QFEcFrz.ledC (QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y)
              Wc ε us φ).z j) c (Sum.inr τ) ≤
          E (j, ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).bs j).get τ.1) c

theorem le_mul_div_of_lower {E g gl : ℝ} (hgl : 0 < gl) (hE : 0 ≤ E) (hg : gl ≤ g) : E ≤ g * (E / gl) := by
  rw [mul_div_assoc', le_div_iff₀ hgl, mul_comm g]
  exact mul_le_mul_of_nonneg_left hg hE

/-- **Consumer check into `QFEgEnd.EntryUnif`.** A uniform bound `E ≥ 0` of the canonical entries and a lower
bound `gl b > 0` of `gLG ρ x b` on the base points of the pairs, at the tested births, give `EntryUnif` at the
modulus `θS b c = E b c / gl b` (no sample argument). -/
theorem entryUnif_of_lower {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ} {Wc ε us : ℝ}
    {φ : ρ.κ → Fin ρ.L → ℝ} (E : Bix → ρ.κ → ℝ) (gl : Bix → ℝ)
    (hgl : ∀ b, ρ.tst b → 0 < gl b) (hE0 : ∀ b, ρ.tst b → ∀ c ∈ S, 0 ≤ E b c)
    (hlow : ∀ x y, Pr x y → ∀ b, ρ.tst b → gl b ≤ gLG ρ x b)
    (hE : EntryBd ρ Pr S Wc ε us φ E) :
    QFEgEnd.EntryUnif ρ Pr S Wc ε us φ (fun b c => E b c / gl b) := by
  intro x y hxy j hj τ ht c hc
  exact (hE x y hxy j hj τ ht c hc).trans
    (le_mul_div_of_lower (hgl _ ht) (hE0 _ ht c hc) (hlow x y hxy _ ht))

end Entry

/-! ## 2. What W7 needs of `θ`: the product with a tag-proportional prefactor -/

section Exp

/-- The `up` bookkeeping at a floor `φ` with `2 φ ≤ dq + j + e`, a tag-proportional loss `a₁ P` and a
leftover entry rate `δ`, at any exit exponent `X ≥ (160 − s) P + (r/2) e`. -/
theorem up_exp_tag_gen (P e dq j φ r η a a1 w δ s X : ℝ) (hP : 40 ≤ P) (hdq : 0 ≤ dq)
    (hj : j ≤ 216 * P) (hd : 2 * φ ≤ dq + j + e) (hr : 0 ≤ r) (hw : r / 2 + δ ≤ w)
    (hX : (160 - s) * P + r / 2 * e ≤ X)
    (hη : 0 ≤ 160 - s - 108 * r - η - a1) (hnum : η + a ≤ (160 - s - 108 * r - η - a1) * 40) :
    r * φ + η * (P + 1) + a + a1 * P + δ * dq ≤ X + w * dq := by
  have h1 : r * (2 * φ) ≤ r * (dq + j + e) := mul_le_mul_of_nonneg_left hd hr
  have h2 : r * j ≤ r * (216 * P) := mul_le_mul_of_nonneg_left hj hr
  have h3 : (r / 2 + δ) * dq ≤ w * dq := mul_le_mul_of_nonneg_right hw hdq
  have h5 : (160 - s - 108 * r - η - a1) * 40 ≤ (160 - s - 108 * r - η - a1) * P :=
    mul_le_mul_of_nonneg_left hP hη
  linarith [h1, h2, h3, h5]

/-- **The exponent inequality W7 needs, exit leg in max form, tag-proportional prefactor.** Side condition:
`η + a ≤ (160 − r/(2κ) − 108 r − η − a₁)·40` (and the bracket `≥ 0`). -/
theorem up_exp_tag (P e dq j φ r η a a1 w δ κ : ℝ) (hP : 40 ≤ P) (hdq : 0 ≤ dq)
    (hj : j ≤ 216 * P) (hd : 2 * φ ≤ dq + j + e) (hκ : 0 < κ) (hr : 0 ≤ r) (hrκ : r ≤ 320 * κ)
    (hw : r / 2 + δ ≤ w)
    (hη : 0 ≤ 160 - r / (2 * κ) - 108 * r - η - a1)
    (hnum : η + a ≤ (160 - r / (2 * κ) - 108 * r - η - a1) * 40) :
    r * φ + η * (P + 1) + a + a1 * P + δ * dq ≤ 160 * max P (κ * e) + w * dq :=
  up_exp_tag_gen P e dq j φ r η a a1 w δ (r / (2 * κ)) _ hP hdq hj hd hr hw
    (QFGeoExpMax.exit_max P e r κ hκ hr hrκ) hη hnum

/-- **`QFGeoExpMax.up_prod_max` with a tag-proportional prefactor.** From `J ≤ A₁ ε^{160·max(P, κ e)}`,
`M ≤ A₂ ε^{w dq}` and `A₁ A₂ ≤ A ε^{−a − a₁ P}`: `J · M ≤ ε^{δ dq} · A ε^{r φ} ε^{η (P+1)}` for every floor
`φ` with `2 φ ≤ dq + j + e`. (Sign hypotheses: `0 ≤ J`, `0 ≤ A₂`; `M` may be negative.) -/
theorem up_prod_max_tag {ε A1 A2 A J M P e dq j φ r η a a1 w δ κ : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hJ0 : 0 ≤ J) (hA2 : 0 ≤ A2) (hA0 : 0 ≤ A)
    (hJ : J ≤ A1 * ε ^ (160 * max P (κ * e))) (hM : M ≤ A2 * ε ^ (w * dq))
    (hA : A1 * A2 ≤ A * ε ^ (-a - a1 * P))
    (hP : 40 ≤ P) (hdq : 0 ≤ dq) (hj : j ≤ 216 * P) (hd : 2 * φ ≤ dq + j + e) (hκ : 0 < κ) (hr : 0 ≤ r)
    (hrκ : r ≤ 320 * κ) (hw : r / 2 + δ ≤ w)
    (hη : 0 ≤ 160 - r / (2 * κ) - 108 * r - η - a1)
    (hnum : η + a ≤ (160 - r / (2 * κ) - 108 * r - η - a1) * 40) :
    J * M ≤ ε ^ (δ * dq) * (A * ε ^ (r * φ) * ε ^ (η * (P + 1))) := by
  have hE := up_exp_tag P e dq j φ r η a a1 w δ κ hP hdq hj hd hκ hr hrκ hw hη hnum
  have hY : 0 ≤ ε ^ (w * dq) := Real.rpow_nonneg h0.le _
  have step1 : J * M ≤ J * (A2 * ε ^ (w * dq)) := mul_le_mul_of_nonneg_left hM hJ0
  have step1' : J * (A2 * ε ^ (w * dq)) ≤ (A1 * ε ^ (160 * max P (κ * e))) * (A2 * ε ^ (w * dq)) :=
    mul_le_mul_of_nonneg_right hJ (mul_nonneg hA2 hY)
  have step2 : (A1 * ε ^ (160 * max P (κ * e))) * (A2 * ε ^ (w * dq)) =
      (A1 * A2) * ε ^ (160 * max P (κ * e) + w * dq) := by
    rw [Real.rpow_add h0]; ring
  have step3 : (A1 * A2) * ε ^ (160 * max P (κ * e) + w * dq) ≤
      (A * ε ^ (-a - a1 * P)) * ε ^ (160 * max P (κ * e) + w * dq) :=
    mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg h0.le _)
  have step4 : (A * ε ^ (-a - a1 * P)) * ε ^ (160 * max P (κ * e) + w * dq) =
      A * ε ^ ((-a - a1 * P) + (160 * max P (κ * e) + w * dq)) := by
    rw [Real.rpow_add h0 (-a - a1 * P)]; ring
  have step5 : ε ^ ((-a - a1 * P) + (160 * max P (κ * e) + w * dq)) ≤
      ε ^ (δ * dq + (r * φ + η * (P + 1))) :=
    Real.rpow_le_rpow_of_exponent_ge h0 h1 (by linarith)
  have key : J * M ≤ A * ε ^ (δ * dq + (r * φ + η * (P + 1))) := by
    calc J * M ≤ _ := step1
      _ ≤ _ := step1'
      _ = _ := step2
      _ ≤ _ := step3
      _ = _ := step4
      _ ≤ _ := mul_le_mul_of_nonneg_left step5 hA0
  rw [Real.rpow_add h0, Real.rpow_add h0] at key
  calc J * M ≤ _ := key
    _ = _ := by ring

/-- **The numerical side condition has room at the constants of the row** (`r = 1 + κ_B ≤ 1 + 1/400000`, exit
floor rate `κ = 1/4`): any ledger rate `η = us − r ≤ 20`, any tag-proportional loss `a₁ ≤ 20` (in `w7_point`:
`a₁ = κ_B + a' + s`) and any constant loss `a ≤ 300` satisfy it. -/
theorem num_room (r η a a1 : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 1 + 1 / 400000) (hη : η ≤ 20) (ha1 : a1 ≤ 20)
    (ha : a ≤ 300) :
    r ≤ 320 * (1 / 4 : ℝ) ∧ 0 ≤ 160 - r / (2 * (1 / 4 : ℝ)) - 108 * r - η - a1 ∧
      η + a ≤ (160 - r / (2 * (1 / 4 : ℝ)) - 108 * r - η - a1) * 40 := by
  have e : r / (2 * (1 / 4 : ℝ)) = 2 * r := by ring
  rw [e]
  refine ⟨by linarith, by linarith, by linarith⟩

end Exp

section W7
open ImbrieModel PX.RS QUO2aRun QPFRow

/-- **What W7 needs of `θ`, pointwise.** At one frozen birth `b` (tag `P = tagB ρ b ≥ 40`), one point `y` and
one coordinate `k`: from
* W5's form `J b y ≤ A₁ ε^{160·max(P, κ e)}` (`e` the exit leg), `0 ≤ J b y`;
* the modulus bound `θ b k ≤ A₂ ε^{−t P} ε^{w dq}` (`A₂ ε^{−t P}`: the mass of the entry and the factor
  `1 / gLG ≤ 2 ε^{−κ_B P} / min(τ_0, 1)`, see `entry_le_gTheta`; `dq` the entry leg);
* the size of the block `√(2^{|B|}) ≤ ε^{−s P}`;
* `A₁ · 2 A₂ ≤ Ld.A ε^{−a}`; the geometry `2 φ ≤ dq + j + e`, `j ≤ 216 P`;
* the rates `w ≥ r/2 + δ`, `r ≤ 320 κ`, and with `η = us − r` the numerical condition
  `η + a ≤ (160 − r/(2κ) − 108 r − η − (t + s))·40`,
the product form of `QFGeoLedP.WProdOff` holds with the multiplicity `dw b k = ε^{δ dq}`:
`J b y · Mθ ρ 2 θ b y k ≤ ε^{δ dq} · wProd Ld (tagB ρ b) φ`. -/
theorem w7_point (ρ : FormalRow) (Ld : QPGeoFz.Ledg) (J : Bix → (ρ.κ → ℝ) → ℝ) (θ : Bix → ρ.κ → ℝ)
    (b : Bix) (y : ρ.κ → ℝ) (k : ρ.κ) {A1 A2 e dq j φ a t s w δ κ : ℝ}
    (h0 : 0 < Ld.ε) (h1 : Ld.ε ≤ 1) (hA0 : 0 ≤ Ld.A) (hlam : 0 ≤ Ld.lam)
    (hJ0 : 0 ≤ J b y) (hA2 : 0 ≤ A2)
    (hJ : J b y ≤ A1 * Ld.ε ^ (160 * max ((QPGeoFz.tagB ρ b : ℕ) : ℝ) (κ * e)))
    (hθ : θ b k ≤ A2 * Ld.ε ^ (-(t * ((QPGeoFz.tagB ρ b : ℕ) : ℝ))) * Ld.ε ^ (w * dq))
    (hcard : Real.sqrt (Fintype.card (BHFibers.Inside (clip ρ.L b.2.2.1))) ≤
      Ld.ε ^ (-(s * ((QPGeoFz.tagB ρ b : ℕ) : ℝ))))
    (hA : A1 * (2 * A2) ≤ Ld.A * Ld.ε ^ (-a))
    (hP : (40 : ℝ) ≤ ((QPGeoFz.tagB ρ b : ℕ) : ℝ)) (hdq : 0 ≤ dq)
    (hj : j ≤ 216 * ((QPGeoFz.tagB ρ b : ℕ) : ℝ)) (hd : 2 * φ ≤ dq + j + e)
    (hκ : 0 < κ) (hr : 0 ≤ Ld.r) (hrκ : Ld.r ≤ 320 * κ) (hw : Ld.r / 2 + δ ≤ w)
    (hη : 0 ≤ 160 - Ld.r / (2 * κ) - 108 * Ld.r - (Ld.us - Ld.r) - (t + s))
    (hnum : (Ld.us - Ld.r) + a ≤
      (160 - Ld.r / (2 * κ) - 108 * Ld.r - (Ld.us - Ld.r) - (t + s)) * 40) :
    J b y * QRM12.Mθ ρ 2 θ b y k ≤
      Ld.ε ^ (δ * dq) * QFGeoLedP.wProd Ld (QPGeoFz.tagB ρ b) φ := by
  set P : ℝ := ((QPGeoFz.tagB ρ b : ℕ) : ℝ) with hPdef
  set c : ℝ := Real.sqrt (Fintype.card (BHFibers.Inside (clip ρ.L b.2.2.1))) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hu : 0 < Ld.ε ^ (-(t * P)) := Real.rpow_pos_of_pos h0 _
  have hv : 0 < Ld.ε ^ (-(s * P)) := Real.rpow_pos_of_pos h0 _
  have hY : 0 ≤ Ld.ε ^ (w * dq) := Real.rpow_nonneg h0.le _
  have hΘ0 : 0 ≤ A2 * Ld.ε ^ (-(t * P)) * Ld.ε ^ (w * dq) := mul_nonneg (mul_nonneg hA2 hu.le) hY
  -- the modulus: `Mθ = 2 · √card · θ`
  have hM : QRM12.Mθ ρ 2 θ b y k ≤ (2 * A2 * Ld.ε ^ (-((t + s) * P))) * Ld.ε ^ (w * dq) := by
    show 4 / 2 * c * θ b k ≤ _
    have e1 : Ld.ε ^ (-((t + s) * P)) = Ld.ε ^ (-(t * P)) * Ld.ε ^ (-(s * P)) := by
      have hx : -((t + s) * P) = -(t * P) + -(s * P) := by ring
      rw [hx, Real.rpow_add h0]
    have h2 : c * θ b k ≤ Ld.ε ^ (-(s * P)) * (A2 * Ld.ε ^ (-(t * P)) * Ld.ε ^ (w * dq)) :=
      (mul_le_mul_of_nonneg_left hθ hc0).trans (mul_le_mul_of_nonneg_right hcard hΘ0)
    rw [e1]
    linarith [h2]
  have hA' : A1 * (2 * A2 * Ld.ε ^ (-((t + s) * P))) ≤ Ld.A * Ld.ε ^ (-a - (t + s) * P) := by
    have e2 : Ld.ε ^ (-a - (t + s) * P) = Ld.ε ^ (-a) * Ld.ε ^ (-((t + s) * P)) := by
      have hx : -a - (t + s) * P = -a + -((t + s) * P) := by ring
      rw [hx, Real.rpow_add h0]
    rw [e2]
    have hpos : 0 ≤ Ld.ε ^ (-((t + s) * P)) := Real.rpow_nonneg h0.le _
    linarith [mul_le_mul_of_nonneg_right hA hpos]
  have hprod := up_prod_max_tag (ε := Ld.ε) (A1 := A1) (A2 := 2 * A2 * Ld.ε ^ (-((t + s) * P)))
    (A := Ld.A) (J := J b y) (M := QRM12.Mθ ρ 2 θ b y k) (P := P) (e := e) (dq := dq) (j := j) (φ := φ)
    (r := Ld.r) (η := Ld.us - Ld.r) (a := a) (a1 := t + s) (w := w) (δ := δ) (κ := κ) h0 h1 hJ0
    (mul_nonneg (mul_nonneg (by norm_num) hA2) (Real.rpow_nonneg h0.le _)) hA0 hJ hM hA' hP hdq hj hd
    hκ hr hrκ hw hη hnum
  refine hprod.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg h0.le _))
  have hP0 : 0 ≤ P := le_trans (by norm_num) hP
  have hone : 1 ≤ Ld.ε ^ (-(Ld.lam * P)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 h1 (neg_nonpos.2 (mul_nonneg hlam hP0))
  have hnn : 0 ≤ Ld.A * Ld.ε ^ (Ld.r * φ) * Ld.ε ^ ((Ld.us - Ld.r) * (P + 1)) :=
    mul_nonneg (mul_nonneg hA0 (Real.rpow_nonneg h0.le _)) (Real.rpow_nonneg h0.le _)
  show Ld.A * Ld.ε ^ (Ld.r * φ) * Ld.ε ^ ((Ld.us - Ld.r) * (P + 1)) ≤
    Ld.A * Ld.ε ^ (Ld.r * φ) * Ld.ε ^ ((Ld.us - Ld.r) * (P + 1)) * Ld.ε ^ (-(Ld.lam * P))
  exact le_mul_of_one_le_right hnn hone

/-- **Consumer check: `QFGeoLedP.WProdOff` (W7 as `RowLeafP` states it) from the sizes of `J` and `θ`**, with
the explicit multiplicity `dw b k = ε^{δ · dq b k}`. The per-tag counts `hcnt` are the only clause that is
not a pointwise size (on paper: the new supports of the births of one clock are disjoint, so at most two of
them are at each distance from `k`, and `Σ ε^{δ dq} ≤ (1 + ε^δ)/(1 − ε^δ)`; this needs `δ > 0`). -/
theorem wProdOff_of_theta (ρ : FormalRow) (rt : RouteG ρ) (D : Set (ρ.κ → ℝ)) (S : Finset ρ.κ)
    (J : Bix → (ρ.κ → ℝ) → ℝ) (θ : Bix → ρ.κ → ℝ) (Ld : QPGeoFz.Ledg) (φ : ρ.κ → ℝ) (Hom : Bix → Prop)
    {A1 A2 a t s w δ κ : ℝ} (dq : Bix → ρ.κ → ℝ) (e j : Bix → ℝ)
    (h0 : 0 < Ld.ε) (h1 : Ld.ε ≤ 1) (hA0 : 0 ≤ Ld.A) (hlam : 0 ≤ Ld.lam) (hA2 : 0 ≤ A2)
    (hA : A1 * (2 * A2) ≤ Ld.A * Ld.ε ^ (-a))
    (hκ : 0 < κ) (hr : 0 ≤ Ld.r) (hrκ : Ld.r ≤ 320 * κ) (hw : Ld.r / 2 + δ ≤ w)
    (hη : 0 ≤ 160 - Ld.r / (2 * κ) - 108 * Ld.r - (Ld.us - Ld.r) - (t + s))
    (hnum : (Ld.us - Ld.r) + a ≤
      (160 - Ld.r / (2 * κ) - 108 * Ld.r - (Ld.us - Ld.r) - (t + s)) * 40)
    (hJ0 : ∀ b ∈ IxG rt, ¬ Hom b → ∀ y ∈ D, 0 ≤ J b y)
    (hJ : ∀ b ∈ IxG rt, ¬ Hom b → ∀ y ∈ D,
      J b y ≤ A1 * Ld.ε ^ (160 * max ((QPGeoFz.tagB ρ b : ℕ) : ℝ) (κ * e b)))
    (hθ : ∀ b ∈ IxG rt, ¬ Hom b → ∀ k ∈ S,
      θ b k ≤ A2 * Ld.ε ^ (-(t * ((QPGeoFz.tagB ρ b : ℕ) : ℝ))) * Ld.ε ^ (w * dq b k))
    (hcard : ∀ b ∈ IxG rt, ¬ Hom b →
      Real.sqrt (Fintype.card (BHFibers.Inside (clip ρ.L b.2.2.1))) ≤
        Ld.ε ^ (-(s * ((QPGeoFz.tagB ρ b : ℕ) : ℝ))))
    (hP : ∀ b ∈ IxG rt, ¬ Hom b → (40 : ℝ) ≤ ((QPGeoFz.tagB ρ b : ℕ) : ℝ))
    (hdq : ∀ b ∈ IxG rt, ¬ Hom b → ∀ k ∈ S, 0 ≤ dq b k)
    (hj : ∀ b ∈ IxG rt, ¬ Hom b → j b ≤ 216 * ((QPGeoFz.tagB ρ b : ℕ) : ℝ))
    (hd : ∀ b ∈ IxG rt, ¬ Hom b → ∀ k ∈ S, 2 * φ k ≤ dq b k + j b + e b)
    (hcnt : ∀ k ∈ S, ∀ i, ∑ b ∈ (IxG rt).filter (fun b => QPGeoFz.tagB ρ b = i ∧ ¬ Hom b),
      Ld.ε ^ (δ * dq b k) ≤ Ld.Dbar) :
    QFGeoLedP.WProdOff rt D S J (QRM12.Mθ ρ 2 θ) Ld φ Hom :=
  ⟨fun b k => Ld.ε ^ (δ * dq b k), fun _ _ _ _ _ => Real.rpow_nonneg h0.le _, hcnt,
    fun b hb hH y hy k hk =>
      w7_point ρ Ld J θ b y k h0 h1 hA0 hlam (hJ0 b hb hH y hy) hA2 (hJ b hb hH y hy)
        (hθ b hb hH k hk) (hcard b hb hH) hA (hP b hb hH) (hdq b hb hH k hk) (hj b hb hH)
        (hd b hb hH k hk) hκ hr hrκ hw hη hnum⟩

end W7

/-! ## 3. The profile requirement -/

section Prof
open QUO2aRun QPFRow

/-- **The requirement on the profile (for the engine-core lead).** `φ : κ → Fin L → ℝ` is the profile of the
frozen invariant (`QFEcFrz.Inv`), `us` its rate, `Sg b` the support of the new table of the frozen birth `b`
(`aSupp` of the out-state at `Sum.inr τ`: the new cell and the core, `QRS4C.env_out_inr`), `dq b k` the entry
leg of W7. The need: on every site of the new support the profile of the column `k` pays the entry leg at
the rate `w` (`w ≥ r/2 + δ` in `w7_point`): `w · dq b k ≤ us · φ k s`. -/
def ProfNeed {κ : Type} {L : ℕ} (us w : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (T : Bix → Prop)
    (Sg : Bix → Finset (Fin L)) (dq : Bix → κ → ℝ) : Prop :=
  ∀ b, T b → (Sg b).Nonempty ∧ ∀ k ∈ S, ∀ s ∈ Sg b, w * dq b k ≤ us * φ k s

/-- Under `ProfNeed` the floor of the profile on the new support pays the entry leg. -/
theorem floor_of_profNeed {κ : Type} {L : ℕ} {us w : ℝ} {S : Finset κ} {φ : κ → Fin L → ℝ}
    {T : Bix → Prop} {Sg : Bix → Finset (Fin L)} {dq : Bix → κ → ℝ}
    (h : ProfNeed us w S φ T Sg dq) {b : Bix} (hb : T b) {k : κ} (hk : k ∈ S) :
    w * dq b k ≤ us * QRS4C.sFloor (φ k) (Sg b) := by
  obtain ⟨hne, hall⟩ := h b hb
  obtain ⟨s, hs, hEq⟩ := Finset.exists_mem_eq_inf' hne (φ k)
  have e : QRS4C.sFloor (φ k) (Sg b) = φ k s := by
    unfold QRS4C.sFloor
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    exact hEq
  rw [e]
  exact hall k hk s hs

/-- **`QFEcFrz.ledgNext_le_mass` under `ProfNeed`**: the closed form of an additive entry,
`W · |M| · ε^{us · max(0, floor of φ k on the new support)}`, is at most `W · |M| · ε^{w · dq b k}`. -/
theorem env_le_of_profNeed {κ : Type} {L : ℕ} {W ε us w M : ℝ} (hW : 0 ≤ W) (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hus : 0 ≤ us) {S : Finset κ} {φ : κ → Fin L → ℝ} {T : Bix → Prop} {Sg : Bix → Finset (Fin L)}
    {dq : Bix → κ → ℝ} (h : ProfNeed us w S φ T Sg dq) {b : Bix} (hb : T b) {k : κ} (hk : k ∈ S) :
    QPS2.env W ε us M 0 0 (QRS4C.sFloor (φ k) (Sg b)) ≤ W * |M| * ε ^ (w * dq b k) := by
  have hf := floor_of_profNeed h hb hk
  unfold QPS2.env
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge h0 h1 ?_)
    (mul_nonneg hW (abs_nonneg _))
  exact hf.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hus)

/-- **The distance profile `QFEgNeed.phiDist` meets `ProfNeed`** when `dq b k` is at most the lattice
distance from the site of the coordinate `k` to every site of the new support, and `w · Cφ ≤ us`. -/
theorem profNeed_phiDist {κ : Type} {L : ℕ} {us w Cφ : ℝ} (hC : 0 < Cφ) (hw : 0 ≤ w)
    (hrate : w * Cφ ≤ us) (S : Finset κ) (site : κ → ℤ) (T : Bix → Prop) (Sg : Bix → Finset (Fin L))
    (dq : Bix → κ → ℝ) (hne : ∀ b, T b → (Sg b).Nonempty)
    (hdq : ∀ b, T b → ∀ k ∈ S, ∀ s ∈ Sg b, dq b k ≤ |((((s : ℕ) : ℤ) - site k : ℤ) : ℝ)|) :
    ProfNeed us w S (QFEgNeed.phiDist (L := L) site Cφ) T Sg dq := by
  intro b hb
  refine ⟨hne b hb, fun k hk s hs => ?_⟩
  have h1 := hdq b hb k hk s hs
  have habs : 0 ≤ |((((s : ℕ) : ℤ) - site k : ℤ) : ℝ)| := abs_nonneg _
  show w * dq b k ≤ us * (|((((s : ℕ) : ℤ) - site k : ℤ) : ℝ)| / Cφ)
  rw [← mul_div_assoc, le_div_iff₀ hC]
  linarith [mul_le_mul_of_nonneg_right hrate habs, mul_le_mul_of_nonneg_left h1 (mul_nonneg hw hC.le)]

/-- **The mass bound W7 needs**: the additive mass of the entry of a frozen birth (the `M` of
`QFEcFrz.ledgNext_le_mass`) grows at most like `Am · ε^{−a' P_b}`. In `w7_point` the tag rate is
`t = κ_B + a'`, so `a'` may be as large as the numerical condition leaves room for. -/
def MassNeed (ρ : FormalRow) (ε Am a' : ℝ) (T : Bix → Prop) (M : Bix → ℝ) : Prop :=
  ∀ b, T b → |M b| ≤ Am * ε ^ (-(a' * ((QPGeoFz.tagB ρ b : ℕ) : ℝ)))

/-- **From the closed form of the entry to the modulus `Θ` of `w7_point`** (real arithmetic): an entry
`≤ W · Mb · ε^{w dq}` with mass `Mb ≤ Am ε^{−a' P}`, and a gap scale `g ≥ m0 ε^{κ_B P} / 2`, give
`entry ≤ g · Θ` with `Θ = (2 W Am / m0) · ε^{−(κ_B + a') P} · ε^{w dq}`. -/
theorem entry_le_gTheta {ent W Mb Am m0 ε κB a' P w dq g : ℝ} (h0 : 0 < ε) (hW : 0 ≤ W)
    (hAm : 0 ≤ Am) (hm0 : 0 < m0) (hent : ent ≤ W * Mb * ε ^ (w * dq))
    (hM : Mb ≤ Am * ε ^ (-(a' * P))) (hg : m0 * ε ^ (κB * P) / 2 ≤ g) :
    ent ≤ g * ((2 * W * Am / m0) * ε ^ (-((κB + a') * P)) * ε ^ (w * dq)) := by
  have hu : 0 < ε ^ (κB * P) := Real.rpow_pos_of_pos h0 _
  have hv : 0 < ε ^ (a' * P) := Real.rpow_pos_of_pos h0 _
  have hY : 0 < ε ^ (w * dq) := Real.rpow_pos_of_pos h0 _
  have e1 : ε ^ (-(a' * P)) = (ε ^ (a' * P))⁻¹ := Real.rpow_neg h0.le _
  have e2 : ε ^ (-((κB + a') * P)) = (ε ^ (κB * P))⁻¹ * (ε ^ (a' * P))⁻¹ := by
    have hx : -((κB + a') * P) = -(κB * P) + -(a' * P) := by ring
    rw [hx, Real.rpow_add h0, Real.rpow_neg h0.le, Real.rpow_neg h0.le]
  have hE : ent ≤ W * (Am * (ε ^ (a' * P))⁻¹) * ε ^ (w * dq) := by
    rw [e1] at hM
    exact hent.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hW) hY.le)
  have hΘ : 0 ≤ (2 * W * Am / m0) * ((ε ^ (κB * P))⁻¹ * (ε ^ (a' * P))⁻¹) * ε ^ (w * dq) := by
    have : 0 ≤ 2 * W * Am / m0 := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hW) hAm) hm0.le
    exact mul_nonneg (mul_nonneg this (mul_nonneg (inv_nonneg.2 hu.le) (inv_nonneg.2 hv.le))) hY.le
  have key : W * (Am * (ε ^ (a' * P))⁻¹) * ε ^ (w * dq) =
      (m0 * ε ^ (κB * P) / 2) *
        ((2 * W * Am / m0) * ((ε ^ (κB * P))⁻¹ * (ε ^ (a' * P))⁻¹) * ε ^ (w * dq)) := by
    have hm : m0 / m0 = 1 := div_self hm0.ne'
    have huu : ε ^ (κB * P) * (ε ^ (κB * P))⁻¹ = 1 := mul_inv_cancel₀ hu.ne'
    calc W * (Am * (ε ^ (a' * P))⁻¹) * ε ^ (w * dq)
        = W * (Am * (ε ^ (a' * P))⁻¹) * ε ^ (w * dq) * (m0 / m0) *
            (ε ^ (κB * P) * (ε ^ (κB * P))⁻¹) := by rw [hm, huu]; ring
      _ = _ := by ring
  rw [e2]
  calc ent ≤ _ := hE
    _ = _ := key
    _ ≤ _ := mul_le_mul_of_nonneg_right hg hΘ

end Prof

end QFEgTh
