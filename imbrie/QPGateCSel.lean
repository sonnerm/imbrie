import imbrie.QPGateCEv
import imbrie.QPFRowRad
import imbrie.QPRun
import imbrie.QPFRowII
import imbrie.QPDRCert
import imbrie.QUBxRowsDR
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertB
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCSel
import imbrie.SLRows

/-! # QPGateCSel · route (C): SEL-CERT (filter form) on `D_c^{gap}`

Round of 2026-12-08. Log: `QP_GATEC_log.md`. New file; no existing file edited.

The certificate of a plan on `D_c^{gap}`: `ccG` (`toCertG` at the record's boxes; same coordinates, rows and
data as `QPBXTCCert.cc`, `dom = domRGap`). `Plan`, `TriPlan`, `AdmP`, `YTriStmtP` do not read the domain, so
they are reused verbatim.

* `CoreLeadRG` (`CoreLeadR` on `domRGap`), `HomRG` (its homogeneity clause), **`coreLeadRG_of`**: from `HomRG`,
  `LamGapLink` and `G.cg ≤ 1` (gap clause `QPGateL.coreGapRGap_of`); `homRG_of_coreLeadR` (the old clause
  restricts).
* `LinesJointG` (joint-form lines on `domRGap`), `LinesJointG.toClassJoint`, **`filtG_of_planJoint`**.
* **`linesJointG_of_rows`**: `FreeCoefR` + `CoreLeadRG` + the OLD joint bundle `FrozenRowsJ` (on `domR`,
  restricted: `JointP domRGap ⊆ JointP domR`).
* `LinesJointGStmtP`, `SelCertGStmt`, **`selCertG_of_partsJ`**, `linesJointGP_of_rows`, and at `F3 P qStar`
  **`selCertG_F3J`** (measurability discharged: `measGap_F3`, `QPMR2.measurable_rowVal`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun

namespace QPGateC
open QPFRow QPFRowRad QPDR SLRows QPT2Moment QUBxRowsDR QPBXTCCertP
  QPBXTCCert QPBXTCCertB QPT2Cat QPT2Cover QPBXT QPBXTC QPBXTCStop CLEx QPBXTCSel

/-! ## 1. `CoreLeadR` on `D_c^{gap}` -/

section Core
variable (T2 : T2Par) (F : RuleFam) (γ : ℝ) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ)
  (Λp : LeadProv)

/-- The certificate class of a record on `D_c^{gap}`. -/
abbrev ccG (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) (d : CertData (QuC e) c.rows.length) : CertClass :=
  toCertG T2 F γ L (QuC e) (Qu e) c n d

/-- **CORE-LEAD on `D_c^{gap}`** (`QPBXTCCertP.CoreLeadR` with `domRGap` in place of `domR`). -/
def CoreLeadRG (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) : Prop :=
  ∀ P : Plan T2 F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (b : PX.FH.BirthRec),
    CoreOwnAtP G P v b →
      (∀ x ∈ QPGateL.domRGap T2 F γ L e c, ∀ u : Fin c.rows.length → ℝ, (∀ w, 0 < u w) →
        dilB (P.d.pivot (P.d.group v)) u x ∈ QPGateL.domRGap T2 F γ L e c →
          Λp.lam L e c (c.rows.get v) b (dilB (P.d.pivot (P.d.group v)) u x) =
            u v * Λp.lam L e c (c.rows.get v) b x) ∧
      ∀ x ∈ QPGateL.domRGap T2 F γ L e c, ∀ N, IsNorm (P.d.pivot (P.d.group v)) x v N →
        G.cg * (F.P γ).ε ^ ((kOf T2 F γ).κB * P.d.tag v) * N ≤ |Λp.lam L e c (c.rows.get v) b x|

/-- **The homogeneity clause of CORE-LEAD on `D_c^{gap}`** (open; on paper W9 `SpecHomN`). -/
def HomRG (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) : Prop :=
  ∀ P : Plan T2 F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (b : PX.FH.BirthRec),
    CoreOwnAtP G P v b →
      ∀ x ∈ QPGateL.domRGap T2 F γ L e c, ∀ u : Fin c.rows.length → ℝ, (∀ w, 0 < u w) →
        dilB (P.d.pivot (P.d.group v)) u x ∈ QPGateL.domRGap T2 F γ L e c →
          Λp.lam L e c (c.rows.get v) b (dilB (P.d.pivot (P.d.group v)) u x) =
            u v * Λp.lam L e c (c.rows.get v) b x

variable {T2 F γ G C dstar Λp}

/-- The old homogeneity clause (on `domR`) restricts to `domRGap`. -/
theorem homRG_of_coreLeadR {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    (h : CoreLeadR T2 F γ G C dstar Λp L e n c) : HomRG T2 F γ G C dstar Λp L e n c :=
  fun P hA v b hb x hx u hu hux =>
    (h P hA v b hb).1 x (QPGateL.domRGap_sub T2 F γ L e c hx) u hu (QPGateL.domRGap_sub T2 F γ L e c hux)

/-- **CORE-LEAD on `D_c^{gap}` at every `G.cg ≤ 1`**: homogeneity plus `LamGapLink` (gap clause by
`QPGateL.coreGapRGap_of`, route (C)'s `cg = 1`). -/
theorem coreLeadRG_of {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class} (hcg : G.cg ≤ 1) (hϑ : T2.ϑ = T2.fp.ϑ)
    (hκ : (kOf T2 F γ).κB = F.bp.κB) (hε : 0 ≤ (F.P γ).ε)
    (hH : HomRG T2 F γ G C dstar Λp L e n c) (hL : QPBXTCCertYH.LamGapLink Λp T2 F γ L e c) :
    CoreLeadRG T2 F γ G C dstar Λp L e n c :=
  fun P hA v b hb => ⟨hH P hA v b hb,
    QPGateL.coreGapRGap_of (G := G) (C := C) (dstar := dstar) (n := n) hcg hϑ hκ hε hL P hA v b hb⟩

end Core

/-! ## 2. Joint-form lines and the filter on `D_c^{gap}` -/

section Lines
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
  {C : I1BRun.Consts} {dstar : ℝ}

/-- **LINES, joint form, on `D_c^{gap}`** (`QPFRowRad.LinesJoint` with the class `ccG`). -/
structure LinesJointG (P : Plan T F γ L e n c C dstar) where
  lead : ∀ v, Lead (ccG T F γ L e n c P.d) v
  lead_g' : ∀ v, P.g' v ≤ (lead v).g'
  joint : ∀ v, JointLip (P.d.pivot (P.d.group v)) (fun k => (P.kind v k).rate C dstar)
    (ccG T F γ L e n c P.d).dom (fun x => (ccG T F γ L e n c P.d).row v x - (lead v).Λ x)

def LinesJointG.toClassJoint {P : Plan T F γ L e n c C dstar} (H : LinesJointG P) :
    ClassJoint (ccG T F γ L e n c P.d) (kOf T F γ) where
  Λ := fun v => (H.lead v).Λ
  g' := fun v => (H.lead v).g'
  β := fun v k => (P.kind v k).rate C dstar
  w := P.w
  hblk := P.hblk
  hom := fun v => (H.lead v).hom
  gap := fun v => (H.lead v).gap
  β_nonneg := fun _ _ => PK.rate_nonneg C dstar _
  joint := H.joint
  slope_le := fun v => le_trans (P.slope_le v) (sub_le_sub_right (H.lead_g' v) _)
  w_pos := P.w_pos
  weights := P.weights

/-- **The Y filter on `D_c^{gap}` from a plan and its joint-form lines on `D_c^{gap}`.** -/
theorem filtG_of_planJoint (P : Plan T F γ L e n c C dstar) (H : LinesJointG P)
    (hmd : QPGateL.MeasGap T F γ L e c)
    (hmr : ∀ i, Measurable ((cc T F γ L e n c (bareData (QuC e) c.rows.length)).row i))
    (hrows : (c.rows.length : ℝ) ≤ (kOf T F γ).V * n)
    (hco : ((crd (QuC e)).card : ℝ) ≤ (kOf T F γ).Cκ * n) (hV : 0 ≤ T.K.V) :
    filtG T F γ L e n c :=
  ⟨P.d, cert_of_joint H.toClassJoint hmd hmr hrows (q_le T F γ L (QuC e) (Qu e) c n P.d hV)
    P.groups_pos P.groups_le (by simpa [toCertG, CertClass.withDom, toCert] using hco) P.pivot_ne
    P.tags_le P.dim_le P.slope_ge⟩

end Lines

/-! ## 3. The lines on `D_c^{gap}` from the ladder -/

section Ladder
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {G : DRGeoP} {Λp : LeadProv} {C : I1BRun.Consts}
  {dstar : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}

/-- The leading part of an admissible own block is a `Lead` of `ccG` (`QPBXTCCertPL.exists_lead` on
`D_c^{gap}`). -/
theorem exists_leadG (hF : FreeCoefR Λp L e n c) (hC : CoreLeadRG T F γ G C dstar Λp L e n c)
    {P : Plan T F γ L e n c C dstar} (hA : AdmP G P) (v : Fin c.rows.length) {o : OwnW}
    (ho : OwnAt G P v o) :
    ∃ l : Lead (ccG T F γ L e n c P.d) v, P.g' v ≤ l.g' ∧
      ∀ x, l.Λ x = OwnW.lead Λp L e c (c.rows.get v) o x := by
  cases o with
  | free s =>
    obtain ⟨a, ha, hs, -, hblk, -, -, hg'⟩ := ho
    obtain ⟨k₀, hk₀⟩ := P.pivot_ne v
    have hk₀s : k₀.1 = (s, 0) := (hblk k₀).mp hk₀
    have hb : ∀ k, (ccG T F γ L e n c P.d).pivot ((ccG T F γ L e n c P.d).group v) k = some v ↔
        k = k₀ := fun k => by
      refine (hblk k).trans ⟨fun h => Subtype.ext (h.trans hk₀s.symm), fun h => by rw [h]; exact hk₀s⟩
    have hmem : (s, (0 : Fin 3)) ∈ crd (QuC e) := hk₀s ▸ k₀.2
    refine ⟨Lead.free k₀ hb (Λp.afree L e c (c.rows.get v) s), ?_, fun x => ?_⟩
    · show P.g' v ≤ |Λp.afree L e c (c.rows.get v) s|
      rw [hF _ (List.get_mem _ _) s hs]; rw [ha] at hg'; exact hg'
    · show Λp.afree L e c (c.rows.get v) s * x k₀ = _
      simp only [OwnW.lead, hmem, ↓reduceDIte]
      congr 2
      exact Subtype.ext hk₀s
  | core b =>
    have hb := hC P hA v b ho
    refine ⟨⟨Λp.lam L e c (c.rows.get v) b, G.cg * (F.P γ).ε ^ ((kOf T F γ).κB * P.d.tag v),
      fun x hx u hu hux => hb.1 x hx u hu hux, fun x hx N hN => hb.2 x hx N hN⟩, ho.2.2.2.2.2.2.2,
      fun x => rfl⟩

/-- **The joint-form lines on `D_c^{gap}` of a record** from FREE-COEF, CORE-LEAD on `D_c^{gap}` and the
joint bundle on `D_c` (`FrozenRowsJ`, unchanged; restricted to the joint pairs of `D_c^{gap}`). -/
theorem linesJointG_of_rows (hϑ : T.ϑ = T.fp.ϑ)
    (hF : FreeCoefR Λp L e n c) (hC : CoreLeadRG T F γ G C dstar Λp L e n c)
    (hR : FrozenRowsJ T F γ G Λp C dstar L e n c) (P : Plan T F γ L e n c C dstar) (hA : AdmP G P) :
    Nonempty (LinesJointG P) := by
  have hex : ∀ v : Fin c.rows.length, ∃ o, OwnAt G P v o := fun v => exists_ownAt (hA.1 v).1
  choose o ho using hex
  have hl := fun v => exists_leadG hF hC hA v (ho v)
  choose l hlg hlΛ using hl
  refine ⟨⟨l, hlg, fun v x y hxy => ?_⟩⟩
  have hxy' : JointP (domR T F γ L e c) (P.d.pivot (P.d.group v)) x y :=
    ⟨QPGateL.domRGap_sub T F γ L e c hxy.1, QPGateL.domRGap_sub T F γ L e c hxy.2.1, hxy.2.2⟩
  have key := bound_of_rowBoundGR (fun x y h => ⟨h.1, h.2.1⟩) (hR P hA v (o v) (ho v)) x y hxy'
  rw [val_rowII hϑ, val_rowII hϑ] at key
  show |((ccG T F γ L e n c P.d).row v y - (l v).Λ y) -
    ((ccG T F γ L e n c P.d).row v x - (l v).Λ x)| ≤ _
  rw [hlΛ v x, hlΛ v y]
  exact key

end Ladder

/-! ## 4. SEL-CERT on `D_c^{gap}` -/

section Sel
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (T2 : T2Par) (k : QUY2Erase.YConsts)
  (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ)

/-- **DR-LINES, joint form, on `D_c^{gap}`** (`QPFRowRad.LinesJointStmtP` with `LinesJointG`). -/
def LinesJointGStmtP : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ (pv : PX.FH.BirthRec → Bool), ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ (keep : SInfo L → Bool)
          (P : Plan T2 F γ L (key F γ ω L j i) (grade F γ ω L j i) (recC F γ L ω j i pv keep τ) C dstar),
          AdmP G P → Nonempty (LinesJointG P)

/-- **SEL-CERT, filter form, on `D_c^{gap}`** (`QPFRowRad.SelCertFStmt` with `filtG`). -/
def SelCertGStmt : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), ∃ pv : PX.FH.BirthRec → Bool,
      CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ keep : SInfo L → Bool,
          Nonempty (QUY2Erase.YCert (copiesOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep (toL τ))
            (grade F γ ω L j i) k) ∧
          filtG T2 F γ L (key F γ ω L j i) (grade F γ ω L j i)
            (toClass (QPBX.recSt F γ L ω j i (codeOfC F γ L ω j i pv keep τ)))

/-- **MEAS on `D_c^{gap}`**: `MeasGap` and Borel rows for every record. -/
def MeasGStmt : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ (pv : PX.FH.BirthRec → Bool), ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ keep : SInfo L → Bool,
          QPGateL.MeasGap T2 F γ L (key F γ ω L j i) (recC F γ L ω j i pv keep τ) ∧
          ∀ r, Measurable ((cc T2 F γ L (key F γ ω L j i) (grade F γ ω L j i)
            (recC F γ L ω j i pv keep τ) (bareData _ _)).row r)

variable {F γ cut T2 k G C dstar}

/-- **SEL-CERT on `D_c^{gap}` from Y-TRI (unchanged) and the joint-form lines on `D_c^{gap}`.** -/
theorem selCertG_of_partsJ (hV : 0 ≤ T2.K.V)
    (hrows : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ∀ (pv : PX.FH.BirthRec → Bool), ∀ τ ∈ ltYCx F γ cut L ω j i t, ∀ keep : SInfo L → Bool,
          ((recC F γ L ω j i pv keep τ).rows.length : ℝ) ≤ (kOf T2 F γ).V * grade F γ ω L j i)
    (hco : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ((crd (QuC (key F γ ω L j i))).card : ℝ) ≤ (kOf T2 F γ).Cκ * grade F γ ω L j i)
    (hY : YTriStmtP F γ cut T2 k G C dstar) (hL : LinesJointGStmtP F γ cut T2 G C dstar)
    (hM : MeasGStmt F γ cut T2) : SelCertGStmt F γ cut T2 k := by
  intro L ω j i t
  obtain ⟨pv, hpv⟩ := hY L ω j i t
  refine ⟨pv, fun hf τ hτ hne => ?_⟩
  obtain ⟨keep, hYc, P, hA⟩ := hpv hf τ hτ hne
  obtain ⟨H⟩ := hL L ω j i t hf pv τ hτ hne keep P.toPlan hA
  obtain ⟨hmd, hmr⟩ := hM L ω j i t hf pv τ hτ hne keep
  exact ⟨keep, hYc, filtG_of_planJoint P.toPlan H hmd hmr (hrows L ω j i t hf pv τ hτ keep)
    (hco L ω j i t hf) hV⟩

/-- **The joint-form DR-LINES on `D_c^{gap}` from the ladder** (`linesJointP_of_rows` with `CoreLeadRG`). -/
theorem linesJointGP_of_rows {Λp : LeadProv} (hϑ : T2.ϑ = T2.fp.ϑ)
    (hF : QPBXTCCertP.AllRec F γ cut (FreeCoefR Λp))
    (hC : QPBXTCCertP.AllRec F γ cut (CoreLeadRG T2 F γ G C dstar Λp))
    (hR : QPBXTCCertP.AllRec F γ cut (FrozenRowsJ T2 F γ G Λp C dstar)) :
    LinesJointGStmtP F γ cut T2 G C dstar := by
  intro L ω j i t hf pv τ hτ hne keep P hA
  exact linesJointG_of_rows hϑ (hF L ω j i t hf pv τ hτ hne keep) (hC L ω j i t hf pv τ hτ hne keep)
    (hR L ω j i t hf pv τ hτ hne keep) P hA

end Sel

end QPGateC
