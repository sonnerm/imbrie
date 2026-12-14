import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCLinkF3
import imbrie.QPBXTCSel
import imbrie.QPBXTCStopRule
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPDRCert
import imbrie.QPFRow
import imbrie.QPFRowRad
import imbrie.QPGeoFzRows
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPT2Moment
import imbrie.QRGFRow
import imbrie.QUBxRowsDR
import imbrie.QXFinal3
import imbrie.SLRows

/-! # QRGFCert · SEL-CERT and the `geo` field on the filtered class semantics `semF Φ`

Log: `imbrie/QR_GF_log.md` §1.2–1.3. New file; nothing edited.

Route C's class-level M12 statements read the class run through `domRGap` (points, joint pairs, dilations) and
`rowVal` (the frozen rows). Here every one of them is restated for the class filter family `Φ`, on `domF Φ` with the
rows `valF (rowII …) (Φ L e c)` of `QPGhE.semF Φ`; `Plan`, `AdmP`, `OwnAt`, `YTriStmtP`, `FreeCoefR`, `LeadProv`
read neither and are reused verbatim.

* `ccF Φ` (the certificate class `QPGhE.toCertS (semF Φ)`), `HomRGF`, `LamGap2F`, `CoreLeadRGF`,
  `coreLeadRGF_of_gap2`, `exists_leadF`;
* `FrozenRowsJGF`, **`FrozenRowsJDF`** (the frozen rows on the filtered run), `frozenRowsJGF_of_DF`;
* `LinesJointF`, `filtF_of_planJoint` (the Y filter `filtS (semF Φ)`), **`linesJointF_of_rowsF`**;
* `LinesJointFStmtP`, **`SelCertFStmt Φ`** (`QPGateC.SelCertGStmt` with `filtS (semF Φ)`), `MeasFStmt Φ`,
  **`selCertF_of_partsJ`**, `linesJointFP_of_rowsF`;
* **`GeoOpenRgF Φ`** (the `geo` field of the top on the filtered run: `QPSpine.GeoOpenRg` with `HomRGF`, `LamGap2F`,
  `FrozenRowsJDF`), **`linesF_of_geo`**. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RP

namespace QRGF
open QPFRow QPFRowRad QPDR QPRun SLRows QPT2Moment QUBxRowsDR QPBXTCCertP
  QPBXTCCert QPT2Cat QPT2Cover QPBXT QPBXTC QPBXTCStop CLEx QPBXTCSel QPGeoFz

/-! ## 1. Class-level statements on `domF Φ` -/

section Core
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ)
  (Λp : LeadProv) (Φ : QPGhE.ClsFl)

/-- The certificate class of a record under the filtered semantics. -/
abbrev ccF (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) (d : CertData (QuC e) c.rows.length) : CertClass :=
  QPGhE.toCertS (QPGhE.semF T F γ Φ) T L e c n d

/-- **CORE-LEAD on `domF Φ`** (`QPGateC.CoreLeadRG` with `domF Φ`). -/
def CoreLeadRGF (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) : Prop :=
  ∀ P : Plan T F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (b : PX.FH.BirthRec),
    CoreOwnAtP G P v b →
      (∀ x ∈ QPGhE.domF T F γ L e c Φ, ∀ u : Fin c.rows.length → ℝ, (∀ w, 0 < u w) →
        dilB (P.d.pivot (P.d.group v)) u x ∈ QPGhE.domF T F γ L e c Φ →
          Λp.lam L e c (c.rows.get v) b (dilB (P.d.pivot (P.d.group v)) u x) =
            u v * Λp.lam L e c (c.rows.get v) b x) ∧
      ∀ x ∈ QPGhE.domF T F γ L e c Φ, ∀ N, IsNorm (P.d.pivot (P.d.group v)) x v N →
        G.cg * (F.P γ).ε ^ ((kOf T F γ).κB * P.d.tag v) * N ≤ |Λp.lam L e c (c.rows.get v) b x|

/-- **The homogeneity clause of CORE-LEAD on `domF Φ`** (`QPGateC.HomRG` with `domF Φ`). -/
def HomRGF (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) : Prop :=
  ∀ P : Plan T F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (b : PX.FH.BirthRec),
    CoreOwnAtP G P v b →
      ∀ x ∈ QPGhE.domF T F γ L e c Φ, ∀ u : Fin c.rows.length → ℝ, (∀ w, 0 < u w) →
        dilB (P.d.pivot (P.d.group v)) u x ∈ QPGhE.domF T F γ L e c Φ →
          Λp.lam L e c (c.rows.get v) b (dilB (P.d.pivot (P.d.group v)) u x) =
            u v * Λp.lam L e c (c.rows.get v) b x

/-- **The gap-factor-2 link on `domF Φ`** (`QPGeoFz.LamGap2` with `domF Φ`; `g_B` reads only the clock of the
birth's state, `b.k + 1`, so it is the same number in the filtered run). -/
def LamGap2F (L : ℕ) (e : CD.Key) (c : T2Class) : Prop :=
  ∀ h ∈ c.rows, ∀ b ∈ c.piv, ∀ x ∈ QPGhE.domF T F γ L e c Φ,
    2 * I1WRun.gB (W (rowII T F γ L e c h) x) (ofSample (QuC e) x) 0 L
      (zG (rowII T F γ L e c h) x b.k).st.k b.S ≤ |Λp.lam L e c h b x|

/-- **`FrozenRowsJG` on the filtered run** (FROZEN): the filtered bundle at the Type II row of `v`, filter
`Φ L e c`, on `domF Φ` and its joint pairs. -/
def FrozenRowsJGF (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) : Prop :=
  ∀ P : Plan T F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (o : OwnW), OwnAt G P v o →
    RowBoundFGR (rowII T F γ L e c (c.rows.get v)) (Φ L e c) (QPGhE.domF T F γ L e c Φ)
      (JointP (QPGhE.domF T F γ L e c Φ) (P.d.pivot (P.d.group v)))
      (OwnW.lead Λp L e c (c.rows.get v) o) (piv (P.d.pivot (P.d.group v)))
      (fun k => (P.kind v k).rate C dstar)

/-- **`FrozenRowsJD` on the filtered run** (FROZEN; the decay form, as `QPGeoFz.FrozenRowsJD`). -/
def FrozenRowsJDF (Ld : Ledg) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) : Prop :=
  ∀ P : Plan T F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (o : OwnW), OwnAt G P v o →
    RowBoundDF (rowII T F γ L e c (c.rows.get v)) (Φ L e c) (QPGhE.domF T F γ L e c Φ)
      (JointP (QPGhE.domF T F γ L e c Φ) (P.d.pivot (P.d.group v)))
      (OwnW.lead Λp L e c (c.rows.get v) o) (piv (P.d.pivot (P.d.group v))) (P.kind v) C dstar Ld

end Core

section Ladder
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {G : DRGeoP} {Λp : LeadProv} {C : I1BRun.Consts}
  {dstar : ℝ} {Φ : QPGhE.ClsFl} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}

theorem frozenRowsJGF_of_DF {Ld : Ledg} (hL : LedgOK Ld C) (h : FrozenRowsJDF T F γ G C dstar Λp Φ Ld L e n c) :
    FrozenRowsJGF T F γ G C dstar Λp Φ L e n c :=
  fun P hA v o ho => rowBoundFGR_of_DF hL (h P hA v o ho)

/-- **CORE-LEAD on `domF Φ`** from homogeneity and the gap-factor-2 link (proof of
`QPGeoFz.coreLeadRG_of_gap2`). -/
theorem coreLeadRGF_of_gap2 (hcg : G.cg ≤ 1) (hκ : (kOf T F γ).κB = F.bp.κB) (hε : 0 ≤ (F.P γ).ε)
    (hH : HomRGF T F γ G C dstar Λp Φ L e n c) (hL : LamGap2F T F γ Λp Φ L e c) :
    CoreLeadRGF T F γ G C dstar Λp Φ L e n c := by
  intro P hA v b hb
  refine ⟨hH P hA v b hb, ?_⟩
  intro x hx N hN
  have hrow : c.rows.get v ∈ c.rows := List.get_mem _ _
  have h2 := hL _ hrow b hb.1 x hx
  obtain ⟨k, hk, hkN⟩ := hN.2
  have hk' := (hb.2.2.2.2.1 k).mp hk
  have hkk : (zG (rowII T F γ L e c (c.rows.get v)) x b.k).st.k = b.k + 1 :=
    QPFRowA8.zG_k_rowII _ x b.k
  have hr : |x k| ≤ rad (ofSample (QuC e) x)
      (I1WRun.boxS F.bp (F.Pr γ (ofSample (QuC e) x)) 0 L (b.k + 1) b.S) := by
    rw [← QPBXTCCertP.rd_ofSample (QuC e) x k]
    exact QPFRowA8.abs_rd_le_radius_R1 _ _ k.1 hk'
  have he : 0 ≤ (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (b.k + 1) : ℝ)) := Real.rpow_nonneg hε _
  have htag : P.d.tag v = (F.P γ).a (b.k + 1) := hb.2.2.2.2.2.1
  have hg : (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (b.k + 1) : ℝ)) * |x k| ≤
      2 * I1WRun.gB (W (rowII T F γ L e c (c.rows.get v)) x) (ofSample (QuC e) x) 0 L
        (zG (rowII T F γ L e c (c.rows.get v)) x b.k).st.k b.S := by
    unfold I1WRun.gB
    rw [hkk]
    show _ ≤ 2 * (rad (ofSample (QuC e) x)
      (I1WRun.boxS F.bp (F.Pr γ (ofSample (QuC e) x)) 0 L (b.k + 1) b.S) *
        (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (b.k + 1) : ℝ)) / 2)
    have := mul_le_mul_of_nonneg_left hr he
    linarith
  rw [htag, hκ, ← hkN]
  have h1 : G.cg * (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (b.k + 1) : ℝ)) * |x k| ≤
      1 * (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (b.k + 1) : ℝ)) * |x k| :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcg he) (abs_nonneg _)
  linarith

/-- The leading part of an admissible own block is a `Lead` of `ccF Φ` (proof of `QPGateC.exists_leadG`). -/
theorem exists_leadF (hF : FreeCoefR Λp L e n c) (hC : CoreLeadRGF T F γ G C dstar Λp Φ L e n c)
    {P : Plan T F γ L e n c C dstar} (hA : AdmP G P) (v : Fin c.rows.length) {o : OwnW}
    (ho : OwnAt G P v o) :
    ∃ l : Lead (ccF T F γ Φ L e n c P.d) v, P.g' v ≤ l.g' ∧
      ∀ x, l.Λ x = OwnW.lead Λp L e c (c.rows.get v) o x := by
  cases o with
  | free s =>
    obtain ⟨a, ha, hs, -, hblk, -, -, hg'⟩ := ho
    obtain ⟨k₀, hk₀⟩ := P.pivot_ne v
    have hk₀s : k₀.1 = (s, 0) := (hblk k₀).mp hk₀
    have hb : ∀ k, (ccF T F γ Φ L e n c P.d).pivot ((ccF T F γ Φ L e n c P.d).group v) k = some v ↔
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

/-- **LINES, joint form, on the filtered semantics.** -/
structure LinesJointF (P : Plan T F γ L e n c C dstar) where
  lead : ∀ v, Lead (ccF T F γ Φ L e n c P.d) v
  lead_g' : ∀ v, P.g' v ≤ (lead v).g'
  joint : ∀ v, JointLip (P.d.pivot (P.d.group v)) (fun k => (P.kind v k).rate C dstar)
    (ccF T F γ Φ L e n c P.d).dom (fun x => (ccF T F γ Φ L e n c P.d).row v x - (lead v).Λ x)

def LinesJointF.toClassJoint {P : Plan T F γ L e n c C dstar} (H : LinesJointF (Φ := Φ) P) :
    ClassJoint (ccF T F γ Φ L e n c P.d) (kOf T F γ) where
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

/-- **The Y filter of the filtered semantics from a plan and its joint-form lines** (`QPGateC.filtG_of_planJoint`
with `filtS (semF Φ)`). -/
theorem filtF_of_planJoint (P : Plan T F γ L e n c C dstar) (H : LinesJointF (Φ := Φ) P)
    (hmd : MeasurableSet (QPGhE.domF T F γ L e c Φ))
    (hmr : ∀ h, Measurable ((QPGhE.semF T F γ Φ).row L e c h))
    (hrows : (c.rows.length : ℝ) ≤ (kOf T F γ).V * n)
    (hco : ((crd (QuC e)).card : ℝ) ≤ (kOf T F γ).Cκ * n) (hV : 0 ≤ T.K.V) :
    QPGhE.filtS (QPGhE.semF T F γ Φ) T F γ L e n c :=
  ⟨P.d, cert_of_joint H.toClassJoint hmd (fun _ => hmr _) hrows
    (q_le T F γ L (QuC e) (Qu e) c n P.d hV)
    P.groups_pos P.groups_le hco P.pivot_ne P.tags_le P.dim_le P.slope_ge⟩

/-- **The joint-form lines of a record on the filtered semantics** from FREE-COEF, CORE-LEAD on `domF Φ` and
the filtered bundle (no `hϑ`: the rows of `semF Φ` ARE `valF` of the Type II row). -/
theorem linesJointF_of_rowsF (hF : FreeCoefR Λp L e n c) (hC : CoreLeadRGF T F γ G C dstar Λp Φ L e n c)
    (hR : FrozenRowsJGF T F γ G C dstar Λp Φ L e n c) (P : Plan T F γ L e n c C dstar) (hA : AdmP G P) :
    Nonempty (LinesJointF (Φ := Φ) P) := by
  have hex : ∀ v : Fin c.rows.length, ∃ o, OwnAt G P v o := fun v => exists_ownAt (hA.1 v).1
  choose o ho using hex
  have hl := fun v => exists_leadF hF hC hA v (ho v)
  choose l hlg hlΛ using hl
  refine ⟨⟨l, hlg, fun v x y hxy => ?_⟩⟩
  have hxy' : JointP (QPGhE.domF T F γ L e c Φ) (P.d.pivot (P.d.group v)) x y :=
    ⟨hxy.1, hxy.2.1, hxy.2.2⟩
  have key := bound_of_rowBoundFGR (fun x y h => ⟨h.1, h.2.1⟩) (hR P hA v (o v) (ho v)) x y hxy'
  show |((ccF T F γ Φ L e n c P.d).row v y - (l v).Λ y) -
    ((ccF T F γ Φ L e n c P.d).row v x - (l v).Λ x)| ≤ _
  rw [hlΛ v x, hlΛ v y]
  exact key

end Ladder

/-! ## 2. SEL-CERT on the filtered semantics -/

section Sel
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (T2 : T2Par) (k : QUY2Erase.YConsts)
  (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (Φ : QPGhE.ClsFl)

/-- **DR-LINES, joint form, on the filtered semantics.** -/
def LinesJointFStmtP : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ (pv : PX.FH.BirthRec → Bool), ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ (keep : SInfo L → Bool)
          (P : Plan T2 F γ L (key F γ ω L j i) (grade F γ ω L j i) (recC F γ L ω j i pv keep τ) C dstar),
          AdmP G P → Nonempty (LinesJointF (Φ := Φ) P)

/-- **SEL-CERT, filter form, on the filtered semantics** (`QPGateC.SelCertGStmt` with `filtS (semF Φ)`). -/
def SelCertFStmt : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), ∃ pv : PX.FH.BirthRec → Bool,
      CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ keep : SInfo L → Bool,
          Nonempty (QUY2Erase.YCert (copiesOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep (toL τ))
            (grade F γ ω L j i) k) ∧
          QPGhE.filtS (QPGhE.semF T2 F γ Φ) T2 F γ L (key F γ ω L j i) (grade F γ ω L j i)
            (toClass (QPBX.recSt F γ L ω j i (codeOfC F γ L ω j i pv keep τ)))

/-- **MEAS on the filtered semantics**: Borel `domF Φ` and Borel filtered rows for every record. -/
def MeasFStmt : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ (pv : PX.FH.BirthRec → Bool), ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ keep : SInfo L → Bool,
          MeasurableSet (QPGhE.domF T2 F γ L (key F γ ω L j i) (recC F γ L ω j i pv keep τ) Φ) ∧
          ∀ h, Measurable ((QPGhE.semF T2 F γ Φ).row L (key F γ ω L j i) (recC F γ L ω j i pv keep τ) h)

variable {F γ cut T2 k G C dstar Φ}

/-- **SEL-CERT on the filtered semantics from Y-TRI (unchanged), the filtered lines and MEAS** (proof of
`QPGateC.selCertG_of_partsJ`). -/
theorem selCertF_of_partsJ (hV : 0 ≤ T2.K.V)
    (hrows : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ∀ (pv : PX.FH.BirthRec → Bool), ∀ τ ∈ ltYCx F γ cut L ω j i t, ∀ keep : SInfo L → Bool,
          ((recC F γ L ω j i pv keep τ).rows.length : ℝ) ≤ (kOf T2 F γ).V * grade F γ ω L j i)
    (hco : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ((crd (QuC (key F γ ω L j i))).card : ℝ) ≤ (kOf T2 F γ).Cκ * grade F γ ω L j i)
    (hY : YTriStmtP F γ cut T2 k G C dstar) (hL : LinesJointFStmtP F γ cut T2 G C dstar Φ)
    (hM : MeasFStmt F γ cut T2 Φ) : SelCertFStmt F γ cut T2 k Φ := by
  intro L ω j i t
  obtain ⟨pv, hpv⟩ := hY L ω j i t
  refine ⟨pv, fun hf τ hτ hne => ?_⟩
  obtain ⟨keep, hYc, P, hA⟩ := hpv hf τ hτ hne
  obtain ⟨H⟩ := hL L ω j i t hf pv τ hτ hne keep P.toPlan hA
  obtain ⟨hmd, hmr⟩ := hM L ω j i t hf pv τ hτ hne keep
  exact ⟨keep, hYc, filtF_of_planJoint P.toPlan H hmd hmr (hrows L ω j i t hf pv τ hτ keep)
    (hco L ω j i t hf) hV⟩

/-- **The filtered DR-LINES from the filtered ladder.** -/
theorem linesJointFP_of_rowsF {Λp : LeadProv}
    (hF : QPBXTCCertP.AllRec F γ cut (FreeCoefR Λp))
    (hC : QPBXTCCertP.AllRec F γ cut (CoreLeadRGF T2 F γ G C dstar Λp Φ))
    (hR : QPBXTCCertP.AllRec F γ cut (FrozenRowsJGF T2 F γ G C dstar Λp Φ)) :
    LinesJointFStmtP F γ cut T2 G C dstar Φ := by
  intro L ω j i t hf pv τ hτ hne keep P hA
  exact linesJointF_of_rowsF (hF L ω j i t hf pv τ hτ hne keep) (hC L ω j i t hf pv τ hτ hne keep)
    (hR L ω j i t hf pv τ hτ hne keep) P hA

end Sel

/-! ## 3. The `geo` field of the top on the filtered run -/

section Geo
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open QXFinal3 QPBXTCLink

/-- **The `geo` field on the filtered run** (`QPSpine.GeoOpenRg` with `HomRGF Φ`, `LamGap2F Φ`, `FrozenRowsJDF Φ`;
`FreeCoefR` unchanged). -/
def GeoOpenRgF (P : DisorderLaw) (G : DRGeoP) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) (Ld : Ledg)
    (Φ : QPGhE.ClsFl) : Prop :=
  ∃ Λp : LeadProv,
    AllRec (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (FreeCoefR Λp) ∧
    AllRec (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (HomRGF (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ G (QUFin.Csg Crec hγ) 2 Λp Φ) ∧
    AllRec (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (fun L e _ c => LamGap2F (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ Λp Φ L e c) ∧
    AllRec (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (FrozenRowsJDF (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ G (QUFin.Csg Crec hγ) 2 Λp Φ Ld)

/-- **The filtered DR-LINES from the filtered `geo` field** (`G.cg ≤ 1`, ledger side conditions). -/
theorem linesF_of_geo (P : DisorderLaw) {G : DRGeoP} {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    {Ld : Ledg} {Φ : QPGhE.ClsFl} (hcg : G.cg ≤ 1) (hL : LedgOK Ld (QUFin.Csg Crec hγ))
    (h : GeoOpenRgF P G hγ Ld Φ) :
    LinesJointFStmtP (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (T3g Crec P QUConst.qStar) G (QUFin.Csg Crec hγ) 2 Φ := by
  obtain ⟨Λp, hF, hH, hLG, hR⟩ := h
  refine linesJointFP_of_rowsF hF (fun L ω j i t hf pv τ hτ hne keep => ?_)
    (fun L ω j i t hf pv τ hτ hne keep => frozenRowsJGF_of_DF hL (hR L ω j i t hf pv τ hτ hne keep))
  exact coreLeadRGF_of_gap2 hcg (QPBXTCCertYH.κB_T3_eq_bpg (Crec := Crec) P QUConst.qStar γ) (QXFinal.eps_X hγ).1.le
    (hH L ω j i t hf pv τ hτ hne keep) (hLG L ω j i t hf pv τ hτ hne keep)

end Geo

end QRGF
