import imbrie.QPGateCSel
import imbrie.QPGateCMeas
import imbrie.QPFRowRate
import imbrie.QPRun
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QPDRA2Ext
import imbrie.QPFRow
import imbrie.QPFRowRad
import imbrie.QPDRCert
import imbrie.QUBxRowsDR
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCert
import imbrie.QPT2CatDef
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCCertYH
import imbrie.QPBXTCLinkF3
import imbrie.QPBXTCCertY
import imbrie.QPBXTCCertYC
import imbrie.QCBudSum

/-! # QPGeoFzRows · the lines bundle restated on `D_c^{gap}` (gap factor 2), with a decay form of the weights

Round 1 of `QA_ROADMAP.md`, item 4 (2026-12-08). Log: `QP_GEOFZ_log.md`. New file; no existing file edited.

**Restated frozen statements (all on `QPGateL.domRGap`).**
* `FrozenRowsJG`: `QPFRowRad.FrozenRowsJ` with `domRGap` in place of `domR` (points and joint pairs).
* `LamGapLinkG`: `QPBXTCCertYH.LamGapLink` with `domRGap`; `LamGap2`: the gap-factor-2 form
  `2 g_B ≤ |Λp.lam|` (no slice labels; `g_B` of the row's own run).
* `FrozenRowsJD`: `FrozenRowsJG` with the closure replaced by (i) the frozen shares `betaFz` per kind and (ii)
  the DECAY FORM of the weights: `J_b(y) M_b(y,k) ≤ d_b(k) · A ε^{u·max(P_b + 1, φ(k))} ε^{−lam P_b}`, `P_b` the
  schedule tag of the birth, `φ(k)` the floor of the kind of the coordinate (`floorK`: `d/C_♯` for `up d`,
  `τ m` for the own core block, `1` for free and low), per-tag counts `Σ d_b ≤ D̄`.

**Links (proved).**
* old ⇒ new: `rowBoundGR_mono`, `frozenRowsJG_of_J`, `lamGapLinkG_of_link`, `selInputsCG_of_C`. The restated
  forms are restrictions, so they do NOT imply the `domR` fields of `QPGateC.SelInputsC`; route C's assembly is
  re-proved from them instead:
* `lamGap2_of_linkG`, `coreGapRGap_of_gap2`, `coreLeadRG_of_gap2`, `linesJointG_of_rowsG`,
  `SelInputsCG`, **`selCertG_routeCG`**, **`bx_routeCG`**, **`qaStatement_routeCG`** (`QAStatement P` with the
  restated bundle in place of `SelInputsC`).
* decay ⇒ closure: `decay_sum_le` (the tag ledger with the exponent `max(P_b + 1, φ)`), `LedgOK`,
  `frameFz_ge`, `shares_fz_le_rate`, **`frozenRowsJG_of_D`**.
* gap factor 2: `testGap2_domRGap` (every tested birth of a Type II row has gaps `≥ 2 g_B` at every point of
  `D_c^{gap}`: the input of P6 at Dan's factor).
* sanity: `frozenRowsJD_clause_of_pair` (with no frozen birth the decay clause is the joint pair bound at the
  frozen shares). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QUO2aRun QUO2a QPDRA2

namespace QPGeoFz
open QPFRow QPFRowRad QPDR QUBxRowsDR QPBXTCCertP QPBXTCCert QPT2Cat QPBXTCStop QPBXTCCertYH

/-! ## 1. Monotonicity of the bundle in the point set and the pair set -/

section Mono
variable {ρ : FormalRow}

/-- **The per-row bundle restricts**: to a smaller point set and a smaller pair set. -/
theorem rowBoundGR_mono {D D' : Set (ρ.κ → ℝ)} {Pr Pr' : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {lead : (ρ.κ → ℝ) → ℝ} {S : Finset ρ.κ} {rate : ρ.κ → ℝ} (hD : D' ⊆ D)
    (hP : ∀ x y, Pr' x y → Pr x y) (h : RowBoundGR ρ D Pr lead S rate) :
    RowBoundGR ρ D' Pr' lead S rate := by
  obtain ⟨rt, Lam, J, M, N, β, hg, hl, hs, he, hp, hf, hc⟩ := h
  exact ⟨rt, Lam, J, M, N, β,
    ⟨fun x hx => hg.1 x (hD hx), fun x y h => hg.2 x y (hP x y h)⟩,
    ⟨fun x hx => hl.1 x (hD hx), fun x y h => hl.2 x y (hP x y h)⟩,
    ⟨fun b hb y hy => hs.1 b hb y (hD hy), fun x y h => hs.2 x y (hP x y h)⟩,
    fun x y h => he x y (hP x y h), fun b hb y hy c hc' => hp b hb y (hD hy) c hc',
    fun x y h => hf x y (hP x y h), hc⟩

theorem jointP_mono {κ ι : Type*} {D D' : Set (κ → ℝ)} (hD : D' ⊆ D) (b : κ → Option ι)
    {x y : κ → ℝ} (h : JointP D' b x y) : JointP D b x y :=
  ⟨hD h.1, hD h.2.1, h.2.2⟩

end Mono

/-! ## 2. The restated statements on `D_c^{gap}` -/

section Restate
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (G : DRGeoP) (Λp : LeadProv) (C : I1BRun.Consts) (dstar : ℝ)

/-- **`FrozenRowsJ` on `D_c^{gap}`** (FROZEN): for every admissible plan, row `v` and own-block witness `o`, the
bundle `RowBoundGR` at the Type II row of `v`, on `D_c^{gap}`, at the joint pairs of `D_c^{gap}` over the pivot
blocks of `v`'s group, with the witness's leading part, at the plan's rates. -/
def FrozenRowsJG (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) : Prop :=
  ∀ P : Plan T F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (o : OwnW), OwnAt G P v o →
    RowBoundGR (rowII T F γ L e c (c.rows.get v)) (QPGateL.domRGap T F γ L e c)
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
      (OwnW.lead Λp L e c (c.rows.get v) o) (piv (P.d.pivot (P.d.group v)))
      (fun k => (P.kind v k).rate C dstar)

/-- **`LamGapLink` on `D_c^{gap}`**: `|Λp.lam|` dominates some slice gap of the pivot's birth matrix in the
point's own run, at the points of `D_c^{gap}` only. -/
def LamGapLinkG (L : ℕ) (e : CD.Key) (c : T2Class) : Prop :=
  ∀ h ∈ c.rows, ∀ b ∈ c.piv, ∀ x ∈ QPGateL.domRGap T F γ L e c, ∃ y a a',
    |I1WRun.lam (birthOp (W (rowII T F γ L e c h) x).P (zG (rowII T F γ L e c h) x b.k) b.C b.B)
          (clip L b.B) (clip L b.S) y a -
        I1WRun.lam (birthOp (W (rowII T F γ L e c h) x).P (zG (rowII T F γ L e c h) x b.k) b.C b.B)
          (clip L b.B) (clip L b.S) y a'| ≤ |Λp.lam L e c h b x| ∧ a ≠ a'

/-- **The gap-factor-2 form of the link** (FROZEN): at every pivot birth `b` read by a kept row `h` and every
point of `D_c^{gap}`, `|Λp.lam| ≥ 2 g_B` (`g_B` of `b` in the point's own run; `2 g_B = s_B = r_{Q_B} ε^{κ_B a}`).
No slice labels. -/
def LamGap2 (L : ℕ) (e : CD.Key) (c : T2Class) : Prop :=
  ∀ h ∈ c.rows, ∀ b ∈ c.piv, ∀ x ∈ QPGateL.domRGap T F γ L e c,
    2 * I1WRun.gB (W (rowII T F γ L e c h) x) (ofSample (QuC e) x) 0 L
      (zG (rowII T F γ L e c h) x b.k).st.k b.S ≤ |Λp.lam L e c h b x|

variable {T F γ G Λp C dstar}

/-- old ⇒ new: the bundle on `D_c` restricts to `D_c^{gap}`. -/
theorem frozenRowsJG_of_J {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    (h : FrozenRowsJ T F γ G Λp C dstar L e n c) : FrozenRowsJG T F γ G Λp C dstar L e n c :=
  fun P hA v o ho => rowBoundGR_mono (QPGateL.domRGap_sub T F γ L e c)
    (fun _ _ hxy => jointP_mono (QPGateL.domRGap_sub T F γ L e c) _ hxy) (h P hA v o ho)

/-- old ⇒ new: the link on `D_c` restricts to `D_c^{gap}`. -/
theorem lamGapLinkG_of_link {L : ℕ} {e : CD.Key} {c : T2Class} (h : LamGapLink Λp T F γ L e c) :
    LamGapLinkG T F γ Λp L e c :=
  fun r hr b hb x hx => h r hr b hb x (QPGateL.domRGap_sub T F γ L e c hx)

/-- **Gap factor 2 on `D_c^{gap}`**: every tested (pivot) birth of a Type II row passes the gap test at Dan's
factor `2` at every point of `D_c^{gap}` (`QPFRow.TestGapG` at `c = 2`, on `D_c^{gap}` instead of `dom`). -/
theorem testGap2_domRGap (hϑ : T.ϑ = T.fp.ϑ) {L : ℕ} {e : CD.Key} {c : T2Class} (h : KRow) :
    ∀ x ∈ QPGateL.domRGap T F γ L e c, ∀ b : Bix, (rowII T F γ L e c h).tst b →
      GapC (W (rowII T F γ L e c h) x) ((rowII T F γ L e c h).emb x) 0
        (zG (rowII T F γ L e c h) x b.1) b.2 2 :=
  fun x hx b hb => QPGateL.gapC2_of_domGap hϑ h x hx (bixRec b) hb

/-- The link on `D_c^{gap}` gives the gap-factor-2 form (every slice gap is `≥ 2 g_B` there). -/
theorem lamGap2_of_linkG (hϑ : T.ϑ = T.fp.ϑ) {L : ℕ} {e : CD.Key} {c : T2Class}
    (h : LamGapLinkG T F γ Λp L e c) : LamGap2 T F γ Λp L e c := by
  intro r hr b hb x hx
  obtain ⟨y, a, a', hle, haa⟩ := h r hr b hb x hx
  exact ((QPGateL.gapC2_of_domGap hϑ r x hx b hb).2 y a a' haa).trans hle

end Restate

/-! ## 3. Route (C)'s assembly from the restated statements -/

section Assembly
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {G : DRGeoP} {Λp : LeadProv} {C : I1BRun.Consts}
  {dstar : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}

/-- **`CoreLeadR`'s gap clause on `D_c^{gap}` at every `G.cg ≤ 1` from the gap-factor-2 link**
(`2 g_B = r_{Q_B} ε^{κ_B a} ≥ ε^{κ_B m} N`). -/
theorem coreGapRGap_of_gap2 (hcg : G.cg ≤ 1) (hκ : (kOf T F γ).κB = F.bp.κB) (hε : 0 ≤ (F.P γ).ε)
    (hL : LamGap2 T F γ Λp L e c) : QPGateL.CoreGapRGap T F γ G C dstar Λp L e n c := by
  intro P _ v b hb x hx N hN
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

/-- **CORE-LEAD on `D_c^{gap}` at every `G.cg ≤ 1`** from homogeneity on `D_c^{gap}` and the gap-factor-2
link. -/
theorem coreLeadRG_of_gap2 (hcg : G.cg ≤ 1) (hκ : (kOf T F γ).κB = F.bp.κB) (hε : 0 ≤ (F.P γ).ε)
    (hH : QPGateC.HomRG T F γ G C dstar Λp L e n c) (hL : LamGap2 T F γ Λp L e c) :
    QPGateC.CoreLeadRG T F γ G C dstar Λp L e n c :=
  fun P hA v b hb => ⟨hH P hA v b hb,
    coreGapRGap_of_gap2 (G := G) (C := C) (dstar := dstar) (n := n) hcg hκ hε hL P hA v b hb⟩

/-- **The joint-form lines on `D_c^{gap}` of a record** from FREE-COEF, CORE-LEAD on `D_c^{gap}` and the
bundle on `D_c^{gap}` (`QPGateC.linesJointG_of_rows` without the detour through `D_c`). -/
theorem linesJointG_of_rowsG (hϑ : T.ϑ = T.fp.ϑ)
    (hF : FreeCoefR Λp L e n c) (hC : QPGateC.CoreLeadRG T F γ G C dstar Λp L e n c)
    (hR : FrozenRowsJG T F γ G Λp C dstar L e n c) (P : Plan T F γ L e n c C dstar) (hA : AdmP G P) :
    Nonempty (QPGateC.LinesJointG P) := by
  have hex : ∀ v : Fin c.rows.length, ∃ o, OwnAt G P v o := fun v => exists_ownAt (hA.1 v).1
  choose o ho using hex
  have hl := fun v => QPGateC.exists_leadG hF hC hA v (ho v)
  choose l hlg hlΛ using hl
  refine ⟨⟨l, hlg, fun v x y hxy => ?_⟩⟩
  have hxy' : JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)) x y :=
    ⟨hxy.1, hxy.2.1, hxy.2.2⟩
  have key := bound_of_rowBoundGR (fun x y h => ⟨h.1, h.2.1⟩) (hR P hA v (o v) (ho v)) x y hxy'
  rw [val_rowII hϑ, val_rowII hϑ] at key
  show |((QPGateC.ccG T F γ L e n c P.d).row v y - (l v).Λ y) -
    ((QPGateC.ccG T F γ L e n c P.d).row v x - (l v).Λ x)| ≤ _
  rw [hlΛ v x, hlΛ v y]
  exact key

/-- **The joint-form DR-LINES on `D_c^{gap}`** from the restated ladder. -/
theorem linesJointGP_of_rowsG {cut : CutFam F γ} (hϑ : T.ϑ = T.fp.ϑ)
    (hF : QPBXTCCertP.AllRec F γ cut (FreeCoefR Λp))
    (hC : QPBXTCCertP.AllRec F γ cut (QPGateC.CoreLeadRG T F γ G C dstar Λp))
    (hR : QPBXTCCertP.AllRec F γ cut (FrozenRowsJG T F γ G Λp C dstar)) :
    QPGateC.LinesJointGStmtP F γ cut T G C dstar := by
  intro L ω j i t hf pv τ hτ hne keep P hA
  exact linesJointG_of_rowsG hϑ (hF L ω j i t hf pv τ hτ hne keep) (hC L ω j i t hf pv τ hτ hne keep)
    (hR L ω j i t hf pv τ hτ hne keep) P hA

end Assembly

section F3
open QPBXTCLink QPBXTCCertY QPBXTCCertYC
variable (P : DisorderLaw)

/-- **The open SEL-CERT inputs of route (C), restated on `D_c^{gap}`** (`QPGateC.SelInputsC` with `LamGap2` in
place of `LamGapLink` and `FrozenRowsJG` in place of `FrozenRowsJ`; everything else verbatim). -/
def SelInputsCG (γ : ℝ) : Prop :=
  ∃ (G : DRGeoP) (C : I1BRun.Consts) (dstar βB c0 u v' K δ0 : ℝ)
    (cls : YClassR (QXFinal3.F3 P QUConst.qStar) γ) (Λp : LeadProv),
    G.cg ≤ 1 ∧
    YThrF3C P γ G C dstar βB c0 u v' K δ0 ∧
    YSlotsR (QXFinal3.F3 P QUConst.qStar) γ (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
      (QXFinal3.T3 P QUConst.qStar) G (selY (QXFinal3.F3 P QUConst.qStar) γ QPBXY.kT cls) u v' K δ0 ∧
    YInertR (QXFinal3.F3 P QUConst.qStar) γ (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) G ∧
    AllRec (QXFinal3.F3 P QUConst.qStar) γ (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
      (FreeCoefR Λp) ∧
    AllRec (QXFinal3.F3 P QUConst.qStar) γ (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
      (QPGateC.HomRG (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ G C dstar Λp) ∧
    AllRec (QXFinal3.F3 P QUConst.qStar) γ (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
      (fun L e _ c => LamGap2 (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ Λp L e c) ∧
    AllRec (QXFinal3.F3 P QUConst.qStar) γ (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
      (FrozenRowsJG (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ G Λp C dstar)

/-- SEL-CERT on `D_c^{gap}` at `F3 P qStar` from Y-TRI and the joint-form lines on `D_c^{gap}` (the proof of
`QPGateC.selCertG_F3J`, repeated here so that this file does not import `QPGateCFin`). -/
theorem selCertG_F3J' {γ : ℝ} (hγ : (QXFinal3.F3 P QUConst.qStar).InRange γ)
    {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ}
    (hY : YTriStmtP (QXFinal3.F3 P QUConst.qStar) γ
      (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar) QPBXY.kT G C dstar)
    (hL : QPGateC.LinesJointGStmtP (QXFinal3.F3 P QUConst.qStar) γ
      (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar) G C dstar) :
    QPGateC.SelCertGStmt (QXFinal3.F3 P QUConst.qStar) γ
      (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar) QPBXY.kT := by
  have hTL := QPBXTCCresFin.treeLink_F3O (Pd := P) (q := QUConst.qStar) hγ
  refine QPGateC.selCertG_of_partsJ (QPConstEx.K2_legal P.densityBound).V_nonneg ?_ ?_ hY hL ?_
  · intro L ω j i t hf pv τ hτ keep
    exact recRows_lex hγ hf (hTL L ω j i t hf) hτ pv keep
  · intro L ω j i t hf
    exact coords_F3 P QUConst.qStar (QUConst.condQ_qStar P).S_pos hγ L ω j i t hf
  · intro L ω j i t _ pv τ _ _ keep
    exact ⟨QPGateC.measGap_F3 P γ L _ _, fun r => (QPMR2.keptRowsDR_meas P γ L _ _ _ _).2 r⟩

/-- **Route (C) SEL-CERT from the restated bundle**: `SelInputsCG` gives SEL-CERT on `D_c^{gap}`. -/
theorem selCertG_routeCG {γ : ℝ} (hγ : (QXFinal3.F3 P QUConst.qStar).InRange γ)
    (h : SelInputsCG P γ) :
    QPGateC.SelCertGStmt (QXFinal3.F3 P QUConst.qStar) γ
      (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar) QPBXY.kT := by
  obtain ⟨G, C, dstar, βB, c0, u, v', K, δ0, cls, Λp, hcg, hT, hS, hI, hF, hH, hLG, hR⟩ := h
  refine selCertG_F3J' P hγ (yTri_F3C_selY P hγ hT cls hS hI) ?_
  refine linesJointGP_of_rowsG rfl hF (fun L ω j i t hf pv τ hτ hne keep => ?_) hR
  exact coreLeadRG_of_gap2 hcg (κB_T3_eq_bp P QUConst.qStar γ) (QXFinal.eps_X hγ).1.le
    (hH L ω j i t hf pv τ hτ hne keep) (hLG L ω j i t hf pv τ hτ hne keep)

end F3

/-! ## 4. The decay form of the weights (M12's statement) -/

section Ledger
open QCBudSum

/-- **The tag ledger with a floor.** Weights `d_b · A ε^{u·max(P_b + 1, φ)} ε^{−lam P_b}` with per-tag counts
`≤ D̄` sum to at most `ε^{r φ}`, as soon as Dan's ledger closes at the exponent `u − r`
(`D̄ A ε^{u−r} ≤ 1 − ε^{u−r−lam}`): split `u·max = r·max + (u−r)·max ≥ r φ + (u−r)(P_b + 1)`. -/
theorem decay_sum_le {ι : Type*} (Bs : Finset ι) (tag : ι → ℕ) (d : ι → ℝ) {ε u r lam A Dbar φ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hA : 0 ≤ A) (hDb : 0 ≤ Dbar) (hr : 0 ≤ r) (hru : r ≤ u)
    (hlam : lam < u - r) (hd : ∀ b ∈ Bs, 0 ≤ d b)
    (hD : ∀ j, ∑ b ∈ Bs.filter (fun b => tag b = j), d b ≤ Dbar)
    (hconst : Dbar * A * ε ^ (u - r) ≤ 1 - ε ^ (u - r - lam)) :
    ∑ b ∈ Bs, d b * (A * ε ^ (u * max ((tag b : ℝ) + 1) φ) * ε ^ (-(lam * (tag b : ℝ)))) ≤
      ε ^ (r * φ) := by
  have hE : 0 ≤ ε ^ (r * φ) := Real.rpow_nonneg hε0.le _
  have hterm : ∀ b ∈ Bs,
      d b * (A * ε ^ (u * max ((tag b : ℝ) + 1) φ) * ε ^ (-(lam * (tag b : ℝ)))) ≤
        ε ^ (r * φ) * (d b * term ε (u - r) lam A (tag b)) := by
    intro b hb
    have hpow : ε ^ (u * max ((tag b : ℝ) + 1) φ) ≤
        ε ^ (r * φ) * ε ^ ((u - r) * ((tag b : ℝ) + 1)) := by
      rw [← Real.rpow_add hε0]
      apply Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le
      have h1 : φ ≤ max ((tag b : ℝ) + 1) φ := le_max_right _ _
      have h2 : (tag b : ℝ) + 1 ≤ max ((tag b : ℝ) + 1) φ := le_max_left _ _
      nlinarith [mul_le_mul_of_nonneg_left h1 hr, mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hru)]
    have h3 : 0 ≤ ε ^ (-(lam * (tag b : ℝ))) := Real.rpow_nonneg hε0.le _
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow hA) h3) (hd b hb)).trans (le_of_eq ?_)
    unfold term
    ring
  calc ∑ b ∈ Bs, d b * (A * ε ^ (u * max ((tag b : ℝ) + 1) φ) * ε ^ (-(lam * (tag b : ℝ))))
      ≤ ∑ b ∈ Bs, ε ^ (r * φ) * (d b * term ε (u - r) lam A (tag b)) := Finset.sum_le_sum hterm
    _ = ε ^ (r * φ) * ∑ b ∈ Bs, d b * term ε (u - r) lam A (tag b) := (Finset.mul_sum _ _ _).symm
    _ ≤ ε ^ (r * φ) * 1 :=
        mul_le_mul_of_nonneg_left (QPFRowRate.frame_le_of_tags Bs tag d hε0 hε1 hA hDb hlam 0
          (fun _ _ => Nat.zero_le _) hD (by rw [pow_zero, mul_one, mul_one]; exact hconst)) hE
    _ = ε ^ (r * φ) := mul_one _

/-- **The constants of the frame ledger**: coupling `ε`, sensitivity exponent `us` (Dan's `u = 160`), tag loss
`lam`, prefactor `A`, per-tag count `Dbar`, and the exponent `r` of the base (`b̃ = ε^r`). -/
structure Ledg where
  ε : ℝ
  us : ℝ
  lam : ℝ
  A : ℝ
  Dbar : ℝ
  r : ℝ

/-- **The numeric side conditions of the ledger** at run constants `C`. -/
structure LedgOK (Ld : Ledg) (C : I1BRun.Consts) : Prop where
  eps_pos : 0 < Ld.ε
  eps_lt : Ld.ε < 1
  A_nonneg : 0 ≤ Ld.A
  D_nonneg : 0 ≤ Ld.Dbar
  r_nonneg : 0 ≤ Ld.r
  r_le : Ld.r ≤ Ld.us
  lam_lt : Ld.lam < Ld.us - Ld.r
  const : Ld.Dbar * Ld.A * Ld.ε ^ (Ld.us - Ld.r) ≤ 1 - Ld.ε ^ (Ld.us - Ld.r - Ld.lam)
  bt_eq : C.bt = Ld.ε ^ Ld.r
  small : Ld.ε ^ Ld.r ≤ 1 / 10

variable (C : I1BRun.Consts) (dstar : ℝ)

/-- **The frozen share of a kind** (what P4 must deliver; gap factor 2, free at Dan's `βP4 = 3/10`). -/
def betaFz : PK → ℝ
  | .core m => 2 * C.bt ^ (min 1 (dstar / C.Cbox) * m)
  | .free _ => 3 / 10
  | .up d => 2 * C.bt ^ (d / C.Cbox)
  | .low => 29 / 10

/-- **The frame share of a kind** (what `Σ_b N_b` may use). -/
def frameFz : PK → ℝ
  | .core m => C.bt ^ (min 1 (dstar / C.Cbox) * m)
  | .free _ => 1 / 10
  | .up d => C.bt ^ (d / C.Cbox)
  | .low => 1 / 10

/-- **The floor of a kind**: the exponent (in units of the tag) below which no weight of a coordinate of that
kind falls: `τ m` on the own core block of tag `m`, `d/C_♯` at an upper entry at channel distance `d`, `1`
(no constraint: `P_b + 1 ≥ 1`) on a free block and at a lower entry. -/
def floorK : PK → ℝ
  | .core m => min 1 (dstar / C.Cbox) * m
  | .free _ => 1
  | .up d => d / C.Cbox
  | .low => 1

/-- **The shares fit the rate of every kind** (free: `3/10 + 1/10 = 2/5 ≤ max(2b̃/(1−b̃), 2/5)`). -/
theorem shares_fz_le_rate : ∀ k : PK, betaFz C dstar k + frameFz C dstar k ≤ k.rate C dstar
  | .core m => by simp only [betaFz, frameFz, PK.rate]; linarith
  | .free a => by
      have := QPFRowRate.twoFifths_le_rate_free C dstar a
      simp only [betaFz, frameFz]
      linarith
  | .up d => by simp only [betaFz, frameFz, PK.rate]; linarith
  | .low => by simp only [betaFz, frameFz, PK.rate]; norm_num

variable {C}

/-- `ε^{r φ(kind)}` is within the frame share of the kind (`b̃ = ε^r`, `ε^r ≤ 1/10`). -/
theorem frameFz_ge {Ld : Ledg} (h : LedgOK Ld C) :
    ∀ k : PK, Ld.ε ^ (Ld.r * floorK C dstar k) ≤ frameFz C dstar k
  | .core m => by
      simp only [floorK, frameFz]
      rw [h.bt_eq, Real.rpow_mul h.eps_pos.le]
  | .free _ => by
      simp only [floorK, frameFz, mul_one]
      exact h.small
  | .up d => by
      simp only [floorK, frameFz]
      rw [h.bt_eq, Real.rpow_mul h.eps_pos.le]
  | .low => by
      simp only [floorK, frameFz, mul_one]
      exact h.small

end Ledger

section Decay
variable {ρ : FormalRow}

/-- The schedule tag of a birth of the row's history: `P_b = a_{k+1}` for a birth recorded at step `k`. -/
def tagB (ρ : FormalRow) (b : Bix) : ℕ := (ρ.F.P ρ.γ).a (b.1 + 1)

/-- The decaying weight: `A ε^{us·max(P + 1, φ)} ε^{−lam P}`. -/
def wDecay (Ld : Ledg) (Pb : ℕ) (φ : ℝ) : ℝ :=
  Ld.A * Ld.ε ^ (Ld.us * max ((Pb : ℝ) + 1) φ) * Ld.ε ^ (-(Ld.lam * (Pb : ℝ)))

/-- **The decay form of the weights** (FROZEN shape; M12): multiplicities `d_b(k) ≥ 0` with per-tag sums
`≤ D̄` at every coordinate, and `J_b(y) M_b(y, k) ≤ d_b(k) · A ε^{us·max(P_b + 1, φ(k))} ε^{−lam P_b}` at every
frozen birth, point of `D` and coordinate of `S`. With `φ(k) = d(k, S⁰_v)/C_♯` this is DR (8.5)–(8.6): an item
whose read box contains `k` and a site of `S⁰_v` has grade `≥ d/C_♯`. -/
def WDecay (rt : RouteG ρ) (D : Set (ρ.κ → ℝ)) (S : Finset ρ.κ) (J : Bix → (ρ.κ → ℝ) → ℝ)
    (M : Bix → (ρ.κ → ℝ) → ρ.κ → ℝ) (Ld : Ledg) (φ : ρ.κ → ℝ) : Prop :=
  ∃ dw : Bix → ρ.κ → ℝ, (∀ b ∈ IxG rt, ∀ k ∈ S, 0 ≤ dw b k) ∧
    (∀ k ∈ S, ∀ j, ∑ b ∈ (IxG rt).filter (fun b => tagB ρ b = j), dw b k ≤ Ld.Dbar) ∧
    ∀ b ∈ IxG rt, ∀ y ∈ D, ∀ k ∈ S, J b y * M b y k ≤ dw b k * wDecay Ld (tagB ρ b) (φ k)

/-- **The per-row bundle in decay form**: `RowBoundGR` with the product and the closure replaced by the frozen
shares `betaFz` of the kinds and the decay form of the weights at the floors `floorK` of the kinds. -/
def RowBoundD (ρ : FormalRow) (D : Set (ρ.κ → ℝ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop)
    (lead : (ρ.κ → ℝ) → ℝ) (S : Finset ρ.κ) (kind : ρ.κ → PK) (C : I1BRun.Consts) (dstar : ℝ)
    (Ld : Ledg) : Prop :=
  ∃ (rt : RouteG ρ) (Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ) (J : Bix → (ρ.κ → ℝ) → ℝ)
    (M : Bix → (ρ.κ → ℝ) → ρ.κ → ℝ) (β : ρ.κ → ℝ),
    GaugeGR rt D Pr ∧ LeadGaugeGR rt D Pr Lam lead ∧ SensPsiGR rt D Pr Lam J ∧ EndGR rt Pr S M ∧
      FrozenPsiGR rt Pr Lam S β ∧ (∀ k ∈ S, β k ≤ betaFz C dstar (kind k)) ∧
      WDecay rt D S J M Ld (fun k => floorK C dstar (kind k))

/-- **Decay form ⇒ bundle at the rates of the kinds** (the closure is the tag ledger `decay_sum_le`). -/
theorem rowBoundGR_of_D {D : Set (ρ.κ → ℝ)} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {lead : (ρ.κ → ℝ) → ℝ} {S : Finset ρ.κ} {kind : ρ.κ → PK} {C : I1BRun.Consts} {dstar : ℝ}
    {Ld : Ledg} (hL : LedgOK Ld C) (h : RowBoundD ρ D Pr lead S kind C dstar Ld) :
    RowBoundGR ρ D Pr lead S (fun k => (kind k).rate C dstar) := by
  obtain ⟨rt, Lam, J, M, β, hg, hl, hs, he, hf, hβ, dw, hdw, hcnt, hprod⟩ := h
  refine ⟨rt, Lam, J, M, fun b k => dw b k * wDecay Ld (tagB ρ b) (floorK C dstar (kind k)), β,
    hg, hl, hs, he, fun b hb y hy k hk => hprod b hb y hy k hk, hf, fun k hk => ?_⟩
  have hsum : ∑ b ∈ IxG rt, dw b k * wDecay Ld (tagB ρ b) (floorK C dstar (kind k)) ≤
      Ld.ε ^ (Ld.r * floorK C dstar (kind k)) :=
    decay_sum_le (IxG rt) (tagB ρ) (fun b => dw b k) hL.eps_pos hL.eps_lt hL.A_nonneg hL.D_nonneg
      hL.r_nonneg hL.r_le hL.lam_lt (fun b hb => hdw b hb k hk) (hcnt k hk) hL.const
  have h1 := frameFz_ge dstar hL (kind k)
  have h2 := shares_fz_le_rate C dstar (kind k)
  have h3 := hβ k hk
  linarith

/-- **Sanity: with no frozen birth the decay bundle is the pair bound at the frozen shares.** (So `RowBoundD`
asks at most a plain joint pair bound of `val − lead` at the rates `betaFz`; the frames only help.) -/
theorem rowBoundD_of_pair {D : Set (ρ.κ → ℝ)} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {lead : (ρ.κ → ℝ) → ℝ} {S : Finset ρ.κ} {kind : ρ.κ → PK} {C : I1BRun.Consts} {dstar : ℝ}
    {Ld : Ledg} (hDb : 0 ≤ Ld.Dbar) (hDd : D ⊆ ρ.dom) (hPd : ∀ x y, Pr x y → x ∈ ρ.dom ∧ y ∈ ρ.dom)
    (hpair : ∀ x y, Pr x y → |(val ρ y - lead y) - (val ρ x - lead x)| ≤
      rho S (fun k => betaFz C dstar (kind k)) x y) :
    RowBoundD ρ D Pr lead S kind C dstar Ld := by
  set rt := routeNoneG ρ (fun y => ownG ρ y) with hrt
  have hI : IxG rt = ∅ := ixNoneG ρ _
  refine ⟨rt, fun y _ => lead y, fun _ _ => 0, fun _ _ _ => 0, fun k => betaFz C dstar (kind k),
    gaugeGR_of_G hDd hPd (gaugeNoneG ρ _), leadGaugeGR_const rt D Pr lead, ⟨fun b hb => ?_, fun x y _ => ?_⟩,
    fun x y _ b hb => ?_, fun x y hxy => ?_, fun _ _ => le_rfl,
    ⟨fun _ _ => 0, fun _ _ _ _ => le_rfl, fun k _ j => by simpa using hDb, fun b hb => ?_⟩⟩
  · rw [hI] at hb; simp at hb
  · rw [hI, Finset.sum_empty, hrt, phiNoneG, phiNoneG]; simp
  · rw [hI] at hb; simp at hb
  · show |(PhiR rt y (piR rt x x) - lead y) - (PhiR rt x (piR rt x x) - lead x)| ≤ _
    rw [hrt, phiNoneG, phiNoneG]
    exact hpair x y hxy
  · rw [hI] at hb; simp at hb

end Decay

section DecayII
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (G : DRGeoP) (Λp : LeadProv) (C : I1BRun.Consts) (dstar : ℝ)
  (Ld : Ledg)

/-- **`FrozenRowsJG` in decay form** (FROZEN; S1–S5 for the own kinds, M12 for `up`/`low`): for every admissible
plan, row `v` and own-block witness `o`, the decay bundle `RowBoundD` at the Type II row of `v`, on `D_c^{gap}`
and its joint pairs, with the plan's kinds. -/
def FrozenRowsJD (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) : Prop :=
  ∀ P : Plan T F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (o : OwnW), OwnAt G P v o →
    RowBoundD (rowII T F γ L e c (c.rows.get v)) (QPGateL.domRGap T F γ L e c)
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
      (OwnW.lead Λp L e c (c.rows.get v) o) (piv (P.d.pivot (P.d.group v))) (P.kind v) C dstar Ld

variable {T F γ G Λp C dstar Ld}

/-- **Decay form ⇒ `FrozenRowsJG`** under the ledger's numeric side conditions. -/
theorem frozenRowsJG_of_D (hL : LedgOK Ld C) {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    (h : FrozenRowsJD T F γ G Λp C dstar Ld L e n c) : FrozenRowsJG T F γ G Λp C dstar L e n c :=
  fun P hA v o ho => rowBoundGR_of_D hL (h P hA v o ho)

end DecayII

end QPGeoFz

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPGeoFz
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open QPFRow QPFRowRad QPDR QUBxRowsDR QPBXTCCertP QPBXTCCert QPT2Cat QPBXTCStop QPBXTCCertYH
open QPBXTCLink QPBXTCCertY QPBXTCCertYC
variable (P : DisorderLaw)

theorem selCertG_F3J'g {γ : ℝ} (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ)
    {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ}
    (hY : YTriStmtP (QXFinal3.F3g Crec P QUConst.qStar) γ
      (cutYO (QXFinal3.F3g Crec P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3g Crec P QUConst.qStar) (QPBXY.kTg Crec) G C dstar)
    (hL : QPGateC.LinesJointGStmtP (QXFinal3.F3g Crec P QUConst.qStar) γ
      (cutYO (QXFinal3.F3g Crec P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3g Crec P QUConst.qStar) G C dstar) :
    QPGateC.SelCertGStmt (QXFinal3.F3g Crec P QUConst.qStar) γ
      (cutYO (QXFinal3.F3g Crec P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3g Crec P QUConst.qStar) (QPBXY.kTg Crec) := by
  have hTL := QPBXTCCresFin.treeLink_F3Og (Pd := P) (q := QUConst.qStar) hγ
  refine QPGateC.selCertG_of_partsJ (QPConstEx.K2g_legal Crec P.densityBound).V_nonneg ?_ ?_ hY hL ?_
  · intro L ω j i t hf pv τ hτ keep
    exact recRows_lexg hγ hf (hTL L ω j i t hf) hτ pv keep
  · intro L ω j i t hf
    exact coords_F3g P QUConst.qStar (QUConst.condQ_qStarg (Crec := Crec) P).S_pos hγ L ω j i t hf
  · intro L ω j i t _ pv τ _ _ keep
    exact ⟨(QPGateC.measGap_F3g (Crec := Crec)) P γ L _ _, fun r => (QPMR2.keptRowsDR_measg (Crec := Crec) P γ L _ _ _ _).2 r⟩

end QPGeoFz
