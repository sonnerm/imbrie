import imbrie.QFClsW9C
import imbrie.QFTyIAudit3
import imbrie.ext.imbrie_lla_closure.ClockOccupancy

/-! # QFXrclsLate · cross-check of Astra's clock anchors against the `cls` leaf: the tail cover is needed only at late, crowded terms and at clocks `≥ 7`

QA workflow, round four, cross-check agent `xref` / area `cls` (Fable, 2026-12-10). Delivery:
`.lake/qa-fable-inbox/astra-xref-cls.md`. New file; nothing existing edited.

**What is used.** Three theorems of `imbrie_lla_closure/ClockAnchorMass.lean` and `ClockOccupancy.lean` (Astra; compiled
strict in this tree, standard axioms). They are stated at `F3g Crec P qStar`, `cutYO (2/3)`, `zsQ₀`, at every term of a
capped shell, with no LLA and no further hypothesis, and they produce anchors in the form of `QRM7.ThinAnchorR`:
* `mass_anchors_for_clocks`: the qualifying entries whose clock lies in a finite set `D` are anchored at total cap
  `≤ 2·|D|·grade root` (no thinness, no `psProj` exclusion);
* `anchors_through_grade`: at root clock `j ≤ 23`, every qualifying entry is anchored at total cap `≤ 42·grade root`;
* `anchors_of_occupancy`: if at every clock at most 19 distinct labels are required, `ThinAnchorR`'s clause holds at
  cap `43·grade root`.

**What is proved here.** The consumer of the `cls` leaf reads `QFClsW9.TailCover15` only through
`QRM7.ThinAnchorR … zsQ₀ 43` (`QFClsW9C.thinAnchorR43_F3g_of_cover`; the cover costs `32`). So:
* `Paid`: the terms that Astra's anchors pay in full: root clock `j ≤ 23`, or at most 19 required labels per clock.
* `zsLate`: the stop oracle `zsQ₀` enlarged by "the term is `Paid`" and "the entry's clock is in `[2, 7)`".
* **`thinAnchorR43_of_late`**: `TailCover15 … zsLate → ThinAnchorR … zsQ₀ 43`. At a `Paid` term Astra's anchors are
  used alone; elsewhere the cover (cap `32`) and Astra's anchors for the five clocks `2, …, 6` (cap `10`) are united.
* `clsSlotsg_of_anchor`: the `cls` field from `ThinAnchorR … zsQ₀ 43` (the chain of `QFClsW9C` with the anchor leaf as
  input).
* **`TailLateLeaf P`**: `TailCover15` at `F3g ConstRec.new P qStar`, `cutYO (2/3)`, **`zsLate`**. It is implied by the
  leaf of record (`tailLateLeaf_of_tailCoverLeaf`), so it is a weaker statement.
* **`cls_field_of_late`**: the field `cls` of the top's input structure from `TailLateLeaf P`.
* **`qaStatement_of_leavesR3T_late`**: the common target of record `QFTyIAudit3.qaStatement_of_leavesR3T` with
  `hTail : QFInrTopGoalR1.TailCoverLeaf P` replaced by `hLate : TailLateLeaf P`; every other hypothesis verbatim.

**What is not proved.** `QFInrTopGoalR1.TailCoverLeaf P` itself is not derived from `TailLateLeaf P` (Astra's per-clock
gap families are not one disjoint gap family, so the literal cover at the paid terms does not follow). The reduction is
at the consumer: the field `cls` and the common target accept the weaker leaf. The content of the leaf at late crowded
terms (the passive-tail argument, `QFClsR3S.SeesQuietStmt`) is untouched.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPBXW QPT2Cat QPT2Cover QPT2Code QPBXT
  QPBXTC QPBXTCStop QXFinal3

namespace QFXrclsLate

open PP PX.FH CLEx QUCovWeight QPBXTCSel QPBXTCCert QPBXTCCertB QPBXTCCertP QPBXTCCertY QPBXTCCertYC
  QUY2Erase QPBXTCCls QPClsWin QRL6 QRM7 QFClsW9 QFClsW9C QRGeoKP

/-! ## 1. The paid terms and the enlarged stop oracle -/

section Defs
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) (γ : ℝ)

/-- **The terms that Astra's clock anchors pay in full**: the root clock is at most `23`
(`ImbrieClosure.ClockGapCover.anchors_through_grade`), or at every clock `c ∈ [2, j)` at most 19 distinct labels are
required by `ThinAnchorR` (`ImbrieClosure.ClockGapCover.anchors_of_occupancy`). -/
def Paid (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (F3g Crec P QUConst.qStar) γ ω L j).ord.idx)
    (t : ShellIx (St (F3g Crec P QUConst.qStar) γ ω L j).aIdx) (τ : CLEx L) : Prop :=
  j ≤ 23 ∨ ∀ c ∈ Finset.Ico 2 j,
    ((ImbrieClosure.ClockGapCover.requiredLabels (QRL6V2.zsQ₀ Crec P γ) i t τ).filter
      (fun σ => σ.clock = c)).card ≤ 19

/-- **The enlarged stop oracle**: `zsQ₀`, or the term is `Paid`, or the entry's clock is one of `2, …, 6`. -/
def zsLate : ZsO (F3g Crec P QUConst.qStar) γ := fun L ω j i t τ σ =>
  QRL6V2.zsQ₀ Crec P γ L ω j i t τ σ ∨ Paid Crec P γ L ω j i t τ ∨ σ.clock ∈ Finset.Ico 2 7

theorem zsLe_zsLate : ZsLe (QRL6V2.zsQ₀ Crec P γ) (zsLate Crec P γ) :=
  fun _ _ _ _ _ _ _ hz => Or.inl hz

end Defs

/-! ## 2. `ThinAnchorR … zsQ₀ 43` from the cover at the enlarged oracle and Astra's anchors -/

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`ThinAnchorR … zsQ₀ 43` from the tail cover at `zsLate`.** At a `Paid` term: Astra's anchors (cap `42` at root
clock `≤ 23`, cap `43` under the occupancy bound). Elsewhere: the cover's anchors with the boundary anchor (cap `32`)
united with Astra's anchors for the clocks `2, …, 6` (cap `2·5 = 10`). -/
theorem thinAnchorR43_of_late (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (hc : TailCover15 (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (zsLate Crec P γ)) :
    ThinAnchorR (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QRL6V2.zsQ₀ Crec P γ) 43 := by
  have hs : 0 < ((F3g Crec P QUConst.qStar).P γ).s := by
    have := (QUY1F3.s_F3g (Crec := Crec)) P QUConst.qStar γ; omega
  have h32 : ThinAnchorR (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (zsLate Crec P γ) 32 :=
    thinAnchorR_weaken (by norm_num) (thinAnchorR_of_in (w6_grade_F3g _)
      (thinAnchorInR_of_cover hs (g3_of_legal (QXFinal.legal_X P.densityBound hγ)) (g4grp_F3g P hγ) hc))
  intro L ω j i t hf τ hτ hne
  have hn : (0 : ℝ) ≤ grade (F3g Crec P QUConst.qStar) γ ω L j i := Nat.cast_nonneg _
  by_cases hp : Paid Crec P γ L ω j i t τ
  · rcases hp with hj | hocc
    · obtain ⟨A, hA, hx⟩ := ImbrieClosure.ClockGapCover.anchors_through_grade P hγ hf hτ
      exact ⟨A, by linarith, fun x hxm h1 h2 _ h4 _ => hx x hxm h1 h2 h4 (Or.inr hj)⟩
    · obtain ⟨A, hA, hx⟩ := ImbrieClosure.ClockGapCover.anchors_of_occupancy P hγ hf hτ hocc
      exact ⟨A, hA, hx⟩
  · obtain ⟨A₁, hA₁, hx₁⟩ := h32 L ω j i t hf τ hτ hne
    obtain ⟨A₂, hA₂, hx₂⟩ :=
      ImbrieClosure.ClockGapCover.mass_anchors_for_clocks P hγ hf hτ (Finset.Ico 2 7)
    refine ⟨A₁ ∪ A₂, ?_, ?_⟩
    · have hui := Finset.sum_union_inter (s₁ := A₁) (s₂ := A₂) (f := fun a : ℕ × ℕ => (a.2 : ℝ))
      have hi : (0 : ℝ) ≤ ∑ a ∈ A₁ ∩ A₂, (a.2 : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hcard : (Finset.Ico 2 7).card = 5 := by decide
      rw [hcard] at hA₂
      have h2 : (∑ a ∈ A₂, (a.2 : ℝ)) ≤ 10 * grade (F3g Crec P QUConst.qStar) γ ω L j i := by
        have h2' : ((∑ a ∈ A₂, a.2 : ℕ) : ℝ) ≤
            ((2 * 5 * grade (F3g Crec P QUConst.qStar) γ ω L j i : ℕ) : ℝ) := by exact_mod_cast hA₂
        push_cast at h2'
        linarith
      linarith
    · intro x hxm h1 h2 h3 h4 h5
      by_cases hcl : x.1.clock ∈ Finset.Ico 2 7
      · obtain ⟨a, ha, hh, hg⟩ := hx₂ x hxm h1 h2 h4 hcl
        exact ⟨a, Finset.mem_union_right _ ha, hh, hg⟩
      · obtain ⟨a, ha, hh, hg⟩ :=
          hx₁ x hxm h1 (fun hz => hz.elim h2 (fun h => h.elim hp hcl)) h3 h4 h5
        exact ⟨a, Finset.mem_union_left _ ha, hh, hg⟩

/-- **`ClsBudgetsW` at `(320000, 23/20, zsQ₀, psProj)` from the anchor leaf** (`QFClsW9C.clsBudgetsW_KP_cover` with
`ThinAnchorR … 43` as the input). -/
theorem clsBudgetsW_of_anchor (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (hB : 21 ≤ Crec.Bsh)
    (hA : ThinAnchorR (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QRL6V2.zsQ₀ Crec P γ) 43) :
    ClsBudgetsW (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QPBXY.kTg Crec) (prPaper 320000 (23 / 20)) (QRL6V2.zsQ₀ Crec P γ)
      (QRM7.psProj (F3g Crec P QUConst.qStar) γ) :=
  ⟨QRM7.budZspanR_F3g_final P hγ 320000 (23 / 20) _, QRM7.w6_budPrebR_F3g_final P hγ 320000 (23 / 20),
    QRM7.w9_budThinR_F3g P hγ 320000 (23 / 20) hA,
    QRM7.w11_budPstarR_F3g P γ 320000 (23 / 20) _ hγ (QRFootW.pointPlyV2_final P γ),
    QRM7.w10_budShortR_F3g hγ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB⟩

/-- **The `cls` field at `geoIP` from the anchor leaf** (`QFClsW9C.clsSlotsg_KP_cover` with `ThinAnchorR … 43` as the
input). -/
theorem clsSlotsg_of_anchor (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (hB : 21 ≤ Crec.Bsh) (ι : T2Class → KRow → PX.FH.BirthRec → Prop)
    (hA : ThinAnchorR (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QRL6V2.zsQ₀ Crec P γ) 43) :
    QRYC.ClsSlotsg Crec P γ (geoIP (F3g Crec P QUConst.qStar) γ ι) :=
  have hBud := clsBudgetsW_of_anchor P hγ hB hA
  QR3P.Gen.clsSlotsg_of_leavesCP hγ ι ⟨_, _, _, _,
    ⟨by have := QRClsKP.kA_ok (Crec := Crec) P; linarith, hBud, QRYCBlk.blkNeW_F3g hγ _ _ _ _ _ _,
      QRYCDim.blkDimW_F3g hγ _ _ _ _ _ _,
      QRTagSum.tagSumW_of_budgets (by norm_num [QUConst.qStar]) hγ (by norm_num [prPaper]) hBud,
      QRClsKP.hallDistCW_KP P hγ ι hBud⟩⟩

end F3g

/-! ## 3. The weaker leaf, the field and the common target -/

section Leaf
variable (P : DisorderLaw)

/-- **The weaker cls leaf**: the tail cover of `QFInrTopGoalR1.TailCoverLeaf` at the enlarged stop oracle `zsLate`,
i.e. only at terms of root clock `≥ 24` that require at least 20 distinct labels at some clock, and there only for
entries of clock `≥ 7`. -/
abbrev TailLateLeaf : Prop :=
  ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
    QFClsW9.TailCover15 (F3g QRPC.ConstRec.new P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g QRPC.ConstRec.new P QUConst.qStar) γ (2 / 3)) (zsLate QRPC.ConstRec.new P γ)

/-- **The `cls` field of the top's input structure from the weaker leaf** (same type as
`QFClsW9C.cls_field_of_cover`). -/
theorem cls_field_of_late (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) (h : TailLateLeaf P) :
    ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QRYC.ClsSlotsg QRPC.ConstRec.new P γ (geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ (ι γ)) :=
  fun γ hγ => clsSlotsg_of_anchor P hγ QRM7.bsh_new (ι γ) (thinAnchorR43_of_late P hγ (h γ hγ))

/-- Consumer check: the field slots into `QFTyIAudit2Q.TopInputsGPPr` (input of the top
`QFTyIAudit2Q.qaStatement_3Q_topKP_pr`). -/
example (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) (h : TailLateLeaf P)
    (hi : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      (QRYS.InertSelWg QRPC.ConstRec.new) P γ (geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ (ι γ)))
    (hg : ∀ γ (hγ : (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ),
      (QPSpine.GeoOpenRg QRPC.ConstRec.new) P (geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ (ι γ)) hγ
        (QPSpine.ledSpg QRPC.ConstRec.new P γ))
    (ht : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QULt.ClsStepB (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ 0 4000)
    (hp : QFTyIAudit2Q.PriceIg QRPC.ConstRec.new P) : QFTyIAudit2Q.TopInputsGPPr QRPC.ConstRec.new P ι :=
  ⟨cls_field_of_late P ι h, hi, hg, ht, hp⟩

/-- **COMMON TARGET with the weaker cls leaf.** `QFTyIAudit3.qaStatement_of_leavesR3T` with
`hTail : QFInrTopGoalR1.TailCoverLeaf P` replaced by `hLate : TailLateLeaf P`; every other hypothesis verbatim. -/
theorem qaStatement_of_leavesR3T_late (sp : ℕ → ℝ) (Ld : ℝ → QPGeoFz.Ledg)
    {Ka Kj Kl Kr : ℕ} (hK : Ka + Kj + Kl + Kr ≤ 122716)
    (ha : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.AncBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) Ka)
    (hj : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.JmpBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) Kj)
    (hl : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.LeafBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) Kl)
    (hr : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.RotBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) Kr)
    (hops : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.OpsBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) 20000)
    (window : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.LabelBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) 35000)
    -- cls: the weaker leaf
    (hLate : TailLateLeaf P)
    -- geo: the clocked gauge-side facts and the row leaves, at the spread `sp` and the ledger `Ld`
    (hLd : ∀ γ (hγ : (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ),
      QFGeoAuditR3Top.LedS (Ld γ) (QUFin.Csg QRPC.ConstRec.new hγ) 2)
    (hG : ∀ γ (hγ : (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ),
      QPBXTCCertP.AllRec (F3g QRPC.ConstRec.new P QUConst.qStar) γ
        (QPBXTCLink.cutYO (F3g QRPC.ConstRec.new P QUConst.qStar) γ (2 / 3))
        fun L e n c => QFGeoAuditR3.GaugeFactsC (T3g QRPC.ConstRec.new P QUConst.qStar)
          (F3g QRPC.ConstRec.new P QUConst.qStar) γ sp
          (QRGeoKP.geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ QRCI.iTop)
          (QUFin.Csg QRPC.ConstRec.new hγ) 2 L e n c)
    (hRow : ∀ γ (hγ : (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ),
      QFGeoAuditR3Top.RowRecP (Crec := QRPC.ConstRec.new) P QUConst.qStar γ
        (QPBXTCLink.cutYO (F3g QRPC.ConstRec.new P QUConst.qStar) γ (2 / 3))
        (QRGeoKP.geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ QRCI.iTop)
        (QUFin.Csg QRPC.ConstRec.new hγ) 2 (Ld γ) sp)
    -- collar strip (geo, t2s completed half, Type I): the three point leaves at the keys `KQ`
    (hC : QFT2sGoal.CoreLeafKQ P) (hL : QFT2sGoal.PadLeafKQ P .L) (hR : QFT2sGoal.PadLeafKQ P .R)
    -- t2s: class core, gap tests below the clock at the class point, formal comparisons
    (hcC : QFT2sGoal.ClsCoreLeaf P)
    (hT : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QFT2sR3Frz.ClsTestsStmt QRPC.ConstRec.new P QUConst.qStar γ)
    (hmF : ∀ s γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QFT2sR3Frz.ClsPadCmpF s (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ
        0 4000)
    -- typeI: the formal collar leaf at canonical principal witnesses, and the row radii
    (hf : QFTyIR3.FormLeafC QRPC.ConstRec.new P) (hrad : QFTyITop.RadDLeaf QRPC.ConstRec.new P) :
    ImbrieModel.QAStatement P :=
  have ht : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QULt.ClsStepB (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ 0 4000 :=
    QFT2sAuditR3.t2s_of_pt QRPC.ConstRec.new P QUConst.qStar hcC
      (fun s γ hγ => match s with
        | .L => hL γ hγ
        | .R => hR γ hγ) hT hmF
  QFTyIAudit2Q.qaStatement_3Q_topKP_pr P (fun _ => QRCI.iTop) hK ha hj hl hr hops window
    ⟨cls_field_of_late P (fun _ => QRCI.iTop) hLate,
      fun γ _ => QFInrTop.inertSelWg_geoIP_top (Crec := QRPC.ConstRec.new) P γ,
      QFT2sKeyCGeoTop.geoField_of_t2s_S P (fun _ => QRCI.iTop) (fun _ => (-1 : ℝ))
        (fun γ hγ => QFT2sAuditR2.collarStripPtS_of_SQ QRPC.ConstRec.new
          (QFT2sAuditR2.collarStripPtSQ_of_three QRPC.ConstRec.new hγ (hC γ hγ) (hL γ hγ) (hR γ hγ)))
        ht
        (QFGeoGoalR3.restLeafs_neg_of_rowRecP P (fun _ => QRCI.iTop) sp Ld
          (fun γ hγ => QFT2sAuditR2.collarStripPtS_of_SQ QRPC.ConstRec.new
            (QFT2sAuditR2.collarStripPtSQ_of_three QRPC.ConstRec.new hγ (hC γ hγ) (hL γ hγ) (hR γ hγ)))
          ht hLd hG hRow),
      ht, QFTyIAudit3.priceIg_of_leavesR3 (QFTyIAudit3.stripNeedC_of_three P hC hL hR) hf hrad⟩

end Leaf

end QFXrclsLate
