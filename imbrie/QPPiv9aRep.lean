import imbrie.QPCodexPivBox
import imbrie.QPSpineSel
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCStopTransfer
import imbrie.QXFinal3
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCCertYC
import imbrie.QUY2Erase
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QPGeoFzDef

/-! # QPPiv9aRep · `BoxGdR` on the unit box, the cheap oracle, and the repaired pivot statement

Round-2 task 9a (2026-12-08). Log: `QP_PIV9A_log.md`. New file; no existing file edited.

**§1 `BoxGdR`.** `boxGdRU_F3`: on the unit box (`AJGood.UnitBox ω`) every birth box of every local history
at `F3` lies in its assignment guard, for every `K_A ≥ cQneed (F3 P q) = 1784109/7`
(`QPBX.rec_facts`: `B ⊆ S`, `|S| ≤ G a_{k+1}`, `S` meets `Q`; `QPDRP9.reach_le_real`). `BoxGdR` AS TYPED
quantifies over every `ω`; the run facts used here are proved only on the unit box (`QPBX.adm_rHY`), so
`BoxGdR` off the unit box is open (not refuted). Its only consumer (`clsCompleteW_of`) uses it under
`CapFail`, which contains the unit box: `clsCompleteW_ofE` below consumes `BoxGdRU` instead.

**§2 The cheap oracle.** `pivSafeW_psTrue`: with the projected-prebirth oracle `ps := True` every non-root
node is classified, and `PivSafeW` holds for EVERY geometry, vacuously. So the existential shape of
`ClsInputsW` (`∃ zs ps, … ∧ PivSafeW …`) carries no pivot content by itself: its pivot content is the
coupling with `ClsBudgetsW` (prebirth budget at the same `ps`). `shapeU_F3`: the reduced shape
(`QPCodex.clsInputsW_iff_remaining`) minus the four other items, with `BoxGdRU`, is met at every in-range `γ`.

**§3 Repair of M8 + M8a (proposed, separately labelled).** `PivSafeE` (the manuscript's (68) form): in an
endpoint component with NO free active site, SOME candidate core (an earlier birth meeting an active site of
the component) is `G.safe`. The prover may choose the live minimum-tag changed core; no absorbed birth and no
component with a changed ordinary site is ever asked for. `clsCompleteW_ofE`: completeness at `clsW` on
`F3` from `0 ≤ K_A`, `BoxGdRU` and `PivSafeE` (box admissibility of the chosen core is proved here for every
candidate, by the argument of `QPCodex.pivBoxW_F3`). `pivSafeE_of_pivSafeW`: the repair is weaker than
`PivSafeW`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPT2Code QPBXT
  QPBXTC QPBXTCStop QXFinal3

namespace QPPiv9a

open CLEx QPBXTCCert QPBXTCCertP QPBXTCCertYC QUY2Erase
  QPBXTCCls QPClsWin QPGeoFz

/-! ## 1. `BoxGdR` on the unit box -/

section Box

/-- **BOX-IN-GUARD on the unit box** (proposed restatement of `QPBXTCCls.BoxGdR`, which has no `ω`
hypothesis): every birth box of the local history lies in the birth's assignment guard. -/
def BoxGdRU (F : RuleFam) (γ : ℝ) (pr : ClsPar) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx), AJGood.UnitBox ω →
    ∀ b ∈ histF F γ L ω j i, ∀ x ∈ QUBxRowsRef.bbox F γ L b.k b.S, Gd pr.KA (tgF F γ) b x

theorem boxGdRU_of_boxGdR {F : RuleFam} {γ : ℝ} {pr : ClsPar} (h : BoxGdR F γ pr) : BoxGdRU F γ pr :=
  fun L ω j i _ => h L ω j i

/-- The integer core of `BoxGdR`: a site of the clipped birth box of a guard `S ⊇ B` with `S.hi ≥ 0` is
within `|S| + r` of `B`. -/
theorem bbox_int {L : ℕ} {B S : PP.Iv} {r : ℕ} (hBS : B.Sub S) (hS0 : 0 ≤ S.hi) {x : ℤ}
    (hx : x ∈ (boxOf 0 L S r).sites) :
    B.lo - ((S.len : ℤ) + r) ≤ x ∧ x ≤ B.hi + ((S.len : ℤ) + r) := by
  simp only [Birth.Geometry.Ival.sites, Finset.mem_Icc] at hx
  rw [QPKeys.boxOf_lo, QPKeys.boxOf_hi] at hx
  have hlen : S.hi - S.lo + 1 ≤ (S.len : ℤ) := by unfold PP.Iv.len; omega
  have hB := B.le
  obtain ⟨h1, h2⟩ := hBS
  obtain ⟨hx1, hx2⟩ := hx
  constructor <;> omega

/-- **`BoxGdR` at `F3` on the unit box, for every `K_A ≥ cQneed (F3 P q)`** (and any `p'`). -/
theorem boxGdRU_F3 {P : DisorderLaw} {q : Par} {γ : ℝ} (hγ : (F3 P q).InRange γ) {KA : ℝ}
    (hKA : QPDRP9.cQneed (F3 P q) ≤ KA) (p' : ℝ) : BoxGdRU (F3 P q) γ (prPaper KA p') := by
  intro L ω j i hω b hb x hx
  let F := F3 P q
  obtain ⟨-, -, hBS, hmeet, hlen⟩ := QPBX.rec_facts (QXFinal.legal_X P.densityBound hγ) hω L j
    (key F γ ω L j i) b hb
  have hS0 : 0 ≤ b.S.hi := by
    have h1 := hmeet.2
    have h2 := QULeftMech.key_lo_ge F γ ω L j i
    simp only [QIv] at h1
    omega
  have hx' : x ∈ (boxOf 0 L b.S (padK F γ b.k)).sites := hx
  have hxI := bbox_int (L := L) hBS hS0 hx'
  -- the real bound `|S| + r ≤ K_A a_{k+1}`
  have ha1 : (1 : ℝ) ≤ (F.par.a (b.k + 1) : ℝ) := by exact_mod_cast F.par.a_pos (b.k + 1)
  have hg : (b.S.len : ℝ) ≤ F.par.G * F.par.a (b.k + 1) :=
    ((Nat.cast_le (α := ℝ)).mpr hlen).trans (QPBX.gG_le F.par b.k)
  have hreach := QPDRP9.reach_le_real F.bp (F.P γ) F.par (fun _ => rfl) b.k (H := QPDRP9.Hof F) le_rfl
  have hG0 : 0 ≤ F.par.G := (QPT1PriceCount.G_pos F.par).le
  have hH0 : 0 ≤ QPDRP9.Hof F := by
    unfold QPDRP9.Hof
    have := F.par.qm_gt
    apply div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith)
  have hPa : (F.P γ).a (b.k + 1) = F.par.a (b.k + 1) := rfl
  have hr : ((padK F γ b.k : ℕ) : ℝ) ≤ ((F.bp.Kcmp : ℝ) + F.bp.Cinv + QPDRP9.Hof F + 3) *
      F.par.a (b.k + 1) := by
    unfold padK
    rw [hPa]
    push_cast
    nlinarith
  have hc : ((F.bp.Kcmp : ℝ) + F.bp.Cinv + QPDRP9.Hof F + 3) + F.par.G ≤ QPDRP9.cQneed F := by
    unfold QPDRP9.cQneed
    have : (0 : ℝ) ≤ F.bp.Kcmp := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ F.bp.Cinv := Nat.cast_nonneg _
    linarith
  have htot : ((b.S.len : ℝ) + (padK F γ b.k : ℕ)) ≤ KA * (tgF F γ b : ℝ) := by
    have e : (tgF F γ b : ℝ) = F.par.a (b.k + 1) := rfl
    rw [e]
    have h0 : (0 : ℝ) ≤ F.par.a (b.k + 1) := by linarith
    nlinarith
  have hxR : ((b.B.lo : ℤ) : ℝ) - ((b.S.len : ℝ) + (padK F γ b.k : ℕ)) ≤ (x : ℝ) ∧
      (x : ℝ) ≤ ((b.B.hi : ℤ) : ℝ) + ((b.S.len : ℝ) + (padK F γ b.k : ℕ)) := by
    obtain ⟨h1, h2⟩ := hxI
    constructor
    · have := (Int.cast_le (R := ℝ)).mpr h1; push_cast at this; linarith
    · have := (Int.cast_le (R := ℝ)).mpr h2; push_cast at this; linarith
  exact ⟨by change (b.B.lo : ℝ) - KA * (tgF F γ b : ℝ) ≤ x; linarith [hxR.1],
    by change (x : ℝ) ≤ b.B.hi + KA * (tgF F γ b : ℝ); linarith [hxR.2]⟩

end Box

/-! ## 2. The cheap oracle -/

section Cheap
variable {F : RuleFam} {γ : ℝ} {cut : CutFam F γ} {k : YConsts} {pr : ClsPar}

/-- **`PivSafeW` is vacuous at `ps := True`**, for every geometry, cut, constants, parameters and `zs`:
every non-root node is classified prebirth, the root outer. -/
theorem pivSafeW_psTrue (G : DRGeoP) (zs : ZsO F γ) :
    PivSafeW F γ cut G k pr zs (fun _ _ _ _ _ _ _ => True) := by
  intro L ω j i t _ τ _ _ x _ hn
  change clsNW _ _ _ _ _ True _ _ _ = none at hn
  exact absurd (Or.inr trivial) (clsNW_none_iff.mp hn).2.1

/-- **The reduced shape, pivot part, at `F3` (on the unit box)**: `0 ≤ K_A`, `BoxGdRU` and oracles at which
`PivSafeW` holds at the spine's geometry exist at every in-range `γ`. Cheap: `ps := True`. -/
theorem shapeU_F3 {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ) :
    ∃ KA p' : ℝ, 0 ≤ KA ∧ BoxGdRU (F3 P QUConst.qStar) γ (prPaper KA p') ∧
      ∃ zs ps : ZsO (F3 P QUConst.qStar) γ,
        PivSafeW (F3 P QUConst.qStar) γ (QPBXTCLink.cutYO (F3 P QUConst.qStar) γ (2 / 3))
          (QPSpine.geoSp (F3 P QUConst.qStar) γ) QPBXY.kT (prPaper KA p') zs ps := by
  refine ⟨QPDRP9.cQneed (F3 P QUConst.qStar), 2, ?_, boxGdRU_F3 hγ le_rfl 2, fun _ _ _ _ _ _ _ => False,
    fun _ _ _ _ _ _ _ => True, pivSafeW_psTrue _ _⟩
  rw [QUConst.cQneed_F3]
  norm_num

/-- **The same with `BoxGdR` as typed**: once `BoxGdR` holds at some `K_A ≥ 0`, the pivot part of the
existential shape is met for free. -/
theorem shape_of_boxGdR {G : DRGeoP} {KA p' : ℝ} (hK : 0 ≤ KA) (hB : BoxGdR F γ (prPaper KA p')) :
    ∃ KA p' : ℝ, 0 ≤ KA ∧ BoxGdR F γ (prPaper KA p') ∧ ∃ zs ps : ZsO F γ,
      PivSafeW F γ cut G k (prPaper KA p') zs ps :=
  ⟨KA, p', hK, hB, fun _ _ _ _ _ _ _ => False, fun _ _ _ _ _ _ _ => True, pivSafeW_psTrue _ _⟩

end Cheap

/-! ## 3. The repaired pivot statement and completeness -/

section Repair
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (G : DRGeoP) (k : YConsts)

/-- **PIV-SAFE, manuscript form (PROPOSED repair of `PivSafeW`; MS (68), L6131–6145)**: at an unclassified
row and an endpoint component with NO free active site (a "radial-assigned" component), SOME candidate
core of the component (an earlier birth whose quantum interval meets an active site in it) is `G.safe`.
The intended witness is the live minimum-tag changed core; absorbed births are never forced. -/
def PivSafeE (pr : ClsPar) (zs ps : ZsO F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ x ∈ tagF (F := F) (γ := γ) ω τ, clsW F γ pr zs ps L ω j i t τ x.1 = none → ∀ s : Bool,
          (∀ y ∈ regW F γ pr ω j i τ x.2 s, ¬ FreeAt (recY F γ k (clsW F γ pr zs ps) L ω j i t τ) x.2 y) →
            ∃ b ∈ histF F γ L ω j i, CandIn x.2 (regW F γ pr ω j i τ x.2 s) b ∧
              G.safe (recY F γ k (clsW F γ pr zs ps) L ω j i t τ) x.2 b

variable {F γ cut G k}

/-- **The repair is weaker than `PivSafeW`** (the paper pivot is a candidate). -/
theorem pivSafeE_of_pivSafeW {pr : ClsPar} {zs ps : ZsO F γ} (hS : PivSafeW F γ cut G k pr zs ps) :
    PivSafeE F γ cut G k pr zs ps := by
  intro L ω j i t hf τ hτ hne x hx hn s hnf
  have hn' := hn
  change clsNW _ _ _ _ _ _ _ _ _ = none at hn'
  obtain ⟨-, -, -, hthin, -, -⟩ := clsNW_none_iff.mp hn'
  have hact : (act x.2).Nonempty := act_ne_of_not_thin (hthin x.2 (mem_rowsAt hx))
  rcases free_or_pivIn (c := recY F γ k (clsW F γ pr zs ps) L ω j i t τ) (endS_mem hact s)
    (mem_reg_self (cs := csW F γ ω j i τ) (KA := pr.KA) (tg := tgF F γ) _) with ⟨y, hy, hf'⟩ | ⟨b, hb⟩
  · exact absurd hf' (hnf y hy)
  · obtain ⟨hbH, hc, -⟩ := pivIn_spec hb
    rw [hist_recC] at hbH
    exact ⟨b, hbH, hc, hS L ω j i t hf τ hτ hne x hx hn s b hb⟩

/-- **Every candidate core of an unclassified row is box-admissible at `F3`** (the argument of
`QPCodex.pivBoxW_F3`, for any candidate instead of `pivIn`). -/
theorem boxOK_of_cand_F3 {P : DisorderLaw} {q : Par} {γ : ℝ} (hγ : (F3 P q).InRange γ)
    {cut : CutFam (F3 P q) γ} {pr : ClsPar} {zs ps : ZsO (F3 P q) γ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (F3 P q) γ ω L j).aIdx}
    (hf : CapFail (F3 P q) γ L ω j i t) {τ : CLEx L} (hτ : τ ∈ ltYCx (F3 P q) γ cut L ω j i t)
    {x : SInfo L × KRow} (hx : x ∈ tagF (F := F3 P q) (γ := γ) ω τ)
    (hn : clsW (F3 P q) γ pr zs ps L ω j i t τ x.1 = none) {R : Set ℤ} {b : PX.FH.BirthRec}
    (hc : CandIn x.2 R b) : QUBxRowsRef.BoxOK (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) b := by
  have h := QXFinal.legal_X P.densityBound hγ
  change clsNW _ _ _ _ _ _ _ _ _ = none at hn
  have hnr := (clsNW_none_iff.mp hn).1
  rcases QPCodex.tag_eq_root_or_windows_inside h hf.1 hτ hx with he | ⟨hlt, _⟩
  · exact (hnr ((rootInfo_ltYCx hτ).trans (congrArg some he.symm))).elim
  obtain ⟨hbk, y, hy, _, hyB⟩ := hc
  have ht := (tagged_spec hx).1
  apply QPCodex.boxOK_of_earlier_meeting hγ hf.1 (by omega)
  obtain ⟨p, hp, hx'⟩ := List.mem_flatMap.mp hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx'
  have hrow := rowsAll_every_of_legal h (QUTreeF3.s_le_F3 P q γ)
    L ω j i t hf (cut L ω j i t) τ hτ p hp r hr
  have hyI := (Finset.mem_filter.mp hy).2
  exact ⟨hyB.1.trans (hyI.2.trans hrow.2.2), hrow.2.1.trans (hyI.1.trans hyB.2)⟩

/-- **Completeness at `clsW` on `F3` from the repaired inputs**: `0 ≤ K_A`, BOX-IN-GUARD on the unit box
and `PivSafeE`. A free active site in the endpoint component is the witness when there is one; otherwise
the safe candidate core of `PivSafeE` is recorded (proved box-admissible), safe, and its box lies in the
component. `PivSafeW` and `PivBoxW` are not used. -/
theorem clsCompleteW_ofE {P : DisorderLaw} {q : Par} {γ : ℝ} (hγ : (F3 P q).InRange γ)
    {cut : CutFam (F3 P q) γ} {G : DRGeoP} {k : YConsts} {pr : ClsPar} {zs ps : ZsO (F3 P q) γ}
    (hKA : 0 ≤ pr.KA) (hG : BoxGdRU (F3 P q) γ pr) (hS : PivSafeE (F3 P q) γ cut G k pr zs ps) :
    ClsCompleteW (F3 P q) γ cut G k pr zs ps := by
  intro L ω j i t hf τ hτ hne x hx hg he s
  obtain ⟨-, hn⟩ := effF_clsW_none hg he
  have hn' := hn
  change clsNW _ _ _ _ _ _ _ _ _ = none at hn'
  obtain ⟨-, -, -, -, hpst, -⟩ := clsNW_none_iff.mp hn'
  by_cases hfree : ∃ y ∈ regW (F3 P q) γ pr ω j i τ x.2 s,
      FreeAt (recY (F3 P q) γ k (clsW (F3 P q) γ pr zs ps) L ω j i t τ) x.2 y
  · obtain ⟨y, hyR, hy⟩ := hfree
    exact ⟨.free y, hy, hyR⟩
  · obtain ⟨b, hbH, hc, hsafe⟩ :=
      hS L ω j i t hf τ hτ hne x hx hn s fun y hy hfy => hfree ⟨y, hy, hfy⟩
    have hbox := boxOK_of_cand_F3 hγ hf hτ hx hn hc
    obtain ⟨hk, y, hy, hyR, hq⟩ := hc
    refine ⟨.core b, ⟨mem_piv_recC.mpr ⟨hbH, hbox⟩, hk, ⟨y, hy, hq⟩, hsafe⟩, fun z hz => ?_⟩
    have hcs : b ∈ csW (F3 P q) γ ω j i τ := cand_mem_coresW hx (tagged_spec hx).2 hpst hbH hy hq
    exact gd_sub_reg hcs hyR (gd_of_inQ hKA hq) (hG L ω j i hf.1 b hbH z hz)

end Repair

end QPPiv9a

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPPiv9a
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open QPBXTCCert QPBXTCCertP QPBXTCCertYC QUY2Erase
  QPBXTCCls QPClsWin QPGeoFz
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (G : DRGeoP) (k : YConsts)
variable {F γ cut G k}

theorem boxOK_of_cand_F3g {P : DisorderLaw} {q : Par} {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    {cut : CutFam (F3g Crec P q) γ} {pr : ClsPar} {zs ps : ZsO (F3g Crec P q) γ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {τ : CLEx L} (hτ : τ ∈ ltYCx (F3g Crec P q) γ cut L ω j i t)
    {x : SInfo L × KRow} (hx : x ∈ tagF (F := (F3g Crec) P q) (γ := γ) ω τ)
    (hn : clsW (F3g Crec P q) γ pr zs ps L ω j i t τ x.1 = none) {R : Set ℤ} {b : PX.FH.BirthRec}
    (hc : CandIn x.2 R b) : QUBxRowsRef.BoxOK (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) b := by
  have h := QXFinal.legal_X P.densityBound hγ
  change clsNW _ _ _ _ _ _ _ _ _ = none at hn
  have hnr := (clsNW_none_iff.mp hn).1
  rcases QPCodex.tag_eq_root_or_windows_inside h hf.1 hτ hx with he | ⟨hlt, _⟩
  · exact (hnr ((rootInfo_ltYCx hτ).trans (congrArg some he.symm))).elim
  obtain ⟨hbk, y, hy, _, hyB⟩ := hc
  have ht := (tagged_spec hx).1
  apply QPCodex.boxOK_of_earlier_meetingg hγ hf.1 (by omega)
  obtain ⟨p, hp, hx'⟩ := List.mem_flatMap.mp hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx'
  have hrow := rowsAll_every_of_legal h (QUTreeF3.s_le_F3g (Crec := Crec) P q γ)
    L ω j i t hf (cut L ω j i t) τ hτ p hp r hr
  have hyI := (Finset.mem_filter.mp hy).2
  exact ⟨hyB.1.trans (hyI.2.trans hrow.2.2), hrow.2.1.trans (hyI.1.trans hyB.2)⟩

theorem clsCompleteW_ofEg {P : DisorderLaw} {q : Par} {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    {cut : CutFam (F3g Crec P q) γ} {G : DRGeoP} {k : YConsts} {pr : ClsPar} {zs ps : ZsO (F3g Crec P q) γ}
    (hKA : 0 ≤ pr.KA) (hG : BoxGdRU (F3g Crec P q) γ pr) (hS : PivSafeE (F3g Crec P q) γ cut G k pr zs ps) :
    ClsCompleteW (F3g Crec P q) γ cut G k pr zs ps := by
  intro L ω j i t hf τ hτ hne x hx hg he s
  obtain ⟨-, hn⟩ := effF_clsW_none hg he
  have hn' := hn
  change clsNW _ _ _ _ _ _ _ _ _ = none at hn'
  obtain ⟨-, -, -, -, hpst, -⟩ := clsNW_none_iff.mp hn'
  by_cases hfree : ∃ y ∈ regW (F3g Crec P q) γ pr ω j i τ x.2 s,
      FreeAt (recY (F3g Crec P q) γ k (clsW (F3g Crec P q) γ pr zs ps) L ω j i t τ) x.2 y
  · obtain ⟨y, hyR, hy⟩ := hfree
    exact ⟨.free y, hy, hyR⟩
  · obtain ⟨b, hbH, hc, hsafe⟩ :=
      hS L ω j i t hf τ hτ hne x hx hn s fun y hy hfy => hfree ⟨y, hy, hfy⟩
    have hbox := boxOK_of_cand_F3g hγ hf hτ hx hn hc
    obtain ⟨hk, y, hy, hyR, hq⟩ := hc
    refine ⟨.core b, ⟨mem_piv_recC.mpr ⟨hbH, hbox⟩, hk, ⟨y, hy, hq⟩, hsafe⟩, fun z hz => ?_⟩
    have hcs : b ∈ csW (F3g Crec P q) γ ω j i τ := cand_mem_coresW hx (tagged_spec hx).2 hpst hbH hy hq
    exact gd_sub_reg hcs hyR (gd_of_inQ hKA hq) (hG L ω j i hf.1 b hbH z hz)

end QPPiv9a
