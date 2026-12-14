import imbrie.QRLEFacts
import imbrie.QRGLHom
import imbrie.QRGLSclOri
import imbrie.QRLECons
import imbrie.QRLEOps
import imbrie.QRS5Bridge
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPBXTCCertP
import imbrie.QPT2CatCode
import imbrie.QPBXTCStopRule
import imbrie.I1RLDefs
import imbrie.QRM11L
import imbrie.QLRun
import imbrie.I1OpRun

/-! # QRLEFactsAsm · `HomLocFacts` from the per-fact statements (proved), the boundary, the consumers

Log: `imbrie/QR_HLF_log.md` §3. New file; no existing file edited.

* the boxes: `kmR_sub_kR`, `kR_succ_sub`, `kR0_sub_zbox`, `clip_sub_ballS`, `clip_sub_kmR`;
* the boundary: `sampAgree_of_agreeRd` (`0 < L`, start box inside `zbox b`: `AgreeRd` gives `SampAgree`);
* the fields proved outright: `sameVal_mSide`, `orc_mSide` (own rotations are equal where the birth
  matrices are, `QPGLoc.birthOp_eq`), `asgIn_of_guard` (`AsgIn b` from `GuardSepZ` at clock `b.k`; at
  `clip b.B = ∅` from `pendOri`);
* **`homLocFacts_of_facts`** (`0 < L`), **`allRec_homLocFacts`** (`L = 0` vacuous: `ord_empty_L0`),
  **`allRec_birthLocHomR_of_facts`**, **`allRec_birthLocOwnR_of_facts`**. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def

namespace QRLE
open QPBXTCCertP QPT2Cat QPBXTCStop I1RLDefs QRM11L QLRun I1OpRun

/-! ## 1. The boxes -/

section Boxes
variable {F : RuleFam} {γ : ℝ} {L : ℕ}

theorem kmR_sub_kR (b : PX.FH.BirthRec) (j : ℕ) : KmR F γ L b j ⊆ KR F γ L b j := by
  intro i hi
  simp only [KmR, KR, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨hi.1, hi.2.1, fun m hm => hi.2.2 m hm.le⟩

theorem kR_succ_sub (b : PX.FH.BirthRec) (j : ℕ) : KR F γ L b (j + 1) ⊆ KmR F γ L b j := by
  intro i hi
  simp only [KmR, KR, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨by omega, fun m hm => hi.2.1 m (by omega), fun m hm => hi.2.2 m (by omega)⟩

theorem kR0_sub_zbox (b : PX.FH.BirthRec) : KR F γ L b 0 ⊆ zbox F γ L b := by
  intro i hi
  simp only [KR, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have h := hi.2.1 0 le_rfl
  simp only [ballS, Finset.mem_filter, Finset.mem_univ, true_and] at h
  simp only [zbox, Finset.mem_filter, Finset.mem_univ, true_and]
  exact h

/-- Every box about `S` holds the sites of `S` in `Λ`. -/
theorem clip_sub_ballS (S : PP.Iv) (r : ℕ) : clip L S ⊆ ballS L S r := by
  intro i hi
  rw [mem_clip] at hi
  have hS := S.le
  have hiL := i.isLt
  simp only [ballS, Finset.mem_filter, Finset.mem_univ, true_and, boxOf, absIv,
    Birth.Geometry.Ival.clip, Birth.Geometry.Ival.pad, Birth.Geometry.Ival.ofEnds,
    Birth.Geometry.Ival.sites, Birth.Geometry.Ival.hi, Finset.mem_Icc]
  omega

theorem clip_sub_kmR (b : PX.FH.BirthRec) : clip L b.S ⊆ KmR F γ L b b.k := by
  intro i hi
  simp only [KmR, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨le_rfl, fun m _ => clip_sub_ballS _ _ hi, fun m _ => clip_sub_ballS _ _ hi⟩

end Boxes

/-! ## 2. The boundary: the start difference source -/

/-- **`AgreeRd` gives `SampAgree` at a start box inside `zbox b`** (`0 < L`: the box contains site `0` only if
`0 ∈ bbox b`, and then `AgreeRd` carries `J_{−1}`). -/
theorem sampAgree_of_agreeRd {F : RuleFam} {γ : ℝ} {L : ℕ} (hL : 0 < L) {b : PX.FH.BirthRec}
    {K0 : Finset (Fin L)} (hK : K0 ⊆ zbox F γ L b) {ω ω' : Disorder} (h : AgreeRd F γ L b ω ω') :
    QULcIso.SampAgree K0 0 ω ω' := by
  refine ⟨fun i hi => ?_, fun h0 => ?_⟩
  · have hz := hK hi
    simp only [zbox, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨h1, h2, h3⟩ := h.1 _ hz
    simp only [field, transverse, bond, zero_add]
    exact ⟨h1, h2, h3⟩
  · have hz := hK (h0 ⟨0, hL⟩ rfl)
    simp only [zbox, Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_zero] at hz
    simpa [bond] using h.2 hz

/-! ## 3. The fields proved outright -/

section Fields
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {c : T2Class}

theorem sameVal_mSide (ω ω' : Disorder) :
    QLShell.SameVal (WT F T.fp γ ω).P (WT F T.fp γ ω').P := ⟨rfl, rfl, rfl, rfl⟩

/-- **The own rotations agree** at a birth whose guard lies in `Km` and whose items are assigned inside it on
both sides, when the two intermediate states agree on `Km`. -/
theorem orc_mSide {Km : Finset (Fin L)} {ω ω' : Disorder} {j : ℕ}
    (hY : LocEq Km (zS T F γ L e c ω j) (zS T F γ L e c ω' j)) {q : PP.Iv × PP.Iv × PP.Iv}
    (hA : QPGLoc.AsgIn (WT F T.fp γ ω).P Km (zS T F γ L e c ω j) q.1 q.2.1)
    (hA' : QPGLoc.AsgIn (WT F T.fp γ ω').P Km (zS T F γ L e c ω' j) q.1 q.2.1) :
    (mSide T F γ L e c ω).R j q (zS T F γ L e c ω j) = (mSide T F γ L e c ω').R j q (zS T F γ L e c ω' j) := by
  obtain ⟨el, hv⟩ := hY
  have hb := QPGLoc.birthOp_eq (P := (WT F T.fp γ ω).P) (P' := (WT F T.fp γ ω').P) el hv
    (QPGLoc.b_eq_of rfl el.k_eq) hA hA'
  show I1OpStep.sRot (WT F T.fp γ ω).P (F.D L) (zS T F γ L e c ω j) q.1 q.2.1 =
    I1OpStep.sRot (WT F T.fp γ ω').P (F.D L) (zS T F γ L e c ω' j) q.1 q.2.1
  unfold I1OpStep.sRot
  rw [hb]

/-- A birth of the history is a birth of its clock. -/
theorem mem_birthsAt_self {H : I1Hist.Hist} {b : PX.FH.BirthRec} (hb : b ∈ H) :
    (b.C, b.B, b.S) ∈ birthsAt H b.k := by
  unfold birthsAt
  exact List.mem_map.2 ⟨b, List.mem_filter.2 ⟨hb, by simp⟩, rfl⟩

/-- **The items of `b` lie in the last pass box**: from `GuardSepZ` at clock `b.k` (guard inside the box), or,
when `b`'s block misses `Λ`, from `pendOri` (no atom is assigned; an assigned pending record has an empty
origin interval, so its operator is `0`). -/
theorem asgIn_of_guard {ω : Disorder} {b : PX.FH.BirthRec} (hb : b ∈ c.hist) (hCB : b.C.Sub b.B)
    {V : Finset (Fin L)} (hSV : clip L b.S ⊆ V)
    (hg : QUSv.GuardSepZ (WT F T.fp γ ω).P (zS T F γ L e c ω b.k) (birthsAt c.hist b.k) V) :
    QPGLoc.AsgIn (WT F T.fp γ ω).P V (zD T F γ L e c ω b.k) b.C b.B := by
  rw [← zst_mSide]
  by_cases hB : (clip L b.B).Nonempty
  · exact QPRLV2.AsgIn.mono (hg.asg _ (mem_birthsAt_self hb) hB hSV) hSV
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    refine ⟨fun j hj => ?_, fun q hq h0 => ?_⟩
    · exfalso
      unfold AsgAtom at hj
      split at hj
      · rw [hB, Finset.inter_empty] at hj
        exact Finset.not_nonempty_empty hj
      · obtain ⟨_, _, hc⟩ := hj
        rw [hB, Finset.inter_empty] at hc
        exact Finset.not_nonempty_empty hc
    · exfalso
      have hI := hq.2.2
      have hC : clip L b.C = ∅ := Finset.subset_empty.1 (hB ▸ QUP4.clip_mono hCB)
      rw [hC] at hI
      have key : ∀ (Z : GState L), Z = zD T F γ L e c ω b.k → ∀ q : Z.st.pend.idx,
          (Z.st.pend.entry q).op ≠ 0 → (Z.ori q).I.Nonempty := by
        intro Z hZ
        subst hZ
        exact QRGLScl.pendOri T F γ L e c ω b.k
      obtain ⟨z, hz⟩ := key _ (zst_mSide T F γ L e c ω b.k) q h0
      exact Finset.notMem_empty z (hI hz)

end Fields

/-! ## 4. ROT is derived (ZONE + GUARD, `QRS5.rotSupp_own_zone`) -/

section Rot
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {L : ℕ} {e : CD.Key}
  {n : ℕ} {c : T2Class}

/-- **ROT from ZONE and GUARD**: the own rotations have the supports `RotSupp` (zone form of `rotSupp_own`). -/
theorem hlfRot_of (hz : HLFZoneStmt T F γ G C dstar L e n c) (hg : HLFGuardStmt T F γ G C dstar L e n c) :
    HLFRotStmt T F γ G C dstar L e n c := by
  intro P hP v bv hbv b hb hbt hbb ω j hj
  obtain ⟨Zr, Zq, h⟩ := hz P hP v bv hbv b hb hbt hbb ω
  obtain ⟨-, -, -, -, -, z2, k2⟩ := h j hj
  exact QRS5.rotSupp_own_zone (WT F T.fp γ ω).P (F.D L) z2 k2 (hg P hP v bv hbv b hb hbt hbb ω j hj) j

/-- **The bundle without ROT.** -/
theorem hlfFacts_of (hz : HLFZoneStmt T F γ G C dstar L e n c) (hc : HLFClosStmt T F γ G C dstar L e n c)
    (hn : HLFNearStmt T F γ G C dstar L e n c) (hi : HLFInterStmt T F γ G C dstar L e n c)
    (hg : HLFGuardStmt T F γ G C dstar L e n c) (hr : HLFRegStmt T F γ G C dstar L e n c)
    (hh : HLFHermStmt T F γ G C dstar L e n c) (hs : HLFSplitStmt T F γ G C dstar L e n c)
    (hb : HLFBoxStmt T F γ G C dstar L e n c) (hq : HLFRqStmt T F γ G C dstar L e n c)
    (hd : HLFRadStmt T F γ G C dstar L e n c) (ha : HLFA0Stmt T F γ G C dstar L e n c) :
    HLFFacts T F γ G C dstar L e n c :=
  ⟨hz, hc, hn, hi, hg, hr, hh, hs, hlfRot_of hz hg, hb, hq, hd, ha⟩

end Rot

/-! ## 5. The assembly -/

section Asm
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {L : ℕ} {e : CD.Key}
  {n : ℕ} {c : T2Class}

/-- **`HomLocFacts` from the thirteen per-fact statements** (`0 < L`). -/
theorem homLocFacts_of_facts (hL : 0 < L) (h : HLFFacts T F γ G C dstar L e n c) :
    HomLocFacts T F γ G C dstar L e n c := by
  intro P hP v bv hbv b hb hbt hbb ω ω' hω
  have hZ := h.zone P hP v bv hbv b hb hbt hbb
  obtain ⟨Zr, Zq, hz⟩ := hZ ω
  obtain ⟨Zr', Zq', hz'⟩ := hZ ω'
  have hcl := h.clos P hP v bv hbv b hb hbt hbb
  have hne := h.near P hP v bv hbv b hb hbt hbb
  have hin := h.inter P hP v bv hbv b hb hbt hbb
  have hgu := h.guard P hP v bv hbv b hb hbt hbb
  have hre := h.reg P hP v bv hbv b hb hbt hbb
  have hhe := h.herm P hP v bv hbv b hb hbt hbb
  have hsp := h.split P hP v bv hbv b hb hbt hbb
  have hro := h.rot P hP v bv hbv b hb hbt hbb
  have hbo := h.box P hP v bv hbv b hb hbt hbb
  have hrq := h.rq P hP v bv hbv b hb hbt hbb ω ω' hω
  have hra := h.rad P hP v bv hbv b hb hbt hbb ω ω' hω
  have ha0 := h.a0 P hP v bv hbv b hb hbt hbb
  refine ⟨KR F γ L b, KmR F γ L b, Zr, Zr', Zq, Zq', b.k + 1, Nat.lt_succ_self _, ?_,
    asgIn_of_guard hb (ha0 b hb).1 (clip_sub_kmR b) (hgu ω b.k le_rfl),
    asgIn_of_guard hb (ha0 b hb).1 (clip_sub_kmR b) (hgu ω' b.k le_rfl)⟩
  refine ⟨wRel_mSide T F γ L e c ω ω', fltLoc_id, ha0, kmR_sub_kR b, kR_succ_sub b,
    start_mSide e c (sampAgree_of_agreeRd hL (kR0_sub_zbox b) hω), fun j hj => ?_⟩
  have hjk : j ≤ b.k := Nat.lt_succ_iff.1 hj
  obtain ⟨z1, k1, g1, g2, g3, z2, k2⟩ := hz j hjk
  obtain ⟨z1', k1', g1', g2', g3', z2', k2'⟩ := hz' j hjk
  exact
    { vz := ⟨sameVal_mSide ω ω', z1, z1', k1, k1', hcl ω j hjk, hcl ω' j hjk, hrq j hjk⟩
      near := hne ω j hjk
      near' := hne ω' j hjk
      prim := ⟨g1, g2, g3, hhe ω j hjk, (hre ω j hjk).1, hsp ω j hjk⟩
      prim' := ⟨g1', g2', g3', hhe ω' j hjk, (hre ω' j hjk).1, hsp ω' j hjk⟩
      inter := hin ω j hjk
      inter' := hin ω' j hjk
      step := ⟨z2, z2', k2, k2', hgu ω j hjk, hgu ω' j hjk, (hre ω j hjk).2, (hre ω j hjk).2, hbo j hjk⟩
      rot := hro ω j hjk
      rot' := hro ω' j hjk
      orc := fun hY q hq hBn _ hS => orc_mSide hY
        (QPRLV2.AsgIn.mono ((hgu ω j hjk).asg q hq hBn hS) hS)
        (QPRLV2.AsgIn.mono ((hgu ω' j hjk).asg q hq hBn hS) hS)
      mode := fun _ _ _ => Or.inl rfl
      radius := hra j hjk }

/-- **At every record class** (`L = 0` vacuous: no ordinary record, `QULcL0.ord_empty_L0`). -/
theorem allRec_homLocFacts {cut : CutFam F γ}
    (h : AllRec F γ cut fun L e n c => HLFFacts T F γ G C dstar L e n c) :
    AllRec F γ cut fun L e n c => HomLocFacts T F γ G C dstar L e n c := by
  intro L ω j i t hcap pv τ hτ hne keep
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ((QULcL0.ord_empty_L0 _).false i).elim
  · exact homLocFacts_of_facts hL (h L ω j i t hcap pv τ hτ hne keep)

/-- **`BirthLocHomR` at every record class** from the per-fact statements. -/
theorem allRec_birthLocHomR_of_facts {cut : CutFam F γ}
    (h : AllRec F γ cut fun L e n c => HLFFacts T F γ G C dstar L e n c) :
    AllRec F γ cut fun L e n c => QRGLHom.BirthLocHomR T F γ G C dstar L e n c :=
  fun L ω j i t hcap pv τ hτ hne keep =>
    birthLocHomR_of_facts (allRec_homLocFacts h L ω j i t hcap pv τ hτ hne keep)

/-- **`BirthLocOwnR` at every record class** from the per-fact statements. -/
theorem allRec_birthLocOwnR_of_facts {cut : CutFam F γ}
    (h : AllRec F γ cut fun L e n c => HLFFacts T F γ G C dstar L e n c) :
    AllRec F γ cut fun L e n c => BirthLocOwnR T F γ G C dstar L e n c :=
  allRec_birthLocOwnR_of_homR (allRec_birthLocHomR_of_facts h)

end Asm

end QRLE
