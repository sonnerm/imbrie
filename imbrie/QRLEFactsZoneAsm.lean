import imbrie.QRLEFactsZoneAsmRun
import imbrie.QRLEFactsBox
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPBXTCCertP
import imbrie.QPT2CatDef
import imbrie.QRM11L
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1WRun

/-! # QRLEFactsZoneAsm · `HLFZoneStmt` from the ZONE leaves

`hlfZone_of`: the zone statement from `ZoneArith`, the per-clock metadata `HLFZoneMetaStmt`, (J5) through the
pass `HLFZoneJ5PassStmt`, GUARD, GUARDLEFT and the guard lengths. The proof is the induction `zj_run` along
`rS = runD = FC.wRunC` (zones `zoneR b j` before the pass, `zoneM b j` after it, value box `KmR b j`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS QPRun QPT1Def

namespace QRLE
open QPBXTCCertP QPT2Cat QRM11L I1OpRun I1OpStep I1WRun

/-! ## 1. The balls -/

section Balls
variable {F : RuleFam} {γ : ℝ} {L : ℕ} {Da Cw Dr : ℕ → ℕ}

theorem rKm_le (F : RuleFam) (γ : ℝ) (b : PX.FH.BirthRec) (j : ℕ) : rKm F γ b j ≤ rK F γ b j := by
  unfold rKm; omega

theorem zoneM_sub_zoneR (ha : ZoneArith F γ Da Cw Dr) (b : PX.FH.BirthRec) {j : ℕ} (hj : j ≤ b.k) :
    zoneM F γ L b j ⊆ zoneR F γ L b j :=
  ballS_mono b.S (by have := (ha b).1 j hj; omega)

theorem kmR_sub_zoneM (b : PX.FH.BirthRec) (j : ℕ) : KmR F γ L b j ⊆ zoneM F γ L b j := by
  intro i hi
  simp only [KmR, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact ballS_mono b.S (Nat.le_add_right _ _) (hi.2.2 j le_rfl)

theorem zone_reach (ha : ZoneArith F γ Da Cw Dr) {b : PX.FH.BirthRec} (hh : 0 ≤ b.S.hi) {j : ℕ}
    (hj : j ≤ b.k) : ∀ y ∈ zoneM F γ L b j, ∀ z : Fin L,
      z.val ≤ y.val + 2 * (Da j + Cw j + Dr j + 2) → y.val ≤ z.val + 2 * (Da j + Cw j + Dr j + 2) →
        z ∈ zoneR F γ L b j := by
  intro y hy z h1 h2
  have hz : z ∈ ballS L b.S (rKm F γ b j + QUGSep.gk F.par j + 2 * (Da j + Cw j + Dr j + 2)) :=
    ballS_grow b.S hh hy (by omega) (by omega)
  refine ballS_mono b.S ?_ hz
  have := (ha b).1 j hj
  omega

/-- A site of a ball of radius at most `rKm j` lies in the pass box `Km j`. -/
theorem mem_kmR_of (ha : ZoneArith F γ Da Cw Dr) {b : PX.FH.BirthRec} {j : ℕ} (hj : j ≤ b.k) {y : Fin L}
    {r : ℕ} (hy : y ∈ ballS L b.S r) (hr : r ≤ rKm F γ b j) : y ∈ KmR F γ L b j := by
  simp only [KmR, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hj, fun m hm => ballS_mono b.S ?_ hy, fun m hm => ballS_mono b.S ?_ hy⟩
  · have := (ha b).2.2.1 m j hm hj
    have h2 := rKm_le F γ b m
    omega
  · have := (ha b).2.2.1 m j hm hj
    omega

theorem zone_next (ha : ZoneArith F γ Da Cw Dr) {b : PX.FH.BirthRec} (hh : 0 ≤ b.S.hi) {j : ℕ}
    (hj : j < b.k) {H : I1Hist.Hist}
    (hlen : ∀ q ∈ birthsAt H j, q.2.2.len ≤ QUGSep.gk F.par j) :
    zoneR F γ L b (j + 1) ⊆ QUSv.zoneStep (KmR F γ L b j) (birthsAt H j) := by
  have hA2 := (ha b).2.1 j hj
  refine QUSv.box_sub_zoneStep (g := QUGSep.gk F.par j) ?_ ?_
    (fun τ => hlen _ (List.get_mem _ _))
  · intro y hy
    exact mem_kmR_of ha hj.le hy (by omega)
  · intro x hx y h1 h2
    have hz : y ∈ ballS L b.S (rK F γ b (j + 1) + QUGSep.gk F.par (j + 1) + 2 * QUGSep.gk F.par j) :=
      ballS_grow b.S hh hx (by omega) (by omega)
    exact mem_kmR_of ha hj.le hz (by omega)

/-- A cell meeting `K j` lies in the zone before the pass of clock `j`. -/
theorem cell_in_zone (ha : ZoneArith F γ Da Cw Dr) {b : PX.FH.BirthRec} (hh : 0 ≤ b.S.hi) {j : ℕ}
    {Pt : Partition L} {cl : Fin Pt.n} (hcell : ∀ y ∈ Pt.cell cl, ∀ z ∈ Pt.cell cl, z.val ≤ y.val + Cw j)
    (hne : (Pt.cell cl ∩ KR F γ L b j).Nonempty) : Pt.cell cl ⊆ zoneR F γ L b j := by
  obtain ⟨y, hy⟩ := hne
  rw [Finset.mem_inter] at hy
  have hyK := hy.2
  simp only [KR, Finset.mem_filter, Finset.mem_univ, true_and] at hyK
  have hyb := hyK.2.1 j le_rfl
  intro z hz
  have h1 := hcell y hy.1 z hz
  have h2 := hcell z hz y hy.1
  have h3 := (ha b).2.2.2 j
  exact ballS_grow b.S hh hyb (d := QUGSep.gk F.par j) (by omega) (by omega)

end Balls

/-! ## 2. The induction with the run, intermediate state and register named -/

section Abstract
variable {L : ℕ} (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- `zj_run` with the states `x k = wRunC`, `z k = wPassC (x k)` and the registers `rg k` named. -/
theorem zj_run' (hH0 : I1WHerm.HermSt Y0.st) (hb0 : QUZ.BareF Y0.st) (x : ℕ → WSt L) (z : ℕ → GState L)
    (rg : ℕ → PP.Reg) (hx : x = FC.wRunC par W D ω o Y0 F0 H)
    (hz : ∀ k, z k = FC.wPassC par W (x k)) (hrg : rg = QUExt.regC par W D ω o Y0 F0 H)
    (R M V : ℕ → Finset (Fin L)) (N : ℕ)
    (h0 : ZJ (R 0) (x 0))
    (hMR : ∀ k ≤ N, M k ⊆ R k) (hVM : ∀ k < N, V k ⊆ M k)
    (hpass : ∀ k ≤ N, ZJ (R k) (x k) →
      ∃ Oh, QRLE.PassS W.P (x k).Y.st (I1WTRun.compPrimT par W.P (x k).F (x k).gt (x k).Y.st)
        (R k) (M k) Oh)
    (hj5 : ∀ k < N, ZJ (R k) (x k) → QUZ.J5Z (M k) (z k).st)
    (hgs : ∀ k < N, QUSv.GuardSepZ W.P (z k) (birthsAt H k) (V k))
    (hcell : ∀ k < N, ∀ τ : TIx L (birthsAt H k),
      (sPart L (rg k)).cell (sCell (rg k) (birthsAt H k) τ) = clip L (I1VCompose.tS τ))
    (hR : ∀ k < N, I1TStep.ClockH (x k).F (birthsAt H k))
    (hco : ∀ k < N, ∀ c0, ∃ c', (z k).st.part.cell c0 ⊆ (sPart L (rg k)).cell c')
    (hgc : ∀ k < N, ∀ Pc ∈ (rg k).cores, (clip L Pc.iv).Nonempty →
      ∃ c', clip L Pc.guard ⊆ (sPart L (rg k)).cell c')
    (hk3 : ∀ k < N, ∀ Pc ∈ (rg k).cores, Pc.iv.Sub Pc.guard)
    (hg4 : ∀ k < N, ∀ τ : TIx L (birthsAt H k), clip L (I1VCompose.tS τ) ⊆ V k →
      ∀ q, AsgPend W.P (z k) (tC τ) q → (z k).st.part.phys ((z k).st.pend.entry q).base ⊆ clip L (tB τ))
    (hnext : ∀ k < N, R (k + 1) ⊆ QUSv.zoneStep (V k) (birthsAt H k)) :
    (∀ k ≤ N, ZJ (R k) (x k)) ∧ ∀ k ≤ N, QUSv.ZInv (M k) (z k).st := by
  subst hx
  have hz' : z = fun k => FC.wPassC par W (FC.wRunC par W D ω o Y0 F0 H k) := funext hz
  subst hz'
  subst hrg
  exact zj_run par W D ω o Y0 F0 H hH0 hb0 R M V N h0 hMR hVM hpass hj5 hgs hcell hR hco hgc hk3 hg4 hnext

end Abstract

/-! ## 3. The assembly -/

section Asm
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ) (e : CD.Key)
  (n : ℕ) (c : T2Class)

theorem hlfZone_of (Da Cw Dr : ℕ → ℕ) (ha : ZoneArith F γ Da Cw Dr)
    (hm : HLFZoneMetaStmt T F γ G C dstar L e n c Da Cw Dr)
    (hj : HLFZoneJ5PassStmt T F γ G C dstar L e n c) (hg : HLFGuardStmt T F γ G C dstar L e n c)
    (hleft : HLFGuardLeftStmt T F γ G C dstar L e n c)
    (hlen : HLFGuardLenAllStmt T F γ G C dstar L e n c) : HLFZoneStmt T F γ G C dstar L e n c := by
  intro P hP v bv hcore b hb hlt hsub ω
  have hm' := hm P hP v bv hcore b hb hlt hsub ω
  have hj' := hj P hP v bv hcore b hb hlt hsub ω
  have hg' := hg P hP v bv hcore b hb hlt hsub ω
  have hh : 0 ≤ b.S.hi := hleft P hP v bv hcore b hb hlt hsub
  have hl := hlen P hP v bv hcore b hb hlt hsub
  have hS : PX.GF.StartS (startD T F γ L e c ω) := QUSup.startS_fstartY_any _ _ _ _ _ _ _
  have hrS : ∀ k, rS T F γ L e c ω k = FC.wRunC T.fp (WT F T.fp γ ω) (F.D L) ω 0 (startD T F γ L e c ω)
      I1Geom.reg0 c.hist k := fun k => run_mSide T F γ L e c ω k
  have hb0 := bareF_of_startS hS
  have hbareR : ∀ k, QUZ.BareF (rS T F γ L e c ω k).Y.st := fun k => by
    rw [hrS k]
    exact (QUZ.bareF_wRunC T.fp (WT F T.fp γ ω) (F.D L) ω 0 (startD T F γ L e c ω) I1Geom.reg0 c.hist
      hb0 k).1
  have h0 : ZJ (zoneR F γ L b 0) (rS T F γ L e c ω 0) := by
    rw [hrS 0]
    exact zj_start (x := FC.wRunC T.fp (WT F T.fp γ ω) (F.D L) ω 0 (startD T F γ L e c ω) I1Geom.reg0
      c.hist 0) ⟨hS.s, hS.FA, hS.herm, hS.notab⟩ rfl _
  have hmk : ∀ j ≤ b.k, ZJ (zoneR F γ L b j) (rS T F γ L e c ω j) →
      ∃ Oh, QRLE.PassS (WT F T.fp γ ω).P (rS T F γ L e c ω j).Y.st
        (I1WTRun.compPrimT T.fp (WT F T.fp γ ω).P (rS T F γ L e c ω j).F (rS T F γ L e c ω j).gt
          (rS T F γ L e c ω j).Y.st) (zoneR F γ L b j) (zoneM F γ L b j) Oh := by
    intro j hj hzj
    obtain ⟨hbk, hpos, htab, hd, hcell, hrec, -⟩ := hm' j hj
    exact passS_of_meta T.fp (WT F T.fp γ ω) hzj (hbareR j) hbk hpos htab (zoneM_sub_zoneR ha b hj) hd hcell
      hrec (by omega) (zone_reach ha hh hj)
  obtain ⟨hrun, hpz⟩ := zj_run' T.fp (WT F T.fp γ ω) (F.D L) ω 0 (startD T F γ L e c ω) I1Geom.reg0 c.hist
    hS.herm hb0 (rS T F γ L e c ω) (zS T F γ L e c ω) (regN T.fp 0 c.hist (mSide T F γ L e c ω))
    (funext hrS) (fun k => rfl)
    (funext fun k => by
      show regN T.fp 0 c.hist (mSide T F γ L e c ω) k = _
      unfold regN
      rw [run_mSide]
      rfl)
    (zoneR F γ L b) (zoneM F γ L b) (KmR F γ L b) b.k h0
    (fun k hk => zoneM_sub_zoneR ha b hk) (fun k _ => kmR_sub_zoneM b k) hmk
    (fun k hk hzj => hj' k hk.le hzj)
    (fun k hk => hg' k hk.le)
    (fun k hk => (hm' k hk.le).2.2.2.2.2.2.2.1)
    (fun k hk => (hm' k hk.le).2.2.2.2.2.2.1)
    (fun k hk => (hm' k hk.le).2.2.2.2.2.2.2.2.2.1)
    (fun k hk => (hm' k hk.le).2.2.2.2.2.2.2.2.2.2.1)
    (fun k hk => (hm' k hk.le).2.2.2.2.2.2.2.2.2.2.2)
    (fun k hk => (hm' k hk.le).2.2.2.2.2.2.2.2.1)
    (fun k hk => zone_next ha hh hk (hl k hk.le))
  refine ⟨zoneR F γ L b, zoneM F γ L b, fun j hjk => ?_⟩
  have hcw := (hm' j hjk).2.2.2.2.1
  exact ⟨(hrun j hjk).z, (kmR_sub_zoneM b j).trans (zoneM_sub_zoneR ha b hjk),
    fun cl => ((hrun j hjk).f.fa cl).1, fun cl => ((hrun j hjk).f.fa cl).2,
    fun cl hne => cell_in_zone ha hh (hcw cl) hne, hpz j hjk, kmR_sub_zoneM b j⟩

end Asm

end QRLE
