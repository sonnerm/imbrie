import imbrie.QAReadZone
import imbrie.QRLEFactsRadPf

/-!
# Comparison of Type I birth matrices

Apply the locality engine at a record of a restricted row. No plan,
Type II ownership, or second row is needed. The final theorem combines
this comparison with the full radial dilation of the run.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.RS PX.RP QRLE QAReadZone

namespace QAReadCompare

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {b : FH.BirthRec}

local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1

section Comparison
variable (h : QAReadBase.ReadAt Crec P γ L e n r b)
include h

theorem radius {ω ω' : Disorder} (hag : QRM11L.AgreeRd F₀ γ L b ω ω') :
    ∀ j ≤ b.k, ∀ q : PP.Iv × PP.Iv × PP.Iv, q ∈ I1OpRun.birthsAt ((QALocalBirth.cls r.1)).hist j → (clip L q.2.1 ∩ KR F₀ γ L b (j + 1)).Nonempty →
      rad ω (I1WRun.boxS (F₀).bp (QPT1Def.WT F₀ p₀ γ ω).P 0 L (zS T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j).st.k q.2.2) =
        rad ω' (I1WRun.boxS (F₀).bp (QPT1Def.WT F₀ p₀ γ ω').P 0 L (zS T₀ F₀ γ L e (QALocalBirth.cls r.1) ω' j).st.k q.2.2) := by
  intro j hj q hq hne
  let F := F₀
  have hpad := padArith_F3g (Crec := Crec) P QUConst.qStar γ
  obtain ⟨β, hβ, hβk, rfl⟩ := I1TAdm.mem_birthsAt.mp hq
  have hA0 := nested h β hβ
  have hh := h.left
  have hGL := lengths h j hj _ hq
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hpc, hpK⟩ := Finset.mem_inter.mp hp
  rw [mem_clip] at hpc
  simp only [KR, Finset.mem_filter, Finset.mem_univ, true_and] at hpK
  obtain ⟨hjk, hpK, -⟩ := hpK
  have hpb := hpK (j + 1) le_rfl
  have hjb : j < b.k := by omega
  have hPA := hpad j b.k hjb
  have hBsub := hA0.2
  simp only [PP.Iv.Sub] at hBsub
  simp only [PP.Iv.len] at hGL
  dsimp only at hGL hpc
  have hpb' : (p : ℤ) ∈ (boxOf 0 L b.S (padB F γ (b.k + 1) - (padB F γ (j + 1) + QUGSep.gk F.par j))).sites := by
    have := hpb
    simp only [ballS, Finset.mem_filter, Finset.mem_univ, true_and, rK, Nat.sub_sub] at this
    exact this
  obtain ⟨hsub1, hl1⟩ := box_arith (L := L) hh (Int.natCast_nonneg _) (by exact_mod_cast p.isLt) hBsub hpc
    hGL hPA hpb'
  rw [zS_k, zS_k]
  show rad ω (boxOf 0 L β.S (padB F γ (j + 1))) = rad ω' (boxOf 0 L β.S (padB F γ (j + 1)))
  have hbb : QUBxRowsRef.bbox F γ L b.k b.S = (boxOf 0 L b.S (padB F γ (b.k + 1))).sites := rfl
  unfold rad
  refine radius_congr_of_agreeOn (agreeOn_of (B := QUBxRowsRef.bbox F γ L b.k b.S) ?_ hag.1 hag.2 ?_)
  · rw [hbb]; exact hsub1
  · rw [hbb]; exact hl1

theorem primitive (ω : Disorder) (hω : QFGeoFrz.GapQ T₀ F₀ γ L e (QALocalBirth.cls r.1) ω)
    (j : ℕ) (hj : j ≤ b.k) :
    PrimSide (KmR F₀ γ L b j) (KR F₀ γ L b j) (zoneR F₀ γ L b j) (rS T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j) := by
  obtain ⟨g, H, hA, hh⟩ := QAReadBase.restricted h
  have ha := zoneArith_cw (zoneArith_F3g (Crec := Crec) P QUConst.qStar γ (d := 313) (by norm_num))
    (fun k => QUZi.cellB_le F₀ k)
  have hZ := (zones h ω hω j hj).1
  have hcw := (QAReadZone.zoneMeta h ω j).2.2.2.2.1
  have hm : I1WHerm.HermSt (rS T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j).Y.st := by
    rw [show rS T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j = QRM11L.runD T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j from run_mSide _ _ _ _ _ _ _ _]
    exact (QUDRBirth.hermSt_wRunC (hermSt_startD T₀ F₀ γ L e (QALocalBirth.cls r.1) ω) j).1
  exact ⟨fun cl => (hZ.fa cl).1, fun cl => (hZ.fa cl).2,
    fun cl hne => cell_in_zone ha h.left (hcw cl) hne, fun a _ => hm.atom a,
    (reg_of_restrict T₀ F₀ γ L e (QALocalBirth.cls r.1) (QPT1Price.Qiv e) hA hh ω j).1,
    fun i hi => splitRd_cls T₀ F₀ γ L e (QALocalBirth.cls r.1) ω hA hh j _ (rS_eq T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j) b i hi⟩

theorem locality {ω ω' : Disorder} (hag : QRM11L.AgreeRd F₀ γ L b ω ω')
    (hω : QFGeoFrz.GapQ T₀ F₀ γ L e (QALocalBirth.cls r.1) ω) (hω' : QFGeoFrz.GapQ T₀ F₀ γ L e (QALocalBirth.cls r.1) ω') :
    LocRun p₀ 0 ((QALocalBirth.cls r.1)).hist (mSide T₀ F₀ γ L e (QALocalBirth.cls r.1) ω) (mSide T₀ F₀ γ L e (QALocalBirth.cls r.1) ω')
      (KR F₀ γ L b) (KmR F₀ γ L b) (zoneR F₀ γ L b) (zoneR F₀ γ L b)
      (zoneM F₀ γ L b) (zoneM F₀ γ L b) (b.k + 1) := by
  obtain ⟨g, H, hA, hh⟩ := QAReadBase.restricted h
  obtain ⟨_, _, _, _, hpos⟩ := QFTyIDr.wit_of_rowBaseC h.row
  have hL := QUDRFin.legal_F3g P QUConst.qStar h.range
  have ha := zoneArith_cw (zoneArith_F3g (Crec := Crec) P QUConst.qStar γ (d := 313) (by norm_num))
    (fun k => QUZi.cellB_le F₀ k)
  refine ⟨wRel_mSide T₀ F₀ γ L e (QALocalBirth.cls r.1) ω ω', fltLoc_id, nested h, kmR_sub_kR b, kR_succ_sub b,
    start_mSide e (QALocalBirth.cls r.1) (sampAgree_of_agreeRd hpos (kR0_sub_zbox b) hag), fun j hlt => ?_⟩
  have hj : j ≤ b.k := Nat.lt_succ_iff.1 hlt
  obtain ⟨z, q⟩ := zones h ω hω j hj
  obtain ⟨z', q'⟩ := zones h ω' hω' j hj
  have k2 := kmR_sub_zoneM (F := F₀) (γ := γ) (L := L) b j
  have k1 := k2.trans (zoneM_sub_zoneR ha b hj)
  have hg := QAReadBase.guard h ω j hj
  have hg' := QAReadBase.guard h ω' j hj
  have hi := (reg_of_restrict T₀ F₀ γ L e (QALocalBirth.cls r.1) (QPT1Price.Qiv e) hA hh ω j).2
  have hbo := box_of_len (L := L) (boxArith_F3g (Crec := Crec) P QUConst.qStar γ)
    ((QALocalBirth.cls r.1)).hist b h.left (lengths h) j hj
  have hrq := rq_cls (T := T₀) (L := L) (e := e) hL hA (QPT1Price.Qiv e) hh
    (rqArith_of_aT _ γ rfl rfl rfl rfl rfl rfl rfl (fun k => QULd.gk_parT k)) b h.left ω ω' hag j hj
  exact
    { vz := ⟨sameVal_mSide ω ω', z.s, z'.s, k1, k1, QAReadBase.clos h ω j hj, QAReadBase.clos h ω' j hj, hrq⟩
      near := QAReadBase.near h ω j hj
      near' := QAReadBase.near h ω' j hj
      prim := primitive h ω hω j hj
      prim' := primitive h ω' hω' j hj
      inter := QAReadBase.inter h ω j
      inter' := QAReadBase.inter h ω' j
      step := ⟨q.s, q'.s, k2, k2, hg, hg', hi, hi, hbo⟩
      rot := QRS5.rotSupp_own_zone (QPT1Def.WT F₀ p₀ γ ω).P ((F₀).D L) q.s k2 hg j
      rot' := QRS5.rotSupp_own_zone (QPT1Def.WT F₀ p₀ γ ω').P ((F₀).D L) q'.s k2 hg' j
      orc := fun hY t ht hBn _ hS => orc_mSide hY
        (QPRLV2.AsgIn.mono (hg.asg t ht hBn hS) hS)
        (QPRLV2.AsgIn.mono (hg'.asg t ht hBn hS) hS)
      mode := fun _ _ _ => Or.inl rfl
      radius := radius h hag j hj }

theorem compare_birth {ω ω' : Disorder} (hag : QRM11L.AgreeRd F₀ γ L b ω ω')
    (hω : QFGeoFrz.GapQ T₀ F₀ γ L e (QALocalBirth.cls r.1) ω) (hω' : QFGeoFrz.GapQ T₀ F₀ γ L e (QALocalBirth.cls r.1) ω') :
    QALocalBirth.Compare T₀ F₀ γ L e r.1 b ω ω' := by
  have hY := locZ_of_ops (locOps (T₀).fp) (locality h hag hω hω') (Nat.lt_succ_self b.k)
  rw [zst_mSide, zst_mSide] at hY
  obtain ⟨el, hv⟩ := hY.1
  have hm : b ∈ ((QALocalBirth.cls r.1)).hist := h.mem
  exact ⟨KmR F₀ γ L b b.k, el, hv,
    asgIn_of_guard hm (nested h b hm).1 (clip_sub_kmR b) (QAReadBase.guard h ω b.k le_rfl),
    asgIn_of_guard hm (nested h b hm).1 (clip_sub_kmR b) (QAReadBase.guard h ω' b.k le_rfl)⟩

end Comparison

/-- The local comparison applies to any tested birth. -/
theorem onRays {k : ℕ} (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hk : k < QPT1Price.jOf (F₀).par e) (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k))
    (htest : ∀ x ∈ QCDom.DStar F₀ p₀ γ L e n r,
      QUGCbStmt.Tested F₀ γ L e r.1 x k (QFEtM4.qOf r τ)) :
    QARay.OnRays (QARadial.columns e (I1WRun.boxS (F₀).bp ((F₀).P γ) 0 L (k+1) (QFEtM4.qOf r τ).2.2))
      (QCDom.DStar F₀ p₀ γ L e n r) (QACoreM4.lead F₀ p₀ γ e r τ) := by
  apply QALocalBirth.onRays_of_local τ htest
  dsimp only
  intro x hx u hu hy hag hg hg'
  have ht := htest x hx
  have hm : QALocalBirth.recOf k (QFEtM4.qOf r τ) ∈ QPRLT1.decH r.1.1 := by
    obtain ⟨β, hβ, hβk, he⟩ := I1TAdm.mem_birthsAt.mp ht.1
    rw [he, ← hβk]
    exact hβ
  have hcl := (QFEtAuditR6.locRun_dStar hs hγ hr x hx).clock k hk
  obtain ⟨y, hy⟩ := τ.2
  have hyS : y ∈ clip L (QFEtM4.qOf r τ).2.2 := clip_mono (hcl.reg.BS _ ht.1) hy
  have hleft : 0 ≤ (QFEtM4.qOf r τ).2.2.hi := (Int.natCast_nonneg _).trans (mem_clip.mp hyS).2
  have h : QAReadBase.ReadAt Crec P γ L e n r (QALocalBirth.recOf k (QFEtM4.qOf r τ)) :=
    ⟨hγ, hr, hm, hk, hleft, ht.2.2⟩
  exact compare_birth h hag hg hg'

/-- A core pair has a homogeneous extension on precisely the variables
of the measured birth box, including its incoming bond. -/
theorem coreM4 {k : ℕ} (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hd : (QCDom.DStar F₀ p₀ γ L e n r).Nonempty)
    (hk : k < QPT1Price.jOf (F₀).par e) (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k))
    (hoff : ∀ i, i ∉ clip L (I1OpStep.tB τ) → (QPRLT1.labL r.1.2.2.1 : Config L) i = QPRLT1.labL r.1.2.2.2 i)
    (hlast : ∀ k', k < k' → k' < QPT1Price.jOf (F₀).par e →
      ∀ b' ∈ I1OpRun.birthsAt (QPRLT1.decH r.1.1) k', Disjoint (clip L (I1OpStep.tB τ)) (clip L b'.2.1)) :
    QFEtR6Frz.CoreM4Out F₀ p₀ γ L e n r τ (QCDom.DStar F₀ p₀ γ L e n r)
      (QARadial.columns e (I1WRun.boxS (F₀).bp ((F₀).P γ) 0 L (k+1) (QFEtM4.qOf r τ).2.2)) := by
  apply (QACoreM4.iff_onRays hs hγ hr hd hk τ hoff hlast).mpr
  exact onRays hs hγ hr hk τ
    (QFEtAuditR6.htest_of_strip hs hγ hr hk τ hoff (QARadial.distinct hr) hlast)

end QAReadCompare
