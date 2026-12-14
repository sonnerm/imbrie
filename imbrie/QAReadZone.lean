import imbrie.QAReadBase

/-!
# Zones at a tested Type I birth

Specialize the zone comparison to the birth itself. The direct containment
of its box in the key takes the place of the Type II pivot and plan. The
argument for earlier stored gates uses the same nesting inequality.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.RP QAReadBase

namespace QAReadZone

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {b : FH.BirthRec}

local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1

variable (h : ReadAt Crec P γ L e n r b)
include h

theorem nested : ∀ β : FH.BirthRec, β ∈ ((QALocalBirth.cls r.1)).hist → β.C.Sub β.B ∧ β.B.Sub β.S := by
  obtain ⟨g, H, hA, hh⟩ := restricted h
  intro β hβ
  rw [hh] at hβ
  have hm := hA.recs β (QULt.mem_of_restrict hβ)
  exact ⟨hm.CB, hm.BS⟩

theorem lengths : ∀ j ≤ b.k, ∀ q : PP.Iv × PP.Iv × PP.Iv, q ∈ I1OpRun.birthsAt ((QALocalBirth.cls r.1)).hist j → q.2.2.len ≤ QUGSep.gk (F₀).par j := by
  obtain ⟨g, H, hA, hh⟩ := restricted h
  intro j _ q hq
  rw [hh] at hq
  obtain ⟨β, hβ, hβk, rfl⟩ := I1TAdm.mem_birthsAt.mp hq
  subst hβk
  exact (hA.recs β (List.mem_of_mem_filter hβ)).glen

theorem zoneMeta (ω : Disorder) (j : ℕ) :
    QRLE.ZMBody T₀ F₀ γ L e (QALocalBirth.cls r.1) (fun k => 617 * QPConstEx.aT (k + 1)) (QUZi.cellB F₀)
      (fun k => 313 * QPConstEx.aT (k + 1)) b ω j := by
  obtain ⟨g, H, hA, hh⟩ := restricted h
  have hL := QUDRFin.legal_F3g P QUConst.qStar h.range
  have hfp : (T₀).fp.ϑ = (T₀).ϑ := rfl
  have hD : QLPass.AllDiam (617 * QPConstEx.aT (j+1))
      (QPD3.RC T₀ F₀ γ L ω (QPT2Cat.maskFn (QPT2Cat.Qu e) (QALocalBirth.cls r.1)) (FH.Hist.restrict (QPT1Price.Qiv e) H) j).Y := by
    show QLPass.AllDiam _ (FC.wRunC (T₀).fp (QPT2Cat.wpar T₀ F₀ γ ω) _ ω 0 _ _ _ j).Y
    rw [← QRLE.WT_eq_wpar T₀ F₀ γ ω hfp]
    exact QULt.allDiam_complCg (L := L) (Crec := Crec) P QUConst.qStar p₀ hL hA
      (QPT1Price.Qiv e) ω (QPT2Cat.maskFn (QPT2Cat.Qu e) (QALocalBirth.cls r.1)) j
  have hR := QRLE.zm_selD_313 (T := T₀) L ω (QPT2Cat.maskFn (QPT2Cat.Qu e) (QALocalBirth.cls r.1)) (QPT1Price.Qiv e) hL hA
    (QUZi.cph_F3g (Crec := Crec) P QUConst.qStar) (fun t => by
      show 5 * QPConstEx.aT (t + 2) ≤ 9 * QPConstEx.aT (t + 1)
      rw [QPConstEx.aT_succ_succ]
      omega) j
  rw [← hh] at hD hR
  exact QRLE.zmBody_of hL hfp hA (I1HistAdm.ofReg_mono _) L e (QALocalBirth.cls r.1) _ hh _ _ _
    (fun _ => le_rfl) ω j hD hR b

/-- Gate persistence and nesting, as in the class proof, now without a pivot. -/
theorem gates (ω : Disorder) (hω : QFGeoFrz.GapQ T₀ F₀ γ L e (QALocalBirth.cls r.1) ω)
    (j : ℕ) (hj : j ≤ b.k) : QUZ.GateOne (QRLE.zoneM F₀ γ L b j) (QRLE.rS T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j) := by
  intro i hi Pu hPu hne
  let T := T₀
  let F := F₀
  let c := (QALocalBirth.cls r.1)
  let Da := fun j => 617 * QPConstEx.aT (j + 1)
  let Dr := fun j => 313 * QPConstEx.aT (j + 1)
  have hz := QRLE.zoneArith_F3g (Crec := Crec) P QUConst.qStar γ (d := 313) (by norm_num)
  have hrS : QRLE.rS T F γ L e c ω j = QRM11L.runD T F γ L e c ω j :=
    QRLE.run_mSide T F γ L e c ω j
  simp only [I1WPrim.coreUnits, List.mem_map] at hPu
  obtain ⟨Pc, hPc, rfl⟩ := hPu
  obtain ⟨p, hp⟩ := hne
  rw [Finset.mem_inter] at hp
  obtain ⟨hp1, hp2⟩ := hp
  have hp1' : p ∈ PX.RS.clip L Pc.iv := hp1
  have hzone : p ∈ QRLE.zoneM F γ L b j := hi hp2
  -- (1) gate persistence
  change Pc ∈ (QRLE.rS T F γ L e c ω j).F.cores at hPc
  rw [hrS] at hPc
  obtain ⟨m, hm, q, hq, he1, he2⟩ := QFGeoGOneCore.wRunC_core_gate T.fp (QPT1Def.WT F T.fp γ ω) (F.D L) ω 0
    (QRM11L.startD T F γ L e c ω) I1Geom.reg0 rfl c.hist j Pc hPc
  -- (2) geometry
  have hmk : m ≤ b.k := by omega
  have hm1 : m + 1 ≤ b.k := by omega
  obtain ⟨hz1, hz2, hz3, hz4⟩ := hz b
  have hr1 : QRLE.rKm F γ b j + 2 * (Da j + QUGSep.gk F.par j + Dr j + 2) ≤ QRLE.rK F γ b j := hz1 j hj
  have hr1' : QRLE.rKm F γ b (m + 1) + 2 * (Da (m + 1) + QUGSep.gk F.par (m + 1) + Dr (m + 1) + 2) ≤
      QRLE.rK F γ b (m + 1) := hz1 (m + 1) hm1
  have hanti : QRLE.rK F γ b j ≤ QRLE.rK F γ b (m + 1) := (hz3 (m + 1) j (by omega) hj).2
  have hrK : QRLE.rK F γ b (m + 1) =
      QRLE.padB F γ (b.k + 1) - QRLE.padB F γ (m + 1) - QUGSep.gk F.par m := rfl
  have hR : (QRLE.rKm F γ b j + QUGSep.gk F.par j) + QUGSep.gk F.par m + QRLE.padB F γ (m + 1) ≤
      QRLE.padB F γ (b.k + 1) := by omega
  obtain ⟨β, hβ, hβk, hqβ⟩ := I1TAdm.mem_birthsAt.mp hq
  have hA := nested h β hβ
  have hlenq : q.2.2.len ≤ QUGSep.gk F.par m := lengths h m hmk q hq
  have hBS : q.2.1.Sub q.2.2 := by
    rw [hqβ]
    exact hA.2
  have hpB : q.2.1.lo ≤ (p.val : ℤ) ∧ (p.val : ℤ) ≤ q.2.1.hi := by
    rw [he1]
    exact PX.RS.mem_clip.mp hp1'
  have hpS : (p.val : ℤ) ∈ (boxOf 0 L b.S (QRLE.rKm F γ b j + QUGSep.gk F.par j)).sites := by
    unfold QRLE.zoneM QRLE.ballS at hzone
    exact (Finset.mem_filter.mp hzone).2
  have hpL : (p.val : ℤ) ≤ (L : ℤ) - 1 := by
    have := p.isLt
    omega
  have hbbS : QUBxRowsRef.bbox F γ L m q.2.2 ⊆ QUBxRowsRef.bbox F γ L b.k b.S := by
    rw [QFGeoGOneTop.bbox_eq, QFGeoGOneTop.bbox_eq]
    exact QFGeoGOneCore.sites_box_mono (Nat.cast_nonneg _) hpL hpS h.left hpB hBS hlenq hR
  have hbb : QUBxRowsRef.bbox F γ L m q.2.2 ⊆ QPT2Cat.Qu e := hbbS.trans h.box
  -- (3) the gate
  show ((QRLE.rS T F γ L e c ω j).gt Pc.iv).1 = 1
  rw [hrS]
  show ((FC.wRunC T.fp (QPT1Def.WT F T.fp γ ω) (F.D L) ω 0 (QRM11L.startD T F γ L e c ω) I1Geom.reg0 c.hist j).gt
    Pc.iv).1 = 1
  rw [he2]
  exact I1WAgree.birthGate_one T.fp.ϑ_one (hω m q hq hbb)

/-- The zone induction for the local history and an arbitrary gap-tested disorder. -/
theorem zones (ω : Disorder) (hω : QFGeoFrz.GapQ T₀ F₀ γ L e (QALocalBirth.cls r.1) ω) :
    ∀ j ≤ b.k, QUZ.ZC (QRLE.zoneR F₀ γ L b j) (QRLE.rS T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j) ∧
      QUZ.ZC (QRLE.zoneM F₀ γ L b j)
        ⟨QRLE.zS T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j, (QRLE.rS T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j).F, (QRLE.rS T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j).gt⟩ := by
  let T := T₀
  let F := F₀
  let c := (QALocalBirth.cls r.1)
  let Da := fun j => 617 * QPConstEx.aT (j + 1)
  let Cw := QUZi.cellB F
  let Dr := fun j => 313 * QPConstEx.aT (j + 1)
  have ha := QRLE.zoneArith_cw (QRLE.zoneArith_F3g (Crec := Crec) P QUConst.qStar γ (d := 313) (by norm_num))
    (fun k => QUZi.cellB_le F k)
  obtain ⟨g, H, hA, hH⟩ := restricted h
  have hreg := QFGeoJ5OpTop.regF_class (T := T) (F := F) (γ := γ) rfl hA L e c (QPT1Price.Qiv e) hH
  have hg' := QAReadBase.guard h ω
  have hh := h.left
  have hl := lengths h
  have hgate := gates h ω hω
  have hS : PX.GF.StartS (QRM11L.startD T F γ L e c ω) := QUSup.startS_fstartY_any _ _ _ _ _ _ _
  have hrS : ∀ k, QRLE.rS T F γ L e c ω k = FC.wRunC T.fp (QPT1Def.WT F T.fp γ ω) (F.D L) ω 0
      (QRM11L.startD T F γ L e c ω) I1Geom.reg0 c.hist k := fun k => QRLE.run_mSide T F γ L e c ω k
  have h0 : QUZ.ZC (QRLE.zoneR F γ L b 0) (QRLE.rS T F γ L e c ω 0) := by
    rw [hrS 0]
    exact (QUZ.F.zc_regF_canonical T.fp (QPT1Def.WT F T.fp γ ω) (F.D L) (F.n γ) (QPT2Cat.maskFn (QPT2Cat.Qu e) c) ω 0
      (F.plus L) c.hist (QRLE.zoneR F γ L b 0)).1
  exact QFGeoJ5OpTop.zcRun_zone T.fp (QPT1Def.WT F T.fp γ ω) (F.D L) ω 0 (QRM11L.startD T F γ L e c ω) I1Geom.reg0 c.hist rfl
    hS.herm (QRLE.bareF_of_startS hS)
    (QRLE.rS T F γ L e c ω) (QRLE.zS T F γ L e c ω) (QRLE.regN T.fp 0 c.hist (QRLE.mSide T F γ L e c ω))
    (funext hrS) (fun k => rfl)
    (funext fun k => by
      show QRLE.regN T.fp 0 c.hist (QRLE.mSide T F γ L e c ω) k = _
      unfold QRLE.regN
      rw [QRLE.run_mSide]
      rfl)
    (QRLE.zoneR F γ L b) (QRLE.zoneM F γ L b) (QRLE.KmR F γ L b) Da Cw Dr b.k h0
    (fun k => QRLE.kmR_sub_zoneM b k)
    (fun k _ => hreg ω k)
    (fun k hk => (zoneMeta h ω k).1)
    (fun k hk => (zoneMeta h ω k).2.1)
    (fun k hk => (zoneMeta h ω k).2.2.1)
    (fun k hk => (zoneMeta h ω k).2.2.2.1)
    (fun k hk => (zoneMeta h ω k).2.2.2.2.1)
    (fun k hk => (zoneMeta h ω k).2.2.2.2.2.1)
    (fun k hk => QRLE.zone_reach ha hh hk)
    (fun k hk => hgate k hk)
    (fun k hk => QRLE.zone_next ha hh hk (hl k hk.le))
    (fun k hk => (zoneMeta h ω k).2.2.2.2.2.2.1)
    (fun k hk => hg' k hk.le)
    (fun k hk => (zoneMeta h ω k).2.2.2.2.2.2.2.1)
    (fun k hk => (zoneMeta h ω k).2.2.2.2.2.2.2.2.1)

end QAReadZone
