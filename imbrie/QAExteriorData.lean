import imbrie.QALocalBirth
import imbrie.QATestsFormal

/-! # Local data for an arbitrary comparison interval

The geometric parts of QAReadBase and QAReadCompare apply to an arbitrary
interval, including one that extends outside the row. There is no hypothesis
that the interval occurs as a guard or is tested.
-/

set_option autoImplicit false
noncomputable section
open ImbrieModel PX PX.RS PX.RP

namespace QAExterior

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {b : FH.BirthRec}

local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1

structure Window (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw)
    (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (r : QPRLK.RowKey'') (b : FH.BirthRec) : Prop where
  range : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ
  row : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) p₀ γ L e n r).Nonempty
  last : b.k ≤ QPT1Price.jOf (QXFinal3.F3g Crec P QUConst.qStar).par e
  left : 0 ≤ b.S.hi

variable (h : Window Crec P γ L e n r b)

include h in
theorem restricted :
    ∃ (g : ℕ → PP.Iv → PP.Iv) (H : FH.Hist),
      FH.Adm (FH.FPar.ofReg (F₀).par) g (fun _ _ => true) FH.CC.empty H ∧
      (QALocalBirth.cls r.1).hist = FH.Hist.restrict (QPT1Price.Qiv e) H := by
  obtain ⟨ω, j, hW, _, _⟩ := QFTyIDr.wit_of_rowBaseC h.row
  obtain ⟨g, hA⟩ := QPBX.adm_rHY (QUDRFin.legal_F3g P QUConst.qStar h.range) hW.1 L j
  exact ⟨g, _, hA, QATests.decH_canonical hW rfl⟩

include h in
theorem near (ω : Disorder) (j : ℕ) (hj : j ≤ b.k) :
    I1RPPass.NearOK (QPT1Def.WT F₀ p₀ γ ω).P (QRLE.KmR F₀ γ L b j) (QRLE.KR F₀ γ L b j)
      (QRLE.rS T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j).Y := by
  obtain ⟨g, H, hA, hh⟩ := restricted h
  have hL := QUDRFin.legal_F3g P QUConst.qStar h.range
  have hat := QRLE.atHyp_F3g (Crec := Crec) P QUConst.qStar γ
  have hd := QULt.allDiam_complCg (L := L) (Crec := Crec) P QUConst.qStar p₀ hL hA (QPT1Price.Qiv e) ω
    (QPT2Cat.maskFn (QPT2Cat.Qu e) (QALocalBirth.cls r.1)) j
  have he : QRLE.rS T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j =
      QPT1Def.runT F₀ p₀ γ L ω (QPT2Cat.maskFn (QPT2Cat.Qu e) (QALocalBirth.cls r.1)) (FH.Hist.restrict (QPT1Price.Qiv e) H) j := by
    rw [show QRLE.rS T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j = QRM11L.runD T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j from
      QRLE.run_mSide _ _ _ _ _ _ _ _]
    unfold QRM11L.runD
    rw [hh]
    rfl
  rw [he]
  exact QRLE.nearOK_runT (T := T₀) hL hA (QPT1Price.Qiv e) ω _ j hd
    (QRLE.reach_KmR_KR b h.left hj (QRLE.rKm_pass hat b hj) (fun _ hm => QRLE.rKm_below hat b hm hj))

include h in
theorem clos (ω : Disorder) (j : ℕ) (hj : j ≤ b.k) :
    QLShell.AllClos (QRLE.KmR F₀ γ L b j) (QRLE.KR F₀ γ L b j) (QRLE.rS T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j).Y := by
  obtain ⟨g, H, hA, hh⟩ := restricted h
  have hL := QUDRFin.legal_F3g P QUConst.qStar h.range
  have hd : QLPass.AllDiam (617 * QPConstEx.aT (j + 1))
      (QPT1Def.runT F₀ p₀ γ L ω (QPT2Cat.maskFn (QPT2Cat.Qu e) (QALocalBirth.cls r.1)) (QALocalBirth.cls r.1).hist j).Y := by
    rw [hh]
    exact QULt.allDiam_complCg (L := L) (Crec := Crec) P QUConst.qStar p₀ hL hA (QPT1Price.Qiv e) ω _ j
  have h1 := QRLE.passMargin_of_aT F₀ γ rfl rfl rfl rfl (fun k => QULd.gk_parT k) b hj
  rw [show QRLE.rS T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j = QRM11L.runD T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j from
    QRLE.run_mSide _ _ _ _ _ _ _ _]
  exact QRLE.allClos_of_boxes b h.left hj hd h1
    (QRLE.earlier_of_boxArith (QRLE.boxArith_F3g (Crec := Crec) P QUConst.qStar γ) b hj h1)

include h in
theorem inter (ω : Disorder) (j : ℕ) :
    I1RLRun.InterOK (QRLE.zS T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j) := by
  obtain ⟨g, H, hA, hh⟩ := restricted h
  have hL := QUDRFin.legal_F3g P QUConst.qStar h.range
  have ht := QULt.interC2 (T := T₀) hL hA (QPT1Price.Qiv e) (L := L) ω (QPT2Cat.maskFn (QPT2Cat.Qu e) (QALocalBirth.cls r.1)) j
  have hfp : (T₀).fp.ϑ = (T₀).ϑ := rfl
  rw [QRLE.zS, QRLE.zst_mSide]
  unfold QRM11L.zD QRM11L.runD QRM11L.startD
  rw [QRLE.WT_eq_wpar T₀ F₀ γ ω hfp, hh]
  exact ht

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

theorem radius {ω ω' : Disorder} (hag : QRM11L.AgreeRd F₀ γ L b ω ω') :
    ∀ j ≤ b.k, ∀ q : PP.Iv × PP.Iv × PP.Iv, q ∈ I1OpRun.birthsAt ((QALocalBirth.cls r.1)).hist j → (clip L q.2.1 ∩ QRLE.KR F₀ γ L b (j + 1)).Nonempty →
      rad ω (I1WRun.boxS (F₀).bp (QPT1Def.WT F₀ p₀ γ ω).P 0 L (QRLE.zS T₀ F₀ γ L e (QALocalBirth.cls r.1) ω j).st.k q.2.2) =
        rad ω' (I1WRun.boxS (F₀).bp (QPT1Def.WT F₀ p₀ γ ω').P 0 L (QRLE.zS T₀ F₀ γ L e (QALocalBirth.cls r.1) ω' j).st.k q.2.2) := by
  intro j hj q hq hne
  let F := F₀
  have hpad := QRLE.padArith_F3g (Crec := Crec) P QUConst.qStar γ
  obtain ⟨β, hβ, hβk, rfl⟩ := I1TAdm.mem_birthsAt.mp hq
  have hA0 := nested h β hβ
  have hh := h.left
  have hGL := lengths h j hj _ hq
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hpc, hpK⟩ := Finset.mem_inter.mp hp
  rw [mem_clip] at hpc
  simp only [QRLE.KR, Finset.mem_filter, Finset.mem_univ, true_and] at hpK
  obtain ⟨hjk, hpK, -⟩ := hpK
  have hpb := hpK (j + 1) le_rfl
  have hjb : j < b.k := by omega
  have hPA := hpad j b.k hjb
  have hBsub := hA0.2
  simp only [PP.Iv.Sub] at hBsub
  simp only [PP.Iv.len] at hGL
  dsimp only at hGL hpc
  have hpb' : (p : ℤ) ∈ (boxOf 0 L b.S (QRLE.padB F γ (b.k + 1) - (QRLE.padB F γ (j + 1) + QUGSep.gk F.par j))).sites := by
    have := hpb
    simp only [QRLE.ballS, Finset.mem_filter, Finset.mem_univ, true_and, QRLE.rK, Nat.sub_sub] at this
    exact this
  obtain ⟨hsub1, hl1⟩ := QRLE.box_arith (L := L) hh (Int.natCast_nonneg _) (by exact_mod_cast p.isLt) hBsub hpc
    hGL hPA hpb'
  rw [QRLE.zS_k, QRLE.zS_k]
  show rad ω (boxOf 0 L β.S (QRLE.padB F γ (j + 1))) = rad ω' (boxOf 0 L β.S (QRLE.padB F γ (j + 1)))
  have hbb : QUBxRowsRef.bbox F γ L b.k b.S = (boxOf 0 L b.S (QRLE.padB F γ (b.k + 1))).sites := rfl
  unfold rad
  refine QRLE.radius_congr_of_agreeOn (QRLE.agreeOn_of (B := QUBxRowsRef.bbox F γ L b.k b.S) ?_ hag.1 hag.2 ?_)
  · rw [hbb]; exact hsub1
  · rw [hbb]; exact hl1

end QAExterior
