import imbrie.QAEncoderDirectSetup
import imbrie.QAEncoderDirectCanon
import imbrie.QAEncoderDirectTrack

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.RS
namespace QAAligned

variable {ρ : QPFRow.FormalRow} {x y : ρ.κ → ℝ} {j : ℕ}
local notation "T" => pair ρ x y

variable {e : CD.Key} {P : DisorderLaw} {ε : ℝ}

theorem Setup.table (h : Setup ρ e P ε x y) (hj : j < ρ.clock)
    (ν : I1OpStep.TIx ρ.L ((T).bs j)) :
    I1RLDefs.aSupp ((T).rA (j+1)).Y (.inr ν) = clip ρ.L (I1VCompose.tS ν) :=
  QAGauge.table_support (T).W.P ((T).zA j) ((T).reg j) ((T).bs j) ((T).tA j) ((T).cnj j) ν
    (pair_cell h.rx hj y ν) (clip_mono ((h.rx.hck j hj).BS _ (List.get_mem _ ν.1)))

theorem Setup.support (h : Setup ρ e P ε x y) (hj : j < ρ.clock) :
    I1MPass.SInv ((T).zA j).st := by
  have hh := (QUGCdRun.h1_wRunC (par := ρ.par') (W := QPFRow.W ρ x) (D := ρ.F.D ρ.L)
    (ω := ρ.emb x) (o := 0) (F0 := I1Geom.reg0) (H := ρ.hist) h.lx.1 rfl
    ρ.clock h.lx.2 j hj.le).1
  change I1MPass.SInv (QRD7.ZAG ρ x j).st
  rw [QRD7.ZAG,QRD7.runAG,QPFRow.runG_own]
  exact (QUGCdOut.h1_pass hh.1 hh.2 (h.lx.2 j hj)).1

theorem Setup.watch (h : Setup ρ e P ε x y) (hj : j < ρ.clock) :
    QAProtected.Watch T (j+1) j (inner ρ.L e (j+1)) := by
  refine ⟨⟨_,h.marked j hj,?_⟩,?_,I1MPass.suppP_of (h.support hj),?_,?_⟩
  · intro ν hν
    exact List.mem_filter.2 ⟨List.get_mem _ _,decide_eq_true
      (Finset.not_disjoint_iff_nonempty_inter.2 hν)⟩
  · change QPConstEx.aT (j+1) ≤ (QPFRow.W ρ x).P.a ((QRD7.ZAG ρ x j).st.k + 1)
    rw [(h.pass j hj).clock,h.a]
    exact QPConstEx.aT_strictMono.monotone (Nat.le_succ _)
  · intro ν
    rw [← pair_cell h.rx hj y ν]
    obtain ⟨hB,hM⟩ := (QRD7.own_supp_loc_gen ρ x h.lx hj).2.2.1 ν
    exact I1VFrame.sRot_supp (QPFRow.W ρ x).P (ρ.F.D ρ.L) (QRD7.ZAG ρ x j) hB hM
  · intro ν
    have rot := rotationB h.diag h.lx h.ly h.simple hj ν
    have he : QRD7.RgG ρ y j = (T).reg j := QAGauge.run_reg_indep ρ (QPFRow.ownG ρ y) (fun _ _ => false) x y j
    rw [he] at rot
    rw [← pair_cell h.rx hj y ν]
    exact rot

theorem Setup.steps (h : Setup ρ e P ε x y) :
    Steps T ρ.clock (inner ρ.L e) (QAGauge.postBox ρ.L e) := by
  intro j hj _
  have hp := h.pass j hj
  have hs := h.support hj
  refine ⟨rfl,next_sub _ _ _,?_,h.watch hj,QPFRowGen.zG_herm ρ (QPS3.herm_start ρ x) j,?_,
    fun ν => QRRA.tabCanonG_of_loc ρ h.diag (fun _ _ => true) x h.lx hj ν rfl,
    canonicalB h.diag h.lx h.ly h.simple hj,finiteA (y := y) h.rx j,?_,hp.roster.p2,hp.bb⟩
  · exact QAProtected.Prices.shapes_from_hulls hp.wf hp.coh hp.roster h.s hp.pending hp.floor (I1MPass.suppO_of hs)
      (I1MPass.suppP_of hs)
  · exact (QRRA.hermSt_wRunR_any (par := ρ.par') (W := QPFRow.W ρ y) (R := (T).R1) (cn := (T).cn)
      (ω := ρ.emb y) (o := 0) (F0 := I1Geom.reg0) (H := ρ.hist)
      (QPS3.herm_start ρ y) j).2
  · intro ν hν
    have ht : clip ρ.L (I1VCompose.tS ν) ⊆ QAGauge.afterZone ρ.L e j :=
      (h.table hj ν).symm.subset.trans (hν.trans (next_after e j))
    have ha := (h.asg j hj).asg _ (List.get_mem _ ν.1) ν.2 ht
    have hw := ht.trans (QAGauge.after_post e j)
    exact ⟨fun i hi => (ha.atom i hi).trans hw,fun q hq =>
      ⟨(ha.pend q hq).1.trans hw,(ha.pend q hq).2⟩⟩

end QAAligned
