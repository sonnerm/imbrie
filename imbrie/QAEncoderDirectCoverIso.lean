import imbrie.QAEncoderDirectLow
import imbrie.QAGaugeSafe

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel
namespace QAAligned

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar

theorem cover_guarded (hγ : (F₀).InRange γ) (hl : QULt.ClsStepB T₀ F₀ γ 0 4000) :
    QAGauge.BoxSafe.Actual T₀ F₀ γ := by
  intro L ω N i t hf e c hc r ht j hj
  change j < r.t at hj
  let ρ := QPFRow.rowII T₀ F₀ γ L e c r
  let x := QPT2Moment.sample (QPT2Cat.crd (QPT2Cat.QuC e)) ω
  have hR : QFInrRegDef.RowRegII ρ x r.t := registered hγ (QULn.pos_L i) hf.1 hc
  have hLo := low_inside hγ hf.1 hc hR hj
  have hL := QXFinal.legal_X P.densityBound hγ
  have hR' := QULt.t2RunsNC_ofg P QUConst.qStar hγ (cp := 4000) (r0 := 0) (by norm_num) hl
    (QULt.rqT2B_F3g P QUConst.qStar hγ (cp := 4000) (r0 := 0) (by norm_num) le_rfl (by norm_num))
  let B := QULt.KT2 0 (QULd.pF 4000) (QUGSep.gk (F₀).par) QULq.gdB L ω N e c
  let V := QULt.KmT2 0 (QULd.pF 4000) (QUGSep.gk (F₀).par) QULq.gdB L ω N e c
  let ω' := QPT2Cat.ext (QPT2Cat.QuC e) ω
  have hcF : ∀ k < N + 1,
      QPS6eIv.C2F T₀ F₀ γ L ω' (QPT2Cat.maskFn (QPT2Cat.Qu e) c) c.hist (fun _ => id) B V k :=
    fun k hk => (QPS6eIv.c2F_id_iff T₀ F₀ γ L _ _ _ _ _ k).2
      (hR'.cls L ω N i t (by omega) hf c hc k hk)
  have hs := QRD3B.loc_of_Bg P QUConst.qStar hγ (cp := 4000) (r0 := 0) hf hc
    (show j < N+1 by omega) (fun k hk => hcF k (by omega))
  have hm := hR'.mid L ω N i t (by omega) hf c hc j (by omega)
  have hpc := QPLR.passLoc (QULk.KmT_sub_KT _ _ _ _ L _ N j)
    (hcF j (by omega)).pass (hs j le_rfl)
  have hp := QPLR.locEq_trans hm hpc.symm
  rw [QPS6eLgR.runF_id_eq] at hp
  have hi := QPS6eBr.isoAt_formal_full (T := T₀) hL QPCI.Iso.iso_const_T
    (T₀).fp.ϑ_one (QPConstEx.τT_pos _) hf.1 L N j
  have hb : ∀ b ∈ picks L e c.hist j, b ∈ I1OpRun.birthsAt (QULg.HF F₀ γ L ω N) j := by
    intro b hb
    obtain ⟨a,ha,hk,rfl⟩ := QURLGate.mem_full_of_loc hc (List.mem_filter.1 hb).1
    exact I1TAdm.mem_birthsAt.2 ⟨a,ha,hk,rfl⟩
  have he : QLRun.LocEq (QAGauge.postBox L e j) (I1JPass.gpassF (QPT2Cat.wpar T₀ F₀ γ ω).P
      (QULg.ZF T₀ F₀ γ L ω N j)) (QRD7.ZAG ρ x j) := by
    rw [QRD7.ZAG, QRD7.runAG, QPFRow.runG_own]
    exact hp
  have hbp : (QPFRow.W ρ x).P.b = (QPT2Cat.wpar T₀ F₀ γ ω).P.b :=
    (rfl : _ = ((F₀).P γ).b).trans rfl
  exact QPGhE.isoAt_of_lowPend he hi hb hbp hLo

end QAAligned
