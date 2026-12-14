import imbrie.QAAlignedWeights
import imbrie.QXFinal3

/-! # Physical inventory after the aligned row pass -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.PW QXFinal3
namespace QAAligned

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

def Sample {L : ℕ} (T : QUNv.TwoRun L) (N : ℕ) (b : CD.Key) : Prop :=
  ∀ k < N, ∀ U, (U : Finset (Fin L)).Nonempty → U ⊆ QAGauge.postBox L b k →
    ∀ n, QPConstEx.aT (k+1) ≤ n → T.W.P.b (T.zA k).st.k ≤ 2*n ∧
      ∃ Z : GState L, QAGauge.Inventory Z.st U (2*n) QPConstEx.CresT (32*QPConstExCI.DsT) ∧
        Nonempty (I1RLDefs.LocIso U (T.zA k) Z)

theorem all_sample (P : DisorderLaw) (q : Par) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) (cut : QPBXTCStop.CutFam (F3g Crec P q) γ)
    (hl : QULt.ClsStepB (T3g Crec P q) (F3g Crec P q) γ 0 4000) :
    QPBXTCCertP.AllRec (F3g Crec P q) γ cut fun L e _ c => ∀ h ∈ c.rows,
      let ρ := QPFRow.rowII (T3g Crec P q) (F3g Crec P q) γ L e c h
      ∀ x y, Sample (pair ρ x y) ρ.clock e := by
  intro L ω j i t hcap pv u hu _ keep h hr ρ x y k hk U hne hs n hn
  let T := T3g Crec P q
  let F := F3g Crec P q
  let e := QPT2Cover.key F γ ω L j i
  let c := QPBXTCCert.recC F γ L ω j i pv keep u
  let ω₀ := QPT2Cat.ext (QPT2Cat.QuC e) ω
  have hL := QXFinal.legal_X P.densityBound hγ
  have hct : h.t ≤ j := QRM12ZC.row_clock_le hu pv keep hr
  have hk' : k < j := Nat.lt_of_lt_of_le hk hct
  have hR : QFInrRegDef.RowRegII ρ x ρ.clock :=
    baseReg <| QFInrRegII.regRecII_F3g P q hγ L ω j i t hcap pv keep u (fun _ => 0) h x h.t (Nat.le_succ_of_le hct)
  have hRt := QULt.t2RunsNC_ofg P q hγ (cp := 4000) (r0 := 0) (by norm_num) hl
    (QULt.rqT2B_F3g P q hγ (cp := 4000) (r0 := 0) (by norm_num) le_rfl (by norm_num))
  have hmid := hRt.mid L ω j i t (by omega) hcap c (QRM12ZL.locData_recC F γ L ω j i pv keep u) k (by omega)
  have hV : QAGauge.postBox L e k ⊆ QULt.KmT2 0 (QULd.pF 4000) (QUGSep.gk F.par) QULq.gdB L ω j e c k :=
    Finset.Subset.refl _
  obtain ⟨E⟩ := loc_pass (T := T) (h := h) (c := c) (e := e) hL rfl ω₀ (x := x) hR y (hs.trans hV) hmid
  have hL' : 0 < L := by
    obtain ⟨x,_⟩ := hne
    exact (Nat.zero_le x.val).trans_lt x.isLt
  have ha : (F.P γ).a (k+2) ≤ 2*n := (hL.valid.a_double (k+1)).trans (Nat.mul_le_mul_left 2 hn)
  refine ⟨?_,_,?_,⟨E⟩⟩
  · have he : (pair ρ x y).W.P.b ((pair ρ x y).zA k).st.k =
        (F.P γ).b (I1JPass.gpassF (QPT2Cat.wpar T F γ ω).P (QULg.ZF T F γ L ω j k)).st.k :=
      congrArg (F.P γ).b E.k_eq.symm
    rw [he, QAGauge.physical_full (T := T) hL T.fp.ϑ_one (QPConstEx.τT_pos P.densityBound) hcap.1 L j k hk'.le]
    have hc : (QAGauge.Physical F γ ω (L := L) k).k = k+1 := QPKeys.clock F γ ω L k
    rw [hc]
    exact ha
  rw [QAGauge.physical_full (T := T) hL T.fp.ϑ_one (QPConstEx.τT_pos P.densityBound) hcap.1 L j k hk'.le]
  exact QAGauge.physical_inventory (F := F) hL hcap.1 hL' U k ha QPConstExCI.one_le_DsT (QAGauge.dprev_bound P q hγ)

end QAAligned
