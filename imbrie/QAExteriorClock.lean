import imbrie.QAExteriorStep
import imbrie.QRLEOps
import imbrie.I1WRun
import imbrie.I1OpRun

/-! # Compare one clock using exact supports and the larger read interval -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS PX.RP I1WRun I1OpRun QRLE

namespace QAExterior

def Gate : Prop :=
  ∀ (L : ℕ) (W W' : WPar) (ω ω' : Disorder) (o : ℤ) (Z Z' : GState L) (g g' : PP.Iv → ℝ × ℝ)
    (bs : List QUO2aRun.Trip) (K K1 Kv : Finset (Fin L)),
    WRel W W' → K1 ⊆ K → QLRun.LocEq Kv Z Z' → GtEq K g g' →
    (∀ q ∈ bs, (clip L q.2.1 ∩ K1).Nonempty →
      QPGLoc.AsgIn W.P Kv Z q.1 q.2.1 ∧ QPGLoc.AsgIn W'.P Kv Z' q.1 q.2.1 ∧
        rad ω (boxS W.bp W.P o L Z.st.k q.2.2) = rad ω' (boxS W'.bp W'.P o L Z'.st.k q.2.2)) →
      GtEq K1 (setGates W ω o Z g bs) (setGates W' ω' o Z' g' bs)

theorem gate : Gate := by
  intro L W W' ω ω' o Z Z' g g' bs K K1 Kv hW hK1 hLoc hg hbs
  unfold setGates
  refine gateFold K1 bs ?_ g g' (gtEq_mono hg hK1)
  intro q hqm hqne
  obtain ⟨hA, hA', hrad⟩ := hbs q hqm hqne
  obtain ⟨e, hv⟩ := hLoc
  have hk : Z'.st.k = Z.st.k := e.k_eq
  have hP := hW.P
  have hε : W'.P.ε = W.P.ε := by
    have h := congrArg (fun Q : PX.Params => Q.ε) hP
    exact h
  have ha : W'.P.a = W.P.a := by
    have h := congrArg (fun Q : PX.Params => Q.a) hP
    exact h
  have hb : W'.P.b Z'.st.k = W.P.b Z.st.k := QPGLoc.b_eq_of ha hk
  have hO : birthOp W'.P Z' q.1 q.2.1 = birthOp W.P Z q.1 q.2.1 :=
    QPGLoc.birthOp_eq e hv hb hA hA'
  have hg : gB W' ω' o L Z'.st.k q.2.2 = gB W ω o L Z.st.k q.2.2 := by
    unfold gB
    rw [← hrad, hk, hW.bp, hε, ha]
  unfold birthGate
  rw [hO, hg, hW.ϑ]
variable {L : ℕ} {par : I1FRun.Params} {o : ℤ} {H : I1Hist.Hist}

structure Clock (par : I1FRun.Params) (o : ℤ) (H : I1Hist.Hist)
    (s s' : Side L) (K Km K1 W : Finset (Fin L)) (j : ℕ) : Prop where
  vz : QUZ.C.ValStZ s.W.P s'.W.P Km K Finset.univ Finset.univ (run par o H s j).Y (run par o H s' j).Y
  near : I1RPPass.NearOK s.W.P Km K (run par o H s j).Y
  near' : I1RPPass.NearOK s'.W.P Km K (run par o H s' j).Y
  prim : PrimSide Km K Finset.univ (run par o H s j)
  prim' : PrimSide Km K Finset.univ (run par o H s' j)
  inter : I1RLRun.InterOK (zst par o H s j)
  inter' : I1RLRun.InterOK (zst par o H s' j)
  box : QPRLV2.BoxOK (birthsAt H j) K1 W Km
  sep : ∀ τ τ' : I1OpStep.TIx L (birthsAt H j), τ ≠ τ' →
    Disjoint (clip L (I1VCompose.tS τ)) (clip L (I1VCompose.tS τ'))
  a : StrongSide s.W.P (zst par o H s j) (regN par o H s j) (birthsAt H j) W Km
  a' : StrongSide s'.W.P (zst par o H s' j) (regN par o H s' j) (birthsAt H j) W Km
  radius : ∀ q ∈ birthsAt H j, (clip L q.2.1 ∩ K1).Nonempty →
    rad s.ω (boxS s.W.bp s.W.P o L (zst par o H s j).st.k q.2.2) =
      rad s'.ω (boxS s'.W.bp s'.W.P o L (zst par o H s' j).st.k q.2.2)

theorem pass (hO : LocOps par) {s s' : Side L} {K Km K1 W : Finset (Fin L)} {j : ℕ}
    (hw : WRel s.W s'.W) (hf : FltLoc s.fl s'.fl) (hKm : Km ⊆ K)
    (hc : Clock par o H s s' K Km K1 W j) (hI : LocInv K (run par o H s j) (run par o H s' j)) :
    LocY Km (zst par o H s j) (zst par o H s' j) := by
  obtain ⟨⟨⟨e, hv⟩, hcg⟩, hreg, hgt⟩ := hI
  have hpa := hO.prim _ s.W.P s'.W.P Km K Finset.univ Finset.univ _ _ hKm hw.P hc.vz hc.near hc.near' hc.prim hc.prim' hreg hgt e
    hv hcg
  have hpass := hO.pass _ s.W.P s'.W.P Km K Finset.univ Finset.univ _ _ hKm hw.P hc.vz hc.near hc.near' e hv _ _ hpa
  refine hf j Km _ _ ⟨?_, ?_⟩
  · exact hpass
  · exact cellGt_mono hcg hKm

theorem advance {s s' : Side L} {K Km K1 W : Finset (Fin L)} {j : ℕ}
    (D : RS.Diag L) (hr : s.R = QUO2aRun.ownProv s.W.P D) (hr' : s'.R = QUO2aRun.ownProv s'.W.P D)
    (hm : s.cn = fun _ _ => false) (hm' : s'.cn = fun _ _ => false)
    (hw : WRel s.W s'.W) (hf : FltLoc s.fl s'.fl)
    (h0 : ∀ q ∈ birthsAt H j, q.1.Sub q.2.1 ∧ q.2.1.Sub q.2.2)
    (hk0 : Km ⊆ K) (hc : Clock par o H s s' K Km K1 W j)
    (hI : LocInv K (run par o H s j) (run par o H s' j)) :
    LocInv K1 (run par o H s (j+1)) (run par o H s' (j+1)) := by
  have hZ := pass (locOps par) hw hf hk0 hc hI
  have hk : (run par o H s' j).Y.st.k = (run par o H s j).Y.st.k := hI.y.1.elim fun e _ => e.k_eq
  have hreg := hI.reg
  have hcfg : cfg s'.W.par (run par o H s' j).Y.st.k = cfg s.W.par (run par o H s j).Y.st.k := by
    rw [hw.par, hk]
  refine ⟨?_, ?_, ?_⟩
  · rw [run_succ, run_succ]
    show LocY K1
      (QUO2aRun.opStepT s.W.P (cfg s.W.par (run par o H s j).Y.st.k) (zst par o H s j) (run par o H s j).F
          (birthsAt H j) (fun i => s.R j ((birthsAt H j).get i) (zst par o H s j))
          (fun i => s.cn j ((birthsAt H j).get i))).1
      (QUO2aRun.opStepT s'.W.P (cfg s'.W.par (run par o H s' j).Y.st.k) (zst par o H s' j) (run par o H s' j).F
          (birthsAt H j) (fun i => s'.R j ((birthsAt H j).get i) (zst par o H s' j))
          (fun i => s'.cn j ((birthsAt H j).get i))).1
    rw [hcfg, hreg]
    rw [hr,hr',hm,hm']
    have hmatch : regN par o H s' j = regN par o H s j := by
      unfold regN
      rw [hcfg,hreg]
    have ha := hc.a'
    rw [hmatch] at ha
    have hPa : s'.W.P.a = s.W.P.a := congrArg (fun Q : PX.Params => Q.a)
      (a₁ := { s'.W.P with rq := s.W.P.rq }) (a₂ := s.W.P) hw.P
    exact strong D hPa hZ hc.inter hc.inter' h0 hc.box hc.sep hc.a ha
  · rw [run_succ, run_succ]
    show I1OpStep.cc (I1OpStep.commitBs (cfg s'.W.par (run par o H s' j).Y.st.k) (run par o H s' j).F (birthsAt H j)) =
      I1OpStep.cc (I1OpStep.commitBs (cfg s.W.par (run par o H s j).Y.st.k) (run par o H s j).F (birthsAt H j))
    rw [hcfg, hreg]
  · rw [run_succ, run_succ]
    refine gate _ s.W s'.W s.ω s'.ω o _ _ _ _ (birthsAt H j) K K1 Km hw
      (hc.box.kw.trans (hc.box.wv.trans hk0)) hZ.1 hI.gt fun q hq hB => ?_
    have hBS : clip L q.2.1 ⊆ clip L q.2.2 := QUP4.clip_mono (h0 q hq).2
    have hnear : I1RLStepAux.NearK K1 q := by
      obtain ⟨z, hz⟩ := hB
      exact ⟨z, Finset.mem_inter.2 ⟨hBS (Finset.mem_inter.1 hz).1, (Finset.mem_inter.1 hz).2⟩⟩
    have hBn : (clip L q.2.1).Nonempty := hB.mono Finset.inter_subset_left
    have hn := QPRLV2.nearK_mono hc.box.kw hnear
    exact ⟨hc.a.read q hq hBn hn,hc.a'.read q hq hBn hn,hc.radius q hq hB⟩

end QAExterior
