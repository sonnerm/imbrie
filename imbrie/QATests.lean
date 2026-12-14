import imbrie.QFT2sClsTests
import imbrie.QFT2sAuditR3Core
import imbrie.QFTyIZone
import imbrie.QPT2Cover
import imbrie.QXFinal3

/-! # Tests of the completed class run below the current clock

A prefix of the operator hypotheses suffices to construct the two-run context
up to its endpoint, without using the operator hypothesis at that endpoint.
This allows the class step to read its earlier gap tests without invoking a
global class step theorem.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open ImbrieModel PX PX.RS QXFinal3 QPT2Cover

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : Par) {γ : ℝ}

/-- The class clocks, formal locality and completed-pass comparisons up to
the endpoint of a prefix of the two operator hypotheses. -/
theorem ctx_of_opBelow (hγ : (F3g Crec P q).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx}
    {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx} (hj : 1 ≤ j)
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : QPT2Cat.T2Class}
    (hc : QPRLT2.LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c)
    (k : ℕ) (hk : k < j + 1)
    (hop : ∀ m < k, QRD3B.OpInAt (T3g Crec P q) (F3g Crec P q) γ L ω j i c m) :
    QRD3B.Ctx (T3g Crec P q) (F3g Crec P q) γ 0 4000 L ω j i c k := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2ofg_ϑ_one Crec P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  let e := key (F3g Crec P q) γ ω L j i
  let K := QULt.KT2 0 (QULd.pF 4000) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c
  let Km := QULt.KmT2 0 (QULd.pF 4000) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c
  have hclF : ∀ n, QLShell.AllClos (Km n) (K n) (QULg.RF (T3g Crec P q) (F3g Crec P q) γ L ω j n).Y := by
    intro n
    have hd := QULt.diamF_F3g P q hγ hf n
    have hm : 617 * QPConstEx.aT (n + 1) ≤ QULd.pF 4000 n := Nat.mul_le_mul_right _ (by norm_num : 617 ≤ 4000)
    exact QLPass.allClos_of_diam hd (fun x hx y h1 h2 =>
      QULk.pass 0 (QULd.pF 4000) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L e j n x hx y
        (h1.trans (by omega)) (h2.trans (by omega)))
  have hmK : ∀ n, Km n ⊆ K n := fun n => QULk.KmT_sub_KT _ _ _ _ L _ j n
  have hKm : ∀ n, K (n + 1) ⊆ Km n := fun n => QULk.KT_succ_sub_KmT _ _ _ _ L _ j n
  induction k with
  | zero =>
    refine QRD3B.ctx_of_Bg P q hγ hf hc hk
      (fun m hm => QULg.cClockG_full hL hϑ hτ rfl hf.1 L j m (by omega) (hclF m))
      (fun m hm => (Nat.not_lt_zero _ hm).elim) ?_ (fun m hm => (Nat.not_lt_zero _ hm).elim)
    intro m hm
    obtain rfl : m = 0 := by omega
    exact QULcH0.iv0_T2 hc (QULn.pos_L i) (fun x hx => QULk.KT_mem _ _ _ _ L _ j hx)
  | succ n ih =>
    have hn : n < j + 1 := by omega
    have hx := ih hn (fun m hm => hop m (by omega))
    have hstep := QRD3B.step_locg P q hγ (by norm_num) le_rfl (by norm_num) hj hf hc hn hx
      (fun m hm => hop m (by omega))
    have hrq := QULt.rqT2B_F3g P q hγ (cp := 4000) (r0 := 0) (by norm_num) le_rfl (by norm_num)
      L ω j i t hj hf c hc n hn
    have hiv := hx.2.2.1 n le_rfl
    have midn := QPS6eIv.midStep2F hL hϑ hτ rfl hf.1 hmK (by omega : n ≤ j) (hclF n) hstep hrq hiv
    have ivn := QPS6eIv.ivStep2F hL hϑ hτ rfl hf.1 (Q := QPT2Code.QIv e) hc.1
      (fun a => QULt.KmT2_sub_clip _ _ _ _ L ω j _ c a) hmK hKm (by omega : n ≤ j)
      (QULk.margin _ _ _ _ L _ j n) (hclF n) hstep hrq hiv
    refine QRD3B.ctx_of_Bg P q hγ hf hc hk hx.1 ?_ ?_ ?_
    · intro m hm
      apply (QPS6eIv.c2F_id_iff (T3g Crec P q) (F3g Crec P q) γ L _ _ _ K Km m).1
      rcases Nat.lt_or_ge m n with h | h
      · exact hx.2.1 m h
      · obtain rfl : m = n := by omega
        exact hstep
    · intro m hm
      rcases Nat.lt_or_ge m (n + 1) with h | h
      · exact hx.2.2.1 m (by omega)
      · obtain rfl : m = n + 1 := by omega
        exact ivn
    · intro m hm
      rcases Nat.lt_or_ge m n with h | h
      · exact hx.2.2.2.1 m h
      · obtain rfl : m = n := by omega
        exact midn

/-- At an earlier clock the assigned items on both sides lie in the
comparison region. The resulting equality of spectra transports the actual
birth test to the completed class run. -/
theorem clsGapBelow (hγ : (F3g Crec P q).InRange γ) :
    QFT2sClsTests.ClsGapBelowStmt Crec P q γ := by
  intro L ω j i t hj hf c hc k hk _ hop m hm b hb hbox
  have hx := ctx_of_opBelow P q hγ hj hf hc k hk hop
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2ofg_ϑ_one Crec P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  have hB := QULn.meet_F3g P q hγ L ω j i t hf c hc m b hb
  let e := key (F3g Crec P q) γ ω L j i
  have hS := QUFinP.hSm_Bg (Crec := Crec) P q γ (cp := 4000) (r0 := 0) le_rfl (by norm_num)
    L e j ω m b.2.2 hbox
  have hfull := hx.1 m (by omega)
  have hlc := hx.2.1 m hm
  have hmid := hx.2.2.2.2.2 m hm
  have hBL := QPLR.birthLoc_chain
    (QULg.midC_full (T := T3g Crec P q) hL hϑ hτ hf.1 L j m (by omega) _)
    hmid (QLRun.LocEq.refl _ _)
    (QPRLV2.AsgIn.mono (hfull.rest.st.asg b (QPLR.trips_full hc hb) hB) hS)
    (QPRLV2.AsgIn.mono (hlc.rest.st.asg b hb hB hS) hS)
  have hlam := QPGLoc.lam_eq_of_birthLoc
    (P := (QPT2Cat.wpar (T3g Crec P q) (F3g Crec P q) γ ω).P)
    (P' := (QPT2Cat.wpar (T3g Crec P q) (F3g Crec P q) γ (QPT2Cat.ext (QPT2Cat.QuC e) ω)).P)
    rfl hBL (clip L b.2.1) (clip L b.2.2)
  unfold QPS6eIv.Z2F QPS6eIv.zS at hlam
  rw [QPS6eLgR.runF_id_eq] at hlam
  exact QPD3.gapOK_cls hL hϑ hτ hf.1 hc hb hbox
    (QULg.clock_frun (T := T3g Crec P q) (F := F3g Crec P q) (γ := γ) (L := L)
      (QPT2Cat.Qu e) c (QPT2Cat.ext (QPT2Cat.QuC e) ω) m) hlam

/-- The gap-test hypothesis of the class comparison, from the coupling
range alone. -/
theorem clsTests (hγ : (F3g Crec P q).InRange γ) :
    QFT2sR3Frz.ClsTestsStmt Crec P q γ :=
  QFT2sClsTests.clsTests_of_gapBelow Crec P q γ hγ (clsGapBelow P q hγ)

/-- The point core bound at 833 already implies support in the guard alone:
the earlier operator clauses remove the free sites, and the earlier gap
tests remove the comparison zone. In particular no stronger core estimate
is needed when the class comparison uses a different zone constant. -/
theorem coreSKc_of_coreSK (hγ : (F3g Crec P q).InRange γ) {par' : I1FRun.Params}
    {K : ℕ → CD.Key → Prop} (hpt : QFT2sAuditR2.CoreSK Crec K P q par' γ) (cp : ℕ) :
    QFT2sAuditR3Core.CoreSKc Crec K cp P q par' γ := by
  intro L e r ω H μ j hW hK y t ht ht1 hy hop τ a hL hR hb ha hnt
  have hleg := QUDRFin.legal_F3g P q hγ
  have hJ := QUSur.jOf_wit hleg hW
  have hL0 : 0 < L := by
    obtain ⟨z, _⟩ := τ.2
    exact Nat.zero_lt_of_lt z.isLt
  have hzone := QFTyIZone.zoneLt Crec P q par' γ hγ L e r ω H μ j hW hL0 y t (by omega) hy.2.2
  have hlow := QUSur.clockLoc_upto hleg (QUSur.hCA_F3g (Crec := Crec) P q γ) hW
    ((F3g Crec P q).D L) y (QUSup.locRun_start (F3g Crec P q) γ L e r y) (M := t) (by omega) hop
  have he := QRCLP.edgeReadsAt_low hleg.valid.ε_pos.le QRCLP.compPrimFlipS hW
    ((F3g Crec P q).D L) y (by omega) hlow
  have hstrip := hpt L e r ω H μ j hW hK y t ht ht1 hy hop τ a hL hR hb ha hnt
  have hfar := QRCov.supp_of_compl ((he a hnt).mono Finset.subset_union_right) hstrip
  exact QRCSD.supp_mono (QRCov.supp_of_compl (hzone.1 τ a ha) hfar)
    (Finset.subset_union_left.trans Finset.subset_union_left)

/-- Only the formal half of the class core comparison remains once the
point core estimate of record is available. -/
theorem clsCore_of_pt_formal (hγ : (F3g Crec P q).InRange γ)
    (hpt : QFT2sAuditR2.CoreSK Crec QFT2sAuditR2.KQ P q (T3g Crec P q).fp γ)
    (hform : QFT2sAuditR3Core.ClsCoreF (T3g Crec P q) (F3g Crec P q) γ 0 4000) :
    QFT2sClsBk.ClsCoreB (T3g Crec P q) (F3g Crec P q) γ 0 4000 :=
  QFT2sAuditR3Core.clsCoreB_iff.mpr
    ⟨QFT2sAuditR3Core.clsCoreC_of_pt Crec P q γ hγ (coreSKc_of_coreSK P q hγ hpt 4000)
      (clsTests P q hγ), hform⟩

end QATests
