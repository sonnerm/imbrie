import imbrie.QATests
import imbrie.QFStFrz
import imbrie.QFT2sR3Frz
import imbrie.QFTyIR3
import imbrie.QPRLT1
import imbrie.QPRLT2
import imbrie.QPT1Price
import imbrie.QPT2Cover
import imbrie.QXFinal3

/-! # The formal strip at canonical principal witnesses

For a principal with a capped shell, the formal state in the class comparison is
a formal point state of the same canonical principal. The two points of interest
are the full sample of the key and the sample with its left exterior coordinate
erased. The second point is needed only at actual capped shells with an interior
left boundary. The formal point estimate can use both the earlier gap tests and
the earlier formal operator clauses.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open ImbrieModel PX PX.PW PX.RS PX.RP QPT1Price QPRLT1 QXFinal3 QPT2Cover QPRLT2
open QFTyIR3 (CanonPrinW)
open QFT2sR3Frz (clsPt)

section Canonical

variable {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {C θ0 β' : ℝ} {K : Count.Consts}
  {L : ℕ} {ω : Disorder} {j : ℕ}

/-- An actual capped shell gives the principal required by the formal row estimate. -/
theorem canonPrinW_of_cap
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hτ : 0 < F.bp.τ0) {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    (hf : CapFail F γ L ω j i t) (r : RowKey) :
    CanonPrinW F par' γ L (key F γ ω L j i) r ω (QPD4.hR F γ ω L j) (SB.mask (F.n γ) ω) j := by
  have hNR : ∀ k < j, I1JPass.NoRef (RT.withRq F.bp (F.P γ) ω 0)
      (FC.xA F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) k).1.st :=
    fun k _ a => FC.legal_not_isLongY_of h F.bp ω hf.1 (F.plus L) (F.D L) k a
  have E := (FC.wRunC_rule_A (o := 0) F.bp (F.plus L) (F.D L) θ0 K (h.hypY hf.1) h.small_θ
    h.compat j par'.ϑ par'.ϑ_one hτ h.valid.ε_pos par' hNR j le_rfl).1
  have hY : (QPT1Def.runT F par' γ L ω (SB.mask (F.n γ) ω) (QPD4.hR F γ ω L j) j).Y.st = St F γ ω L j :=
    (congrArg (fun p => p.1.st) E).symm
  have hR : (QPT1Def.runT F par' γ L ω (SB.mask (F.n γ) ω) (QPD4.hR F γ ω L j) j).F =
      I1OpStep.cc (F.runAt γ ω L j).2 := (congrArg Prod.snd E).symm
  refine ⟨rfl, rfl, grade F γ ω L j i, ?_⟩
  rw [hY, hR]
  refine ⟨i, hf.2.2.1, rfl, ?_, rfl⟩
  exact (sub_add_cancel (boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (St F γ ω L j) i).lo 1).symm

/-- The clock truncation in the row code deletes no records from a canonical history. -/
theorem decH_canonical {e : CD.Key} {r : RowKey} {H : I1Hist.Hist} {μ : ℤ → Bool}
    (hW : RowWit F par' γ L e r ω H μ j) (hH : H = QPD4.hR F γ ω L j) :
    decH r.1 = FH.Hist.restrict (Qiv e) (QPD4.hR F γ ω L j) := by
  rw [decH_of_rowWit hW, hH]
  apply List.filter_eq_self.mpr
  intro β hβ
  have hβ' : β ∈ QPD4.hR F γ ω L j := (List.mem_filter.mp hβ).1
  have hk : β.k < j := I1OpRun.runHist_clock _ _ _ _ _ j β hβ'
  exact decide_eq_true (by omega : β.k < j + 1)

end Canonical

section Formal
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : Par) {γ : ℝ}

/-- A canonical class history equals the decoded point history in full.
Clock truncation is redundant because the canonical history has already
stopped. Consequently the two formal states agree at every clock. -/
theorem zF_eq_formD (hγ : (F3g Crec P q).InRange γ) {L : ℕ} {ω : Disorder}
    (hu : AJGood.UnitBox ω) {j : ℕ} (i : (St (F3g Crec P q) γ ω L j).ord.idx) (c : QPT2Cat.T2Class)
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) (k : ℕ) :
    QRCov.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j i c k =
      QUSur.formD (F3g Crec P q) (T3g Crec P q).fp γ L (key (F3g Crec P q) γ ω L j i)
        (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)) ((F3g Crec P q).D L)
        (clsPt (key (F3g Crec P q) γ ω L j i) ω) k := by
  let F := F3g Crec P q
  let T := T3g Crec P q
  let e := key F γ ω L j i
  let r := QRM12ZL.rKey F γ ω L j e
  have hleg := QUDRFin.legal_F3g P q hγ
  have hτ : 0 < F.bp.τ0 := QPConstEx.τT_pos P.densityBound
  have hQ := QRCC0.key_lo_le (F := F) (γ := γ) (ω := ω) (L := L) (j := j) i
  have hw : RowWit F T.fp γ L e r ω (QPD4.hR F γ ω L j) (SB.mask (F.n γ) ω) j :=
    QPD4.rowWit_canon (par' := T.fp) hleg hτ T.fp.ϑ_one (L := L) hu j (e := e) (j := j) rfl ∅ ∅
  have hh : c.hist = decH r.1 := by
    rw [hc.1, decH_canonical hw rfl]
    unfold QPT2Code.locHist
    rw [QRCC0.QIv_eq_Qiv hQ]
  have hm := QRCC0.maskFn_eq_maskL hc r rfl
  have hp := QPGateL.wpar_eq (T := T) (F := F) (γ := γ) rfl (QPT2Cat.ext (QPT2Cat.QuC e) ω)
  unfold QRCov.ZF QULt.Z2 QUSur.formD QFT2sR3Frz.clsPt
  rw [hh, QRCC0.ofBox_sample_ext, hm, hp]
  rfl

/-- A formal atom of a canonical row cannot read a free decoupled site. -/
theorem formal_edge (hγ : (F3g Crec P q).InRange γ)
    {L : ℕ} {ω : Disorder} {j : ℕ} {e : CD.Key} {r : RowKey} {H : I1Hist.Hist} {μ : ℤ → Bool}
    (hW : RowWit (F3g Crec P q) q.par1 γ L e r ω H μ j)
    (hH : H = QPD4.hR (F3g Crec P q) γ ω L j) (y : coords e → ℝ) (t : ℕ)
    (hop : ∀ m < t, QUSur.OpInForm (F3g Crec P q) q.par1 γ L e r ((F3g Crec P q).D L) y m)
    (a : (QUSur.formD (F3g Crec P q) q.par1 γ L e r ((F3g Crec P q).D L) y t).st.aIdx) :
    MFI.SupportedOn (QRCov.freeDec (QUSur.formD (F3g Crec P q) q.par1 γ L e r
      ((F3g Crec P q).D L) y t) e)ᶜ
      ((QUSur.formD (F3g Crec P q) q.par1 γ L e r ((F3g Crec P q).D L) y t).st.atom a).op := by
  have hL := QUDRFin.legal_F3g P q hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hW.1 L j
  have hdec := decH_canonical hW hH
  have hd := QRCLP.diag_formal_resg P q hL hA (Qiv e) (ofBox e y) (maskL e r) hdec t hop a
  refine QRCL.supp_compl_of_sites fun z hz => QRCL.supp_off_of_diag hd ?_
  exact (QRCLF.flipSt_ZF_res (T3g Crec P q) (F3g Crec P q) γ hL hA (Qiv e) (ofBox e y)
    (maskL e r) hdec (QRCL.dec_of_freeDec hz) t
      ((QRCLF.free_gpassF_iff _ _ z).1 (QRCL.free_of_freeDec hz))).atom a

/-- The required support away from the zone, before removing the free sites
and the part of the zone outside a given guard. -/
def StripAt {L : ℕ} (e : CD.Key) (Km : Finset (Fin L))
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (Z : GState L) : Prop :=
  ∀ τ : I1OpStep.TIx L bs, ¬ clip L (I1VCompose.tS τ) ⊆ Km → ∀ a : Z.st.aIdx,
    AsgAtom Z (I1OpStep.tB τ) a → ¬ (Z.st.atom a).IsTable →
      MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ Km) ∪ QRCov.freeDec Z e) (Z.st.atom a).op

/-- A pointwise, single-clock estimate with earlier tests and operator clauses available. -/
def FormalStep (C : QRPC.ConstRec) [QRPC.Adm C] (P : DisorderLaw) (q : Par) (γ : ℝ)
    (L : ℕ) (e : CD.Key) (r : RowKey) (j : ℕ) (y : coords e → ℝ) : Prop :=
  ∀ k < j, 1 ≤ k →
    QFTyIPC.TestsLt (F3g C P q) q.par1 γ L (ofBox e y) (maskL e r) (decH r.1) e k →
    (∀ m < k, QUSur.OpInForm (F3g C P q) q.par1 γ L e r ((F3g C P q).D L) y m) →
    StripAt e (QUFinP.KmBg C P q 4000 0 L e j k) (I1OpRun.birthsAt (decH r.1) k)
      (QUSur.formD (F3g C P q) q.par1 γ L e r ((F3g C P q).D L) y k)

/-- At a principal witness, the pointwise formal strip suffices for the original
Type I collar clause. In particular, the strip only needs earlier tests and
earlier formal operator clauses. -/
theorem opInForm_of_step (hγ : (F3g Crec P q).InRange γ)
    {L : ℕ} {ω : Disorder} {j : ℕ} {e : CD.Key} {r : RowKey} {H : I1Hist.Hist} {μ : ℤ → Bool}
    (hW : RowWit (F3g Crec P q) q.par1 γ L e r ω H μ j)
    (hp : CanonPrinW (F3g Crec P q) q.par1 γ L e r ω H μ j)
    (hL : 0 < L) (hs : FormalStep Crec P q γ L e r j (QPT2Moment.sample (coords e) ω)) :
    ∀ k < j, QFTyIPC.TestsLt (F3g Crec P q) q.par1 γ L
      (ofBox e (QPT2Moment.sample (coords e) ω)) (maskL e r) (decH r.1) e k →
      QUSur.OpInForm (F3g Crec P q) q.par1 γ L e r ((F3g Crec P q).D L)
        (QPT2Moment.sample (coords e) ω) k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk ht
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · have hC : QUSw.Chain0 (F3g Crec P q) q.par1 γ L e ω μ H :=
        QRCol0.chain0_of _ q.par1 γ L e ω μ H (by show 2 ≤ QPConstEx.aT 1; decide)
          (QRCC0.a12_F3g P q γ ω)
      exact QRCC0.opInForm0_F3g_of_chain P q hγ hW
        (QFTyIR3.keyBdK_of_canonPrinW hL hp).2.1 hC ((F3g Crec P q).D L) _
    have hz := QFTyIOpZ.opInF_zone_F3Bg P q hγ hW hL (cp := 4000) (r0 := 0)
      (by norm_num) le_rfl (by norm_num) (k := k) (by omega)
    intro τ a ha hnt
    by_cases hb : clip L (I1VCompose.tS τ) ⊆ QUFinP.KmBg Crec P q 4000 0 L e j k
    · exact hz.2.2 τ hb a ha
    have hlow := fun m (hm : m < k) => ih m hm (hm.trans hk) (ht.mono hm.le)
    have he := formal_edge P q hγ hW hp.1 _ k hlow a
    have hstrip := hs k hk hk1 ht hlow τ hb a ha hnt
    have hfar := QRCov.supp_of_compl (he.mono Finset.subset_union_right) hstrip
    exact QRCov.supp_of_compl (hz.2.1 τ a ha) hfar

end Formal

section TypeI
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)

/-- The formal strip at the full samples of canonical principal witnesses. -/
def FormalSample (C : QRPC.ConstRec) [QRPC.Adm C] (P : DisorderLaw) : Prop :=
  ∀ γ, (F3g C P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3g C P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j →
    CanonPrinW (F3g C P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L →
    FormalStep C P QUConst.qStar γ L e r j (QPT2Moment.sample (coords e) ω)

/-- Exact reduction of the Type I collar clause to its zone and free-site relaxation. -/
theorem formalSample_iff : FormalSample Crec P ↔ QFTyIR3.FormLeafC Crec P := by
  constructor
  · intro h γ hγ L e r ω H μ j hw hp hL k hk _ ht τ a _ ha hnt
    exact opInForm_of_step P QUConst.qStar hγ hw hp hL (h γ hγ L e r ω H μ j hw hp hL)
      k hk ht τ a ha hnt
  · intro h γ hγ L e r ω H μ j hw hp hL k hk hk1 ht _ τ hn a ha hnt
    have hbox : ¬ (I1WRun.boxS (F3g Crec P QUConst.qStar).bp ((F3g Crec P QUConst.qStar).P γ)
        0 L (k + 1) (I1VCompose.tS τ)).sites ⊆ QPT1Def.resBox e := fun hb =>
      hn (QUFinP.hSm_Bg (Crec := Crec) P QUConst.qStar γ (cp := 4000) (r0 := 0) le_rfl
        (by norm_num) L e j ω k (I1VCompose.tS τ) hb)
    exact QRCSD.supp_mono (h γ hγ L e r ω H μ j hw hp hL k hk hk1 ht τ a hbox ha hnt)
      (Finset.subset_union_left.trans Finset.subset_union_left)

end TypeI

section Class

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : Par) {γ : ℝ}

/-- Clipping at the left physical boundary preserves the whole sample. -/
theorem clsPt_eq_sample {e : CD.Key} (ω : Disorder) (h : CD.lo e = -1) :
    clsPt e ω = QPT2Moment.sample (coords e) ω := by
  unfold clsPt QPT2Cat.QuC
  rw [ite_eq_left h]
  exact (QPRLT1.sample_congr (QPT2Cat.blockEq_ext _ ω)).symm

/-- The class strip can be read at the same canonical row key, at a point
satisfying all of the lower-clock premises of the formal step. -/
theorem clsFormal_of_step (hγ : (F3g Crec P q).InRange γ)
    {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx}
    {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hj : 1 ≤ j) (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : QPT2Cat.T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c)
    (hs : FormalStep Crec P q γ L (key (F3g Crec P q) γ ω L j i)
      (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)) j
      (clsPt (key (F3g Crec P q) γ ω L j i) ω)) (k : ℕ) (hk1 : 1 ≤ k)
    (hop : ∀ m < k, QRD3B.OpInAt (T3g Crec P q) (F3g Crec P q) γ L ω j i c m) :
    StripAt (key (F3g Crec P q) γ ω L j i) (QRCov.KmC (F3g Crec P q) γ 0 4000 L ω j i c k)
      (I1OpRun.birthsAt c.hist k) (QRCov.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j i c k) := by
  have hleg := QUDRFin.legal_F3g P q hγ
  have hτ : 0 < (F3g Crec P q).bp.τ0 := QPConstEx.τT_pos P.densityBound
  have hQ := QRCC0.key_lo_le (F := F3g Crec P q) (γ := γ) (ω := ω) (L := L) (j := j) i
  let e := key (F3g Crec P q) γ ω L j i
  let r := QRM12ZL.rKey (F3g Crec P q) γ ω L j e
  have hW : RowWit (F3g Crec P q) q.par1 γ L e r ω (QPD4.hR (F3g Crec P q) γ ω L j)
      (SB.mask ((F3g Crec P q).n γ) ω) j :=
    QPD4.rowWit_canon (par' := q.par1) hleg hτ q.par1.ϑ_one (L := L) hf.1 j (e := e) (j := j) rfl ∅ ∅
  have hbs := fun m (hm : m ≤ j) => QFT2sZIdB.births_cls_le hc hQ hW hm
  have hz : ∀ m ≤ j, QRCov.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j i c m =
      QUSur.formD (F3g Crec P q) q.par1 γ L e r ((F3g Crec P q).D L) (clsPt e ω) m :=
    fun m _ => zF_eq_formD P q hγ hf.1 i c hc m
  intro τ
  have hkj := QULg.clock_lt hc (List.get_mem _ τ.1)
  have ht : QFTyIPC.TestsLt (F3g Crec P q) q.par1 γ L (ofBox e (clsPt e ω)) (maskL e r)
      (decH r.1) e k := by
    unfold clsPt
    rw [QRCC0.ofBox_sample_ext]
    exact clsTests P q hγ L ω j i t hj hf c hc k (by omega) hk1 hop
  have hlow : ∀ m < k, QUSur.OpInForm (F3g Crec P q) q.par1 γ L e r
      ((F3g Crec P q).D L) (clsPt e ω) m :=
    fun m hm => QFT2sZIdB.xfer_op (hbs m (by omega)) (hz m (by omega)) (hop m hm).2
  have hh := hs k hkj hk1 ht hlow
  rw [← hbs k hkj.le, ← hz k hkj.le] at hh
  exact hh τ

/-- The extra point required for the class calculation. This is needed only
at a capped shell for which erasure actually changes the sample. -/
def FormalInterior (C : QRPC.ConstRec) [QRPC.Adm C] (P : DisorderLaw) (q : Par) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (F3g C P q) γ ω L j).ord.idx)
    (t : ShellIx (St (F3g C P q) γ ω L j).aIdx),
    1 ≤ j → CapFail (F3g C P q) γ L ω j i t →
    ∀ c : QPT2Cat.T2Class, LocData (F3g C P q) γ L ω j (key (F3g C P q) γ ω L j i) c →
    let e := key (F3g C P q) γ ω L j i
    CD.lo e ≠ -1 → clsPt e ω ≠ QPT2Moment.sample (coords e) ω →
    FormalStep C P q γ L e (QRM12ZL.rKey (F3g C P q) γ ω L j e) j (clsPt e ω)

/-- Shared formal estimate for the class core and both pads. -/
theorem clsFormal_of_sample_interior (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (hs : FormalSample Crec P) (hi : FormalInterior Crec P QUConst.qStar γ) :
    QFT2sAuditR3Core.ClsCoreF (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ 0 4000 ∧
    ∀ s, QFStFrz.ClsPadOpF s (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ 0 4000 := by
  let F := F3g Crec P QUConst.qStar
  let T := T3g Crec P QUConst.qStar
  have hall : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t →
      ∀ c : QPT2Cat.T2Class, LocData F γ L ω j (key F γ ω L j i) c → ∀ k, 1 ≤ k →
      (∀ m < k, QRD3B.OpInAt T F γ L ω j i c m) →
      StripAt (key F γ ω L j i) (QRCov.KmC F γ 0 4000 L ω j i c k)
        (I1OpRun.birthsAt c.hist k) (QRCov.ZF T F γ L ω j i c k) := by
    intro L ω j i t hj hf c hc k hk hop
    refine clsFormal_of_step P QUConst.qStar hγ hj hf hc ?_ k hk hop
    let e := key F γ ω L j i
    let r := QRM12ZL.rKey F γ ω L j e
    by_cases h : clsPt e ω = QPT2Moment.sample (coords e) ω
    · have hleg := QUDRFin.legal_F3g P QUConst.qStar hγ
      have hτ : 0 < F.bp.τ0 := QPConstEx.τT_pos P.densityBound
      have hW : RowWit F QUConst.qStar.par1 γ L e r ω (QPD4.hR F γ ω L j) (SB.mask (F.n γ) ω) j :=
        QPD4.rowWit_canon (par' := QUConst.qStar.par1) hleg hτ QUConst.qStar.par1.ϑ_one
          (L := L) hf.1 j (e := e) (j := j) rfl ∅ ∅
      have hp := canonPrinW_of_cap (par' := QUConst.qStar.par1) hleg hτ hf r
      have hstep := hs γ hγ L e r ω _ _ j hW hp (QULn.pos_L i)
      rw [← h] at hstep
      exact hstep
    · exact hi L ω j i t hj hf c hc (fun h0 => h (clsPt_eq_sample ω h0)) h
  exact ⟨fun L ω j i t hj hf c hc k _ hk hop _ τ _ _ => hall L ω j i t hj hf c hc k hk hop τ,
    fun _ L ω j i t hj hf c hc k _ hk hop _ τ _ => hall L ω j i t hj hf c hc k hk hop τ⟩

end Class

end QATests
