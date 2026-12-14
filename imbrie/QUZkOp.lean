import imbrie.QUZkB
import imbrie.QPD3Pass
import imbrie.QPD4Wit
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.I1RLDefs
import imbrie.QLRun
import imbrie.QUZcTwo
import imbrie.QPConstExGeom
import imbrie.QXFinal3
import imbrie.QPRLKey

/-! # QUZkOp · the operator clause from the zone bundle; D4's witness agreement without `opIn`/`opInF`

Log `imbrie/QU_ZK_log.md` §4.

**Generic (any state, any birth list, any zone; no run, no history, no sample):**
* `opIn_zone_in`: `ZInv V` and `GuardSepZ … V` give `opIn` at every birth whose guard clips into `V`;
* `opIn_zone_out`: at EVERY birth, `opIn` up to `Vᶜ` (support in `clip S ∪ Vᶜ`);
* `opInZ_of_zone`: QPD3's `OpInZ Z bs` (full clause) when every guard of `bs` clips into `V`.
These apply verbatim to any state carrying the zone bundle, in particular to D3's class states (`QPD3.OpInS`
is `OpInZ` of `wPassC`, `OpInFCls` is `OpInZ` of `gpassF (Z2 k)`); what the class instances miss is the
zone bundle itself on the class runs (see the log).

**Type I instances at `F3`/`gdB` (`833 ≤ c_p ≤ 4000`, `r0 ≤ 481`, `γ` in range), no residual:**
* `opInLoc_zone_F3B`: on the local completed run at every point `x ∈ Dr` (hence `Dr''`), clock `k ≤ j`, zone
  `V = KmB k`: both forms; `opInLoc_F3B_of_guards`: QUSur's full `OpInLoc` at such `(x, k)` when the guards
  of clock `k` clip into `KmB k`;
* `opInF_zone_F3B`: the same on the local FORMAL run after the pass at the witness sample (`gpassF (fZL k)`).

**D4 without the operator clauses:** `midLoc_F3B` (the two COMPLETED runs agree on `KmB k` after the pass:
witness `QULb.midCR`, `mid` of `ivmidZ_F3B`, local `QUZ.C.midCZ`) is the conclusion of `QUDom.locEq_wit_loc`
with its inputs `opIn`, `opInF` dropped; hence **`witAgreeC_qStar'`** = `QPD4.witAgreeC_qStar` without `opIn`,
`opInF` (only `CanonLowC` left). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZi

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP PX.FH I1OpRun I1OpStep QPRun QPT1Def QPT1Price
  QPRLT1 I1RLDefs QLRun QPConstEx QXFinal3

variable {L : ℕ}

/-! ## 1. Generic -/

section Gen
variable {P : Params} {Z : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)} {V : Finset (Fin L)}

/-- **`opIn` at the births whose guard clips into the zone.** -/
theorem opIn_zone_in (hz : QUSv.ZInv V Z.st) (gs : QUSv.GuardSepZ P Z bs V) (τ : TIx L bs)
    (hS : clip L (I1VCompose.tS τ) ⊆ V) (i : Z.st.aIdx) (hi : AsgAtom Z (tB τ) i) :
    MFI.SupportedOn (clip L (I1VCompose.tS τ)) (Z.st.atom i).op := by
  have hc : bs.get τ.1 ∈ bs := List.get_mem _ _
  have ha : aSupp Z i ⊆ clip L (I1VCompose.tS τ) := (gs.asg _ hc τ.2 hS).atom i hi
  exact ((QUSv.inside_of_zinv hz hS).2.2 i ha).mono ha

/-- **`opIn` up to the complement of the zone, at every birth.** -/
theorem opIn_zone_out (hz : QUSv.ZInv V Z.st) (gs : QUSv.GuardSepZ P Z bs V) (τ : TIx L bs)
    (i : Z.st.aIdx) (hi : AsgAtom Z (tB τ) i) :
    MFI.SupportedOn (clip L (I1VCompose.tS τ) ∪ Vᶜ) (Z.st.atom i).op := by
  have hc : bs.get τ.1 ∈ bs := List.get_mem _ _
  have ha : aSupp Z i ⊆ clip L (I1VCompose.tS τ) ∪ Vᶜ := (gs.out _ hc τ.2).atom i hi
  have hb : Z.st.part.phys (Z.st.atom i).book ⊆ clip L (I1VCompose.tS τ) ∪ Vᶜ :=
    (subset_union_left.trans ha : _)
  refine (hz.atom i).mono ?_
  intro x hx
  rcases Finset.mem_union.1 hx with h | h
  · exact hb h
  · exact Finset.mem_union_right _ h

/-- **QPD3's full `OpInZ` when every guard of the clock clips into the zone.** -/
theorem opInZ_of_zone (hz : QUSv.ZInv V Z.st) (gs : QUSv.GuardSepZ P Z bs V)
    (hS : ∀ τ : TIx L bs, clip L (I1VCompose.tS τ) ⊆ V) : QPD3.OpInZ Z bs :=
  fun τ i hi _ => opIn_zone_in hz gs τ (hS τ) i hi

end Gen

/-! ## 2. Type I at `F3`, gate depth `gdB` -/

section F3B
variable (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}
  {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **The zone bundle of the local completed state after the pass at `x ∈ Dr`**: `ZInv (KmB k)` and
`GuardSepZ` at `KmB k` (no residual). -/
theorem zone_passD_F3B (hγ : (F3 P q).InRange γ) (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (hL0 : 0 < L)
    {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) {x : coords e → ℝ}
    (hx : x ∈ Dr (F3 P q) par' γ L e r) {k : ℕ} (hk : k < j + 1) :
    QUSv.ZInv (QUFinP.KmB P q cp r0 L e j k)
        (QUGCdStmt.passD (F3 P q) par' γ L e r ((F3 P q).D L) x k).st ∧
      QUSv.GuardSepZ ((F3 P q).Pr γ (ofBox e x))
        (QUGCdStmt.passD (F3 P q) par' γ L e r ((F3 P q).D L) x k) (birthsAt (decH r.1) k)
        (QUFinP.KmB P q cp r0 L e j k) :=
  ⟨((zc_run_dom_F3B P q hγ hW hL0 hcp hcp' hr0 hx).2 k hk).s,
    QUZx.gs_dom (QXFinal.legal_X P.densityBound hγ) hW hk
      ((ivmidZ_F3B P q hγ hW hL0 hcp hcp' hr0).2.2.2.1 k hk)
      (QULr.reachAtom_B P q hγ (by omega) hW hk) ((F3 P q).D L) x⟩

/-- **`opIn` on the local completed run at every point of `Dr`, zone form** (`F3`/`gdB`, clocks `k ≤ j`):
at every birth up to `(KmB k)ᶜ`, and exactly at the births whose guard clips into `KmB k`. -/
theorem opInLoc_zone_F3B (hγ : (F3 P q).InRange γ) (hW : RowWit (F3 P q) par' γ L e r ω H μ j)
    (hL0 : 0 < L) {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) {x : coords e → ℝ}
    (hx : x ∈ Dr (F3 P q) par' γ L e r) {k : ℕ} (hk : k < j + 1) :
    (∀ (τ : TIx L (birthsAt (decH r.1) k))
      (i : (QUGCdStmt.passD (F3 P q) par' γ L e r ((F3 P q).D L) x k).st.aIdx),
      AsgAtom (QUGCdStmt.passD (F3 P q) par' γ L e r ((F3 P q).D L) x k) (tB τ) i →
      MFI.SupportedOn (clip L (I1VCompose.tS τ) ∪ (QUFinP.KmB P q cp r0 L e j k)ᶜ)
        ((QUGCdStmt.passD (F3 P q) par' γ L e r ((F3 P q).D L) x k).st.atom i).op) ∧
    (∀ (τ : TIx L (birthsAt (decH r.1) k)), clip L (I1VCompose.tS τ) ⊆ QUFinP.KmB P q cp r0 L e j k →
      ∀ (i : (QUGCdStmt.passD (F3 P q) par' γ L e r ((F3 P q).D L) x k).st.aIdx),
      AsgAtom (QUGCdStmt.passD (F3 P q) par' γ L e r ((F3 P q).D L) x k) (tB τ) i →
      MFI.SupportedOn (clip L (I1VCompose.tS τ))
        ((QUGCdStmt.passD (F3 P q) par' γ L e r ((F3 P q).D L) x k).st.atom i).op) := by
  obtain ⟨hz, gs⟩ := zone_passD_F3B P q hγ hW hL0 hcp hcp' hr0 hx hk
  exact ⟨fun τ i hi => opIn_zone_out hz gs τ i hi, fun τ hS i hi => opIn_zone_in hz gs τ hS i hi⟩

/-- **QUSur's full `OpInLoc` at `(x, k)`** when every guard of clock `k` clips into `KmB k`. -/
theorem opInLoc_F3B_of_guards (hγ : (F3 P q).InRange γ) (hW : RowWit (F3 P q) par' γ L e r ω H μ j)
    (hL0 : 0 < L) {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) {x : coords e → ℝ}
    (hx : x ∈ Dr (F3 P q) par' γ L e r) {k : ℕ} (hk : k < j + 1)
    (hS : ∀ τ : TIx L (birthsAt (decH r.1) k), clip L (I1VCompose.tS τ) ⊆ QUFinP.KmB P q cp r0 L e j k) :
    QUSur.OpInLoc (F3 P q) par' γ L e r ((F3 P q).D L) x k := by
  obtain ⟨hz, gs⟩ := zone_passD_F3B P q hγ hW hL0 hcp hcp' hr0 hx hk
  exact opInZ_of_zone hz gs hS

/-- **`opIn` on the local FORMAL run after the pass at the witness sample, zone form** (`F3`/`gdB`). -/
theorem opInF_zone_F3B (hγ : (F3 P q).InRange γ) (hW : RowWit (F3 P q) par' γ L e r ω H μ j)
    (hL0 : 0 < L) {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) {k : ℕ}
    (hk : k < j + 1) :
    QUSv.ZInv (QUFinP.KmB P q cp r0 L e j k)
        (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω k)).st ∧
    (∀ (τ : TIx L (birthsAt (decH r.1) k))
      (i : (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω k)).st.aIdx),
      AsgAtom (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω k)) (tB τ) i →
      MFI.SupportedOn (clip L (I1VCompose.tS τ) ∪ (QUFinP.KmB P q cp r0 L e j k)ᶜ)
        ((I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω k)).st.atom i).op) ∧
    (∀ (τ : TIx L (birthsAt (decH r.1) k)), clip L (I1VCompose.tS τ) ⊆ QUFinP.KmB P q cp r0 L e j k →
      ∀ (i : (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω k)).st.aIdx),
      AsgAtom (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω k)) (tB τ) i →
      MFI.SupportedOn (clip L (I1VCompose.tS τ))
        ((I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω k)).st.atom i).op) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hI := ivmidZ_F3B P q hγ hW hL0 hcp hcp' hr0
  have hasg : ∀ k' < j + 1, QULh.AsgMR ((F3 P q).Pr γ (QPLR.wL e ω))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω k'))
      (birthsAt (decH r.1) k') (KmG P q QULq.gdB cp r0 L e j k') := fun k' hk' =>
    asgMR_g P q QULq.gdB hL hW hk'
      (fun x hx y h1 h2 => by
        have hp : 762 * aT (k' + 1) ≤ QULd.pF cp k' := Nat.mul_le_mul_right _ (by omega)
        exact QULk.reachMargin r0 _ _ _ L e j k' x hx y (by omega) (by omega))
      (hI.2.2.2.1 k' hk')
  have hz := ((zf_loc_g P q QULq.gdB hL hW hL0 hcp (N := j + 1) le_rfl hasg).2 k hk).s
  have gs := QUSv.GuardSepZ.of_asgMR (hasg k hk)
    (QUGCdReg.reg_runLD hW ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) (by omega))
  exact ⟨hz, fun τ i hi => opIn_zone_out hz gs τ i hi, fun τ hS i hi => opIn_zone_in hz gs τ hS i hi⟩

/-- **The two COMPLETED runs agree on `KmB k` after the pass of every clock `k < j + 1`** (QULb's
`TwoRunsR.midLoc` assembled from the witness's `midCR`, `mid` of `ivmidZ_F3B`, the local `midCZ`): the
conclusion of `QUDom.locEq_wit_loc` without its inputs `opIn`, `opInF`, any `q`, `c_p`, `r0`, `par'`. -/
theorem midLoc_F3B (hγ : (F3 P q).InRange γ) (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (hL0 : 0 < L)
    {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) {k : ℕ} (hk : k < j + 1) :
    LocEq (QUFinP.KmB P q cp r0 L e j k)
      (FC.wPassC par' (WT (F3 P q) par' γ ω)
        (FC.wRunC par' (WT (F3 P q) par' γ ω) ((F3 P q).D L) ω 0
          (FC.fstartY ((F3 P q).Pr γ ω) ((F3 P q).n γ) μ ω 0 L ((F3 P q).plus L)) I1Geom.reg0 H k))
      (FC.wPassC par' (WT (F3 P q) par' γ (QPLR.wL e ω))
        (FC.wRunC par' (WT (F3 P q) par' γ (QPLR.wL e ω)) ((F3 P q).D L) (QPLR.wL e ω) 0
          (FC.fstartY ((F3 P q).Pr γ (QPLR.wL e ω)) ((F3 P q).n γ) (maskL e r) (QPLR.wL e ω) 0 L
            ((F3 P q).plus L)) I1Geom.reg0 (decH r.1) k)) := by
  have hLg := QXFinal.legal_X P.densityBound hγ
  have hI := ivmidZ_F3B P q hγ hW hL0 hcp hcp' hr0
  have hc : QULb.CRunCFR par' (WT (F3 P q) par' γ ω) ((F3 P q).D L) ω 0
      (FC.fstartY ((F3 P q).Pr γ ω) ((F3 P q).n γ) μ ω 0 L ((F3 P q).plus L)) H
      (QUFinP.KB P q cp r0 L e j) (QUFinP.KmB P q cp r0 L e j) (j + 1) :=
    ⟨QULk.KmT_sub_KT r0 _ _ _ L e j, QULk.KT_succ_sub_KmT r0 _ _ _ L e j,
      QULk.w_F3g P q (by omega) hLg r0 (QULq.gd_le_gdB P q γ) L e r ω H μ j hW⟩
  have hcW := QULb.CRunR.ofC rfl (QPLR.wit_hist hW).1 (QPLR.wit_hist hW).2
    (QULb.crunCR_wit hW (QULb.cRunCGR_wit hLg hW hc) (fun k _ => QULk.margin r0 _ _ _ L e j k))
  have hcL := locRunZ hW (QULk.KmT_sub_KT r0 _ _ _ L e j) (QULk.KT_succ_sub_KmT r0 _ _ _ L e j)
    (fun k _ => QULk.margin r0 _ _ _ L e j k) le_rfl hI.2.2.1
  exact QPLR.locEq_trans (QULb.midCR _ _ _ _ _ _ _ _ hcW k hk)
    (QPLR.locEq_trans (hI.2.1 k hk) (QUZ.C.midCZ _ _ _ _ _ _ _ _ hcL k hk).symm)

end F3B

/-! ## 3. D4's witness agreement without the operator clauses -/

section Star
open QPD4 QPRLK
variable {P : DisorderLaw} {γ : ℝ}

/-- **`QPD4.witAgreeC_qStar` without `opIn`, `opInF`**: `WitAgreeC` at `F3 P qStar` from the repaired
`CanonLowC` alone (`QUDom.locEq_wit_loc` replaced by `midLoc_F3B` at `c_p = 4000`, `r0 = 0`). -/
theorem witAgreeC_qStar' (hγ : (F3 P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key} {n : ℕ}
    {r : RowKey''} (hL : 0 < L) (hc : CanonLowC P γ L e r) :
    WitAgreeC (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r := by
  refine ⟨fun ω hω k hk => ?_⟩
  obtain ⟨hu, j, hA, hB, hj, hkey, hm, -⟩ := hω
  have hW : RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 ω
      (hR (F3 P QUConst.qStar) γ ω L j) (SB.mask ((F3 P QUConst.qStar).n γ) ω) j :=
    ⟨hu, hA, rfl, hB, hj, hkey, hm⟩
  have hjo : jOf (F3 P QUConst.qStar).par e = j :=
    QUSur.jOf_wit (QXFinal.legal_X P.densityBound hγ) hW
  have hkj : k < j := by rw [← hjo]; exact hk
  obtain ⟨j', hsub, hcan, hlow⟩ := hc ω _ _ j ⟨hW, j, le_rfl, rfl⟩ k hkj
  have hloc := midLoc_F3B P QUConst.qStar hγ hW hL (cp := 4000) (r0 := 0) (by norm_num) le_rfl
    (by norm_num) (Nat.lt_succ_of_lt hkj)
  have hag := QUDom.locEq_canon_own (r := r) hcan hloc
  refine ⟨j', hsub, ?_, QUDom.pendAgree_of_locEq hag hlow⟩
  obtain ⟨e', -⟩ := hag
  exact e'.k_eq

end Star

end QUZi

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QUZi
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP PX.FH I1OpRun I1OpStep QPRun QPT1Def QPT1Price
  QPRLT1 I1RLDefs QLRun QPConstEx QXFinal3
variable {L : ℕ}
variable (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}
  {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

theorem zone_passD_F3Bg (hγ : (F3g Crec P q).InRange γ) (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) (hL0 : 0 < L)
    {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) {x : coords e → ℝ}
    (hx : x ∈ Dr (F3g Crec P q) par' γ L e r) {k : ℕ} (hk : k < j + 1) :
    QUSv.ZInv (QUFinP.KmBg Crec P q cp r0 L e j k)
        (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k).st ∧
      QUSv.GuardSepZ ((F3g Crec P q).Pr γ (ofBox e x))
        (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k) (birthsAt (decH r.1) k)
        (QUFinP.KmBg Crec P q cp r0 L e j k) :=
  ⟨((zc_run_dom_F3Bg P q hγ hW hL0 hcp hcp' hr0 hx).2 k hk).s,
    QUZx.gs_dom (QXFinal.legal_X P.densityBound hγ) hW hk
      ((ivmidZ_F3Bg P q hγ hW hL0 hcp hcp' hr0).2.2.2.1 k hk)
      (QULr.reachAtom_Bg P q hγ (by omega) hW hk) ((F3g Crec P q).D L) x⟩

theorem opInLoc_zone_F3Bg (hγ : (F3g Crec P q).InRange γ) (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j)
    (hL0 : 0 < L) {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) {x : coords e → ℝ}
    (hx : x ∈ Dr (F3g Crec P q) par' γ L e r) {k : ℕ} (hk : k < j + 1) :
    (∀ (τ : TIx L (birthsAt (decH r.1) k))
      (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k).st.aIdx),
      AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k) (tB τ) i →
      MFI.SupportedOn (clip L (I1VCompose.tS τ) ∪ (QUFinP.KmBg Crec P q cp r0 L e j k)ᶜ)
        ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k).st.atom i).op) ∧
    (∀ (τ : TIx L (birthsAt (decH r.1) k)), clip L (I1VCompose.tS τ) ⊆ (QUFinP.KmBg Crec) P q cp r0 L e j k →
      ∀ (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k).st.aIdx),
      AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k) (tB τ) i →
      MFI.SupportedOn (clip L (I1VCompose.tS τ))
        ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) x k).st.atom i).op) := by
  obtain ⟨hz, gs⟩ := zone_passD_F3Bg P q hγ hW hL0 hcp hcp' hr0 hx hk
  exact ⟨fun τ i hi => opIn_zone_out hz gs τ i hi, fun τ hS i hi => opIn_zone_in hz gs τ hS i hi⟩

end QUZi
