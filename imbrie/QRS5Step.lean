import imbrie.QUGCfStep
import imbrie.QUZcRun
import imbrie.I1RLDefs
import imbrie.I1RPVal
import imbrie.QLRun
import imbrie.QUO2aRun
import imbrie.I1RLStepAux
import imbrie.I1RLStep
import imbrie.I1RLStepIso
import imbrie.I1RLRun
import imbrie.QLPass
import imbrie.QPRLCov
import imbrie.QPRLV2
import imbrie.QULbSep

/-! # QRS5Step · one strong step of two PROVIDER runs in ZONE form (S7 restatement of `QUGCfStep.stepLocT`)

Round of 2026-12-09, item S5/S7, prefix `QRS5`. Log: `imbrie/QR_S5_log.md`.

`QUGCfStep.stepLocT` takes QULb's `StepSt2R`, whose fields `gs`, `gs'` (`GuardSepR`) carry the GLOBAL
supports `aop`, `pop` (every atom / pending record of the intermediate state exactly on its nominal
support), and whose `osup`, `psup` are global too. Under S1 (`QU_SUP_log.md`) these are false at every
later state of a row with a ring birth (`QU_GCF_log.md` F1). Here the same step is proved from QUZc's zone
form `QUZ.C.StepSt2Z` (booking-only `QUSv.GuardSepZ` + the zone invariants `QUSv.ZInv Zn`, `Zn'` of the two
intermediate states, both holding the value box `Kv`), i.e. the supports are read only inside the zones.

The agreement of the two providers is asked only at the births whose guard meets `Kv` AND lies in `Kv`
(`heq`): QUGCf's form asked it at every birth whose guard meets `Kv`; the step reads it only at births near
the filter box `W`, whose guards lie in `Kv` by `BoxOK.inV`. This is what allows providers that READ the
state (aligned / in-run tested rotations): there the agreement comes from the birth matrices, which agree
when the guard lies in the box (`stepLocTZ_loc`).

* **`stepLocTZ`**: `LocEq Kv` before the step ⟹ `LocEq K` after it, for two provider steps.
* `LocalProv`: a provider that reads the state only through the birth matrix of the birth.
* **`stepLocTZ_loc`**: the same with `heq` replaced by "both providers are the SAME local provider at the
  births near `Kv`" (the in-run tested-provider variant: `QP_D8B_log.md` §3, `QU_GCF_log.md` §1b (a)). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS

namespace QRS5

open I1RLDefs I1RPVal QLRun QUO2aRun QUGCfStep
open PX.FH I1RLStepAux I1RLStep I1RLStepIso QLPass QPRLCov QPRLV2 QULb

variable {L : ℕ}

open I1RLRun in
/-- **One strong step of two provider runs, zone form.** Same births `bs`, same register `R`, same table
modes `cm`; the rotations `rot`, `rot'` any unitaries with the supports `RotSupp` at `Kv`. From `LocEq Kv`
of the two intermediate states, `InterOK` of both, (A0) of the births, QUZc's `StepSt2Z` (zone invariants
at zones `Zn`, `Zn'` holding `Kv`, booking-only `GuardSepZ` at `Kv`, injective new cells, a filter box) and
the agreement of the two providers at the births whose guard meets AND lies in `Kv`: `LocEq K` after the
step. -/
theorem stepLocTZ (D : RS.Diag L) {P : Params} {Z Z' : GState L} {R : PP.Reg}
    {bs : List (PP.Iv × PP.Iv × PP.Iv)} {rot rot' : (PP.Iv × PP.Iv × PP.Iv) → unitaryGroup (Config L) ℂ}
    (cm : (PP.Iv × PP.Iv × PP.Iv) → Bool) {K Kv Zn Zn' : Finset (Fin L)} (hK : K ⊆ Kv)
    (h : LocEq Kv Z Z') (i1 : InterOK Z) (i2 : InterOK Z')
    (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
    (hst : QUZ.C.StepSt2Z P P Z Z' bs bs (FH.Reg.cc R) (FH.Reg.cc R) K Kv Zn Zn')
    (hs : RotSupp rot bs Kv) (hs' : RotSupp rot' bs Kv)
    (heq : ∀ c ∈ bs, (clip L c.2.1).Nonempty → NearK Kv c → clip L c.2.2 ⊆ Kv → rot c = rot' c) :
    LocEq K (OutT P Z R bs rot cm) (OutT P Z' R bs rot' cm) := by
  obtain ⟨e, hv⟩ := h
  have hy : Hyp P P Z Z' bs bs (FH.Reg.cc R) (FH.Reg.cc R) K :=
    { ha := rfl, p2 := i1.1, p2' := i2.1, bb := i1.2, bb' := i2.2, near := rfl, a0 := ha0,
      a0' := ha0, cells := fun _ _ _ => Iff.rfl }
  obtain ⟨W, hW⟩ := hst.box
  have hKZ : K ⊆ Zn := hK.trans hst.hV
  -- the assigned sums of the near tables (they do not see the rotations), zone form
  have hns := QUZ.C.nearStep_ofZ (D := D) R R hy rfl e hv hst.z hst.z' hst.hV hst.hV' hst.gs hst.gs'
    hst.inj hst.inj' hW
  -- the near factors of the two provider steps
  have hfac : NearFactorsR W (gT P Z R bs rot).toStrongData (gT P Z' R bs rot').toStrongData :=
    nearFactorsT hW.wv hW.inV hs hs' hst.gs.sep hst.inj
      (fun c hc hB hn => heq c hc hB (nearK_mono hW.wv hn) (hW.inV c hc hn))
  have hsplit := nearSplit_of_factorsR hfac
  have hsplit' : NearSplit W (withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Tall
      (withT (FH.opData P D Z' bs (FH.Reg.cc R) R) (gT P Z' R bs rot').T).Tall := hsplit
  have hconj : ∀ F : Op L, MFI.SupportedOn K F →
      ((withT (FH.opData P D Z' bs (FH.Reg.cc R) R) (gT P Z' R bs rot').T).Tall : Op L) * F *
          star ((withT (FH.opData P D Z' bs (FH.Reg.cc R) R) (gT P Z' R bs rot').T).Tall : Op L) =
        ((withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Tall : Op L) * F *
          star ((withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Tall : Op L) :=
    fun F hF => conj_of_nearSplit hsplit' (supp_mono hF hW.kw)
  refine (congrArg₂ (LocEq K) (outT_eq P D Z R bs rot cm) (outT_eq P D Z' R bs rot' cm)).mpr
    ⟨isoReval (stepIso (D := D) (D' := D) R R hy (e.mono hK)) _ _ _ _ _ _ _ _,
      valAgree_reval _ _ _ _ _ _ _ _ _ ?_ ?_ ?_⟩
  · rintro ⟨j | τ, hj⟩
    · exact hv.atom ⟨j.1, (aSupp_sub_newA (FH.Reg.cc R) Z j.1).trans (hj.trans hK)⟩
    · have hg := tabE_get hy ⟨τ, hj⟩
      have ha : (FH.opData P D Z' bs (FH.Reg.cc R) R).Atab (tabE hy ⟨τ, hj⟩).1 =
          (FH.opData P D Z bs (FH.Reg.cc R) R).Atab τ := hns.atab τ hj
      have hsupp : MFI.SupportedOn W ((FH.opData P D Z bs (FH.Reg.cc R) R).Atab τ) :=
        hns.atab_supp τ hj
      have hT : (FH.opData P D Z' bs (FH.Reg.cc R) R).tCore (tabE hy ⟨τ, hj⟩).1 =
          (FH.opData P D Z bs (FH.Reg.cc R) R).tCore τ := by
        show clip L (bs.get (tabE hy ⟨τ, hj⟩).1.1).2.1 = clip L (bs.get τ.1).2.1
        rw [hg]
      have hF : (withT (FH.opData P D Z' bs (FH.Reg.cc R) R) (gT P Z' R bs rot').T).Ftab
            (tabE hy ⟨τ, hj⟩).1 =
          (withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Ftab τ := by
        refine (Ftab_withT _ _ _).trans (Eq.trans ?_ (Ftab_withT _ _ _).symm)
        refine (congrArg (fun A : Op L =>
          ((withT (FH.opData P D Z' bs (FH.Reg.cc R) R) (gT P Z' R bs rot').T).Tall : Op L) * A *
            star ((withT (FH.opData P D Z' bs (FH.Reg.cc R) R) (gT P Z' R bs rot').T).Tall : Op L))
          ha).trans ?_
        exact conj_of_nearSplit hsplit' hsupp
      show cond (cm (bs.get (tabE hy ⟨τ, hj⟩).1.1))
          (canonTab ((FH.opData P D Z' bs (FH.Reg.cc R) R).tCore (tabE hy ⟨τ, hj⟩).1)
            ((FH.opData P D Z' bs (FH.Reg.cc R) R).Atab (tabE hy ⟨τ, hj⟩).1))
          ((withT (FH.opData P D Z' bs (FH.Reg.cc R) R) (gT P Z' R bs rot').T).Ftab (tabE hy ⟨τ, hj⟩).1) =
        cond (cm (bs.get τ.1))
          (canonTab ((FH.opData P D Z bs (FH.Reg.cc R) R).tCore τ)
            ((FH.opData P D Z bs (FH.Reg.cc R) R).Atab τ))
          ((withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Ftab τ)
      rw [hg, hT, ha, hF]
  · rintro ⟨i | r, hi⟩
    · have hi1 : oSupp Z i ⊆ Kv := (oSupp_sub_newO (FH.Reg.cc R) Z i).trans (hi.trans hK)
      have hi2 : oSupp Z i ⊆ K := (oSupp_sub_newO (FH.Reg.cc R) Z i).trans hi
      show ((withT (FH.opData P D Z' bs (FH.Reg.cc R) R) (gT P Z' R bs rot').T).Tall : Op L) *
          (Z'.st.ord.entry (e.eo ⟨i, hi1⟩).1).op *
          star ((withT (FH.opData P D Z' bs (FH.Reg.cc R) R) (gT P Z' R bs rot').T).Tall : Op L) =
        ((withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Tall : Op L) *
          (Z.st.ord.entry i).op *
          star ((withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Tall : Op L)
      rw [hv.ord ⟨i, hi1⟩]
      have hb : Z.st.part.phys (Z.st.ord.entry i).book ⊆ K := (Finset.subset_insert _ _).trans hi2
      exact hconj _ (supp_mono (hst.z.ordIn i (hb.trans hKZ)) hb)
    · have hr := pSub_of_newR hy.p2 hy.bb r.1 hi
      have hr1 : pSupp Z r.1 ⊆ Kv ∧ (Z.ori r.1).I.Nonempty := ⟨hr.1.trans hK, hr.2⟩
      show ((withT (FH.opData P D Z' bs (FH.Reg.cc R) R) (gT P Z' R bs rot').T).Tall : Op L) *
          (Z'.st.pend.entry (e.ep ⟨r.1, hr1⟩).1).op *
          star ((withT (FH.opData P D Z' bs (FH.Reg.cc R) R) (gT P Z' R bs rot').T).Tall : Op L) =
        ((withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Tall : Op L) *
          (Z.st.pend.entry r.1).op *
          star ((withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Tall : Op L)
      rw [hv.pend ⟨r.1, hr1⟩]
      have hb : Z.st.part.phys (Z.st.pend.entry r.1).base ⊆ K := (base_sub_pSupp Z r.1).trans hr.1
      exact hconj _ (supp_mono (hst.z.pendIn r.1 (hb.trans hKZ)) hb)
  · intro s
    have hs1 : pSupp Z s.1.1 ⊆ K := (pSupp_sub_newP (FH.Reg.cc R) Z s.1.1).trans s.2.1
    have hs2 : pSupp Z s.1.1 ⊆ Kv ∧ (Z.ori s.1.1).I.Nonempty := ⟨hs1.trans hK, s.2.2⟩
    show ((withT (FH.opData P D Z' bs (FH.Reg.cc R) R) (gT P Z' R bs rot').T).Tall : Op L) *
        (Z'.st.pend.entry (e.ep ⟨s.1.1, hs2⟩).1).op *
        star ((withT (FH.opData P D Z' bs (FH.Reg.cc R) R) (gT P Z' R bs rot').T).Tall : Op L) =
      ((withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Tall : Op L) *
        (Z.st.pend.entry s.1.1).op *
        star ((withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Tall : Op L)
    rw [hv.pend ⟨s.1.1, hs2⟩]
    have hb : Z.st.part.phys (Z.st.pend.entry s.1.1).base ⊆ K := (base_sub_pSupp Z s.1.1).trans hs1
    exact hconj _ (supp_mono (hst.z.pendIn s.1.1 (hb.trans hKZ)) hb)

/-! ## The in-run (local) tested provider -/

/-- **A provider that reads the state only through the birth matrix of the birth** (at clock `j`, birth
`c`): `R j c Z = U j c (birthOp P Z c.1 c.2.1)`. The run's own provider `ownProv P D` is local
(`ownProv_local`), with `U = oRot`. -/
def LocalProv (P : Params) (R : Prov L) : Prop :=
  ∃ U : ℕ → (PP.Iv × PP.Iv × PP.Iv) → Op L → unitaryGroup (Config L) ℂ,
    ∀ j c Z, R j c Z = U j c (birthOp P Z c.1 c.2.1)

open I1RLRun in
/-- **The two providers agree at a birth whose guard lies in the value box**, when both are the same local
provider there: the birth matrices agree (`QPGLoc.birthOp_eq`, from `LocEq Kv` and the assigned items of
the birth in its guard on both sides, `GuardSepZ.asg`). -/
theorem agree_of_local {P : Params} {Z Z' : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    {Kv : Finset (Fin L)} (h : LocEq Kv Z Z') (gs : QUSv.GuardSepZ P Z bs Kv)
    (gs' : QUSv.GuardSepZ P Z' bs Kv) {R : Prov L} (hR : LocalProv P R) (j : ℕ)
    {c : PP.Iv × PP.Iv × PP.Iv} (hc : c ∈ bs) (hB : (clip L c.2.1).Nonempty)
    (hS : clip L c.2.2 ⊆ Kv) : R j c Z = R j c Z' := by
  obtain ⟨U, hU⟩ := hR
  obtain ⟨e, hv⟩ := h
  rw [hU, hU]
  have hbq : P.b Z'.st.k = P.b Z.st.k := QPGLoc.b_eq_of rfl e.k_eq
  rw [QPGLoc.birthOp_eq e hv hbq (AsgIn.mono (gs.asg c hc hB hS) hS) (AsgIn.mono (gs'.asg c hc hB hS) hS)]

open I1RLRun in
/-- **One strong step of two provider runs, zone form, in-run tested provider.** As `stepLocTZ`, with the
agreement replaced by: at every birth whose guard meets `Kv` and lies in `Kv`, the two providers are the
same LOCAL provider `R0` (e.g. both the run's own rotation `sRot` at their own states, or the same aligned
frame read from the birth matrix). -/
theorem stepLocTZ_loc (D : RS.Diag L) {P : Params} {Z Z' : GState L} {R : PP.Reg}
    {bs : List (PP.Iv × PP.Iv × PP.Iv)} {rot rot' : (PP.Iv × PP.Iv × PP.Iv) → unitaryGroup (Config L) ℂ}
    (cm : (PP.Iv × PP.Iv × PP.Iv) → Bool) {K Kv Zn Zn' : Finset (Fin L)} (hK : K ⊆ Kv)
    (h : LocEq Kv Z Z') (i1 : InterOK Z) (i2 : InterOK Z')
    (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
    (hst : QUZ.C.StepSt2Z P P Z Z' bs bs (FH.Reg.cc R) (FH.Reg.cc R) K Kv Zn Zn')
    (hs : RotSupp rot bs Kv) (hs' : RotSupp rot' bs Kv) {R0 : Prov L} (hR0 : LocalProv P R0) (j : ℕ)
    (h1 : ∀ c ∈ bs, (clip L c.2.1).Nonempty → NearK Kv c → clip L c.2.2 ⊆ Kv → rot c = R0 j c Z)
    (h2 : ∀ c ∈ bs, (clip L c.2.1).Nonempty → NearK Kv c → clip L c.2.2 ⊆ Kv → rot' c = R0 j c Z') :
    LocEq K (OutT P Z R bs rot cm) (OutT P Z' R bs rot' cm) :=
  stepLocTZ D cm hK h i1 i2 ha0 hst hs hs' fun c hc hB hn hS => by
    rw [h1 c hc hB hn hS, h2 c hc hB hn hS]
    exact agree_of_local h hst.gs hst.gs' hR0 j hc hB hS

/-- **The run's own provider is local** (`sRot P D Z C B = oRot` of the birth matrix). -/
theorem ownProv_local (P : Params) (D : RS.Diag L) : LocalProv P (ownProv P D) :=
  ⟨fun _ c A => BHFibers.controlled (clip L c.2.1) fun e =>
    D.U (clip L c.2.1) (BHFibers.slice (clip L c.2.1) A e), fun _ _ _ => rfl⟩

end QRS5
