import imbrie.QUDRSupp
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey

/-! # QUDRExt · M3: the extension `Ft := Fe` of the row function, at every clock

Round QA against upstream, prefix `QUDR` (goal 13). Log: `QU_DR_log.md`.

The field `ext : ∀ x ∈ Dr'', Fr'' x = Ft x` of the row data (`QPRLK.FreeRowOn`/`CoreRowOn`, and of
DRAE's `QPDRAe.FreeRowAe`/`CoreRowAe`) has its content in the choice of an extension that is one
formula on the whole product domain, so that the regularity fields `lip`, `der` (M2, M1) can hold
off `Dr''` (DRAE log §4). The extension is QUT1's principal-free value
`Fe = E_ref(labL u_Q) − E_ref(labL v_Q)` of the local state; `QUT1Ref.Fr''_eq_Fe` proves `Fr'' = Fe`
on `Dr''` under `AtomSupp` of the local state. This file supplies `AtomSupp` of the local state at
every clock (not only the first), from the admissibility of the local run:

* `atomSupp_ji`: `AtomSupp` along `wRunC` from a general start, under GF's joint induction hypotheses
  (`AdmC`, `Sched`, `Valid`, `ϑ`, `ε ≥ 0`, `StartM`, `StartS`, `StartH`, `FBf`);
* `LocalAdm F par' γ L e r x`: the start of the local run (canonical start at the free mask `maskL e r`
  at the local sample) satisfies `StartM`, `StartS`, `StartH`, and the local history `decH r.1` is
  `AdmC` for the local run; `atomSupp_runL_adm` (every clock);
* `localAdm_of_canon`: `QUDRSupp.LocalCanon` (local mask = the local sample's own mask, and `AdmC`)
  gives `LocalAdm` (the start clauses by GF at the rule's mask);
* **`mask_iff_collar`**: at a point of `Dr` (and `τ₀ ≤ 1`), the local mask is the local sample's own
  mask iff the collar site `lo e` is hard, `τ₀ ≤ |Γ_{lo e}|`. `Dr` does not constrain `Γ_{lo e}`
  (the section of the product domain at `(lo e, Γ)` is `[−1, 1]`), so `LocalCanon.mask` fails on the
  part of `Dr''` with a soft collar; there `LocalAdm` (free-mask start) is the hypothesis to prove;
* **`ext_of_localAdm`** (M3 at every clock): for a witnessed new row, if the local run is admissible
  at every point of `Dr''`, then `Fr'' = Fe` on `Dr''`; `ext_of_supp` (the form with `AtomSupp` of
  the local state as the hypothesis).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUDRExt

open ImbrieModel PX PX.PW PX.RS PX.FC PX.GF QPT1Price QPRLT1 QPRLK

variable {L : ℕ}

/-- **`AtomSupp` at every clock of `wRunC` from a general start** (GF's joint induction supplies
`SplitDiagC`: `GF.gd_diag_wRunC`). -/
theorem atomSupp_ji {par : I1FRun.Params} {W : I1WRun.WPar} {D : Diag L} {ω : Disorder} {o : ℤ}
    {Y0 : GState L} {F0 : PP.Reg} {H : I1Hist.Hist}
    (hA : AdmC par W D ω o Y0 F0 H) (hS : Sched W.P W.par) (hP : W.P.Valid) (hϑ : par.ϑ = W.ϑ)
    (hε : 0 ≤ W.P.ε) (hs : StartM W.P Y0 F0) (h0 : StartS Y0) (hH : I1TAdmRun.StartH Y0 F0)
    (hB : I1VFrame.FBf Y0.st (I1OpStep.cc F0)) (j : ℕ) :
    QUT1Ref.AtomSupp (wRunC par W D ω o Y0 F0 H j).Y.st :=
  QUDRSupp.atomSupp_wRunC hA hS hP hs h0 j
    (fun i _ => gd_diag_wRunC hA hS hP hϑ hε hs h0 hH hB i) j le_rfl

/-- **The local run of a row at `x` is admissible**: its start (the canonical start at the free mask
`maskL e r`, at the local sample) satisfies GF's start clauses, and the local history `decH r.1` is
`AdmC` for it. A locality statement about the local run; not a clause of `Dr''` (log §2). -/
structure LocalAdm (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (r : RowKey) (x : coords e → ℝ) : Prop where
  startM : StartM (F.Pr γ (ofBox e x))
    (fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
  startS : StartS (fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L))
  startH : I1TAdmRun.StartH
    (fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
  adm : AdmC par' (QPT1Def.WT F par' γ (ofBox e x)) (F.D L) (ofBox e x) 0
    (fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
    (decH r.1)

/-- **`AtomSupp` of the local run at every clock**, at a point of `Dr` where the local run is
admissible. -/
theorem atomSupp_runL_adm {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key}
    {r : RowKey} {x : coords e → ℝ} (hx : x ∈ Dr F par' γ L e r)
    (h : LocalAdm F par' γ L e r x) (k : ℕ) :
    QUT1Ref.AtomSupp (runL F par' γ L e r x k).Y.st := by
  obtain ⟨-, hS, hP, hε⟩ := QUDRSupp.hyp_pr hL (QUDRSupp.unitBox_ofBox hx)
  exact atomSupp_ji (W := QPT1Def.WT F par' γ (ofBox e x)) h.adm hS hP rfl hε h.startM h.startS
    h.startH (I1VAlong.FBf_of_gates_one _ _ fun _ => rfl) k

/-- Where the local mask is the local sample's own mask, the start clauses hold (GF, `HypY`). -/
theorem localAdm_of_canon {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key}
    {r : RowKey} {x : coords e → ℝ} (hx : x ∈ Dr F par' γ L e r)
    (hc : QUDRSupp.LocalCanon F par' γ L e r x) : LocalAdm F par' γ L e r x := by
  obtain ⟨hY, -, -, -⟩ := QUDRSupp.hyp_pr hL (QUDRSupp.unitBox_ofBox hx)
  have hm := hc.mask
  refine ⟨?_, ?_, ?_, hc.adm⟩
  · rw [← hm]; exact startM_fstartY hY 0 L (F.plus L)
  · rw [← hm]; exact startS_fstartY hY 0 L (F.plus L)
  · rw [← hm]; exact startH_fstartY hY 0 L (F.plus L)

/-- **The local mask is the local sample's own mask iff the collar is hard** (at a point of `Dr`,
`τ₀ ≤ 1`): on `Q` by the mask clause of `Dr`, outside `box e` by `Γ = 1`, and at the one site
`lo e` of `box e ∖ Q`, where `maskL` says hard and the sample is free. -/
theorem mask_iff_collar {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}
    {r : RowKey} {x : coords e → ℝ} (hx : x ∈ Dr F par' γ L e r) (hτ : (F.n γ).τ0 ≤ 1) :
    SB.mask (F.n γ) (ofBox e x) = maskL e r ↔
      (F.n γ).τ0 ≤ |transverse (ofBox e x) (CD.lo e)| := by
  have hlo : CD.lo e ∉ QPT1Def.resBox e := by simp [QPT1Def.resBox]
  constructor
  · intro h
    have h1 := congrFun h (CD.lo e)
    simp only [SB.mask, Birth.Stage.hardMask, maskL, hlo, not_false_eq_true, or_true,
      decide_true, decide_eq_true_eq] at h1
    exact h1
  · intro h
    funext y
    simp only [SB.mask, Birth.Stage.hardMask, maskL]
    by_cases hy : y ∈ QPT1Def.resBox e
    · have := hx.2.1 y hy
      simp only [hy, not_true_eq_false, or_false]
      exact decide_eq_decide.mpr this.symm
    · simp only [hy, not_false_eq_true, or_true, decide_true, decide_eq_true_eq]
      by_cases hb : y ∈ CD.box e
      · have hyl : y = CD.lo e := by
          simp only [QPT1Def.resBox, Finset.mem_Icc, not_and_or, not_le] at hy
          simp only [CD.box, Finset.mem_Icc] at hb
          omega
        rw [hyl]; exact h
      · simp [ofBox, QPT2Cat.ofSample, transverse, hb, hτ]

/-- `ext` with `Ft := Fe` from `AtomSupp` of the local state on `Dr''` (`QUT1Ref.Fr''_eq_Fe`). -/
theorem ext_of_supp {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {n : ℕ}
    {r : RowKey''} (hne : (rowBase'' F par' γ L e n r).Nonempty)
    (hs : ∀ x ∈ Dr'' F par' γ L e n r, QUT1Ref.AtomSupp (QUT1Ref.stL F par' γ L e r.1 x)) :
    ∀ x ∈ Dr'' F par' γ L e n r, Fr'' F par' γ L e n r x = QUT1Ref.Fe F par' γ L e r.1 x :=
  fun x hx => QUT1Ref.Fr''_eq_Fe hne hx (hs x hx)

/-- **M3 at every clock**: for a witnessed new row whose local run is admissible at every point of
`Dr''`, the row function is the one formula `Fe` on `Dr''`. -/
theorem ext_of_localAdm {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key} {n : ℕ}
    {r : RowKey''} (hne : (rowBase'' F par' γ L e n r).Nonempty)
    (h : ∀ x ∈ Dr'' F par' γ L e n r, LocalAdm F par' γ L e r.1 x) :
    ∀ x ∈ Dr'' F par' γ L e n r, Fr'' F par' γ L e n r x = QUT1Ref.Fe F par' γ L e r.1 x :=
  fun x hx => QUT1Ref.Fr''_eq_Fe hne hx (atomSupp_runL_adm hL hx.1 (h x hx) _)

end QUDRExt
