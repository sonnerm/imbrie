import imbrie.QPT1Price
import imbrie.QPCBox
import imbrie.GFRun
import imbrie.GFStart
import imbrie.QPRun
import imbrie.QPT1Def

/-! # QPRLBox · package RL, target 1: W1 and (C-box) for the formal records of `baseI`

Round QA, package **RL** (follow-up of T1B); log `QP_RL_log.md`.

The two fields `QPT1Price.T1Hyp.grade_ge` and `T1Hyp.box_le` are about the *formal* records of the
Type I base: the principal is a selected record of the state of `𝔚_{H,μ} = FC.wRunPC` after `j`
steps, for an arbitrary `AdmC` history `H` (not the rule's). T1A proved the run-side versions
(`QPT1Cover.grade_ge`, CBOX's `QPCBox.boxLen`). Here:

* `grade_ge` (W1) holds **outright**, with no hypothesis: the PX clock of `wRunC` after `j` steps is
  `j + 1` for every history (`clock_runT`), and selection reads `a_{X.k} ≤ grade`.
* `box_le` ((C-box)) holds from `FC.LegalRunHyp` and CBOX's two constant conditions, through the
  formal record's own legality: `AdmC` gives `I1Geom.Adm`, hence (`GF.runM_wRunC`) partition
  coherence, the roster invariant ((J2) bookings, (J3) `|Σ| ≤ s p`) and the formal register
  `fReg F.par H j`, which is `WFReg F.par j` (`I1Geom.wfReg`); the start is a metadata start
  (`GF.startM_fstartY`) because the mask is pinned to the sample's (`maskDom`). Then CBOX's generic
  steps (`ctx_len_le`, `boxOf_len_le`, `reach_le_par`) apply verbatim. The run-side proof is not
  reused: it reads the actual run's invariants (`QPFacts.run_inv`), which a formal record does not
  have; the formal-record version needs exactly the metadata invariant of `wRunC`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def

namespace QPRLBox

variable {L : ℕ}

/-- The PX clock of the completed run after `j` steps is the start's plus `j`, for every history. -/
theorem clock_wRunC (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (ω : Disorder) (o : ℤ)
    (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist) (j : ℕ) :
    (FC.wRunC par W D ω o Y0 F0 H j).Y.st.k = Y0.st.k + j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show (FC.wPassC par W (FC.wRunC par W D ω o Y0 F0 H j)).st.k + 1 = Y0.st.k + (j + 1)
    rw [show (FC.wPassC par W (FC.wRunC par W D ω o Y0 F0 H j)).st.k =
      (FC.wRunC par W D ω o Y0 F0 H j).Y.st.k from rfl, ih]
    omega

/-- **The clock of `𝔚_{H,μ}`**: after `j` steps the PX clock is `j + 1` (any `H`, `μ`, `ω`). -/
theorem clock_runT (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (ω : Disorder)
    (μ : ℤ → Bool) (H : I1Hist.Hist) (j : ℕ) : (runT F par' γ L ω μ H j).Y.st.k = j + 1 := by
  unfold runT FC.wRunPC
  rw [clock_wRunC]
  have : (FC.fstartY (WT F par' γ ω).P (F.n γ) μ ω 0 L (F.plus L)).st.k = 1 := rfl
  omega

/-- Membership in `Weak.sel` gives membership in `selSet`. -/
theorem selSet_of_sel {P : Params} {X : State L} {i : X.ord.idx} (hi : i ∈ Weak.sel P X) :
    i ∈ Weak.selSet P X := by
  unfold Weak.sel at hi
  split_ifs at hi with hf
  · exact hf.mem_toFinset.1 hi
  · exact absurd hi (Finset.notMem_empty i)

/-- **W1 for formal records, the field `T1Hyp.grade_ge`** (proved outright, no hypothesis). -/
theorem grade_ge (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) :
    ∀ L e n, (baseI F par' γ L e n).Nonempty → CD.scale e ≤ n := by
  rintro L e n ⟨ω, -, H, μ, -, -, -, j, hj, i, hi, hg, -⟩
  have hs := (selSet_of_sel hi).1
  rw [clock_runT, hg] at hs
  rw [← hj]
  exact hs

/-! ## (C-box) for a formal record -/

section Box
variable {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {K : Count.Consts}

/-- **(C-box) at any state with the metadata invariants** of clock `j`: PX clock `j + 1`, a
well-formed register of step `j`, partition coherence, (J2)/(J3) for the record. Under (R1) and the
seed condition, a selected record has `|Q_g| ≤ C_seed a_{j+1}` (CBOX's argument, state-generic). -/
theorem boxLen_gen (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hR1 : 4 / 3 * (3 * F.par.qp + 24 + F.par.G / F.par.qm) ≤ (F.bp.Cinv : ℝ)) {Cseed : ℕ}
    (hS : (F.bp.Cinv : ℝ) + 2 * ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (F.par.qm - 1) + 2 ≤
      Cseed)
    (ω : Disorder) {X : State L} {R : PP.Reg} {j : ℕ} (hk : X.k = j + 1)
    (hW : PP.WFReg F.par j R) (hp : PCoh X R) (i : X.ord.idx)
    (hB : X.part.IsBooking (X.ord.entry i).book)
    (hc : (X.ord.entry i).book.card ≤ (F.Pr γ ω).s * (X.ord.entry i).grade)
    (hi : i ∈ Weak.sel (F.Pr γ ω) X) :
    (boxG F.bp (F.Pr γ ω) 0 R X i).len ≤ Cseed * (F.P γ).a (j + 1) := by
  have hs : (F.Pr γ ω).s = 3 := h.sched.s
  have hgr := (selSet_of_sel hi).2
  have hlen := QPCBox.ctx_len_le (F.Pr γ ω) F.par j hW hp i hB
  rw [hk] at hlen hgr
  have ha : (F.Pr γ ω).a (j + 1) = F.par.a (j + 1) := h.sched.a _
  have hb : (F.Pr γ ω).b (j + 1) = F.par.a (j + 1 + 1) := h.sched.a _
  have hPa : (F.P γ).a (j + 1) = F.par.a (j + 1) := h.sched.a _
  rw [hs] at hc
  rw [hb] at hgr
  rw [ha] at hlen
  have hratio := F.par.hi_ratio (j + 1)
  have hgR : ((X.ord.entry i).grade : ℝ) ≤ F.par.a (j + 1 + 1) := by exact_mod_cast hgr.le
  have hcR : ((X.ord.entry i).book.card : ℝ) ≤ 3 * ((X.ord.entry i).grade : ℝ) := by
    exact_mod_cast hc
  have e : F.par.G * (F.par.a (j + 1) : ℝ) / F.par.qm =
      F.par.G / F.par.qm * (F.par.a (j + 1) : ℝ) := by ring
  rw [e] at hlen
  have hlin : 4 / 3 * (3 * (F.par.qp * (F.par.a (j + 1) : ℝ)) + 24 * (F.par.a (j + 1) : ℝ) +
      F.par.G / F.par.qm * (F.par.a (j + 1) : ℝ)) =
      4 / 3 * (3 * F.par.qp + 24 + F.par.G / F.par.qm) * F.par.a (j + 1) := by ring
  have hctx0 : ((ctxG (F.Pr γ ω) R X i).len : ℝ) ≤
      4 / 3 * (3 * F.par.qp + 24 + F.par.G / F.par.qm) * F.par.a (j + 1) := by
    linarith only [hlen, hcR, hgR, hratio, hlin]
  have hctx : ((ctxG (F.Pr γ ω) R X i).len : ℝ) ≤ F.bp.Cinv * F.par.a (j + 1) :=
    hctx0.trans (mul_le_mul_of_nonneg_right hR1 (Nat.cast_nonneg _))
  have hbox := QPCBox.boxOf_len_le L (ctxG (F.Pr γ ω) R X i) (reach F.bp (F.Pr γ ω) X.k + 1)
  rw [hk] at hbox
  have hboxR : ((boxG F.bp (F.Pr γ ω) 0 R X i).len : ℝ) ≤
      ((ctxG (F.Pr γ ω) R X i).len : ℝ) + 2 * (reach F.bp (F.Pr γ ω) (j + 1) : ℝ) + 2 := by
    have e2 : boxG F.bp (F.Pr γ ω) 0 R X i =
        boxOf 0 L (ctxG (F.Pr γ ω) R X i) (reach F.bp (F.Pr γ ω) (j + 1) + 1) := by
      unfold boxG; rw [hk]
    rw [e2]
    have h1 : ((boxOf 0 L (ctxG (F.Pr γ ω) R X i) (reach F.bp (F.Pr γ ω) (j + 1) + 1)).len : ℝ) ≤
        ((ctxG (F.Pr γ ω) R X i).len : ℝ) +
          2 * ((reach F.bp (F.Pr γ ω) (j + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast hbox
    rw [Nat.cast_add, Nat.cast_one] at h1
    linarith only [h1]
  have hPa' : ∀ n, (F.Pr γ ω).a n = F.par.a n := fun n => h.sched.a n
  have hr := QPCBox.reach_le_par F.bp (F.Pr γ ω) F.par hPa' (j + 1)
  have hq : 0 < F.par.qm - 1 := sub_pos.mpr F.par.qm_gt
  rw [hPa]
  have ha1 : (1 : ℝ) ≤ F.par.a (j + 1) := by exact_mod_cast F.par.a_pos (j + 1)
  have hreach : (reach F.bp (F.Pr γ ω) (j + 1) : ℝ) ≤
      ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (F.par.qm - 1) * F.par.a (j + 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hq, mul_comm]
    exact hr
  have hfin : ((boxG F.bp (F.Pr γ ω) 0 R X i).len : ℝ) ≤ (Cseed : ℝ) * F.par.a (j + 1) := by
    calc _ ≤ (F.bp.Cinv : ℝ) * F.par.a (j + 1) +
          2 * (((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (F.par.qm - 1) * F.par.a (j + 1)) +
          2 * F.par.a (j + 1) := by linarith only [hboxR, hctx, hreach, ha1]
      _ = ((F.bp.Cinv : ℝ) + 2 * ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (F.par.qm - 1) + 2) *
          F.par.a (j + 1) := by ring
      _ ≤ (Cseed : ℝ) * F.par.a (j + 1) := mul_le_mul_of_nonneg_right hS (Nat.cast_nonneg _)
  exact_mod_cast hfin

/-- **(C-box) for a formal record of `baseI`**: the principal's residual box has
`|Q_g| ≤ C_seed a_{j+1}`. Uses the formal record's own legality (`AdmC`) and the pinned mask. -/
theorem formal_boxLen (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hR1 : 4 / 3 * (3 * F.par.qp + 24 + F.par.G / F.par.qm) ≤ (F.bp.Cinv : ℝ)) {Cseed : ℕ}
    (hS : (F.bp.Cinv : ℝ) + 2 * ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (F.par.qm - 1) + 2 ≤
      Cseed)
    (par' : I1FRun.Params) {L : ℕ} {ω : Disorder} (hu : AJGood.UnitBox ω) {H : I1Hist.Hist}
    (hA : GF.AdmC par' (WT F par' γ ω) (F.D L) ω 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) (SB.mask (F.n γ) ω) ω 0 L (F.plus L)) I1Geom.reg0 H)
    (j : ℕ) (i : (runT F par' γ L ω (SB.mask (F.n γ) ω) H j).Y.st.ord.idx)
    (hi : i ∈ Weak.sel (F.Pr γ ω) (runT F par' γ L ω (SB.mask (F.n γ) ω) H j).Y.st) :
    (boxG F.bp (F.Pr γ ω) 0 (runT F par' γ L ω (SB.mask (F.n γ) ω) H j).F
        (runT F par' γ L ω (SB.mask (F.n γ) ω) H j).Y.st i).len ≤ Cseed * (F.P γ).a (j + 1) := by
  have hY := h.hypY hu
  have hM := GF.startM_fstartY (FC.hypY_withRq F.bp 0 hY) 0 L (F.plus L)
  have hV : (F.Pr γ ω).Valid := PX.SH.withRq_valid F.bp h.valid
  have hAd := (GF.adm_of_admC hA).1
  have hR := GF.runM_wRunC (W := WT F par' γ ω) (D := F.D L) (par := par') (ω := ω) (o := 0)
    hV hAd hM j
  have hW : PP.WFReg F.par j (runT F par' γ L ω (SB.mask (F.n γ) ω) H j).F := by
    have e : (runT F par' γ L ω (SB.mask (F.n γ) ω) H j).F = I1Geom.fReg F.par H j := hR.F
    rw [e]
    exact I1Geom.wfReg hAd j
  exact boxLen_gen h hR1 hS ω (clock_runT F par' γ L ω _ H j) hW hR.pcoh i
    (hR.roster.st.ordBk i) (hR.roster.st.ordJ3 i) hi

/-- **(C-box) for formal records, the field `T1Hyp.box_le`**, at `K.Cseed = C_seed` (CBOX's
conditions (R1) and `C_inv + 2(C_inv + K_cmp + 3)/(q_- − 1) + 2 ≤ C_seed`; CONST's family:
`QPCBoxEx.r1_c`, `QPCBoxEx.seed_c` with `C_seed = 144978`). -/
theorem box_le (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hR1 : 4 / 3 * (3 * F.par.qp + 24 + F.par.G / F.par.qm) ≤ (F.bp.Cinv : ℝ)) {Cseed : ℕ}
    (hS : (F.bp.Cinv : ℝ) + 2 * ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (F.par.qm - 1) + 2 ≤
      Cseed)
    (par' : I1FRun.Params) (KT : QPT1Price.T1Consts) (hK : KT.Cseed = (Cseed : ℝ)) :
    ∀ L e n, (baseI F par' γ L e n).Nonempty → ((CD.hi e - CD.lo e : ℤ) : ℝ) ≤ KT.Cseed * n := by
  rintro L e n ⟨ω, hu, H, μ, hA, hμ, -, j, hj, i, hi, hg, hlo, hhi, -⟩
  have hμ' : SB.mask (F.n γ) ω = μ := hμ
  subst hμ'
  have hb := formal_boxLen h hR1 hS par' hu hA j i hi
  set Q := boxG F.bp (F.Pr γ ω) 0 (runT F par' γ L ω (SB.mask (F.n γ) ω) H j).F
    (runT F par' γ L ω (SB.mask (F.n γ) ω) H j).Y.st i with hQ
  have hlen : CD.hi e - CD.lo e = (Q.len : ℤ) := by
    have h1 : Q.hi = Q.lo + Q.span := rfl
    have h2 : Q.len = Q.span + 1 := rfl
    rw [h2]
    push_cast
    omega
  have hn : (F.P γ).a (j + 1) ≤ n := by
    have hs := (selSet_of_sel hi).1
    rw [clock_runT, hg] at hs
    exact hs
  rw [hlen, hK]
  have : Q.len ≤ Cseed * n := hb.trans (Nat.mul_le_mul_left _ hn)
  push_cast
  exact_mod_cast this

end Box

end QPRLBox
