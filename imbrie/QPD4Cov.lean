import imbrie.QPD4
import imbrie.QPCyl
import imbrie.QPRun
import imbrie.QPEvents
import imbrie.QPObs
import imbrie.QPT1Def

/-! # QPD4Cov · D4 repair, cover side: the Type I event at the canonical witness

REPAIR (labelled; nothing existing is changed). `QPT1Def.baseI` takes ANY admissible history `H` and any mask
`μ`. `baseIC` fixes them to the rule's own pair (`QPD4.hR … j`, `SB.mask`). Proved here:

* `baseIC_sub`: `baseIC ⊆ baseI` (so the existing price of `typeI` bounds the new event; the point of the
  repair is that a certificate for `baseIC` only has to work at canonical witnesses, where (R1) is proved,
  `QPD4.r1_canon`).
* **`mem_baseIC`, `typeIC_cover`**: the Type I cover holds verbatim for the canonical event (the proof of
  `QPT1Cover.mem_baseI` already uses the canonical pair; this is a copy with the witness exposed).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPCyl QPRun QPEvents QPObs QPT1Def

namespace QPD4

/-- **REPAIR. The base of the Type I event at the canonical witness.** -/
def baseIC (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) :
    Set Disorder :=
  {ω | AJGood.UnitBox ω ∧ ∃ j, (F.P γ).a (j + 1) = CD.scale e ∧
    PrincipalAt F γ ω e n (runT F par' γ L ω (SB.mask (F.n γ) ω) (hR F γ ω L j) j).Y.st
      (runT F par' γ L ω (SB.mask (F.n γ) ω) (hR F γ ω L j) j).F}

/-- **REPAIR. The canonical Type I event.** -/
def typeIC (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) :
    Set Disorder :=
  cylHull (CD.box e) (baseIC F par' γ L e n)

variable {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {K : Count.Consts}

/-- **The canonical base lies in the base**: its witness is admissible and passes the birth tests
(`rowWit_canon`). -/
theorem baseIC_sub (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (hτ : 0 < F.bp.τ0)
    {par' : I1FRun.Params} (hϑ : ∀ s, s ≤ 1 / 4 → par'.ϑ s = 1) (L : ℕ) (e : CD.Key) (n : ℕ) :
    baseIC F par' γ L e n ⊆ baseI F par' γ L e n := by
  rintro ω ⟨hu, j, hj, hp⟩
  have hW := rowWit_canon (L := L) h hτ hϑ hu j hj ∅ ∅
  exact ⟨hu, hR F γ ω L j, SB.mask (F.n γ) ω, hW.2.1, hW.2.2.1, hW.2.2.2.1, j, hj, hp⟩

theorem typeIC_sub (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (hτ : 0 < F.bp.τ0)
    {par' : I1FRun.Params} (hϑ : ∀ s, s ≤ 1 / 4 → par'.ϑ s = 1) (L : ℕ) (e : CD.Key) (n : ℕ) :
    typeIC F par' γ L e n ⊆ typeI F par' γ L e n :=
  cylHull_subset (cylHull_depOn _ _)
    ((baseIC_sub h hτ hϑ L e n).trans (subset_cylHull _ _))

/-- **The Type I cover at one sample, at the canonical witness** (copy of `QPT1Cover.mem_baseI`). -/
theorem mem_baseIC (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (par' : I1FRun.Params) {Cseed : ℕ} (hB : QPT1Cover.BoxBound F γ Cseed)
    {L : ℕ} {ω : Disorder} (hu : AJGood.UnitBox ω) (hh : F.HardIn L ω) {j : ℕ}
    {i : (F.runAt γ ω L j).1.st.ord.idx} (hi : i ∈ Weak.sel (F.Pr γ ω) (F.runAt γ ω L j).1.st)
    (hlo : PN.lo (F.Pr γ ω) (F.runAt γ ω L j).1.st i ≠ 0)
    (hτ : 0 < F.bp.τ0) (hϑ : ∀ s, s ≤ 1 / 4 → par'.ϑ s = 1) :
    ω ∈ baseIC F par' γ L (regKey F.bp (F.Pr γ ω) j (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i)
      ((F.runAt γ ω L j).1.st.ord.entry i).grade := by
  have hga := QPT1Cover.grade_ge h hu hi
  have hε : 0 < (F.P γ).ε := h.valid.ε_pos
  have hY := h.hypY hu
  have hNR : ∀ i' < j, I1JPass.NoRef (RT.withRq F.bp (F.P γ) ω 0)
      (FC.xA F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) i').1.st :=
    fun i' _ k => FC.legal_not_isLongY_of h F.bp ω hu (F.plus L) (F.D L) i' k
  have hRun := (FC.rule_run_legalY_of h F.bp ω hu 0 (F.plus L) (F.D L)).1 j
  have hG := hRun.1.1.2.1
  have hwin : Weak.win (F.Pr γ ω) (F.runAt γ ω L j).1.st i =
      thrG F.bp (F.P γ) ω 0 (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i :=
    hRun.1.1.2.2.2.2.2.2 i
  obtain ⟨hA, -⟩ := FC.wRunC_rule (o := 0) F.bp (F.plus L) (F.D L) θ0 K hY h.small_θ h.compat j
    par'.ϑ hϑ hτ hε par' hNR j le_rfl
  have hYj : (runT F par' γ L ω (SB.mask (F.n γ) ω) (hR F γ ω L j) j).Y =
      I1OpStep.strip (F.runAt γ ω L j).1 := (congrArg Prod.fst hA).symm
  have hFj : (runT F par' γ L ω (SB.mask (F.n γ) ω) (hR F γ ω L j) j).F =
      I1OpStep.cc (F.runAt γ ω L j).2 := (congrArg Prod.snd hA).symm
  refine ⟨hu, j, rfl, ?_⟩
  rw [hYj, hFj]
  change PrincipalAt F γ ω _ _ (F.runAt γ ω L j).1.st (I1OpStep.cc (F.runAt γ ω L j).2)
  have hV : (F.Pr γ ω).Valid := PX.SH.withRq_valid F.bp h.valid
  have hrq : 0 < (F.Pr γ ω).rq L (F.runAt γ ω L j).1.st.part
      ((F.runAt γ ω L j).1.st.ord.entry i).book (F.runAt γ ω L j).1.st.k :=
    lt_of_lt_of_le h.tau_pos (FC.rq_ge_runY_of h F.bp ω (F.plus L) (F.D L) j i)
  obtain ⟨u, v, huv, -, hag, hlt, heq⟩ := PN.H4 hV hG.wf i hrq hlo
  refine ⟨i, hi, rfl, ?_, rfl, u, v, huv, hag, ?_⟩
  · show (boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i).lo =
      (boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i).lo - 1 + 1
    ring
  · have ha1 : 1 ≤ (F.P γ).a (j + 1) :=
      h.valid.one_le_a0.trans (h.valid.a_mono.monotone (Nat.zero_le _))
    rw [heq] at hlt
    exact QPT1Cover.lt_tI hu hB.Cdim_ge (hB.len_le L ω hu hh j i hi) hga ha1
      (Real.rpow_pos_of_pos hε _).le hwin hlt

/-- **The Type I cover with the canonical event** (the form of `QPLadder.SeedPrices.typeI_cover`). -/
theorem typeIC_cover (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (hτ : 0 < F.bp.τ0)
    (par' : I1FRun.Params) (hϑ : ∀ s, s ≤ 1 / 4 → par'.ϑ s = 1) {Cseed : ℕ}
    (hB : QPT1Cover.BoxBound F γ Cseed) :
    ∀ L e, lowObs F γ L e ⊆ ⋃ n : ℕ, typeIC F par' γ L e (CD.scale e + n) := by
  rintro L e ω ⟨hu, hh, j, i, hi, hlo, rfl⟩
  have hga := QPT1Cover.grade_ge h hu hi
  refine Set.mem_iUnion.2 ⟨((F.runAt γ ω L j).1.st.ord.entry i).grade - (F.P γ).a (j + 1), ?_⟩
  have e1 : CD.scale (regKey F.bp (F.Pr γ ω) j (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i) +
      (((F.runAt γ ω L j).1.st.ord.entry i).grade - (F.P γ).a (j + 1)) =
      ((F.runAt γ ω L j).1.st.ord.entry i).grade := by
    show (F.P γ).a (j + 1) + _ = _
    omega
  rw [e1]
  exact subset_cylHull _ _ (mem_baseIC h par' hB hu hh hi hlo hτ hϑ)

end QPD4
