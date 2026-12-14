import imbrie.I1MRule
import imbrie.I1OpStep

/-!
# I1MRuleCtl: T6's control clause `CtlOK` along the rule's own history (worker T7, task M-3)

T6's split agreement (`I1KRun.splitAgree_clock`) asks at each clock that every core's controls `S ∖ B`
be free sites or `B`s of OLDER cores (`I1KSplitAux.CtlOK`, IS (G3)). This file derives it on the rule's
own run from a register invariant:

* `Nest R` ((G3) on a register): of two current cores, the older has its frozen guard off the younger's
  guard, or inside it and off its quantum interval. `nest_commitOne`, `nest_commitBs`, `nest_step`:
  kept by the commits of a clock under T5's `ClockH` ((A2′)+(G1) `gsub`, (G2) `absorb`, guards of one clock
  disjoint, `B ⊆ S`).
* `ctlOK_of_pairwise`, **`ctlOK_free`**: `CtlOK` at the free sites for every list of interface cores in
  which an older core's guard misses every younger core's `B`; `coreList_pairwise` from `Nest` and (K3).
* **`nest_rX`** ((G3) at every step of the rule's run, with `I1MRule.clockH_rule`), **`ctlAt_rule`**
  (`CtlOK` at every clock `≤ N` of `𝔚` along the rule's history, under the hypotheses of `wRun_rule`).

Log: `imbrie/I1M_log.md`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1MRuleCtl

open MBL ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1MRule
open Birth.Stage (Numerics)

variable {L : ℕ}

/-! ## The nesting of the frozen guards of current cores (IS (G3)) -/

/-- **(G3) on a register**: of two current cores, the older (earlier in the list) has its guard off the
younger's guard, or inside it and off its quantum interval. -/
def Nest (R : PP.Reg) : Prop :=
  R.cores.Pairwise (fun P Q : PP.Core => ¬ P.guard.Meets Q.guard ∨ (P.guard.Sub Q.guard ∧ ¬ P.guard.Meets Q.iv))

theorem nest_commitOne (c : PP.StepCfg) (R : PP.Reg) (C B S : PP.Iv) (hn : Nest R)
    (hg : ∀ P ∈ R.cores, P.guard.Meets S → P.guard.Sub S)
    (ha : ∀ P ∈ R.cores, P.guard.Meets B → P.iv.Sub B) : Nest (R.commitOne c C B S) := by
  show (R.cores.filter (fun P : PP.Core => !decide (P.iv.Sub B)) ++ [(⟨B, c.a, S⟩ : PP.Core)]).Pairwise _
  rw [List.pairwise_append]
  refine ⟨hn.filter _, List.pairwise_singleton _ _, fun P hP N hN => ?_⟩
  rw [List.mem_singleton] at hN
  subst hN
  obtain ⟨hPR, hPB⟩ := List.mem_filter.mp hP
  rw [Bool.not_eq_true', decide_eq_false_iff_not] at hPB
  by_cases hm : P.guard.Meets S
  · exact Or.inr ⟨hg P hPR hm, fun hmB => hPB (ha P hPR hmB)⟩
  · exact Or.inl hm

theorem nest_commitBs (c : PP.StepCfg) : ∀ (bs : List (PP.Iv × PP.Iv × PP.Iv)) (R : PP.Reg), Nest R →
    (∀ q ∈ bs, ∀ P ∈ R.cores, P.guard.Meets q.2.2 → P.guard.Sub q.2.2) →
    (∀ q ∈ bs, ∀ P ∈ R.cores, P.guard.Meets q.2.1 → P.iv.Sub q.2.1) →
    bs.Pairwise (fun q q' => ¬ q.2.2.Meets q'.2.2) → (∀ q ∈ bs, q.2.1.Sub q.2.2) →
    Nest (commitBs c R bs)
  | [], _, hn, _, _, _, _ => hn
  | q :: bs, R, hn, hg, ha, hp, hBS => by
    rw [List.pairwise_cons] at hp
    show Nest (commitBs c (R.commitOne c q.1 q.2.1 q.2.2) bs)
    refine nest_commitBs c bs _ (nest_commitOne c R q.1 q.2.1 q.2.2 hn (hg q List.mem_cons_self)
      (ha q List.mem_cons_self)) ?_ ?_ hp.2 (fun q' hq' => hBS q' (List.mem_cons_of_mem _ hq'))
    · intro q' hq' P hP hm
      have hP' : P ∈ R.cores.filter (fun P : PP.Core => !decide (P.iv.Sub q.2.1)) ++ [(⟨q.2.1, c.a, q.2.2⟩ : PP.Core)] := hP
      rcases List.mem_append.mp hP' with h1 | h1
      · exact hg q' (List.mem_cons_of_mem _ hq') P (List.mem_filter.mp h1).1 hm
      · rw [List.mem_singleton] at h1
        subst h1
        exact absurd hm (hp.1 q' hq')
    · intro q' hq' P hP hm
      have hP' : P ∈ R.cores.filter (fun P : PP.Core => !decide (P.iv.Sub q.2.1)) ++ [(⟨q.2.1, c.a, q.2.2⟩ : PP.Core)] := hP
      rcases List.mem_append.mp hP' with h1 | h1
      · exact ha q' (List.mem_cons_of_mem _ hq') P (List.mem_filter.mp h1).1 hm
      · rw [List.mem_singleton] at h1
        subst h1
        exact absurd (I1UBirth.meets_mono hm (hBS q' (List.mem_cons_of_mem _ hq'))) (hp.1 q' hq')

/-- (G3) through the register step, from T5's register clauses `ClockH` of the clock. -/
theorem nest_step (c : PP.StepCfg) (R : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv)) (hn : Nest R)
    (hC : I1TStep.ClockH (cc R) bs) : Nest (commitBs c (cc R) bs) :=
  nest_commitBs c bs (cc R) hn hC.gsub hC.absorb
    (List.pairwise_iff_get.2 fun i i' h => hC.apart i i' (ne_of_lt h)) hC.BS

/-! ## T6's control clause `CtlOK` from the nesting -/

theorem mem_foldrB {l : List (I1FRun.Core L)} {x : Fin L}
    (h : x ∈ l.foldr (fun Q acc => Q.B ∪ acc) ∅) : ∃ Q ∈ l, x ∈ Q.B := by
  induction l with
  | nil => simp at h
  | cons Q l ih =>
    rw [List.foldr_cons, Finset.mem_union] at h
    rcases h with h | h
    · exact ⟨Q, List.mem_cons_self, h⟩
    · obtain ⟨Q', hQ', hx⟩ := ih h
      exact ⟨Q', List.mem_cons_of_mem _ hQ', hx⟩

theorem foldrB_mem {l : List (I1FRun.Core L)} {x : Fin L} {Q : I1FRun.Core L} (hQ : Q ∈ l)
    (hx : x ∈ Q.B) : x ∈ l.foldr (fun Q acc => Q.B ∪ acc) ∅ := by
  induction l with
  | nil => simp at hQ
  | cons Q' l ih =>
    rw [List.foldr_cons, Finset.mem_union]
    rcases List.mem_cons.mp hQ with rfl | hQ'
    · exact Or.inl hx
    · exact Or.inr (ih hQ')

theorem ctlOK_of_pairwise : ∀ (l : List (I1FRun.Core L)) (d : Finset (Fin L)),
    l.Pairwise (fun P Q => Disjoint P.S Q.B) →
    (∀ P ∈ l, P.S \ P.B ⊆ d ∪ l.foldr (fun Q acc => Q.B ∪ acc) ∅) → I1KSplitAux.CtlOK d l
  | [], _, _, _ => trivial
  | P :: Ps, d, hp, h => by
    rw [List.pairwise_cons] at hp
    refine ⟨?_, ctlOK_of_pairwise Ps (d ∪ P.B) hp.2 fun Q hQ => ?_⟩
    · intro i hi
      have h1 := h P List.mem_cons_self hi
      rw [List.foldr_cons, Finset.mem_union, Finset.mem_union] at h1
      rcases h1 with h2 | h2 | h2
      · exact h2
      · exact absurd h2 (Finset.mem_sdiff.mp hi).2
      · obtain ⟨Q, hQ, hiQ⟩ := mem_foldrB h2
        exact absurd hiQ (Finset.disjoint_left.mp (hp.1 Q hQ) (Finset.mem_sdiff.mp hi).1)
    · intro i hi
      have h1 := h Q (List.mem_cons_of_mem _ hQ) hi
      rw [List.foldr_cons] at h1
      simp only [Finset.mem_union] at h1 ⊢
      tauto

/-- **`CtlOK` at the free sites from (G3)** for any list of interface cores in which an older core's
guard misses every younger core's `B`. -/
theorem ctlOK_free (l : List (I1FRun.Core L)) (hp : l.Pairwise (fun P Q => Disjoint P.S Q.B)) :
    I1KSplitAux.CtlOK (Finset.univ.filter fun i => ∀ P ∈ l, i ∉ P.B) l := by
  refine ctlOK_of_pairwise l _ hp fun P _ i _ => ?_
  by_cases hi : ∀ Q ∈ l, i ∉ Q.B
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  · push Not at hi
    obtain ⟨Q, hQ, hiQ⟩ := hi
    exact Finset.mem_union_right _ (foldrB_mem hQ hiQ)

/-- The interface cores of a register with (G3) and (K3) satisfy the hypothesis of `ctlOK_free`. -/
theorem coreList_pairwise (Y : GState L) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ) (hn : Nest F)
    (hk3 : ∀ Pc ∈ F.cores, Pc.iv.Sub Pc.guard) :
    (I1TCover.coreList Y.st F gt).Pairwise (fun P Q => Disjoint P.S Q.B) := by
  unfold I1TCover.coreList I1TCover.regIn
  rw [List.pairwise_map]
  refine List.Pairwise.filter _ (hn.imp_of_mem fun {P Q} _ hQ hPQ => ?_)
  show Disjoint (clip L P.guard) (clip L Q.iv)
  rcases hPQ with h1 | ⟨-, h2⟩
  · exact Finset.disjoint_of_subset_right (clip_mono (hk3 Q hQ)) (I1UBirth.disjoint_clip h1)
  · exact I1UBirth.disjoint_clip h2

/-! ## Along the rule's own run -/

private theorem nest_of_cc {R : PP.Reg} (h : Nest (cc R)) : Nest R := h

private theorem runStW_zero_snd {P : PX.Params} {par : PP.RegParams} {D : Diag L} {gate : GateRule L}
    {Y0 : GState L} {R0 : PP.Reg} :
    (runStW P par D gate Y0 R0 0).2 = R0 := rfl

private theorem runStW_succ_snd {P : PX.Params} {par : PP.RegParams} {D : Diag L} {gate : GateRule L}
    {Y0 : GState L} {R0 : PP.Reg} (j : ℕ) :
    (runStW P par D gate Y0 R0 (j + 1)).2 =
      (PP.strongRegLog (cfg par (runStW P par D gate Y0 R0 j).1.st.k)
        (oracleG P gate (gpassZ P) (runStW P par D gate Y0 R0 j).1 (runStW P par D gate Y0 R0 j).2)
        (runStW P par D gate Y0 R0 j).2).1 := rfl

section Run
variable (bp : BoxPar) {P : PX.Params} {par : PP.RegParams} {n : Numerics} {C : ℝ} {ω : Disorder}
  {o : ℤ} (plus : Config L) (D : Diag L) (θ0 : ℝ) (K : Count.Consts) (h : SB.Hyp P par n C ω)
  (hSm : P.Small θ0) (hK : P.Compat K)
include h hSm hK

/-- **(G3) along the rule's run**: at every step the register's current cores are nested. -/
theorem nest_rX (j : ℕ) : Nest (rX bp P par n ω o plus D j).2 := by
  induction j with
  | zero =>
    apply nest_of_cc
    rw [rX, runStW_zero_snd, I1OpStart.cc_startReg]
    exact List.Pairwise.nil
  | succ j ih =>
    obtain ⟨-, hR, hwf, hS, hI, hp, -⟩ := inv_rX bp P par n ω o plus D θ0 K h hSm hK j
    have hF := facts (RT.withRq bp P ω o) par (ruleGate bp (RT.withRq bp P ω o) ω o)
      (rX bp P par n ω o plus D j).1 (rX bp P par n ω o plus D j).2 hS hI hp hR
    have hC := clockH_rule (RT.withRq bp P ω o) par (ruleGate bp (RT.withRq bp P ω o) ω o) _ _ hF hwf
      (gc_rX bp P par n ω o plus D j)
    have e := reg_factor (cfg par (rX bp P par n ω o plus D j).1.st.k)
      (oracleG (RT.withRq bp P ω o) (ruleGate bp (RT.withRq bp P ω o) ω o) (gpassZ (RT.withRq bp P ω o))
        (rX bp P par n ω o plus D j).1 (rX bp P par n ω o plus D j).2) (rX bp P par n ω o plus D j).2
    apply nest_of_cc
    rw [rX, runStW_succ_snd, e]
    exact nest_step _ _ _ ih hC

variable (N : ℕ) (ϑ : ℝ → ℝ) (hϑ : ∀ s, s ≤ 1 / 4 → ϑ s = 1) (hτ : 0 < bp.τ0) (hε : 0 < P.ε)
include hϑ hτ hε

/-- **T6's `CtlOK` at every clock `≤ N` of `𝔚` along the rule's own history.** -/
theorem ctlAt_rule (j : ℕ) (hj : j ≤ N) : CtlAt (rRun bp P par n ω o plus D ϑ N j) := by
  have hF := (ident (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j hj).2.1
  have hwf := (inv_rX bp P par n ω o plus D θ0 K h hSm hK j).2.2.1
  apply ctlOK_free
  apply coreList_pairwise
  · rw [hF]
    exact nest_rX bp plus D θ0 K h hSm hK j
  · rw [hF]
    exact fun Pc hPc => (hwf.k3 Pc hPc).1

end Run

end I1MRuleCtl
