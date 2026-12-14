import imbrie.I1OpStep
import imbrie.I1QNat
import imbrie.I1RLDefs
import imbrie.QUNearDef
import imbrie.QUNearStep
import imbrie.QUNvBud
import imbrie.QUNvStep

/-! # QUNvBudRun · the step of the relative budget and the two-run theorem with explicit weights (B4)

Round of 2026-12-08 00:25, worker `QUNv` (`UP_BRIEF2.md`). Log: `QU_NVAL_log.md`.

* `sum_asg`: the atoms of a post-pass state are the unassigned ones and, birth by birth, the assigned ones;
* `StepMod`: the NAMED data of one strong step in budget form: (J6) at the first state, the rotation
  distance `‖T' − T‖ ≤ δT`, Hermitian slices at canonical births, the budget `Ip` of the pending records
  ASSIGNED at the clock, the injection `Tn` of the tables written in the run's mode;
* **`bud_step`**: `Bud G A ρo ρp e₁` and `StepMod` give
  `Bud G (A + Ip + Tn) (ρo + ρp + 2 δT) (ρp + 2 δT) (stepIsoU …)`: the atoms gain the budget of the
  pending records assigned to the new tables (and the run-mode injection); every carried record gains
  `2 δT`; released pending records join the ordinary ledger with the pending budget. With common
  rotations (`δT = 0`) and canonical tables nothing is injected (`bud_step_common`);
* **`bud_run`**: along two provider runs (`QUNv.TwoRun`: any two samples, providers, parameter records with
  the same roster numbers), with budgets given clock by clock by the recursion
  `AP j = A j + Ds j`, `ρoP j = ρo j + ρd j + σ j`, `ρpP j = ρp j + ρR j + σ j`,
  `A (j+1) = AP j + Ip j + Tn j`, `ρo (j+1) = ρoP j + ρpP j + 2 δT j`, `ρp (j+1) = ρpP j + 2 δT j`,
  and the named moduli at each clock (asked only of correspondences within the budget of that clock): at
  every clock `j ≤ N` the two states correspond within `Bud G (A j) (ρo j) (ρp j)`;
* **`read_run`**: hence the two-point bound of the readouts with explicit weights: the read of the
  reference at two labels (`Φ`-type) and the read of the positive atoms of grade `≥ m` (`QUCore.highPos`)
  move by at most `2 · A N`, `A N = A 0 + Σ_{j<N} (Ds j + Ip j + Tn j)` (`A_closed`).
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QUNv

open MBL Matrix ImbrieModel PX PX.PW I1RLDefs I1QNat I1OpStep QUNear

variable {L : ℕ}

/-! ## 1. The atoms of a step, by assignment -/

/-- The unassigned items and, target by target, the assigned ones, are all the items. -/
theorem sum_asg {ι τ : Type} [Fintype ι] [Fintype τ] (asg : ι → Option τ) (f : ι → ℝ)
    {inst : Fintype {i // asg i = none}} {d : ∀ t i, Decidable (asg i = some t)} :
    (@Finset.univ _ inst).sum (fun j : {i // asg i = none} => f j.1) +
        ∑ t, ∑ i, @ite ℝ (asg i = some t) (d t i) (f i) 0 = ∑ i, f i := by
  rw [QUP4Mat.sum_fibres asg f]
  congr 1
  · exact (Finset.sum_subtype (univ.filter fun i => asg i = none) (fun x => by simp) f).symm
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : asg i = some t
    · exact (QUNear.ite_pos' h).trans (QUNear.ite_pos' h).symm
    · exact (QUNear.ite_neg' h).trans (QUNear.ite_neg' h).symm

/-! ## 2. The step of the budget -/

section StepBud
variable {Z Z' : GState L} {P P' : Params} (hm : SameMeta P P') (e : LocIso (UL L) Z Z')
  (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty) (R' : PP.Reg)
  (bs : List QUO2aRun.Trip) (t t' : Fin bs.length → unitaryGroup (Config L) ℂ)
  (cn : TIx L bs → Bool)

/-- **The named data of one strong step, in budget form.** -/
structure StepMod (G ρp δT Ip Tn : ℝ) : Prop where
  hΓ : 0 ≤ P.Γ
  hΓG : P.Γ ≤ G
  hρp : 0 ≤ ρp
  wo : ∀ i, 0 ≤ (Z.st.ord.entry i).weight
  wp : ∀ q, 0 ≤ (Z.st.pend.entry q).weight
  /-- the run's norm invariant at the first state -/
  hJ : PX.J6 P Z.st
  /-- the rotation distance -/
  rot : ‖((QUO2aRun.stepDataT P' Z' R' bs t').Tall : Op L) -
    ((QUO2aRun.stepDataT P Z R' bs t).Tall : Op L)‖ ≤ δT
  /-- Hermitian slices at the births written canonically -/
  hH : ∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
    ((QUO2aRun.stepDataT P Z R' bs t).tCore τ)
    ((QUO2aRun.stepDataT P Z R' bs t).Atab τ) c).IsHermitian
  hH' : ∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
    ((QUO2aRun.stepDataT P Z R' bs t).tCore τ)
    ((QUO2aRun.stepDataT P' Z' R' bs t').Atab τ) c).IsHermitian
  /-- the pending records assigned at the clock, and their budget -/
  asg : ∃ S : TIx L bs → Finset Z.st.pend.idx,
    (∀ τ q, (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ → q ∈ S τ) ∧
    ∑ τ, ∑ q ∈ S τ, ρp * ((Z.st.pend.entry q).weight * G ^ (Z.st.pend.entry q).grade) ≤ Ip
  /-- the injection into the tables written in the run's mode -/
  run : ∑ τ : TIx L bs, (if cn τ = true then 0
    else 2 * ‖(QUO2aRun.stepDataT P Z R' bs t).Atab τ‖ * δT) ≤ Tn

variable {hm e hne hne' R' bs t t' cn} in
/-- **The step of the budget.** -/
theorem bud_step {G A ρo ρp δT Ip Tn : ℝ} (hρo : 0 ≤ ρo)
    (M : StepMod (P := P) (P' := P') (Z := Z) (Z' := Z') R' bs t t' cn G ρp δT Ip Tn)
    (hb : Bud G A ρo ρp e) :
    Bud G (A + Ip + Tn) (ρo + ρp + 2 * δT) (ρp + 2 * δT)
      (stepIsoU hm e hne hne' R' bs t t' cn) := by
  obtain ⟨ηa, hηa, hsum⟩ := hb.atom
  obtain ⟨S, hS, hIp⟩ := M.asg
  have hδ0 : 0 ≤ δT := (norm_nonneg _).trans M.rot
  have hG0 : 0 ≤ G := M.hΓ.trans M.hΓG
  have key := step_item_J6 hm e hne hne' R' bs t t' cn M.hJ hηa hb.ord
    (fun q => hb.pend ⟨q, Finset.subset_univ _, hne q⟩) M.hH M.hH' S hS M.rot (fun _ => False)
    (fun _ h => h.elim)
  have hpow : ∀ p : ℕ, P.Γ ^ p ≤ G ^ p := fun p => pow_le_pow_left₀ M.hΓ M.hΓG p
  -- a carried record: its budget plus `2 δT`
  have carry : ∀ {w ρ : ℝ} (p : ℕ), 0 ≤ w → 0 ≤ ρ →
      ρ * (w * G ^ p) + 2 * (w * P.Γ ^ p) * δT ≤ (ρ + 2 * δT) * (w * G ^ p) := by
    intro w ρ p hw hρ
    have h1 : w * P.Γ ^ p ≤ w * G ^ p := mul_le_mul_of_nonneg_left (hpow p) hw
    have h2 : 2 * (w * P.Γ ^ p) * δT ≤ 2 * (w * G ^ p) * δT :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two) hδ0
    linarith
  refine ⟨⟨fun x => Sum.elim (fun j => ηa j.1)
      (fun τ => tabB P Z R' bs t cn ηa
        (fun q => ρp * ((Z.st.pend.entry q).weight * G ^ (Z.st.pend.entry q).grade)) S δT τ) x,
      fun x => ?_, ?_⟩, fun x => ?_, fun x => ?_⟩
  · have h := key.atom ⟨x, Finset.subset_univ _⟩
    rw [sub_zero] at h
    exact h
  · -- the total of the atoms
    have e1 : (∑ x : (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.aIdx,
          Sum.elim (fun j => ηa j.1)
            (fun τ => tabB P Z R' bs t cn ηa
              (fun q => ρp * ((Z.st.pend.entry q).weight * G ^ (Z.st.pend.entry q).grade)) S δT τ)
            x) =
        ∑ j : {j // (QUO2aRun.stepDataT P Z R' bs t).asgA j = none}, ηa j.1 +
          ∑ τ : TIx L bs, tabB P Z R' bs t cn ηa
            (fun q => ρp * ((Z.st.pend.entry q).weight * G ^ (Z.st.pend.entry q).grade)) S δT τ :=
      Fintype.sum_sum_type _
    rw [e1]
    unfold tabB asgB
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have e2 : ∑ j : {j // (QUO2aRun.stepDataT P Z R' bs t).asgA j = none}, ηa j.1 +
        ∑ τ : TIx L bs, ∑ j, (if (QUO2aRun.stepDataT P Z R' bs t).asgA j = some τ then ηa j else 0) =
          ∑ j, ηa j :=
      sum_asg (QUO2aRun.stepDataT P Z R' bs t).asgA ηa
    have hrun := M.run
    beta_reduce
    linarith
  · -- ordinary records
    have h := key.ord ⟨x, Finset.subset_univ _⟩
    refine h.trans ?_
    rcases x with i | q
    · have hc := carry (Z.st.ord.entry i).grade (M.wo i) hρo
      have hmj : 0 ≤ (Z.st.ord.entry i).weight * G ^ (Z.st.ord.entry i).grade :=
        mul_nonneg (M.wo i) (pow_nonneg hG0 _)
      show ρo * ((Z.st.ord.entry i).weight * G ^ (Z.st.ord.entry i).grade) +
          2 * ((Z.st.ord.entry i).weight * P.Γ ^ (Z.st.ord.entry i).grade) * δT ≤
        (ρo + ρp + 2 * δT) * ((Z.st.ord.entry i).weight * G ^ (Z.st.ord.entry i).grade)
      nlinarith [mul_nonneg M.hρp hmj]
    · have hc := carry (Z.st.pend.entry q.1).grade (M.wp q.1) M.hρp
      have hmj : 0 ≤ (Z.st.pend.entry q.1).weight * G ^ (Z.st.pend.entry q.1).grade :=
        mul_nonneg (M.wp q.1) (pow_nonneg hG0 _)
      refine (le_of_eq (congrArg (fun z : ℝ =>
        ρp * ((Z.st.pend.entry q.1).weight * G ^ (Z.st.pend.entry q.1).grade) + z)
        (QUNear.ite_neg' not_false))).trans ?_
      show ρp * ((Z.st.pend.entry q.1).weight * G ^ (Z.st.pend.entry q.1).grade) +
          2 * ((Z.st.pend.entry q.1).weight * P.Γ ^ (Z.st.pend.entry q.1).grade) * δT ≤
        (ρo + ρp + 2 * δT) * ((Z.st.pend.entry q.1).weight * G ^ (Z.st.pend.entry q.1).grade)
      nlinarith [mul_nonneg hρo hmj]
  · -- pending records that stay
    have h := key.pend x
    refine h.trans ?_
    have hc := carry (Z.st.pend.entry x.1.1).grade (M.wp x.1.1) M.hρp
    refine (le_of_eq (congrArg (fun z : ℝ =>
      ρp * ((Z.st.pend.entry x.1.1).weight * G ^ (Z.st.pend.entry x.1.1).grade) + z)
      (QUNear.ite_neg' not_false))).trans ?_
    exact hc

end StepBud

/-! ## 3. The two-run theorem -/

/-- **The budgets clock by clock**: the recursion of the pass and of the step. -/
structure BudSeq (N : ℕ) (A ρo ρp AP ρoP ρpP ρd σ ρR Ds δT Ip Tn : ℕ → ℝ) : Prop where
  pA : ∀ j, j < N → AP j = A j + Ds j
  po : ∀ j, j < N → ρoP j = ρo j + ρd j + σ j
  pp : ∀ j, j < N → ρpP j = ρp j + ρR j + σ j
  sA : ∀ j, j < N → A (j + 1) = AP j + Ip j + Tn j
  so : ∀ j, j < N → ρo (j + 1) = ρoP j + ρpP j + 2 * δT j
  sp : ∀ j, j < N → ρp (j + 1) = ρpP j + 2 * δT j
  nnP : ∀ j, j < N → 0 ≤ ρoP j

theorem BudSeq.A_closed {N : ℕ} {A ρo ρp AP ρoP ρpP ρd σ ρR Ds δT Ip Tn : ℕ → ℝ}
    (h : BudSeq N A ρo ρp AP ρoP ρpP ρd σ ρR Ds δT Ip Tn) :
    ∀ j, j ≤ N → A j = A 0 + ∑ k ∈ Finset.range j, (Ds k + Ip k + Tn k) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hj' : j < N := Nat.lt_of_succ_le hj
    rw [h.sA j hj', h.pA j hj', ih hj'.le, Finset.sum_range_succ]
    ring

namespace TwoRun
variable {T : TwoRun L}

/-- **The relative budget along two provider runs.** The named moduli of the pass and of the step of clock
`j` are asked of every correspondence of the two states within the budget of that clock. -/
theorem bud_run {N : ℕ} (ok : T.OK N) {G Γ : ℝ}
    {A ρo ρp AP ρoP ρpP ρd σ ρR Ds δT Ip Tn : ℕ → ℝ}
    (hseq : BudSeq N A ρo ρp AP ρoP ρpP ρd σ ρR Ds δT Ip Tn)
    (e0 : LocIso (UL L) (T.rA 0).Y (T.rB 0).Y) (h0 : Bud G (A 0) (ρo 0) (ρp 0) e0)
    (hpass : ∀ j (hj : j < N) (e : LocIso (UL L) (T.rA j).Y (T.rB j).Y),
      Bud G (A j) (ρo j) (ρp j) e →
      ∃ (ND ηD : ℝ) (ηd Nd : (T.rA j).Y.st.ord.idx → ℝ)
        (rs Ms : QULocNF.AccN T.W.P (T.rA j).Y.st (lF T.W.P (T.rA j).Y) → ℝ),
        PassMod (ctx ok j hj e) (T.πA j) (T.πB j) G Γ (ρo j) (ρp j) (ρd j) (σ j) (ρR j) (Ds j) ND
          ηD ηd Nd rs Ms)
    (hstep : ∀ j, j < N → ∀ e1 : LocIso (UL L) (T.zA j) (T.zB j),
      Bud G (AP j) (ρoP j) (ρpP j) e1 →
      StepMod (P := T.W.P) (P' := T.W'.P) (Z := T.zA j) (Z' := T.zB j) (T.reg j) (T.bs j) (T.tA j)
        (T.tB j) (T.cnj j) G (ρpP j) (δT j) (Ip j) (Tn j)) :
    ∀ j, j ≤ N → ∃ e : LocIso (UL L) (T.rA j).Y (T.rB j).Y,
      Bud G (A j) (ρo j) (ρp j) e ∧ (T.rB j).F = (T.rA j).F :=
  run_inv ok (fun j _ _ e => Bud G (A j) (ρo j) (ρp j) e)
    (fun j _ _ e => Bud G (AP j) (ρoP j) (ρpP j) e) e0 h0
    (fun j hj e he => by
      obtain ⟨ND, ηD, ηd, Nd, rs, Ms, M⟩ := hpass j hj e he
      have h := bud_pass M he
      rw [← hseq.pA j hj, ← hseq.po j hj, ← hseq.pp j hj] at h
      exact h)
    (fun j hj e1 he1 => by
      have h := bud_step (hm := T.hm) (hne := ok.nePA j hj) (hne' := ok.nePB j hj)
        (hseq.nnP j hj) (hstep j hj e1 he1) he1
      rw [← hseq.sA j hj, ← hseq.so j hj, ← hseq.sp j hj] at h
      exact h)

/-- **The two-point bound of the readouts, with explicit weights**: the read of the reference at two
labels and the read of the positive atoms of grade `≥ m` move, between the two runs at clock `N`, by at
most `2 · (A 0 + Σ_{j<N} (Ds j + Ip j + Tn j))`. -/
theorem read_run {N : ℕ} (ok : T.OK N) {G Γ : ℝ}
    {A ρo ρp AP ρoP ρpP ρd σ ρR Ds δT Ip Tn : ℕ → ℝ}
    (hseq : BudSeq N A ρo ρp AP ρoP ρpP ρd σ ρR Ds δT Ip Tn)
    (e0 : LocIso (UL L) (T.rA 0).Y (T.rB 0).Y) (h0 : Bud G (A 0) (ρo 0) (ρp 0) e0)
    (hpass : ∀ j (hj : j < N) (e : LocIso (UL L) (T.rA j).Y (T.rB j).Y),
      Bud G (A j) (ρo j) (ρp j) e →
      ∃ (ND ηD : ℝ) (ηd Nd : (T.rA j).Y.st.ord.idx → ℝ)
        (rs Ms : QULocNF.AccN T.W.P (T.rA j).Y.st (lF T.W.P (T.rA j).Y) → ℝ),
        PassMod (ctx ok j hj e) (T.πA j) (T.πB j) G Γ (ρo j) (ρp j) (ρd j) (σ j) (ρR j) (Ds j) ND
          ηD ηd Nd rs Ms)
    (hstep : ∀ j, j < N → ∀ e1 : LocIso (UL L) (T.zA j) (T.zB j),
      Bud G (AP j) (ρoP j) (ρpP j) e1 →
      StepMod (P := T.W.P) (P' := T.W'.P) (Z := T.zA j) (Z' := T.zB j) (T.reg j) (T.bs j) (T.tA j)
        (T.tB j) (T.cnj j) G (ρpP j) (δT j) (Ip j) (Tn j))
    (m : ℕ) (u v : Config L) :
    |QUCore.dd (T.rB N).Y.st.D u v - QUCore.dd (T.rA N).Y.st.D u v| ≤
        2 * (A 0 + ∑ k ∈ Finset.range N, (Ds k + Ip k + Tn k)) ∧
      |QUCore.highPos (T.rB N).Y.st m u v - QUCore.highPos (T.rA N).Y.st m u v| ≤
        2 * (A 0 + ∑ k ∈ Finset.range N, (Ds k + Ip k + Tn k)) := by
  obtain ⟨e, he, -⟩ := bud_run ok hseq e0 h0 hpass hstep N le_rfl
  have h := he.read m u v
  rw [hseq.A_closed N le_rfl] at h
  exact h

end TwoRun

end QUNv
