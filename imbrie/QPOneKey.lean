import imbrie.CDTail

/-! # QPOneKey · the one-key certificate (Lemma K of `CP2_Register_Readout.md` §7)

Round QA (2026-12-07), designer DP. Design: `QP_design.md` §3 (readout ladder, item R1).

**Lemma K.** If a key `e` with `KeyOK M n e` occurs, then for every `x` in its box the machine
reaches, at index `n + 1`, the state whose only root is the singleton waiting object
`⟨x, x, req = M.a (n+1), wait⟩` (stages `0, …, n-1` empty, stage `n` with the one seed `(e, ·)`).
Hence `ω ∈ BigEv M Ev x (M.a (n+1))` as soon as `ω ∈ Ev e`.

This is a statement about the abstract machine of `CDMachine.lean` only (no run, no law). It is
the certificate used by the readout outside the unit box (null member) and on entirely soft
volumes (mask member); `CP2_Register_Readout.md` §8, MR Lemma M2, RS 3.c.4.
Hypotheses: `KeyOK M n e` (scale `M.a n`, `lo ≤ hi`, `|box| ≤ d·a n`), `occ e`, `x ∈ box e`.
They hold for every singleton key `(M.a n, x, x)` (`keyOK_singleton`): the instance
`one_key_bigEv_singleton` is non-degenerate for every `M`. -/

set_option autoImplicit false

noncomputable section
open ImbrieModel ImbrieModel.CD

namespace QPOneKey

variable (M : Params) (occ : Key → Prop)

/-! ## Empty stages -/

/-- The stage with no key, no seed, no plan. -/
def emptyStage (n : ℕ) : StageData M occ n ⟨∅, ∅⟩ where
  retained := ∅
  seeds := ∅
  plans := ∅
  out := fun P => P.eval uobj
  minimal := by intro i hi; simp at hi
  key_ok := by intro e he; simp at he
  seed_ok := by intro s hs; simp at hs
  seeded := by intro e he; simp at he
  inside := by intro P hP; simp at hP
  cover := by intro u hu; simp [units] at hu
  unique := by intro P hP; simp at hP
  legal := by intro P hP; simp at hP
  stable := by intro P hP; simp at hP
  born_proc := by intro P hP; simp [eligPlans] at hP
  born_tag := by intro P hP; simp [eligPlans] at hP
  born_lo := by intro P hP; simp [eligPlans] at hP
  born_hi := by intro P hP; simp [eligPlans] at hP
  born_len := by intro P hP; simp [eligPlans] at hP
  born_apart := by intro P hP; simp [eligPlans] at hP
  born_wait := by intro P hP; simp [eligPlans] at hP
  born_swallow := by intro P hP; simp [eligPlans] at hP
  born_cores := by intro P hP; simp [eligPlans] at hP
  born_sep := by intro P hP; simp [eligPlans] at hP

theorem nextSt_emptyStage (n : ℕ) :
    nextSt M n ⟨∅, ∅⟩ (emptyStage M occ n).plans (emptyStage M occ n).out = ⟨∅, ∅⟩ := by
  simp [nextSt, survivors, bornCores, eligPlans, emptyStage]

/-- The empty state is reachable at every index. -/
theorem reach_empty : ∀ n, Reachable M occ n ⟨∅, ∅⟩
  | 0 => .zero
  | n + 1 => .step (reach_empty n) ⟨emptyStage M occ n, nextSt_emptyStage M occ n⟩

/-! ## The one-key stage -/

theorem one_le_a (n : ℕ) : 1 ≤ M.a n := M.a0.trans (M.mono.monotone (Nat.zero_le n))

/-- The singleton waiting object at `x` with the next requirement. -/
def oneRoot (n : ℕ) (x : ℤ) : Object := ⟨x, x, le_rfl, M.a (n + 1), true⟩

theorem oneRoot_len (n : ℕ) (x : ℤ) : (oneRoot M n x).len = 1 := by
  simp [oneRoot, Object.len]

theorem oneRoot_mass (n : ℕ) (x : ℤ) : (oneRoot M n x).mass = M.a (n + 1) := by
  simp only [Object.mass, oneRoot_len]
  have := one_le_a M (n + 1)
  simp only [oneRoot]
  omega

/-- The one plan: the atom of the one seed. -/
def onePlan (n : ℕ) (e : Key) (x : ℤ) : Plan Unit' := .atom (.inr (e, oneRoot M n x))

theorem onePlan_eval (n : ℕ) (e : Key) (x : ℤ) :
    (onePlan M n e x).eval uobj = oneRoot M n x := rfl

theorem not_eligible_oneRoot (n : ℕ) (x : ℤ) : ¬ Eligible M n (oneRoot M n x) := by
  rintro ⟨-, -, h⟩
  rw [oneRoot_mass] at h
  exact absurd (M.mono (Nat.lt_succ_self n)) (not_lt.mpr h)

theorem eligPlans_one (n : ℕ) (e : Key) (x : ℤ) :
    eligPlans M n {onePlan M n e x} = ∅ := by
  unfold eligPlans
  rw [Finset.filter_singleton, onePlan_eval]
  simp only [not_eligible_oneRoot M n x, ↓reduceIte]

theorem minimal_singleton (e : Key) (h : lo e ≤ hi e) :
    CertificatePly.Minimal ({e} : Finset Key) lo hi := by
  intro i hi'
  rw [Finset.mem_singleton] at hi'
  subst hi'
  simp only [Finset.erase_singleton, Finset.biUnion_empty, Finset.singleton_biUnion]
  intro h'
  have : lo i ∈ Finset.Icc (lo i) (hi i) := Finset.mem_Icc.mpr ⟨le_rfl, h⟩
  rw [← h'] at this
  simp at this

/-- **The one-key stage**: retained `{e}`, one seed `(e, ⟨x, x, a (n+1), wait⟩)`, one atom plan. -/
def oneStage (n : ℕ) (e : Key) (x : ℤ) (hk : KeyOK M n e) (ho : occ e)
    (hx : lo e ≤ x ∧ x ≤ hi e) : StageData M occ n ⟨∅, ∅⟩ where
  retained := {e}
  seeds := {(e, oneRoot M n x)}
  plans := {onePlan M n e x}
  out := fun P => P.eval uobj
  minimal := minimal_singleton e hk.ordered
  key_ok := by
    intro e' he'
    rw [Finset.mem_singleton] at he'
    subst he'
    exact ⟨hk, ho⟩
  seed_ok := by
    intro s hs
    rw [Finset.mem_singleton] at hs
    subst hs
    refine ⟨Finset.mem_singleton_self e, rfl, rfl, ⟨hx.2, hx.1⟩, ?_⟩
    rw [oneRoot_len]
    have h1 : (1 : ℝ) ≤ M.a n := by exact_mod_cast one_le_a M n
    push_cast
    exact one_le_mul_of_one_le_of_one_le M.hd h1
  seeded := by
    intro e' he'
    rw [Finset.mem_singleton] at he'
    exact ⟨(e, oneRoot M n x), Finset.mem_singleton_self _, he'.symm⟩
  inside := by
    intro P hP
    rw [Finset.mem_singleton] at hP
    subst hP
    intro u hu
    simp only [onePlan, Plan.atoms, Finset.mem_singleton] at hu
    subst hu
    simp [units]
  cover := by
    intro u hu
    simp only [units, Finset.image_empty, Finset.empty_union, Finset.image_singleton,
      Finset.mem_singleton] at hu
    subst hu
    exact ⟨onePlan M n e x, Finset.mem_singleton_self _, by simp [onePlan, Plan.atoms]⟩
  unique := by
    intro P hP P' hP' _ _ _
    rw [Finset.mem_singleton] at hP hP'
    rw [hP, hP']
  legal := by
    intro P hP
    rw [Finset.mem_singleton] at hP
    subst hP
    trivial
  stable := by
    intro P hP P' hP' hne
    rw [Finset.mem_singleton] at hP hP'
    exact absurd (hP.trans hP'.symm) hne
  born_proc := by intro P hP; simp [eligPlans_one] at hP
  born_tag := by intro P hP; simp [eligPlans_one] at hP
  born_lo := by intro P hP; simp [eligPlans_one] at hP
  born_hi := by intro P hP; simp [eligPlans_one] at hP
  born_len := by intro P hP; simp [eligPlans_one] at hP
  born_apart := by intro P hP; simp [eligPlans_one] at hP
  born_wait := by intro P hP; simp [eligPlans_one] at hP
  born_swallow := by intro P hP; simp [eligPlans_one] at hP
  born_cores := by intro P hP; simp [eligPlans_one] at hP
  born_sep := by intro P hP; simp [eligPlans_one] at hP

theorem nextSt_oneStage (n : ℕ) (e : Key) (x : ℤ) (hk : KeyOK M n e) (ho : occ e)
    (hx : lo e ≤ x ∧ x ≤ hi e) :
    nextSt M n ⟨∅, ∅⟩ (oneStage M occ n e x hk ho hx).plans (oneStage M occ n e x hk ho hx).out =
      ⟨{oneRoot M n x}, ∅⟩ := by
  have hb : bornCores M n {onePlan M n e x} (fun P => P.eval uobj) = ∅ := by
    simp [bornCores, eligPlans_one]
  have hs : survivors M n {onePlan M n e x} (fun P => P.eval uobj) = {oneRoot M n x} := by
    unfold survivors
    rw [hb, Finset.filter_singleton, onePlan_eval]
    simp only [not_eligible_oneRoot M n x, not_false_eq_true, ↓reduceIte,
      Finset.image_singleton, onePlan_eval]
    simp
  show nextSt M n ⟨∅, ∅⟩ {onePlan M n e x} (fun P => P.eval uobj) = _
  simp only [nextSt, hs, hb, Finset.union_empty, Finset.filter_empty]

/-- **Lemma K (one occurring key).** -/
theorem one_key_reach {n : ℕ} {e : Key} {x : ℤ} (hk : KeyOK M n e) (ho : occ e)
    (hx : lo e ≤ x ∧ x ≤ hi e) : Reachable M occ (n + 1) ⟨{oneRoot M n x}, ∅⟩ :=
  .step (reach_empty M occ n) ⟨oneStage M occ n e x hk ho hx, nextSt_oneStage M occ n e x hk ho hx⟩

/-- **Lemma K, readout form**: an occurring key with `KeyOK` puts every point of its box into
`BigEv` at the mass `M.a (n+1)`. -/
theorem one_key_bigEv {Ω : Type*} (Ev : Key → Set Ω) {ω : Ω} {n : ℕ} {e : Key} {x : ℤ}
    (hk : KeyOK M n e) (ho : ω ∈ Ev e) (hx : lo e ≤ x ∧ x ≤ hi e) :
    ω ∈ BigEv M Ev x (M.a (n + 1)) := by
  refine ⟨n + 1, _, one_key_reach M (fun e => ω ∈ Ev e) hk ho hx, oneRoot M n x,
    Finset.mem_singleton_self _, le_rfl, le_rfl, ?_⟩
  rw [oneRoot_mass]

/-- Every singleton key at a machine scale is `KeyOK`. -/
theorem keyOK_singleton (n : ℕ) (x : ℤ) : KeyOK M n (M.a n, x, x) := by
  refine ⟨rfl, le_rfl, ?_⟩
  have h1 : (1 : ℝ) ≤ M.a n := by exact_mod_cast one_le_a M n
  show (((x - x + 1 : ℤ)) : ℝ) ≤ M.d * M.a n
  simp only [sub_self, zero_add, Int.cast_one]
  exact one_le_mul_of_one_le_of_one_le M.hd h1

/-- **Non-degenerate instance**: for every machine, every stage `n`, every site `x` and every
event family under which the singleton key at `x` occurs, `x` is in `BigEv` at mass `a (n+1)`. -/
theorem one_key_bigEv_singleton {Ω : Type*} (Ev : Key → Set Ω) {ω : Ω} (n : ℕ) (x : ℤ)
    (ho : ω ∈ Ev (M.a n, x, x)) : ω ∈ BigEv M Ev x (M.a (n + 1)) :=
  one_key_bigEv M Ev (keyOK_singleton M n x) ho ⟨le_rfl, le_rfl⟩

end QPOneKey
