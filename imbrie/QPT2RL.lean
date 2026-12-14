import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPRun
import imbrie.FCGenRun

/-! # QPT2RL · Lemma RL, the part that is about the actual run (package T2C, reusable by T1B)

Round QA (2026-12-07), package **T2C** of `QP_workorder.md`; log `QP_T2C_log.md`.

Lemma RL (CP LC §§4.1, 7.4; T2A's choice 1) says: at an actual sample, the actual kept functions
and gates equal those of the class's formal run at the fixed extension `ext Q ω`, with the class's
local history and mask. It has two halves of very different nature:

1. **actual = formal at the full data** (Theorem A, `FC.wRunC_rule`): along the rule's actual run
   from `startY`, the operator state after `j` steps is the state of the canonical completed formal
   run `𝔚` at the *same* sample, with the *full* rule mask `SB.mask n ω` and the run's *own* history
   `FC.rHY … N` (`j ≤ N`), and every current core has gate one. Proved here
   (`runAt_st_eq_fullRun`) from `FC.LegalRunHyp`, with its corollary for kept-row values
   (`actRow_eq_fullRow`).
2. **formal at the full data = formal at the local data** (root locality, values (iv) of LR;
   `LRRun.rl_meta` proves only the metadata half). Not proved; `QPT2Cover` asks it as a field.

Definitions: `actRow` (the actual kept-row function `F_h(ω)` of CP2-T (4.1), read on the actual
run), `fullRun` (the formal run at the full data), `fullRow`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT2Cat

namespace QPT2RL

variable {L : ℕ}

/-- **The actual kept-row function** `F_h(ω) = 𝓔_{t_h}(z_h|I_h,+) − 𝓔_{t_h}(z'_h|I_h,+)` read on the
actual run: the reference energies of the actual state after `t_h` steps (CP2-T (4.1) at the
actual sample). -/
def actRow (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (h : KRow) : ℝ :=
  Weak.eref (F.runAt γ ω L h.t).1.st (lab h.z h.I (F.runAt γ ω L h.t).1.st.plus) -
    Weak.eref (F.runAt γ ω L h.t).1.st (lab h.z' h.I (F.runAt γ ω L h.t).1.st.plus)

/-- **The formal run at the full data**: the canonical completed run `𝔚` at the sample `ω`, the
full rule mask and the actual run's own history of its first `N` steps (`FC.wRunC_rule`). -/
def fullRun (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (N : ℕ) : ℕ → I1WRun.WSt L :=
  FC.wRunPC T.fp (wpar T F γ ω) (F.D L) (F.n γ) (SB.mask (F.n γ) ω) ω 0 (F.plus L)
    (FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) N)

/-- The kept-row function of the formal run at the full data, at horizon `N`. -/
def fullRow (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (N : ℕ) (h : KRow) : ℝ :=
  Weak.eref (fullRun T F γ L ω N h.t).Y.st (lab h.z h.I (fullRun T F γ L ω N h.t).Y.st.plus) -
    Weak.eref (fullRun T F γ L ω N h.t).Y.st (lab h.z' h.I (fullRun T F γ L ω N h.t).Y.st.plus)

variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {K : Count.Consts}

/-- **Theorem A on the run of the family** (`FC.wRunC_rule` with `FC.noRefRun_of`): on the unit box,
for `j ≤ N`, the actual operator state after `j` steps is that of the formal run at the full data,
and every current core of the formal run has gate one. -/
theorem runAt_st_eq_fullRun (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (N : ℕ) :
    ∀ j ≤ N, (F.runAt γ ω L j).1.st = (fullRun T F γ L ω N j).Y.st ∧
      I1WAgree.AllOneSt (fullRun T F γ L ω N j) := by
  intro j hj
  have hNR : ∀ i < N, I1JPass.NoRef (RT.withRq F.bp (F.P γ) ω 0)
      (FC.rXY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) i).1.st :=
    fun i hi => FC.noRefRun_of h F.bp ω hω (F.plus L) (F.D L) N i hi
  obtain ⟨h1, h2⟩ := FC.wRunC_rule F.bp (F.plus L) (F.D L) θ0 K (h.hypY hω) h.small_θ h.compat N
    T.ϑ hϑ hτ h.valid.ε_pos T.fp hNR j hj
  refine ⟨?_, h2⟩
  have := congrArg (fun x => x.1.st) h1
  exact this

/-- **Actual kept rows are the formal rows at the full data** (horizon `N ≥ t_h`). -/
theorem actRow_eq_fullRow (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder}
    (hω : AJGood.UnitBox ω) {N : ℕ} (r : KRow) (hr : r.t ≤ N) :
    actRow F γ L ω r = fullRow T F γ L ω N r := by
  rw [actRow, fullRow, (runAt_st_eq_fullRun (T := T) h hϑ hτ hω N r.t hr).1]

end QPT2RL
