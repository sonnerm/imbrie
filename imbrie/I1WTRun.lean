import imbrie.I1TCover
import imbrie.I1VFrame

/-!
# I1WTRun: the corrected completed formal run (labels fixed) — worker T8, stage W-1

Source: `imbrie/formal_run.md` (FR) 5.2 l.510–514 (the split `𝒯_k = T_{B_r} ∘ ⋯ ∘ T_{B_1} ∘ 𝒵`,
`T_B = χ_BΨ_B + (1 − χ_B)τ_B`) and l.562–566 (`ρ_z = ⊗_u ρ_u^{z_u|η_u(z)}`: every core conditioned on
the labels of its controls IN `z`); BR 03 (c), 06; IB l.1463 ("the split is `𝒯_k` by definition");
the judge's decision `imbrie/judge_split_definitions.md` §§2.1, 3, 6 (L1). Log: `imbrie/I1WT_log.md`.

The run `I1WRun.wRun` (T1) uses `I1WPrim.smear`, the product weights of IB Lemma JR (iii) at EVERY
label (the plus-state formula moved from `+` to `z`), which no text uses for the split
(`I1KCE.split_fails`; the judge's §1.3). Here the split of the completed pass is the interface's
split `I1FRun.Tmap` (FR's composite, `I1FRun` l.114–124, read by the judge as faithful) over the
run's OWN cores, carried to the working frame:

  `splitT par X F gt W := S · 𝒯(S^* W S) · S^*`, `𝒯 = I1TCover.TmapL par (coreList X F gt)`,

with `coreList X F gt` the interface cores of the state (for every register core meeting `Λ`, in
register order = order of birth: `B ∩ Λ`, `S ∩ Λ`, the physical table, the stored `g_B`, `χ_B`).
Everything else of `𝔚` is T1's: the shells of Definition S (`I1WPrim.shellS`, faithful at the plus
label: the judge's §3), the pass `I1WPass.cpassZ` (parametric in the primitive), the births
`I1OpStep.opStep` with the gates `setGates`, the carrier `I1WRun.WSt`, the start `wStart`.

**Why this form and not a direct working-frame formula with the conditioning on `η_u(z)`.** Its
physical value IS the interface's split of the physical value (`phys_splitT`), so a cover whose cores
are `coreList` produces the promoted atoms with the interface's own `split`/`promote`, and the split
agreement `I1TCover.SplitAgree` is no longer an input of the cover (stage W-4); and it needs no new
description of the frame's labels (a direct formula needs the conditional bases `P_B^{b|η}` of the
frame, i.e. Lemma F (i) for the Lean frame, not in Lean). `smear` becomes a lemma (`I1WTAgree`,
`I1WTSmear`).

* `splitT`, **`phys_splitT`** (`S^* splitT(W) S = 𝒯(S^*WS)`), `splitT_herm`, `TmapL_herm`;
* `compPrimT` (split `splitT`, shells `shellS`), `compPrimT_gd`;
* `wPassT`, `wStepT`, **`wRunT`** (from a start along an ARBITRARY history), **`wRunPT`** (from the
  prefix), `wRunT_succ`.

The parameter `par : I1FRun.Params` carries `ψ` (the `Ψ_B = ψ(ad K/g)` of `T_B`); the gates are
stored with `W.ϑ` as in `wRun` (`par.ϑ = W.ϑ` is a hypothesis where the birth's gate clause is read).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1WTRun

open MBL Matrix ImbrieModel PX PX.PW PX.RS I1TCover
open Birth.Stage (Numerics)

variable {L : ℕ}

/-! ## The corrected split -/

/-- **The corrected split in the working frame** (FR 5.2 l.510–514, labels fixed): the interface's
split `T_{B_r} ∘ ⋯ ∘ T_{B_1} ∘ 𝒵` over the cores of the state (`coreList`), applied to the physical
value and carried back to the working frame. -/
def splitT (par : I1FRun.Params) (X : PX.State L) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ) (W : Op L) :
    Op L :=
  (X.S : Op L) * TmapL par (coreList X F gt) (I1OpPhys.phys X W) * star (X.S : Op L)

/-- **The physical value of the corrected split is the interface's split of the physical value.** -/
theorem phys_splitT (par : I1FRun.Params) (X : PX.State L) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ)
    (W : Op L) :
    I1OpPhys.phys X (splitT par X F gt W) = TmapL par (coreList X F gt) (I1OpPhys.phys X W) := by
  have h1 : star (X.S : Op L) * (X.S : Op L) = 1 := I1VFrame.S_star_mul X
  have e : I1OpPhys.phys X (splitT par X F gt W) =
      star (X.S : Op L) * ((X.S : Op L) * TmapL par (coreList X F gt) (I1OpPhys.phys X W) *
        star (X.S : Op L)) * (X.S : Op L) := rfl
  rw [e]
  simp only [mul_assoc]
  rw [h1, mul_one, ← mul_assoc, h1, one_mul]

/-- The interface's split over a list of cores keeps Hermiticity. -/
theorem TmapL_herm (par : I1FRun.Params) (cl : List (I1FRun.Core L)) {V : Op L} (hV : star V = V) :
    star (TmapL par cl V) = TmapL par cl V := by
  unfold TmapL
  refine I1FRun.Tlist_herm par _ ?_
  rw [star_eq_conjTranspose, ← I1FTens.pinch_conjTranspose, ← star_eq_conjTranspose, hV]

/-- The corrected split of a Hermitian operator is Hermitian. -/
theorem splitT_herm (par : I1FRun.Params) (X : PX.State L) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ)
    {W : Op L} (hW : star W = W) : star (splitT par X F gt W) = splitT par X F gt W := by
  have hp : star (I1OpPhys.phys X W) = I1OpPhys.phys X W := by
    rw [← I1VFrame.phys_star, hW]
  unfold splitT
  rw [star_mul, star_mul, star_star, TmapL_herm par _ hp, mul_assoc]

/-! ## The corrected primitive and pass -/

/-- **The corrected completed primitives**: the split `splitT` (labels fixed), the shells of
Definition S `shellS` (unchanged, IB 2.2 with JR (iii) at the plus label). -/
def compPrimT (par : I1FRun.Params) (P : PX.Params) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ)
    (X : State L) : I1WPass.Prim X :=
  ⟨fun i => splitT par X F gt (X.ord.entry i).op, I1WPrim.shellS P (I1WPrim.coreUnits F gt) X,
    I1WPrim.shellS_skew P _ X⟩

theorem compPrimT_gd (par : I1FRun.Params) (P : PX.Params) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ)
    (X : State L) (i : X.ord.idx) :
    (compPrimT par P F gt X).gd i = splitT par X F gt (X.ord.entry i).op := rfl

/-- **The corrected completed weak pass** of a state of the run. -/
def wPassT (par : I1FRun.Params) (W : I1WRun.WPar) (x : I1WRun.WSt L) : GState L :=
  I1WPass.cpassZ W.P x.Y (compPrimT par W.P x.F x.gt x.Y.st)

/-- **One clock of the corrected run**: the corrected pass, then the births `bs` committed by
`I1OpStep.opStep`, each with its gate `(χ_B, g_B)` read on the state after the corrected pass. -/
def wStepT (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (ω : Disorder) (o : ℤ)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (x : I1WRun.WSt L) : I1WRun.WSt L :=
  ⟨(I1OpStep.opStep W.P D (cfg W.par x.Y.st.k) (wPassT par W x) x.F bs).1,
    (I1OpStep.opStep W.P D (cfg W.par x.Y.st.k) (wPassT par W x) x.F bs).2,
    I1WRun.setGates W ω o (wPassT par W x) x.gt bs⟩

/-- **The corrected completed formal run** `𝔚` from the start `(Y0, F0)` along an ARBITRARY
history `H` (same carrier and start as `I1WRun.wRun`). -/
def wRunT (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
    (F0 : PP.Reg) (H : I1Hist.Hist) : ℕ → I1WRun.WSt L
  | 0 => I1WRun.wStart Y0 F0
  | j + 1 => wStepT par W D ω o (I1OpRun.birthsAt H j) (wRunT par W D ω o Y0 F0 H j)

/-- **The corrected completed formal run from the prefix** at a sample, with a free mask `μ`. -/
def wRunPT (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (n : Numerics) (μ : ℤ → Bool)
    (ω : Disorder) (o : ℤ) (plus : Config L) (H : I1Hist.Hist) : ℕ → I1WRun.WSt L :=
  wRunT par W D ω o (I1OpStart.fstart W.P n ω o L μ plus) I1Geom.reg0 H

theorem wRunT_succ (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (ω : Disorder) (o : ℤ)
    (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist) (j : ℕ) :
    wRunT par W D ω o Y0 F0 H (j + 1) =
      wStepT par W D ω o (I1OpRun.birthsAt H j) (wRunT par W D ω o Y0 F0 H j) := rfl

end I1WTRun
