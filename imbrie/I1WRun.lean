import imbrie.I1WPrim
import imbrie.I1OpStart
import imbrie.I1FFam

/-!
# I1WRun: the completed formal run `𝔚_{H,μ}` on the actual Lean state

Source: `imbrie/formal_run.md` (FR) 5.2 (the completed constructors: at a recorded birth
`K_B^{ph} := Σ_{assigned}Φ`, `s_B = r_{Q_B}ε^{κ_Ba_k}`, `g_B = s_B/2`, `χ_B = ϑ(𝖲_B)`,
`𝖲_B = Σ_y [Tr_{HS} f_{p_B}(ad K_B^{(y)}/g_B) − d_B]`; the split `𝒯_k`; the weak pass of clock `k`;
the prefix "RS 1.3 as written with mask `μ`"; Definition 5.1), with the births of an ARBITRARY
history committed unconditionally (FR 3.2 (f2)). Log: `I1W_log.md`.

**Carrier.** The rule's own state in its working frame (`PW.GState L`), the formal register
(`PP.Reg`, as `I1OpRun.formalRun`), and per core (keyed by its quantum interval) the pair
`(χ_B, g_B)` fixed at its birth and never recomputed (FR 5.2 l.462–463). Physical values are
`S^*FS` (`I1OpPhys.phys`); the working frame is the one the rotations `T_B` of the births build,
as in the rule (FR 3.1: the frame is invisible in physical values).

* `gateOf ϑ K B S g` (**FR 5.2 l.471–486**): `ϑ(𝖲)` with the blocks `K^{(y)}` the slices of `K` on
  `B ∩ Λ` at the contexts `y` of `(S ∖ B) ∩ Λ` (`ctxOut`: `0` off `S`; in the working frame `K` is
  supported on `S` for an admissible pair, so the slice does not depend on this choice), the spectrum
  `lam` of each slice, `p_B = I1FRun.pGate` (`M = 2^{|S∖B|}`, `d_B = 2^{|B|}`).
* `boxS`, `gB`: `Q_B` and `g_B = r_{Q_B} ε^{κ_B a_k}/2` from the guard `S` of the record and the
  clock (RS (X8), `RP.boxB` with the guard of the history).
* `birthGate W ω o Z (C, B, S)`: `(χ_B, g_B)` of the birth matrix `RS.birthOp P Z C B` of the state
  `Z` after the completed weak pass (the assignment of RS G5).
* `wPass W x`: **the completed weak pass** (`I1WPass.cpassZ` at `I1WPrim.compPrim`: the split
  `𝒯_k` and the shells of Definition S for the current cores and their gates).
* `wStep`: the completed pass, then the births of the clock committed by `I1OpStep.opStep` (the
  rule's strong step with the births supplied from outside), and `(χ_B, g_B)` stored per new core.
* **`wRun W D ω o Y0 F0 H`**: the completed formal run from a start along an ARBITRARY history;
  **`wRunP`**: from the prefix start (`I1OpStart.fstart`) at a sample with a free mask `μ`.

The run is total: no gap, no admissibility, no oracle. Agreement with the exact run on the gated
set and with the rule's actual run: `I1WAgree`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1WRun

open MBL ImbrieModel PX PX.PW PX.RS PX.RP I1WPrim

variable {L : ℕ}

/-- The fixed data of the completed formal run: the parameters of the state and of the register,
the constants of the boxes and of the gate, and the gate function `ϑ`. -/
structure WPar where
  P : PX.Params
  par : PP.RegParams
  bp : BoxPar
  ϑ : ℝ → ℝ

/-- A state of the completed formal run: the operator state in the rule's working frame, the formal
register, and for each core (by its quantum interval) its gate `χ_B` and `g_B`. -/
structure WSt (L : ℕ) where
  Y : GState L
  F : PP.Reg
  gt : PP.Iv → ℝ × ℝ

/-! ## The gate of a birth (FR 5.2) -/

/-- The labels `y` of `S ∖ B` as a configuration off `B` (`0` off `S`). -/
def ctxOut (B S : Finset (Fin L)) (y : I1FEmb.Cfg (S \ B)) : BHFibers.Outside B :=
  fun i => if h : i.1 ∈ S \ B then y ⟨i.1, h⟩ else 0

/-- The spectrum of the block `K^{(y)}` (the slice of `K` on `B` at the context `y`). -/
def lam (K : Op L) (B S : Finset (Fin L)) (y : I1FEmb.Cfg (S \ B)) : BHFibers.Inside B → ℝ :=
  if h : (BHFibers.slice B K (ctxOut B S y)).IsHermitian then h.eigenvalues else fun _ => 0

/-- `𝖲_B = Σ_y Σ_{a ≠ a'} f_{p_B}((λ^y_a − λ^y_{a'})/g)`, `p_B` with `M = 2^{|S∖B|}`, `d = 2^{|B|}`. -/
def gSum (K : Op L) (B S : Finset (Fin L)) (g : ℝ) : ℝ :=
  I1Gate.gateSum (I1FRun.pGate B (S \ B)) g (lam K B S)

/-- **The gate** `χ_B = ϑ(𝖲_B)`. -/
def gateOf (ϑ : ℝ → ℝ) (K : Op L) (B S : Finset (Fin L)) (g : ℝ) : ℝ := ϑ (gSum K B S g)

/-- The box `Q_B` of a birth with guard `S` at PX clock `k` (RS (X8), as `RP.boxB` with the guard of
the history in place of the guard computed from the state). -/
def boxS (bp : BoxPar) (P : PX.Params) (o : ℤ) (L : ℕ) (k : ℕ) (S : PP.Iv) :
    Birth.Geometry.Ival :=
  boxOf o L S (bp.Kcmp * P.a k + (reach bp P k + bp.Cinv * P.a k + 3))

/-- `g_B = s_B / 2`, `s_B = r_{Q_B} ε^{κ_B a_k}`. -/
def gB (W : WPar) (ω : Disorder) (o : ℤ) (L : ℕ) (k : ℕ) (S : PP.Iv) : ℝ :=
  rad ω (boxS W.bp W.P o L k S) * W.P.ε ^ (W.bp.κB * W.P.a k) / 2

/-- **`(χ_B, g_B)` of a birth `(C, B, S)`** on the state `Z` after the weak pass: the gate of the
birth matrix `K_B` (the assigned atoms and pending records, `RS.birthOp`). -/
def birthGate (W : WPar) (ω : Disorder) (o : ℤ) (Z : GState L) (q : PP.Iv × PP.Iv × PP.Iv) :
    ℝ × ℝ :=
  (gateOf W.ϑ (birthOp W.P Z q.1 q.2.1) (clip L q.2.1) (clip L q.2.2) (gB W ω o L Z.st.k q.2.2),
    gB W ω o L Z.st.k q.2.2)

/-! ## The step and the run -/

/-- **The completed weak pass** of a state: `gpassZ` with the completed split and the shells of
Definition S for the current cores and their gates. -/
def wPass (W : WPar) (x : WSt L) : GState L :=
  I1WPass.cpassZ W.P x.Y (compPrim W.P (coreUnits x.F x.gt) x.Y.st)

/-- The gates after the births `bs` (one entry per quantum interval). -/
def setGates (W : WPar) (ω : Disorder) (o : ℤ) (Z : GState L) (gt : PP.Iv → ℝ × ℝ)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) : PP.Iv → ℝ × ℝ :=
  bs.foldl (fun g q => Function.update g q.2.1 (birthGate W ω o Z q)) gt

/-- **One clock of the completed formal run**: the completed weak pass, then the births `bs`
committed unconditionally (`I1OpStep.opStep`: assignment, rotation, tables, release, cells and
cores), each with its gate `χ_B` and `g_B`. -/
def wStep (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (bs : List (PP.Iv × PP.Iv × PP.Iv))
    (x : WSt L) : WSt L :=
  ⟨(I1OpStep.opStep W.P D (cfg W.par x.Y.st.k) (wPass W x) x.F bs).1,
    (I1OpStep.opStep W.P D (cfg W.par x.Y.st.k) (wPass W x) x.F bs).2,
    setGates W ω o (wPass W x) x.gt bs⟩

/-- The start of the completed run from a state and a register (their operator parts; no core). -/
def wStart (Y0 : GState L) (F0 : PP.Reg) : WSt L := ⟨I1OpStep.strip Y0, I1OpStep.cc F0, fun _ => (1, 0)⟩

/-- **The completed formal run** `𝔚` from the start `(Y0, F0)` along an ARBITRARY history `H`. -/
def wRun (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L) (F0 : PP.Reg)
    (H : I1Hist.Hist) : ℕ → WSt L
  | 0 => wStart Y0 F0
  | j + 1 => wStep W D ω o (I1OpRun.birthsAt H j) (wRun W D ω o Y0 F0 H j)

/-- **The completed formal run from the prefix** at a sample, with a free mask `μ`. -/
def wRunP (W : WPar) (D : Diag L) (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ)
    (plus : Config L) (H : I1Hist.Hist) : ℕ → WSt L :=
  wRun W D ω o (I1OpStart.fstart W.P n ω o L μ plus) I1Geom.reg0 H

theorem wRun_succ (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L) (F0 : PP.Reg)
    (H : I1Hist.Hist) (j : ℕ) :
    wRun W D ω o Y0 F0 H (j + 1) =
      wStep W D ω o (I1OpRun.birthsAt H j) (wRun W D ω o Y0 F0 H j) := rfl

/-! ## The gate at gates one (Lemma G) -/

theorem card_inside (B : Finset (Fin L)) : Fintype.card (BHFibers.Inside B) = 2 ^ B.card :=
  I1FFam.card_cfg B

theorem pGate_eq (B S : Finset (Fin L)) :
    I1FRun.pGate B (S \ B) =
      I1Gate.pB (Fintype.card (I1FEmb.Cfg (S \ B))) (Fintype.card (BHFibers.Inside B)) := by
  rw [I1FRun.pGate, I1FFam.card_cfg, card_inside]

/-- All gaps of all blocks `≥ 2g`, `g > 0`: the gate is open (`I1Gate.gate_eq_one`). -/
theorem gateOf_eq_one {ϑ : ℝ → ℝ} (hϑ : ∀ s, s ≤ 1 / 4 → ϑ s = 1) {K : Op L}
    {B S : Finset (Fin L)} {g : ℝ} (hg : 0 < g)
    (h : ∀ y a a', a ≠ a' → 2 * g ≤ |lam K B S y a - lam K B S y a'|) :
    gateOf ϑ K B S g = 1 := by
  unfold gateOf gSum
  rw [pGate_eq]
  exact I1Gate.gate_eq_one hg (lam K B S) ϑ hϑ h

end I1WRun
