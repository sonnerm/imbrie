import imbrie.QUNvRes
import imbrie.QUCoreRest
import imbrie.QUNearInj
import imbrie.I1ZDefs
import imbrie.I1RLDefs
import imbrie.I1QNat
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.I1RPPass

/-! # QUNvRun · the two-run induction along the clocks, with explicit correspondences, and the readouts (B4)

Round of 2026-12-08 00:25, worker `QUNv` (`UP_BRIEF2.md`). Log: `QU_NVAL_log.md`.

**Two provider runs** (`TwoRun`): `QUO2aRun.wRunR` along the SAME history from the same register, with
two split parameters, two parameter records with the same roster numbers, two providers, two samples, two
starts, equal table modes. Nothing is pinned to a row, a domain or a family: the row fields are
parameters (history `H`, samples `ω`, `ω'`, providers `R`, `R1`, modes `cn`).

* `TwoRun.OK N`: the state invariants the correspondences read, per run and per clock `< N` (`NearOK` before
  the pass; nonempty origin intervals of the pending records before and after the pass);
* **`TwoRun.run_inv`** (the induction): for ANY family of properties `Inv j` (before the pass of clock `j`)
  and `InvP j` (after it) of a correspondence between two states, if the pass carries `Inv j e` to
  `InvP j (passIsoN …)` and the step carries `InvP j e₁` to `Inv (j+1) (stepIsoU …)`, AT THE STATES OF THE
  TWO RUNS and for the explicit correspondences of `QUNvNF.passIsoN` and `QUNear.stepIsoU`, then at every
  clock `j ≤ N` the two states correspond with `Inv j`, and the registers are equal. The per-item bounds of
  `QUNv.pass_item` and `QUNv.step_item` are statements about exactly these correspondences, so a per-item
  budget is propagated by proving the two implications for it;
* the rotation distance of a clock: `tall_sub_le2` (`‖T' − T‖ ≤ Σ_births ‖t' − t‖`), and **`rot_of_end`**: if
  the provider's rotations obey an endpoint bound `‖t' − t‖ ≤ c_E · ‖birthOp' − birthOp‖`, then
  `‖t' − t‖ ≤ c_E · (Σ_{assigned atoms} ηa + Σ_{assigned pending} ηp)`: the rotation difference of a birth
  through the per-item bounds of the SAME clock (`QUNear.birthOp_sub_le`);
* **the readouts** of a correspondence with per-item bounds on the atoms (`AtomNear`):
  `dd_ref_sub_le` (the reference read at two labels moves by at most `2 Σ_atoms ηa`: the `Φ`-type
  readout), **`highPos_sub_le`** (the read of the positive atoms of grade `≥ m`, `QUCore.highPos`, moves by
  at most `2 Σ ηa` over THOSE atoms only: the consumer `QUCore.HighPosRad`), `highPos_iff` (a positive
  atom of grade `≥ m` corresponds to one).
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QUNv

open MBL Matrix ImbrieModel PX PX.PW PX.RS I1ZDefs I1RLDefs I1QNat I1OpStep I1OpRun I1WRun I1RPPass
  QUNear

variable {L : ℕ}

/-! ## 1. Two provider runs -/

/-- **Two provider runs along one history**: split parameters, parameters, providers, samples, starts;
the same register at the start, the same history, the same table modes. -/
structure TwoRun (L : ℕ) where
  par : I1FRun.Params
  par' : I1FRun.Params
  W : WPar
  W' : WPar
  R : QUO2aRun.Prov L
  R1 : QUO2aRun.Prov L
  cn : QUO2aRun.TabMode
  ω : Disorder
  ω' : Disorder
  o : ℤ
  o' : ℤ
  Y0 : GState L
  Y0' : GState L
  F0 : PP.Reg
  H : I1Hist.Hist
  hm : SameMeta W.P W'.P
  hpar : W'.par = W.par

namespace TwoRun
variable (T : TwoRun L)

/-- The first run. -/
abbrev rA (j : ℕ) : WSt L := QUO2aRun.wRunR T.par T.W T.R T.cn T.ω T.o T.Y0 T.F0 T.H j
/-- The second run. -/
abbrev rB (j : ℕ) : WSt L := QUO2aRun.wRunR T.par' T.W' T.R1 T.cn T.ω' T.o' T.Y0' T.F0 T.H j
/-- The state of the first run after the completed pass of clock `j`. -/
abbrev zA (j : ℕ) : GState L := PX.FC.wPassC T.par T.W (T.rA j)
/-- The state of the second run after the completed pass of clock `j`. -/
abbrev zB (j : ℕ) : GState L := PX.FC.wPassC T.par' T.W' (T.rB j)
/-- The births of clock `j`. -/
abbrev bs (j : ℕ) : List QUO2aRun.Trip := birthsAt T.H j
/-- The register after the births of clock `j` (of the first run; the second has the same). -/
abbrev reg (j : ℕ) : PP.Reg :=
  cc (commitBs (cfg T.W.par (T.rA j).Y.st.k) (T.rA j).F (T.bs j))
/-- The rotations of the births of clock `j` in the first run. -/
abbrev tA (j : ℕ) : Fin (T.bs j).length → unitaryGroup (Config L) ℂ :=
  fun i => T.R j ((T.bs j).get i) (T.zA j)
/-- The rotations of the births of clock `j` in the second run. -/
abbrev tB (j : ℕ) : Fin (T.bs j).length → unitaryGroup (Config L) ℂ :=
  fun i => T.R1 j ((T.bs j).get i) (T.zB j)
/-- The table modes of the births of clock `j`. -/
abbrev cnj (j : ℕ) : TIx L (T.bs j) → Bool := fun τ => T.cn j ((T.bs j).get τ.1)
/-- The completed primitives of the first run at clock `j`. -/
abbrev πA (j : ℕ) : I1WPass.Prim (T.rA j).Y.st :=
  I1WTRun.compPrimT T.par T.W.P (T.rA j).F (T.rA j).gt (T.rA j).Y.st
/-- The completed primitives of the second run at clock `j`. -/
abbrev πB (j : ℕ) : I1WPass.Prim (T.rB j).Y.st :=
  I1WTRun.compPrimT T.par' T.W'.P (T.rB j).F (T.rB j).gt (T.rB j).Y.st

/-- **The state invariants the correspondences read**, per run and per clock `< N`. -/
structure OK (N : ℕ) : Prop where
  okA : ∀ j, j < N → NearOK T.W.P (UL L) (UL L) (T.rA j).Y
  okB : ∀ j, j < N → NearOK T.W'.P (UL L) (UL L) (T.rB j).Y
  neA : ∀ j, j < N → ∀ q, ((T.rA j).Y.ori q).I.Nonempty
  neB : ∀ j, j < N → ∀ q, ((T.rB j).Y.ori q).I.Nonempty
  nePA : ∀ j, j < N → ∀ q, ((T.zA j).ori q).I.Nonempty
  nePB : ∀ j, j < N → ∀ q, ((T.zB j).ori q).I.Nonempty

variable {T}

/-- The data of the correspondence of the pass of clock `j`. -/
def ctx {N : ℕ} (ok : T.OK N) (j : ℕ) (hj : j < N) (e : LocIso (UL L) (T.rA j).Y (T.rB j).Y) :
    PCtx T.W.P T.W'.P (T.rA j).Y (T.rB j).Y :=
  ⟨T.hm, ok.okA j hj, ok.okB j hj, e, ok.neA j hj, ok.neB j hj⟩

/-- **The two-run induction with explicit correspondences.** `Inv j`, `InvP j`: any properties of a
correspondence of two states (before and after the pass of clock `j`). -/
theorem run_inv {N : ℕ} (ok : T.OK N)
    (Inv InvP : ℕ → ∀ {Y Y' : GState L}, LocIso (UL L) Y Y' → Prop)
    (e0 : LocIso (UL L) (T.rA 0).Y (T.rB 0).Y) (h0 : Inv 0 e0)
    (hpass : ∀ j (hj : j < N) (e : LocIso (UL L) (T.rA j).Y (T.rB j).Y), Inv j e →
      InvP j (passIsoN (ctx ok j hj e) (T.πA j) (T.πB j)))
    (hstep : ∀ j (hj : j < N) (e1 : LocIso (UL L) (T.zA j) (T.zB j)), InvP j e1 →
      Inv (j + 1) (stepIsoU T.hm e1 (ok.nePA j hj) (ok.nePB j hj) (T.reg j) (T.bs j) (T.tA j)
        (T.tB j) (T.cnj j))) :
    ∀ j, j ≤ N → ∃ e : LocIso (UL L) (T.rA j).Y (T.rB j).Y, Inv j e ∧ (T.rB j).F = (T.rA j).F := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨e0, h0, rfl⟩
  | succ j ih =>
    intro hjN
    have hj : j < N := Nat.lt_of_succ_le hjN
    obtain ⟨e, he, hF⟩ := ih hj.le
    have hk : (T.rB j).Y.st.k = (T.rA j).Y.st.k := e.k_eq
    have hR : cc (commitBs (cfg T.W'.par (T.rB j).Y.st.k) (T.rB j).F (T.bs j)) = T.reg j := by
      rw [T.hpar, hk, hF]
    have h2 := hstep j hj _ (hpass j hj e he)
    have key : ∀ RB : PP.Reg, RB = T.reg j →
        ∃ e' : LocIso (UL L) (T.rA (j + 1)).Y
          (QUO2aRun.outR (QUO2aRun.stepDataT T.W'.P (T.zB j) RB (T.bs j) (T.tB j)) (T.cnj j)),
          Inv (j + 1) e' := by
      rintro _ rfl
      exact ⟨_, h2⟩
    obtain ⟨e', he'⟩ := key _ hR
    exact ⟨e', he', hR⟩

end TwoRun

/-! ## 2. The rotation distance of a clock -/

section Rot
variable {Z Z' : GState L} {P P' : Params}

/-- **The product of the cell rotations moves by at most the sum of the birth rotations' motions**
(two states: the product does not read the state). -/
theorem tall_sub_le2 (R' : PP.Reg) (bs : List QUO2aRun.Trip)
    (t t' : Fin bs.length → unitaryGroup (Config L) ℂ) :
    ‖((QUO2aRun.stepDataT P' Z' R' bs t').Tall : Op L) -
        ((QUO2aRun.stepDataT P Z R' bs t).Tall : Op L)‖ ≤ ∑ i, ‖(t' i : Op L) - (t i : Op L)‖ :=
  QUP5.tall_sub_le P Z R' bs t' t

/-- **The rotation difference of a birth through the per-item bounds of the same clock**: an endpoint
bound of the provider, `‖t' − t‖ ≤ c_E ‖birthOp' − birthOp‖`, gives
`‖t' − t‖ ≤ c_E (Σ_{assigned atoms} ηa + Σ_{assigned pending} ηp)`. -/
theorem rot_of_end (hm : SameMeta P P') (e : LocIso (UL L) Z Z')
    (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty) (C B : PP.Iv)
    {ηa : Z.st.aIdx → ℝ} {ηp : Z.st.pend.idx → ℝ}
    (hA : ∀ j, ‖(Z'.st.atom (eaU e j)).op - (Z.st.atom j).op‖ ≤ ηa j)
    (hP : ∀ q, ‖(Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op‖ ≤ ηp q)
    (S : Finset Z.st.pend.idx) (hS : ∀ q, AsgPend P Z C q → q ∈ S) {u u' : Op L} {cE : ℝ}
    (hcE : 0 ≤ cE) (hend : ‖u' - u‖ ≤ cE * ‖birthOp P' Z' C B - birthOp P Z C B‖) :
    ‖u' - u‖ ≤ cE * (∑ j ∈ univ.filter (fun j => AsgAtom Z B j), ηa j + ∑ q ∈ S, ηp q) := by
  refine hend.trans (mul_le_mul_of_nonneg_left ?_ hcE)
  have h := birthOp_sub_le hm e hne hne' C B (fun _ => 0) S hS
  rw [Finset.sum_const_zero, sub_zero] at h
  refine h.trans (add_le_add (Finset.sum_le_sum fun j _ => ?_) (Finset.sum_le_sum fun q _ => hP q))
  rw [sub_zero]
  exact hA j

end Rot

/-! ## 3. The readouts -/

section Read
variable {Y Y' : GState L}

/-- A positive atom of grade `≥ m` corresponds to a positive atom of grade `≥ m`. -/
theorem highPos_iff (e : LocIso (UL L) Y Y') (m : ℕ) (j : Y.st.aIdx) :
    QUCore.HighPos Y'.st m (eaU e j) ↔ QUCore.HighPos Y.st m j := by
  have hk : eraseρ (Y'.st.atom (eaU e j)).kind = eraseρ (Y.st.atom j).kind :=
    e.ea_kind ⟨j, Finset.subset_univ _⟩
  constructor
  · rintro ⟨p, x, α, I0, h, hp⟩
    rw [h] at hk
    cases hj : (Y.st.atom j).kind with
    | bare s => rw [hj] at hk; exact absurd hk (by simp [eraseρ])
    | pos p' x' α' I0' =>
      rw [hj] at hk
      simp only [eraseρ, AtomKind.pos.injEq] at hk
      exact ⟨p', x', α', I0', hj, hk.1 ▸ hp⟩
    | table K ρ => rw [hj] at hk; exact absurd hk (by simp [eraseρ])
  · rintro ⟨p, x, α, I0, h, hp⟩
    rw [h] at hk
    cases hj : (Y'.st.atom (eaU e j)).kind with
    | bare s => rw [hj] at hk; exact absurd hk (by simp [eraseρ])
    | pos p' x' α' I0' =>
      rw [hj] at hk
      simp only [eraseρ, AtomKind.pos.injEq] at hk
      exact ⟨p', x', α', I0', hj, hk.1 ▸ hp⟩
    | table K ρ => rw [hj] at hk; exact absurd hk (by simp [eraseρ])

/-- The read `dd` of a difference. -/
theorem dd_sub (A B : Op L) (u v : Config L) :
    QUCore.dd (A - B) u v = QUCore.dd A u v - QUCore.dd B u v := by
  unfold QUCore.dd
  simp only [Matrix.sub_apply, Complex.sub_re]
  ring

/-- **The read of the reference at two labels moves by at most twice the atoms' bounds** (the readout of
`Φ`: `Weak.eref` at two labels). -/
theorem dd_ref_sub_le (e : LocIso (UL L) Y Y') {ηa : Y.st.aIdx → ℝ}
    (hA : ∀ j, ‖(Y'.st.atom (eaU e j)).op - (Y.st.atom j).op‖ ≤ ηa j) (u v : Config L) :
    |QUCore.dd Y'.st.D u v - QUCore.dd Y.st.D u v| ≤ 2 * ∑ j, ηa j := by
  rw [← dd_sub]
  refine (QUCore.abs_dd_le _ u v).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  have h := D_near_total e (sa := fun _ => 0) (ηa := ηa) (fun j => by rw [sub_zero]; exact hA j)
  rw [Finset.sum_const_zero, sub_zero] at h
  exact h

/-- **The read of the positive atoms of grade `≥ m` moves by at most twice the bounds of those atoms.** -/
theorem highPos_sub_le (e : LocIso (UL L) Y Y') {ηa : Y.st.aIdx → ℝ}
    (hA : ∀ j, ‖(Y'.st.atom (eaU e j)).op - (Y.st.atom j).op‖ ≤ ηa j) (m : ℕ) (u v : Config L) :
    |QUCore.highPos Y'.st m u v - QUCore.highPos Y.st m u v| ≤
      2 * ∑ j ∈ univ.filter (fun j => QUCore.HighPos Y.st m j), ηa j := by
  have h1 : QUCore.highPos Y'.st m u v =
      ∑ j ∈ univ.filter (fun j => QUCore.HighPos Y.st m j),
        QUCore.dd (Y'.st.atom (eaU e j)).op u v := by
    unfold QUCore.highPos
    refine (Finset.sum_equiv (eaU e) (fun j => ?_) (fun _ _ => rfl)).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (highPos_iff e m j).symm
  rw [h1]
  unfold QUCore.highPos
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← dd_sub]
  exact (QUCore.abs_dd_le _ u v).trans (mul_le_mul_of_nonneg_left (hA j) zero_le_two)

end Read

end QUNv
