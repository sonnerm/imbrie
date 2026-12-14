import imbrie.QUP3Pass
import imbrie.QUP3Phase
import imbrie.QUO2aRun
import imbrie.QPGaugeAlg
import imbrie.QPGaugeRun
import imbrie.I1OpStep
import imbrie.I1OpRun

/-! # QUP3Step · one strong step of the provider run copy is gauge covariant; the induction along `wRunR`

Round of 2026-12-07 21:00, row `QUP3`. Log: `QU_P3_log.md`. The pass is `QUP3Pass`.

**The relation** `GRel Ψ a g` between a state `a` of a first run (the actual local run) and a state `g` of a
second (the gauge run): `g.Y = cjG Ψ a.Y gs U` (every operator conjugated by the diagonal phase `Ψ`, gates `gs`,
any `U`) with frame `S(gs) = Ψ·S(a)`, same register, same stored gates `(χ_B, g_B)`.

* `pass_rel`: the completed pass keeps the relation (`QUP3Pass.wPassC_cjG`).
* `atab_m`, `rho_m`, `ftab_m`, `setGates_cjG` (the gates `χ_B` read only slice eigenvalues), `outAtom_m`,
  `outOrd_m`, `outPend_m` and **`outR_m`**: the output of a step of QUO2a's copy (`stepDataT`, `outR`) on the
  conjugated post-pass state is, up to gates and `U`, the `Ψ'`-conjugate of the first run's output, given
  (T) `Tall_g = Ψ'·Tall_a·Ψ*`, (UA) every unassigned atom satisfies `Ψ a Ψ* = Ψ' a Ψ'*`, (TC) a table written
  canonically by the second run is the `Ψ'`-conjugate of the first run's table;
  **`outS_m`**: the frames are `Ψ'`-related when each run obeys the frame law `S' = Tall·S`.
  (Every equation between a field of the two outputs goes through an explicit middle value, `eq_via`, `heq_via`:
  a direct `rfl` makes the kernel compare the two output states as wholes, gates included, which does not finish.)
* **`wStepR_rel`**: one clock of the copy (`QUO2aRun.wStepR`) keeps the relation, from `StepHyp`.
* **`run_rel`**: induction along `QUO2aRun.wRunR`; `eref_cjG`, **`eref_run`**: the reference energies agree.
  The discharge of `StepHyp` at clocks with at most one new table is in `QUP3Gauge`.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QUP3

open MBL Matrix ImbrieModel PX PX.PW PX.RS QPGauge I1OpStep I1OpRun QUO2aRun

variable {L : ℕ}

/-! ## 1. The relation, the pass -/

/-- **The gauge relation between a state of the first run and a state of the second.** -/
def GRel (Ψ : Phase (Config L)) (a g : I1WRun.WSt L) : Prop :=
  (∃ (gs : Fin a.Y.st.part.n → unitaryGroup (Config L) ℂ) (U : unitaryGroup (Config L) ℂ),
      g.Y = cjG Ψ a.Y gs U ∧ ((cjG Ψ a.Y gs U).st.S : Op L) = Ψ.U.val * (a.Y.st.S : Op L)) ∧
    g.F = a.F ∧ g.gt = a.gt

/-- The relation between post-pass states. -/
def PRel (Ψ : Phase (Config L)) (Za Zg : GState L) : Prop :=
  ∃ (gs : Fin Za.st.part.n → unitaryGroup (Config L) ℂ) (U : unitaryGroup (Config L) ℂ),
    Zg = cjG Ψ Za gs U ∧ ((cjG Ψ Za gs U).st.S : Op L) = Ψ.U.val * (Za.st.S : Op L)

/-- **The completed pass keeps the relation.** -/
theorem pass_rel (par : I1FRun.Params) (W : I1WRun.WPar) {Ψ : Phase (Config L)}
    {a g : I1WRun.WSt L} (h : GRel Ψ a g) : PRel Ψ (PX.FC.wPassC par W a) (PX.FC.wPassC par W g) := by
  obtain ⟨⟨gs, U, hY, hS⟩, hF, hgt⟩ := h
  obtain ⟨Yg, Fg, gtg⟩ := g
  simp only at hY hF hgt
  subst hY hF hgt
  obtain ⟨gs', U', heq⟩ := eq_cjG_of_physG Ψ (wPassC_cjG Ψ par W a gs U hS)
  refine ⟨gs', U', heq, ?_⟩
  rw [← heq, wPassC_S, wPassC_S]
  exact hS

/-- The reference energies of a conjugated state are those of the state. -/
theorem eref_cjG (Ψ : Phase (Config L)) (Z : GState L) (gs : Fin Z.st.part.n → unitaryGroup (Config L) ℂ)
    (U : unitaryGroup (Config L) ℂ) (z : Config L) :
    Weak.eref (cjG Ψ Z gs U).st z = Weak.eref Z.st z := by
  unfold Weak.eref
  rw [D_m (m := cj Ψ.U) Ψ (fun _ => rfl) Z gs U, cj_diag_entry]

/-- The trivial phase relates a state to itself. -/
theorem cjG_one (Y : GState L) :
    ∃ (gs : Fin Y.st.part.n → unitaryGroup (Config L) ℂ) (U : unitaryGroup (Config L) ℂ),
      Y = cjG Phase.one Y gs U ∧
        ((cjG Phase.one Y gs U).st.S : Op L) = (Phase.one : Phase (Config L)).U.val * (Y.st.S : Op L) := by
  obtain ⟨gs, U, heq⟩ := eq_cjG_of_physG Phase.one (cjOps_one Y).symm
  refine ⟨gs, U, heq, ?_⟩
  rw [← heq, Phase.one_U]
  simp

theorem grel_refl (a : I1WRun.WSt L) : GRel Phase.one a a := by
  obtain ⟨gs, U, heq, hS⟩ := cjG_one a.Y
  exact ⟨⟨gs, U, heq, hS⟩, rfl, rfl⟩

/-! ## 2. One step of the copy (abstract `m`) -/

theorem m_zero (Ψ : Phase (Config L)) {m : Op L → Op L} (hm : ∀ A, m A = cj Ψ.U A) : m 0 = 0 := by
  rw [hm, cj_zero]

theorem m_tsum (Ψ : Phase (Config L)) {m : Op L → Op L} (hm : ∀ A, m A = cj Ψ.U A) {ι : Type*}
    (f : ι → Op L) : m (∑' i, f i) = ∑' i, m (f i) := by
  rw [hm, ← cj_tsum]
  exact tsum_congr fun i => (hm _).symm

/-- `outAtom` at a new table written canonically. -/
theorem outAtom_inr_true {Z : GState L} (g : GData Z) (cn : g.tIdx → Bool) (τ : g.tIdx)
    (h : cn τ = true) : outAtom g cn (.inr τ) =
      (⟨canonTab (g.tCore τ) (g.Atab τ), .table (g.tCore τ) (g.rho τ), {g.tCell τ}⟩ : Atom L g.part.n) := by
  show cond (cn τ) _ (g.toStrongData.out.atom (.inr τ)) = _
  rw [h]
  rfl

/-- `outAtom` at a new table written as the run writes it. -/
theorem outAtom_inr_false {Z : GState L} (g : GData Z) (cn : g.tIdx → Bool) (τ : g.tIdx)
    (h : cn τ = false) : outAtom g cn (.inr τ) =
      (⟨g.Ftab τ, .table (g.tCore τ) (g.rho τ), {g.tCell τ}⟩ : Atom L g.part.n) := by
  show cond (cn τ) _ (g.toStrongData.out.atom (.inr τ)) = _
  rw [h]
  rfl

/-- Equality through an explicit middle value: the kernel then compares each side with the middle value, never
the projections of the two sides with each other (those comparisons unfold the two output states, gates
included, and are very slow). -/
theorem eq_via {α : Sort _} {a b : α} (v : α) (h1 : a = v) (h2 : v = b) : a = b := h1.trans h2

/-- `HEq` through an explicit middle value. -/
theorem heq_via {α β γ : Sort _} {a : α} {b : β} (c : γ) (h1 : HEq a c) (h2 : HEq c b) : HEq a b :=
  h1.trans h2

section Gen
variable {Ψ' : Phase (Config L)}

/-! The four generic shapes of an output item with a mapped operator. Stated for free variables (operators,
rotations, records), so that every comparison the kernel makes at a use site pairs the second run's rotation with
itself and the first run's with itself. -/

/-- An atom with a mapped operator, rebooked. -/
theorem rebook_op (Pt Q : PX.Partition L) (d : Atom L Pt.n) (o' : Op L) (h : o' = cj Ψ'.U d.op) :
    Atom.rebook Pt Q { d with op := o' } =
      { Atom.rebook Pt Q d with op := cj Ψ'.U (Atom.rebook Pt Q d).op } :=
  congrArg (fun o => (⟨o, d.kind, Pt.rebook Q d.book⟩ : Atom L Q.n)) h

/-- A record with a mapped operator, carried. -/
theorem carry_op (Pt Q : PX.Partition L) (T T' : Op L) (g : Record L Pt.n) (o' : Op L)
    (h : T' * o' * star T' = cj Ψ'.U (T * g.op * star T)) :
    Record.carry Pt Q T' { g with op := o' } =
      { Record.carry Pt Q T g with op := cj Ψ'.U (Record.carry Pt Q T g).op } :=
  congrArg (fun o => (⟨o, g.grade, g.anchor, g.weight, Pt.rebook Q g.book⟩ : Record L Q.n)) h

/-- A pending record with a mapped operator, carried. -/
theorem pcarry_op (Pt Q : PX.Partition L) (T T' : Op L) (g : PRecord L Pt.n) (o' : Op L)
    (h : T' * o' * star T' = cj Ψ'.U (T * g.op * star T)) :
    PRecord.carry Pt Q T' { g with op := o' } =
      { PRecord.carry Pt Q T g with op := cj Ψ'.U (PRecord.carry Pt Q T g).op } :=
  congrArg (fun o => (⟨⟨o, g.grade, g.anchor, g.weight, Pt.rebook Q g.book⟩, Pt.rebook Q g.base⟩ :
    PRecord L Q.n)) h

/-- A released record with a mapped operator. -/
theorem rel_op (Pt Q : PX.Partition L) (T T' : Op L) (p : PRecord L Pt.n) (o' : Op L)
    (h : T' * o' * star T' = cj Ψ'.U (T * p.op * star T)) :
    (⟨T' * o' * star T', p.grade, p.anchor, p.weight, Pt.rebook Q p.base⟩ : Record L Q.n) =
      { (⟨T * p.op * star T, p.grade, p.anchor, p.weight, Pt.rebook Q p.base⟩ : Record L Q.n) with
          op := cj Ψ'.U
            (⟨T * p.op * star T, p.grade, p.anchor, p.weight, Pt.rebook Q p.base⟩ : Record L Q.n).op } :=
  congrArg (fun o => (⟨o, p.grade, p.anchor, p.weight, Pt.rebook Q p.base⟩ : Record L Q.n)) h

end Gen

section Step
variable (P : Params) (R' : PP.Reg) (bs : List Trip) (Za : GState L)
  (gs : Fin Za.st.part.n → unitaryGroup (Config L) ℂ) (U : unitaryGroup (Config L) ℂ)
  (Ψ : Phase (Config L)) {m : Op L → Op L} (hm : ∀ A, m A = cj Ψ.U A)
  (ta tg : Fin bs.length → unitaryGroup (Config L) ℂ)
include hm

/-- **Assigned sums are mapped.** -/
theorem atab_m (τ : TIx L bs) :
    (stepDataT P (mapG m Za gs U) R' bs tg).Atab τ = m ((stepDataT P Za R' bs ta).Atab τ) := by
  unfold PX.StrongData.Atab
  rw [m_add Ψ hm, m_sum Ψ hm, m_tsum Ψ hm]
  refine congrArg₂ (· + ·) rfl (tsum_congr fun q => ?_)
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · exact (m_zero Ψ hm).symm

/-- **Budgets are invariant.** -/
theorem rho_m (τ : TIx L bs) :
    (stepDataT P (mapG m Za gs U) R' bs tg).rho τ = (stepDataT P Za R' bs ta).rho τ := by
  have ha : ∀ j, Atom.raw ((mapG m Za gs U).st.atom j) = (Za.st.atom j).raw := fun j => by
    show Atom.raw ⟨m (Za.st.atom j).op, (Za.st.atom j).kind, (Za.st.atom j).book⟩ = (Za.st.atom j).raw
    generalize Za.st.atom j = d
    obtain ⟨op, k, b⟩ := d
    cases k with
    | table _ _ => rfl
    | bare _ => exact m_norm Ψ hm op
    | pos _ _ _ _ => exact m_norm Ψ hm op
  have hq : ∀ q, ‖((mapG m Za gs U).st.pend.entry q).op‖ = ‖(Za.st.pend.entry q).op‖ := fun q =>
    m_norm Ψ hm _
  unfold PX.StrongData.rho
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ha j) (tsum_congr fun q => ?_)
  split_ifs with h1 h2 h2
  · exact hq q
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

variable {Ψ' : Phase (Config L)}

/-- **Tables written by the run are covariant** under a gauge of the total rotation. -/
theorem ftab_m
    (hT : ((stepDataT P (mapG m Za gs U) R' bs tg).Tall : Op L) =
      Ψ'.U.val * ((stepDataT P Za R' bs ta).Tall : Op L) * star Ψ.U.val) (τ : TIx L bs) :
    (stepDataT P (mapG m Za gs U) R' bs tg).Ftab τ = cj Ψ'.U ((stepDataT P Za R' bs ta).Ftab τ) := by
  have h1 := atab_m P R' bs Za gs U Ψ hm ta tg τ
  rw [hm] at h1
  unfold PX.StrongData.Ftab
  rw [h1]
  exact conj_gauge hT _

/-- The atoms of the output of one step of the copy, given (UA), (TC) and (T). -/
theorem outAtom_m (mg : Fin bs.length → Bool)
    (hT : ((stepDataT P (mapG m Za gs U) R' bs tg).Tall : Op L) =
      Ψ'.U.val * ((stepDataT P Za R' bs ta).Tall : Op L) * star Ψ.U.val)
    (hUA : ∀ j, (stepDataT P Za R' bs ta).asgA j = none →
      m (Za.st.atom j).op = cj Ψ'.U (Za.st.atom j).op)
    (hTC : ∀ τ : TIx L bs, mg τ.1 = true →
      canonTab (clip L (tB τ)) (m ((stepDataT P Za R' bs ta).Atab τ)) =
        cj Ψ'.U ((stepDataT P Za R' bs ta).Ftab τ)) :
    HEq (outR (stepDataT P (mapG m Za gs U) R' bs tg) (fun τ => mg τ.1)).st.atom (cjOps Ψ' (outR (stepDataT P Za R' bs ta) (fun _ => false))).st.atom := by
  refine @heq_of_eq (({j // (stepDataT P Za R' bs ta).asgA j = none} ⊕ TIx L bs) →
    Atom L (sPart L R').n) _ _ (funext fun x => ?_)
  rcases x with j | τ
  · exact rebook_op Za.st.part (sPart L R') (Za.st.atom j.1) _ (hUA j.1 j.2)
  · show outAtom (stepDataT P (mapG m Za gs U) R' bs tg) (fun τ => mg τ.1) (.inr τ) =
      { outAtom (stepDataT P Za R' bs ta) (fun _ => false) (.inr τ) with
        op := cj Ψ'.U (outAtom (stepDataT P Za R' bs ta) (fun _ => false) (.inr τ)).op }
    rw [outAtom_inr_false (stepDataT P Za R' bs ta) (fun _ => false) τ rfl]
    have hr := rho_m P R' bs Za gs U Ψ hm ta tg τ
    by_cases hmg : mg τ.1 = true
    · rw [outAtom_inr_true (stepDataT P (mapG m Za gs U) R' bs tg) (fun τ => mg τ.1) τ hmg]
      have hop : canonTab (clip L (tB τ)) ((stepDataT P (mapG m Za gs U) R' bs tg).Atab τ) =
          cj Ψ'.U ((stepDataT P Za R' bs ta).Ftab τ) :=
        (congrArg (canonTab (clip L (tB τ))) (atab_m P R' bs Za gs U Ψ hm ta tg τ)).trans
          (hTC τ hmg)
      exact congrArg₂ (fun o r => (⟨o, .table (clip L (tB τ)) r, {sCell R' bs τ}⟩ :
        Atom L (sPart L R').n)) hop hr
    · rw [outAtom_inr_false (stepDataT P (mapG m Za gs U) R' bs tg) (fun τ => mg τ.1) τ
        (by simpa using hmg)]
      exact congrArg₂ (fun o r => (⟨o, .table (clip L (tB τ)) r, {sCell R' bs τ}⟩ :
        Atom L (sPart L R').n)) (ftab_m P R' bs Za gs U Ψ hm ta tg hT τ) hr

/-- The ordinary ledger of the output of one step of the copy, given (T). -/
theorem outOrd_m (mg : Fin bs.length → Bool)
    (hT : ((stepDataT P (mapG m Za gs U) R' bs tg).Tall : Op L) =
      Ψ'.U.val * ((stepDataT P Za R' bs ta).Tall : Op L) * star Ψ.U.val) :
    HEq (outR (stepDataT P (mapG m Za gs U) R' bs tg) (fun τ => mg τ.1)).st.ord (cjOps Ψ' (outR (stepDataT P Za R' bs ta) (fun _ => false))).st.ord := by
  have hc : ∀ A : Op L, ((stepDataT P (mapG m Za gs U) R' bs tg).Tall : Op L) * m A *
      star ((stepDataT P (mapG m Za gs U) R' bs tg).Tall : Op L) =
      cj Ψ'.U (((stepDataT P Za R' bs ta).Tall : Op L) * A *
        star ((stepDataT P Za R' bs ta).Tall : Op L)) := fun A => by
    rw [hm]
    exact conj_gauge hT A
  refine @heq_of_eq (Ledger L (sPart L R').n) _ _ ?_
  show Ledger.mk (Za.st.ord.idx ⊕ (stepDataT P Za R' bs ta).Rel) _ =
    Ledger.mk (Za.st.ord.idx ⊕ (stepDataT P Za R' bs ta).Rel) _
  refine congrArg (Ledger.mk _) (funext fun x => ?_)
  rcases x with i | q
  · exact carry_op Za.st.part (sPart L R') _ _ (Za.st.ord.entry i) _ (hc (Za.st.ord.entry i).op)
  · exact rel_op Za.st.part (sPart L R') _ _ (Za.st.pend.entry q.1) _ (hc (Za.st.pend.entry q.1).op)

/-- The pending ledger of the output of one step of the copy, given (T). -/
theorem outPend_m (mg : Fin bs.length → Bool)
    (hT : ((stepDataT P (mapG m Za gs U) R' bs tg).Tall : Op L) =
      Ψ'.U.val * ((stepDataT P Za R' bs ta).Tall : Op L) * star Ψ.U.val) :
    HEq (outR (stepDataT P (mapG m Za gs U) R' bs tg) (fun τ => mg τ.1)).st.pend (cjOps Ψ' (outR (stepDataT P Za R' bs ta) (fun _ => false))).st.pend := by
  have hc : ∀ A : Op L, ((stepDataT P (mapG m Za gs U) R' bs tg).Tall : Op L) * m A *
      star ((stepDataT P (mapG m Za gs U) R' bs tg).Tall : Op L) =
      cj Ψ'.U (((stepDataT P Za R' bs ta).Tall : Op L) * A *
        star ((stepDataT P Za R' bs ta).Tall : Op L)) := fun A => by
    rw [hm]
    exact conj_gauge hT A
  refine @heq_of_eq (PLedger L (sPart L R').n) _ _ ?_
  show PLedger.mk (stepDataT P Za R' bs ta).Stay _ = PLedger.mk (stepDataT P Za R' bs ta).Stay _
  refine congrArg (PLedger.mk _) (funext fun x => ?_)
  exact pcarry_op Za.st.part (sPart L R') _ _ (Za.st.pend.entry x.1) _ (hc (Za.st.pend.entry x.1).op)

/-- **The output of one step of the copy is covariant** (up to gates and `U`), given (T), (UA), (TC). The
first run writes every table as the run does (`cn = false`). -/
theorem outR_m (mg : Fin bs.length → Bool)
    (hT : ((stepDataT P (mapG m Za gs U) R' bs tg).Tall : Op L) =
      Ψ'.U.val * ((stepDataT P Za R' bs ta).Tall : Op L) * star Ψ.U.val)
    (hUA : ∀ j, (stepDataT P Za R' bs ta).asgA j = none →
      m (Za.st.atom j).op = cj Ψ'.U (Za.st.atom j).op)
    (hTC : ∀ τ : TIx L bs, mg τ.1 = true →
      canonTab (clip L (tB τ)) (m ((stepDataT P Za R' bs ta).Atab τ)) =
        cj Ψ'.U ((stepDataT P Za R' bs ta).Ftab τ)) :
    physG (outR (stepDataT P (mapG m Za gs U) R' bs tg) (fun τ => mg τ.1)) =
      physG (cjOps Ψ' (outR (stepDataT P Za R' bs ta) (fun _ => false))) := by
  have haIdx : (physG (outR (stepDataT P (mapG m Za gs U) R' bs tg) (fun τ => mg τ.1))).st.aIdx =
      (physG (cjOps Ψ' (outR (stepDataT P Za R' bs ta) (fun _ => false)))).st.aIdx :=
    eq_via ({j // (stepDataT P Za R' bs ta).asgA j = none} ⊕ TIx L bs) rfl rfl
  exact QPGaugeWeak.gstate_congr
    (I1WPass.state_ext' (eq_via (Za.st.k + 1) rfl rfl) (eq_via (sPart L R') rfl rfl)
      (heq_via (flagOf L R'.cells (sPart L R')) HEq.rfl HEq.rfl)
      (heq_via (fun _ => (1 : unitaryGroup (Config L) ℂ) :
        Fin (sPart L R').n → unitaryGroup (Config L) ℂ) HEq.rfl HEq.rfl)
      (eq_via (1 : unitaryGroup (Config L) ℂ) rfl rfl) (eq_via Za.st.plus rfl rfl) haIdx
      (Subsingleton.helim (congrArg Fintype haIdx) _ _)
      (outAtom_m P R' bs Za gs U Ψ hm ta tg mg hT hUA hTC) (outOrd_m P R' bs Za gs U Ψ hm ta tg mg hT)
      (outPend_m P R' bs Za gs U Ψ hm ta tg mg hT) (eq_via Za.st.Npos rfl rfl)
      (eq_via Za.st.Nres rfl rfl))
    (eq_via (geoView Za.geo (sRet Za bs) R') rfl rfl)
    (heq_via (fun q : (stepDataT P Za R' bs ta).Stay => Za.orig q.1) HEq.rfl HEq.rfl)

omit hm in
/-- **The frames after the step are `Ψ'`-related** when both runs obey the frame law `S' = Tall · S`. -/
theorem outS_m (mg : Fin bs.length → Bool)
    (hT : ((stepDataT P (mapG m Za gs U) R' bs tg).Tall : Op L) =
      Ψ'.U.val * ((stepDataT P Za R' bs ta).Tall : Op L) * star Ψ.U.val)
    (hS : ((mapG m Za gs U).st.S : Op L) = Ψ.U.val * (Za.st.S : Op L))
    (hFA : ((outR (stepDataT P Za R' bs ta) (fun _ => false)).st.S : Op L) =
      ((stepDataT P Za R' bs ta).Tall : Op L) * (Za.st.S : Op L))
    (hFG : ((outR (stepDataT P (mapG m Za gs U) R' bs tg) (fun τ => mg τ.1)).st.S : Op L) =
      ((stepDataT P (mapG m Za gs U) R' bs tg).Tall : Op L) * ((mapG m Za gs U).st.S : Op L)) :
    ((outR (stepDataT P (mapG m Za gs U) R' bs tg) (fun τ => mg τ.1)).st.S : Op L) =
      Ψ'.U.val * ((outR (stepDataT P Za R' bs ta) (fun _ => false)).st.S : Op L) := by
  rw [hFG, hFA, hT, hS]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star Ψ.U.val) Ψ.U.val, Unitary.coe_star_mul_self, Matrix.one_mul]

end Step

/-! ## 3. The gates `χ_B` read only slice eigenvalues -/

section Gates

theorem lam_cj (Ψ : Phase (Config L)) (K : Op L) (B S : Finset (Fin L)) :
    I1WRun.lam (cj Ψ.U K) B S = I1WRun.lam K B S := by
  funext y
  unfold I1WRun.lam
  rw [slice_cj]
  by_cases hK : (BHFibers.slice B K (I1WRun.ctxOut B S y)).IsHermitian
  · have hK' := cj_isHermitian (Ψ.restr B (I1WRun.ctxOut B S y)).U hK
    rw [dite_eq_left hK', dite_eq_left hK]
    exact eigenvalues_cj hK _ hK'
  · have hK' : ¬ (cj (Ψ.restr B (I1WRun.ctxOut B S y)).U
        (BHFibers.slice B K (I1WRun.ctxOut B S y))).IsHermitian :=
      fun h => hK ((herm_cj_iff _ _).1 h)
    rw [dite_eq_right hK', dite_eq_right hK]

/-- The birth matrix of the conjugated state is the conjugate. -/
theorem birthOp_cjG (P : Params) (Ψ : Phase (Config L)) (Za : GState L)
    (gs : Fin Za.st.part.n → unitaryGroup (Config L) ℂ) (U : unitaryGroup (Config L) ℂ) (C B : PP.Iv) :
    birthOp P (cjG Ψ Za gs U) C B = cj Ψ.U (birthOp P Za C B) :=
  birthOp_cjOps P Ψ Za C B

theorem birthGate_cjG (W : I1WRun.WPar) (ω : Disorder) (o : ℤ) (Ψ : Phase (Config L)) (Za : GState L)
    (gs : Fin Za.st.part.n → unitaryGroup (Config L) ℂ) (U : unitaryGroup (Config L) ℂ)
    (q : Trip) : I1WRun.birthGate W ω o (cjG Ψ Za gs U) q = I1WRun.birthGate W ω o Za q := by
  unfold I1WRun.birthGate I1WRun.gateOf I1WRun.gSum
  rw [birthOp_cjG W.P Ψ Za gs U q.1 q.2.1, lam_cj]
  rfl

/-- **The stored gates after the births are the same.** -/
theorem setGates_cjG (W : I1WRun.WPar) (ω : Disorder) (o : ℤ) (Ψ : Phase (Config L)) (Za : GState L)
    (gs : Fin Za.st.part.n → unitaryGroup (Config L) ℂ) (U : unitaryGroup (Config L) ℂ)
    (gt : PP.Iv → ℝ × ℝ) (bs : List Trip) :
    I1WRun.setGates W ω o (cjG Ψ Za gs U) gt bs = I1WRun.setGates W ω o Za gt bs := by
  have h : ∀ q, I1WRun.birthGate W ω o (cjG Ψ Za gs U) q = I1WRun.birthGate W ω o Za q :=
    birthGate_cjG W ω o Ψ Za gs U
  unfold I1WRun.setGates
  simp only [h]

end Gates

/-! ## 4. One clock of the copy -/

section Clock
variable (par : I1FRun.Params) (W : I1WRun.WPar) (RA RG : Prov L) (cnG : TabMode) (ω : Disorder)
  (o : ℤ) (j : ℕ) (bs : List Trip)

/-- The register after the commits of a clock. -/
abbrev regAt (a : I1WRun.WSt L) : PP.Reg := cc (commitBs (cfg W.par a.Y.st.k) a.F bs)

/-- **The step hypotheses of one clock**, for the post-pass states `Za` (first run) and `Zg` (second run):
for every phase relating them there is a phase `Ψ'` with (T) the total rotations related, (UA) the unassigned
atoms of `Za` compatible, (TC) the canonical tables of the second run the `Ψ'`-conjugates of the first run's;
and (FL) the frame law `S' = Tall · S` in both runs. -/
structure StepHyp (Za Zg : GState L) (R' : PP.Reg) : Prop where
  gauge : ∀ Ψ : Phase (Config L), PRel Ψ Za Zg → ∃ Ψ' : Phase (Config L),
    ((stepDataT W.P Zg R' bs (fun i => RG j (bs.get i) Zg)).Tall : Op L) =
        Ψ'.U.val * ((stepDataT W.P Za R' bs (fun i => RA j (bs.get i) Za)).Tall : Op L) *
          star Ψ.U.val ∧
      (∀ x, (stepDataT W.P Za R' bs (fun i => RA j (bs.get i) Za)).asgA x = none →
        cj Ψ.U (Za.st.atom x).op = cj Ψ'.U (Za.st.atom x).op) ∧
      (∀ τ : TIx L bs, cnG j (bs.get τ.1) = true →
        canonTab (clip L (tB τ))
            (cj Ψ.U ((stepDataT W.P Za R' bs (fun i => RA j (bs.get i) Za)).Atab τ)) =
          cj Ψ'.U ((stepDataT W.P Za R' bs (fun i => RA j (bs.get i) Za)).Ftab τ))
  frameA : ((outR (stepDataT W.P Za R' bs (fun i => RA j (bs.get i) Za)) (fun _ => false)).st.S :
      Op L) = ((stepDataT W.P Za R' bs (fun i => RA j (bs.get i) Za)).Tall : Op L) * (Za.st.S : Op L)
  frameG : ((outR (stepDataT W.P Zg R' bs (fun i => RG j (bs.get i) Zg))
      (fun τ => cnG j (bs.get τ.1))).st.S : Op L) =
    ((stepDataT W.P Zg R' bs (fun i => RG j (bs.get i) Zg)).Tall : Op L) * (Zg.st.S : Op L)

/-- **One clock of the copy keeps the relation.** -/
theorem wStepR_rel {Ψ : Phase (Config L)} {a g : I1WRun.WSt L} (h : GRel Ψ a g)
    (hs : StepHyp W RA RG cnG j bs (PX.FC.wPassC par W a) (PX.FC.wPassC par W g) (regAt W bs a)) :
    ∃ Ψ' : Phase (Config L),
      GRel Ψ' (wStepR par W RA (fun _ _ => false) ω o j bs a) (wStepR par W RG cnG ω o j bs g) := by
  have hp := pass_rel par W h
  obtain ⟨⟨_, _, hY, -⟩, hF, hgt⟩ := h
  obtain ⟨Ψ', hT, hUA, hTC⟩ := hs.gauge Ψ hp
  obtain ⟨gs, U, hZ, hS⟩ := hp
  have hR : regAt W bs g = regAt W bs a := by
    unfold regAt
    rw [hF, hY]
    rfl
  have hFG := hs.frameG
  rw [hZ] at hT hFG
  have hm : ∀ A, cj Ψ.U A = cj Ψ.U A := fun _ => rfl
  have hout := outR_m (m := cj Ψ.U) W.P (regAt W bs a) bs (PX.FC.wPassC par W a) gs U Ψ hm
    (fun i => RA j (bs.get i) (PX.FC.wPassC par W a))
    (fun i => RG j (bs.get i) (cjG Ψ (PX.FC.wPassC par W a) gs U))
    (fun i => cnG j (bs.get i)) hT hUA hTC
  have hSo := outS_m (m := cj Ψ.U) W.P (regAt W bs a) bs (PX.FC.wPassC par W a) gs U Ψ
    (fun i => RA j (bs.get i) (PX.FC.wPassC par W a))
    (fun i => RG j (bs.get i) (cjG Ψ (PX.FC.wPassC par W a) gs U))
    (fun i => cnG j (bs.get i)) hT hS hs.frameA hFG
  obtain ⟨gs', U', heq⟩ := eq_cjG_of_physG Ψ' hout
  have eG : (wStepR par W RG cnG ω o j bs g).Y =
      outR (stepDataT W.P (PX.FC.wPassC par W g) (regAt W bs g) bs
        (fun i => RG j (bs.get i) (PX.FC.wPassC par W g))) (fun τ => cnG j (bs.get τ.1)) := rfl
  refine ⟨Ψ', ⟨gs', U', ?_, ?_⟩, ?_, ?_⟩
  · rw [eG, hR, hZ]
    exact heq
  · exact (congrArg (fun Z : GState L => (Z.st.S : Op L)) heq).symm.trans hSo
  · exact hR
  · show I1WRun.setGates W ω o (PX.FC.wPassC par W g) g.gt bs =
      I1WRun.setGates W ω o (PX.FC.wPassC par W a) a.gt bs
    rw [hZ, hgt, setGates_cjG]

end Clock

/-! ## 5. The run -/

section Run
variable (par : I1FRun.Params) (W : I1WRun.WPar) (RA RG : Prov L) (cnG : TabMode) (ω : Disorder)
  (o : ℤ) (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist)

/-- The post-pass state of the first run at clock `j`. -/
abbrev ZA (j : ℕ) : GState L := PX.FC.wPassC par W (wRunR par W RA (fun _ _ => false) ω o Y0 F0 H j)

/-- The post-pass state of the second run at clock `j`. -/
abbrev ZG (j : ℕ) : GState L := PX.FC.wPassC par W (wRunR par W RG cnG ω o Y0 F0 H j)

/-- **The two runs are gauge related at every clock up to `N`**, given the step hypotheses at every clock
before `N`. Both runs start from the same state. -/
theorem run_rel (N : ℕ)
    (hs : ∀ j < N, StepHyp W RA RG cnG j (I1OpRun.birthsAt H j) (ZA par W RA ω o Y0 F0 H j)
      (ZG par W RG cnG ω o Y0 F0 H j)
      (regAt W (I1OpRun.birthsAt H j) (wRunR par W RA (fun _ _ => false) ω o Y0 F0 H j))) :
    ∀ j ≤ N, ∃ Ψ : Phase (Config L),
      GRel Ψ (wRunR par W RA (fun _ _ => false) ω o Y0 F0 H j) (wRunR par W RG cnG ω o Y0 F0 H j) := by
  intro j
  induction j with
  | zero => intro _; exact ⟨Phase.one, grel_refl _⟩
  | succ j ih =>
    intro hj
    obtain ⟨Ψ, hΨ⟩ := ih (by omega)
    rw [wRunR_succ, wRunR_succ]
    exact wStepR_rel par W RA RG cnG ω o j (I1OpRun.birthsAt H j) hΨ (hs j (by omega))

/-- **The row values agree**: the reference energies of the two runs at clock `N` coincide. -/
theorem eref_run (N : ℕ)
    (hs : ∀ j < N, StepHyp W RA RG cnG j (I1OpRun.birthsAt H j) (ZA par W RA ω o Y0 F0 H j)
      (ZG par W RG cnG ω o Y0 F0 H j)
      (regAt W (I1OpRun.birthsAt H j) (wRunR par W RA (fun _ _ => false) ω o Y0 F0 H j)))
    (z : Config L) :
    Weak.eref (wRunR par W RG cnG ω o Y0 F0 H N).Y.st z =
      Weak.eref (wRunR par W RA (fun _ _ => false) ω o Y0 F0 H N).Y.st z := by
  obtain ⟨Ψ, ⟨gs, U, hY, -⟩, -, -⟩ := run_rel par W RA RG cnG ω o Y0 F0 H N hs N le_rfl
  rw [hY, eref_cjG]

end Run

end QUP3
