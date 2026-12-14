import imbrie.QPS2IStep
import imbrie.QPS2Inv
import imbrie.I1RLDefs
import imbrie.I1QNat
import imbrie.I1OpStep
import imbrie.QUNearDef
import imbrie.QUNvStep

/-! # QPS2JStep · `ItemInv` after the step; run-mode tables with localized rotation distance (milestone 1)

`QA_ROADMAP.md` item S2; log `QP_S2J_log.md` §1. The step of a clock (`QUO2aRun.stepDataT`, correspondence
`QUNear.stepIsoU`), packaged as `QPS2.itemInv_pass` packages the pass.

* **Run-mode tables, localized.** `QUNv.step_item` (and `QPS2.step_cols`) bound a run-mode table
  `T A_τ T*` by `‖A′_τ − A_τ‖ + 2 ‖A_τ‖ ‖T′ − T‖`, with the GLOBAL rotation distance: in column form every
  run-mode table of the clock receives `2 ‖A_τ‖ Σ_{all births} ρ_b`, the same extensive term as the (J6)
  injection (`QPS2.global_inj_sector`). `step_colsL` replaces it by `QPS2.LocConjB` for the table's assigned
  sum `A_τ`: the table reads only the rotations of the births in `Bt τ` (`tabLB`, linear: `asgB_lin`).
* **`itemInv_step`**: the column bounds before the step (any correspondence `e`), the rotation columns `ρ`,
  localized conjugation of ordinary records, pending records and run-mode tables, and the envelope and
  sector inequalities of the EXPLICIT new coefficients (`stA`, `stO`, `stP`) give `ItemInv W′` after the step,
  along `stepIsoU`. As in `itemInv_pass`, the content is in the explicit coefficients; the scalar reductions
  of their envelopes and sectors are in `QPS2JEnv`.
* **`rot_mix_cols`**: the rotation columns of the frozen copies. A frozen birth `(k, bs.get i) ∈ cols`
  moves by exactly its frame distance (column `ρ_b i = [b = (k, bs.get i)]`); an in-run birth by its endpoint
  columns `ρin` (named: `QUNv.rot_of_end` gives them from an endpoint bound of the own provider). -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QPS2

open MBL Matrix ImbrieModel PX PX.PW I1RLDefs I1QNat I1OpStep QUNear QUNv

variable {L : ℕ}

section Step
variable {Z Z' : GState L} {P P' : Params} (hm : SameMeta P P') (e : LocIso (UL L) Z Z')
  (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty) (R' : PP.Reg)
  (bs : List QUO2aRun.Trip) (t t' : Fin bs.length → unitaryGroup (Config L) ℂ)
  (cn : TIx L bs → Bool)

/-! ## 1. Localized run-mode tables -/

/-- The assigned-sum bound is linear in the atom and pending inputs. -/
theorem asgB_lin {ι : Type*} (cols : Finset ι) (d : ι → ℝ) (ua : ι → Z.st.aIdx → ℝ)
    (up : ι → Z.st.pend.idx → ℝ) (S : TIx L bs → Finset Z.st.pend.idx) (τ : TIx L bs) :
    asgB P Z R' bs t (fun j => ∑ b ∈ cols, ua b j * d b) (fun q => ∑ b ∈ cols, up b q * d b) S τ =
      ∑ b ∈ cols, asgB P Z R' bs t (ua b) (up b) S τ * d b := by
  unfold asgB
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]

theorem asgB_nonneg {ua : Z.st.aIdx → ℝ} {up : Z.st.pend.idx → ℝ} (hua : ∀ j, 0 ≤ ua j)
    (hup : ∀ q, 0 ≤ up q) (S : TIx L bs → Finset Z.st.pend.idx) (τ : TIx L bs) :
    0 ≤ asgB P Z R' bs t ua up S τ := by
  unfold asgB
  refine add_nonneg (Finset.sum_nonneg fun j _ => ?_) (Finset.sum_nonneg fun q _ => hup q)
  split_ifs
  · exact hua j
  · exact le_rfl

/-- **The column bound of a new table, localized**: its assigned items' coefficients, plus, in the run's
mode, twice the majorant `Mt τ` times the rotation columns of the births in `Bt τ` only. -/
def tabLB (ua : Z.st.aIdx → ℝ) (up : Z.st.pend.idx → ℝ) (S : TIx L bs → Finset Z.st.pend.idx)
    (Mt : TIx L bs → ℝ) (Bt : TIx L bs → Finset (Fin bs.length)) (ρ : Fin bs.length → ℝ)
    (τ : TIx L bs) : ℝ :=
  asgB P Z R' bs t ua up S τ + (if cn τ = true then 0 else 2 * Mt τ * ∑ k ∈ Bt τ, ρ k)

theorem tabLB_nonneg {ua : Z.st.aIdx → ℝ} {up : Z.st.pend.idx → ℝ} (hua : ∀ j, 0 ≤ ua j)
    (hup : ∀ q, 0 ≤ up q) (S : TIx L bs → Finset Z.st.pend.idx) {Mt : TIx L bs → ℝ}
    (hMt : ∀ τ, 0 ≤ Mt τ) (Bt : TIx L bs → Finset (Fin bs.length)) {ρ : Fin bs.length → ℝ}
    (hρ : ∀ k, 0 ≤ ρ k) (τ : TIx L bs) : 0 ≤ tabLB (P := P) R' bs t cn ua up S Mt Bt ρ τ := by
  unfold tabLB
  refine add_nonneg (asgB_nonneg R' bs t hua hup S τ) ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg zero_le_two (hMt τ)) (Finset.sum_nonneg fun k _ => hρ k)

/-- **The step in column form with localized run-mode tables** (`step_cols` with `hLt` in place of the global
rotation distance of the tables). -/
theorem step_colsL {ι : Type*} (cols : Finset ι) (d : ι → ℝ)
    (ua : ι → Z.st.aIdx → ℝ) (uo : ι → Z.st.ord.idx → ℝ) (upU : ι → Z.st.pend.idx → ℝ)
    (hA : ∀ j, ‖(Z'.st.atom (eaU e j)).op - (Z.st.atom j).op‖ ≤ ∑ b ∈ cols, ua b j * d b)
    (hO : ∀ i, ‖(Z'.st.ord.entry (eoU e i)).op - (Z.st.ord.entry i).op‖ ≤ ∑ b ∈ cols, uo b i * d b)
    (hP : ∀ q, ‖(Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op‖ ≤
      ∑ b ∈ cols, upU b q * d b)
    (ρ : ι → Fin bs.length → ℝ)
    (hrot : ∀ k, ‖(t' k : Op L) - (t k : Op L)‖ ≤ ∑ b ∈ cols, ρ b k * d b)
    (Mo : Z.st.ord.idx → ℝ) (hMo : ∀ i, 0 ≤ Mo i) (Bo : Z.st.ord.idx → Finset (Fin bs.length))
    (hLo : ∀ i, LocConjB (P := P) (P' := P') (Z := Z) (Z' := Z') R' bs t t' (Z.st.ord.entry i).op
      (Z'.st.ord.entry (eoU e i)).op (Mo i) (Bo i))
    (Mp : Z.st.pend.idx → ℝ) (hMp : ∀ q, 0 ≤ Mp q) (Bp : Z.st.pend.idx → Finset (Fin bs.length))
    (hLp : ∀ q, LocConjB (P := P) (P' := P') (Z := Z) (Z' := Z') R' bs t t' (Z.st.pend.entry q).op
      (Z'.st.pend.entry (epU e hne hne' q)).op (Mp q) (Bp q))
    (Mt : TIx L bs → ℝ) (hMt : ∀ τ, 0 ≤ Mt τ) (Bt : TIx L bs → Finset (Fin bs.length))
    (hLt : ∀ τ, cn τ = false → LocConjB (P := P) (P' := P') (Z := Z) (Z' := Z') R' bs t t'
      ((QUO2aRun.stepDataT P Z R' bs t).Atab τ) ((QUO2aRun.stepDataT P' Z' R' bs t').Atab τ) (Mt τ) (Bt τ))
    (hH : ∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs t).tCore τ) ((QUO2aRun.stepDataT P Z R' bs t).Atab τ) c).IsHermitian)
    (hH' : ∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs t).tCore τ) ((QUO2aRun.stepDataT P' Z' R' bs t').Atab τ) c).IsHermitian)
    (S : TIx L bs → Finset Z.st.pend.idx)
    (hS : ∀ τ q, (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ → q ∈ S τ) :
    NearVal (stepIsoU hm e hne hne' R' bs t t' cn) (fun _ => 0)
      (fun x => Sum.elim (fun j => ∑ b ∈ cols, ua b j.1 * d b)
        (fun τ => ∑ b ∈ cols, tabLB (P := P) R' bs t cn (ua b) (upU b) S Mt Bt (ρ b) τ * d b) x.1)
      (fun x => Sum.elim (fun i => ∑ b ∈ cols, (uo b i + 2 * Mo i * ∑ k ∈ Bo i, ρ b k) * d b)
        (fun q => ∑ b ∈ cols, (upU b q.1 + 2 * Mp q.1 * ∑ k ∈ Bp q.1, ρ b k) * d b) x.1)
      (fun s => ∑ b ∈ cols, (upU b s.1.1 + 2 * Mp s.1.1 * ∑ k ∈ Bp s.1.1, ρ b k) * d b) := by
  have h := step_cols hm e hne hne' R' bs t t' cn cols d ua uo upU hA hO hP ρ hrot Mo hMo Bo hLo Mp hMp
    Bp hLp hH hH' S hS
  refine ⟨fun x => ?_, h.ord, h.pend⟩
  rcases x with ⟨j | τ, hx⟩
  · exact h.atom ⟨Sum.inl j, hx⟩
  · show ‖(QUO2aRun.outAtom (QUO2aRun.stepDataT P' Z' R' bs t') cn (Sum.inr τ)).op -
        (QUO2aRun.outAtom (QUO2aRun.stepDataT P Z R' bs t) cn (Sum.inr τ)).op - 0‖ ≤
      ∑ b ∈ cols, tabLB (P := P) R' bs t cn (ua b) (upU b) S Mt Bt (ρ b) τ * d b
    rw [sub_zero]
    have hat := atab_sub_le hm e hne hne' R' bs t t' hA hP S hS τ
    replace hat := hat.trans (le_of_eq (asgB_lin (P := P) R' bs t cols d ua upU S τ))
    by_cases hc : cn τ = true
    · have e1 := op_outAtom_canon (QUO2aRun.stepDataT P' Z' R' bs t') cn τ hc
      have e2 := op_outAtom_canon (QUO2aRun.stepDataT P Z R' bs t) cn τ hc
      have hT : ∀ b, tabLB (P := P) R' bs t cn (ua b) (upU b) S Mt Bt (ρ b) τ =
          asgB P Z R' bs t (ua b) (upU b) S τ := fun b => by
        unfold tabLB; rw [QUNear.ite_pos' hc, add_zero]
      simp only [hT]
      exact (le_of_eq (congrArg norm (congrArg₂ (fun a b : Op L => a - b) e1 e2))).trans
        ((canonTab_sub_le (hH τ hc) (hH' τ hc)).trans hat)
    · have hc' : cn τ = false := by simpa using hc
      have e1 := op_outAtom_run (QUO2aRun.stepDataT P' Z' R' bs t') cn τ hc'
      have e2 := op_outAtom_run (QUO2aRun.stepDataT P Z R' bs t) cn τ hc'
      refine (le_of_eq (congrArg norm (congrArg₂ (fun a b : Op L => a - b) e1 e2))).trans ?_
      refine (hLt τ hc').trans ?_
      have h1 : ∑ k ∈ Bt τ, ‖(t' k : Op L) - (t k : Op L)‖ ≤ ∑ b ∈ cols, (∑ k ∈ Bt τ, ρ b k) * d b := by
        refine (Finset.sum_le_sum fun k _ => hrot k).trans (le_of_eq ?_)
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
      have h2 : 2 * Mt τ * ∑ k ∈ Bt τ, ‖(t' k : Op L) - (t k : Op L)‖ ≤
          ∑ b ∈ cols, (2 * Mt τ * ∑ k ∈ Bt τ, ρ b k) * d b := by
        calc 2 * Mt τ * ∑ k ∈ Bt τ, ‖(t' k : Op L) - (t k : Op L)‖
            ≤ 2 * Mt τ * ∑ b ∈ cols, (∑ k ∈ Bt τ, ρ b k) * d b :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two (hMt τ))
          _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      refine (add_le_add hat h2).trans (le_of_eq ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      unfold tabLB
      rw [QUNear.ite_neg' hc]
      ring

/-! ## 2. `ItemInv` after the step -/

variable {Pf : QUO2aRun.Bix → ℕ} {φ : QUO2aRun.Bix → Fin L → ℝ} {cols : Finset QUO2aRun.Bix}
  {d : QUO2aRun.Bix → ℝ}

/-- The new atom coefficients of column `b`: kept atoms keep theirs, a new table gets `tabLB`. -/
def stA (ua : QUO2aRun.Bix → Z.st.aIdx → ℝ) (upU : QUO2aRun.Bix → Z.st.pend.idx → ℝ)
    (S : TIx L bs → Finset Z.st.pend.idx) (Mt : TIx L bs → ℝ) (Bt : TIx L bs → Finset (Fin bs.length))
    (ρ : QUO2aRun.Bix → Fin bs.length → ℝ) (b : QUO2aRun.Bix) :
    (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.aIdx → ℝ :=
  fun x => Sum.elim (fun j => ua b j.1) (fun τ => tabLB (P := P) R' bs t cn (ua b) (upU b) S Mt Bt (ρ b) τ) x

/-- The new ordinary coefficients of column `b`: carried records and released pending records, each plus
its localized injection `2 M Σ_{k ∈ B} ρ_b k`. -/
def stO (uo : QUO2aRun.Bix → Z.st.ord.idx → ℝ) (upU : QUO2aRun.Bix → Z.st.pend.idx → ℝ)
    (Mo : Z.st.ord.idx → ℝ) (Bo : Z.st.ord.idx → Finset (Fin bs.length)) (Mp : Z.st.pend.idx → ℝ)
    (Bp : Z.st.pend.idx → Finset (Fin bs.length)) (ρ : QUO2aRun.Bix → Fin bs.length → ℝ)
    (b : QUO2aRun.Bix) : (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.ord.idx → ℝ :=
  fun x => Sum.elim (fun i => uo b i + 2 * Mo i * ∑ k ∈ Bo i, ρ b k)
    (fun q => upU b q.1 + 2 * Mp q.1 * ∑ k ∈ Bp q.1, ρ b k) x

/-- The new pending coefficients of column `b`: staying records, plus their localized injection. -/
def stP (upU : QUO2aRun.Bix → Z.st.pend.idx → ℝ) (Mp : Z.st.pend.idx → ℝ)
    (Bp : Z.st.pend.idx → Finset (Fin bs.length)) (ρ : QUO2aRun.Bix → Fin bs.length → ℝ)
    (b : QUO2aRun.Bix) : PSub (UL L) (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn) → ℝ :=
  fun s => upU b s.1.1 + 2 * Mp s.1.1 * ∑ k ∈ Bp s.1.1, ρ b k

include hm in
/-- **`ItemInv` after the step** (see the header): column bounds before the step along any correspondence
`e`, rotation columns, localized conjugation (records and run-mode tables), and the envelope and sector
inequalities of the explicit new coefficients at `W′`. -/
theorem itemInv_step {W' ε u : ℝ}
    (ua : QUO2aRun.Bix → Z.st.aIdx → ℝ) (uo : QUO2aRun.Bix → Z.st.ord.idx → ℝ)
    (upU : QUO2aRun.Bix → Z.st.pend.idx → ℝ)
    (hua : ∀ b j, 0 ≤ ua b j) (huo : ∀ b i, 0 ≤ uo b i) (hup : ∀ b q, 0 ≤ upU b q)
    (hA : ∀ j, ‖(Z'.st.atom (eaU e j)).op - (Z.st.atom j).op‖ ≤ ∑ b ∈ cols, ua b j * d b)
    (hO : ∀ i, ‖(Z'.st.ord.entry (eoU e i)).op - (Z.st.ord.entry i).op‖ ≤ ∑ b ∈ cols, uo b i * d b)
    (hP : ∀ q, ‖(Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op‖ ≤
      ∑ b ∈ cols, upU b q * d b)
    (ρ : QUO2aRun.Bix → Fin bs.length → ℝ) (hρ : ∀ b k, 0 ≤ ρ b k)
    (hrot : ∀ k, ‖(t' k : Op L) - (t k : Op L)‖ ≤ ∑ b ∈ cols, ρ b k * d b)
    (Mo : Z.st.ord.idx → ℝ) (hMo : ∀ i, 0 ≤ Mo i) (Bo : Z.st.ord.idx → Finset (Fin bs.length))
    (hLo : ∀ i, LocConjB (P := P) (P' := P') (Z := Z) (Z' := Z') R' bs t t' (Z.st.ord.entry i).op
      (Z'.st.ord.entry (eoU e i)).op (Mo i) (Bo i))
    (Mp : Z.st.pend.idx → ℝ) (hMp : ∀ q, 0 ≤ Mp q) (Bp : Z.st.pend.idx → Finset (Fin bs.length))
    (hLp : ∀ q, LocConjB (P := P) (P' := P') (Z := Z) (Z' := Z') R' bs t t' (Z.st.pend.entry q).op
      (Z'.st.pend.entry (epU e hne hne' q)).op (Mp q) (Bp q))
    (Mt : TIx L bs → ℝ) (hMt : ∀ τ, 0 ≤ Mt τ) (Bt : TIx L bs → Finset (Fin bs.length))
    (hLt : ∀ τ, cn τ = false → LocConjB (P := P) (P' := P') (Z := Z) (Z' := Z') R' bs t t'
      ((QUO2aRun.stepDataT P Z R' bs t).Atab τ) ((QUO2aRun.stepDataT P' Z' R' bs t').Atab τ) (Mt τ) (Bt τ))
    (hH : ∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs t).tCore τ) ((QUO2aRun.stepDataT P Z R' bs t).Atab τ) c).IsHermitian)
    (hH' : ∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs t).tCore τ) ((QUO2aRun.stepDataT P' Z' R' bs t').Atab τ) c).IsHermitian)
    (S : TIx L bs → Finset Z.st.pend.idx)
    (hS : ∀ τ q, (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ → q ∈ S τ)
    (hEA : ∀ b ∈ cols, ∀ j, stA (P := P) R' bs t cn ua upU S Mt Bt ρ b j ≤
      env W' ε u ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.atom j).weight
        ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.atom j).grade (Pf b)
        (aPhi φ b ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.atom j)))
    (hEO : ∀ b ∈ cols, ∀ i, stO (P := P) R' bs t cn uo upU Mo Bo Mp Bp ρ b i ≤
      env W' ε u ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.ord.entry i).weight
        ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.ord.entry i).grade (Pf b)
        (φ b ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.ord.entry i).anchor))
    (hEP : ∀ b ∈ cols, ∀ q, stP (P := P) R' bs t cn upU Mp Bp ρ b q ≤
      env W' ε u ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.pend.entry q.1).weight
        ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.pend.entry q.1).grade (Pf b)
        (φ b ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.pend.entry q.1).anchor))
    (hSA : ∀ b ∈ cols, ∑ j, stA (P := P) R' bs t cn ua upU S Mt Bt ρ b j ≤ W' * ε ^ (u * (Pf b : ℝ)))
    (hSO : ∀ b ∈ cols, ∀ s : Finset (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.ord.idx,
      ∑ i ∈ s, stO (P := P) R' bs t cn uo upU Mo Bo Mp Bp ρ b i ≤ W' * ε ^ (u * (Pf b : ℝ)))
    (hSP : ∀ b ∈ cols, ∀ s : Finset (PSub (UL L) (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn)),
      ∑ q ∈ s, stP (P := P) R' bs t cn upU Mp Bp ρ b q ≤ W' * ε ^ (u * (Pf b : ℝ))) :
    ItemInv W' ε u Pf φ cols d (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn)
      (QUO2aRun.outR (QUO2aRun.stepDataT P' Z' R' bs t') cn) := by
  have h := step_colsL hm e hne hne' R' bs t t' cn cols d ua uo upU hA hO hP ρ hrot Mo hMo Bo hLo Mp hMp
    Bp hLp Mt hMt Bt hLt hH hH' S hS
  have hinj : ∀ (M : ℝ) (B : Finset (Fin bs.length)) (b : QUO2aRun.Bix), 0 ≤ M →
      0 ≤ 2 * M * ∑ k ∈ B, ρ b k := fun M B b hM =>
    mul_nonneg (mul_nonneg zero_le_two hM) (Finset.sum_nonneg fun k _ => hρ b k)
  refine ⟨stepIsoU hm e hne hne' R' bs t t' cn, stA (P := P) R' bs t cn ua upU S Mt Bt ρ,
    stO (P := P) R' bs t cn uo upU Mo Bo Mp Bp ρ, stP (P := P) R' bs t cn upU Mp Bp ρ, fun b x => ?_, fun b x => ?_,
    fun b q => add_nonneg (hup b _) (hinj _ _ b (hMp _)), fun x => ?_, fun x => ?_, fun q => ?_,
    hEA, hEO, hEP, hSA, hSO, hSP⟩
  · rcases x with j | τ
    · exact hua b j.1
    · exact tabLB_nonneg R' bs t cn (hua b) (hup b) S hMt Bt (hρ b) τ
  · rcases x with i | q
    · exact add_nonneg (huo b i) (hinj _ _ b (hMo i))
    · exact add_nonneg (hup b q.1) (hinj _ _ b (hMp q.1))
  · have := h.atom ⟨x, Finset.subset_univ _⟩
    rw [sub_zero] at this
    refine this.trans (le_of_eq ?_)
    rcases x with j | τ <;> rfl
  · have := h.ord ⟨x, Finset.subset_univ _⟩
    refine this.trans (le_of_eq ?_)
    rcases x with i | q
    · show ∑ b ∈ cols, (uo b i + 2 * Mo i * ∑ k ∈ Bo i, ρ b k) * d b = _
      rfl
    · rfl
  · exact h.pend q

end Step

/-! ## 3. The rotation columns of the frozen copies -/

/-- **The rotation columns of a clock of a frozen copy**: births of `T` are frozen (column `b` only, weight
`1`), the others in-run with columns `ρin`. -/
def rhoMix (T : QUO2aRun.Bix → Prop) (k : ℕ) (bs : List QUO2aRun.Trip)
    (ρin : QUO2aRun.Bix → Fin bs.length → ℝ) (b : QUO2aRun.Bix) (i : Fin bs.length) : ℝ :=
  if T (k, bs.get i) then (if b = (k, bs.get i) then 1 else 0) else ρin b i

theorem rhoMix_nonneg {T : QUO2aRun.Bix → Prop} {k : ℕ} {bs : List QUO2aRun.Trip}
    {ρin : QUO2aRun.Bix → Fin bs.length → ℝ} (h : ∀ b i, 0 ≤ ρin b i) (b : QUO2aRun.Bix)
    (i : Fin bs.length) : 0 ≤ rhoMix T k bs ρin b i := by
  unfold rhoMix
  split_ifs <;> first | exact zero_le_one | exact le_rfl | exact h b i

/-- **`hrot` for the frozen copies' provider** `mixProv T (frzProv p) R2`: a frozen birth of the clock in
`cols` moves by its frame distance `d_b = dist(p′ b, p b)`; an in-run birth by its endpoint columns. -/
theorem rot_mix_cols (T : QUO2aRun.Bix → Prop) (p p' : QUO2aRun.Bix → unitaryGroup (Config L) ℂ)
    (R2 : QUO2aRun.Prov L) (k : ℕ) (bs : List QUO2aRun.Trip) (Z Z' : GState L)
    (cols : Finset QUO2aRun.Bix) (d : QUO2aRun.Bix → ℝ)
    (hd : ∀ b ∈ cols, d b = @dist (QUO2a.Frm L) _ (p' b) (p b))
    (hT : ∀ i, T (k, bs.get i) → (k, bs.get i) ∈ cols)
    (ρin : QUO2aRun.Bix → Fin bs.length → ℝ)
    (hin : ∀ i, ¬ T (k, bs.get i) →
      ‖(R2 k (bs.get i) Z' : Op L) - (R2 k (bs.get i) Z : Op L)‖ ≤ ∑ b ∈ cols, ρin b i * d b) (i : Fin bs.length) :
    ‖(QUO2aRun.mixProv T (QUO2aRun.frzProv p') R2 k (bs.get i) Z' : Op L) -
        (QUO2aRun.mixProv T (QUO2aRun.frzProv p) R2 k (bs.get i) Z : Op L)‖ ≤
      ∑ b ∈ cols, rhoMix T k bs ρin b i * d b := by
  by_cases hTi : T (k, bs.get i)
  · have e1 := mix_frz T p' R2 (k, bs.get i) hTi Z'
    have e2 := mix_frz T p R2 (k, bs.get i) hTi Z
    simp only [rhoMix, hTi, ↓reduceIte, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' cols (k, bs.get i)]
    simp only [hT i hTi, ↓reduceIte]
    rw [hd _ (hT i hTi)]
    have := frz_rot_dist p p' (k, bs.get i) Z Z'
    rw [show (QUO2aRun.mixProv T (QUO2aRun.frzProv p') R2 k (bs.get i) Z' : Op L) =
        (QUO2aRun.frzProv p' (k, bs.get i).1 (k, bs.get i).2 Z' : Op L) by rw [e1]; rfl,
      show (QUO2aRun.mixProv T (QUO2aRun.frzProv p) R2 k (bs.get i) Z : Op L) =
        (QUO2aRun.frzProv p (k, bs.get i).1 (k, bs.get i).2 Z : Op L) by rw [e2]; rfl, this]
  · have e1 : QUO2aRun.mixProv T (QUO2aRun.frzProv p') R2 k (bs.get i) Z' = R2 k (bs.get i) Z' := by
      simp only [QUO2aRun.mixProv, hTi, ↓reduceIte]
    have e2 : QUO2aRun.mixProv T (QUO2aRun.frzProv p) R2 k (bs.get i) Z = R2 k (bs.get i) Z := by
      simp only [QUO2aRun.mixProv, hTi, ↓reduceIte]
    simp only [rhoMix, hTi, ↓reduceIte]
    rw [e1, e2]
    exact hin i hTi

end QPS2
