import imbrie.QPS2JStep
import imbrie.I1OpStep
import imbrie.QUNvStep

/-! # QPS2JSector · the per-kind sectors through the step: kind transfer (truth check)

`QA_ROADMAP.md` item S2; log `QP_S2J_log.md` §6. `ItemInv`'s (I3) bounds each KIND separately (atoms; every
finite set of ordinary records; every finite set of pending records) by `W ε^{u P_b}`. The step moves mass
between kinds: a pending record assigned to a birth enters that birth's new TABLE (an atom), a released
pending record becomes ORDINARY. (The pass does the same: the diagonal part of a short record becomes a promoted
ATOM.)

* **`step_atom_sector`** (exact identity): the atom sector of column `b` after the step is the old atom sector
  plus the assigned pending coefficients plus the tables' localized injections,
  `Σ_{out atoms} stA b = Σ_{atoms} ua b + Σ_τ (Σ_{q ∈ S τ} up b q + inj_τ)`.
  The kept atoms and the tables' assigned atoms together are exactly the old atoms (each atom is assigned to
  at most one birth).
* **`transfer_loss`** (exhibit): with the old atom and pending sectors both at the bound and every pending
  record assigned, the new atom sector is `2 W ε^{u P_b}`: per-kind (I3) after the step costs a factor up
  to `2`, not `1 + θ` with `θ` small, unless the transferred mass is small.
* **What fits** (`transfer_sector`, `transfer_of_env`): the transferred coefficients are bounded through the
  ENVELOPE by `W ε^{u P_b} · Σ_{q transferred} |α_q| ε^{u (max(p_q, P_b, φ) − P_b)}`; so the per-kind sector
  survives with loss `1 + θT_k` whenever the WEIGHTED INVENTORY of the items transferred at clock `k`
  (`Σ |α_q| ε^{u(p_q − P_b)}` over the pending records assigned or released at `k`; above the injection floor
  every term is `≤ |α_q| ε^{u(p_q − P_b)}`) is `≤ θT_k`. This is a statement about the run (weights and grades
  of the records consumed at clock `k`) and joins the per-clock losses: `Σ_k θT_k ≤` the budget of
  `theta_sum_le_half` when the transferred records' grades grow with `a_k` [paper: not checked]. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open Finset

namespace QPS2

open MBL Matrix PX PX.PW I1OpStep QUNv

variable {L : ℕ}

/-! ## 1. The atom sector through the step -/

/-- Partition of the atoms by their assignment. -/
theorem sum_atoms_asg {α : Type*} [Fintype α] {τT : Type*} [Fintype τT] (asg : α → Option τT)
    (f : α → ℝ) :
    ∑ j, f j = ∑ j : {j // asg j = none}, f j.1 +
      ∑ τ, ∑ j ∈ univ.filter (fun j => asg j = some τ), f j := by
  have h1 := (Finset.sum_fiberwise (univ : Finset α) asg f).symm
  rw [h1, Fintype.sum_option]
  congr 1
  rw [← Finset.sum_subtype (univ.filter fun j => asg j = none) (fun j => by simp)]

section Step
variable {Z : GState L} {P : Params} (R' : PP.Reg) (bs : List QUO2aRun.Trip)
  (t : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool)

/-- **The atom sector of a column after the step** (exact). -/
theorem step_atom_sector (ua : QUO2aRun.Bix → Z.st.aIdx → ℝ) (upU : QUO2aRun.Bix → Z.st.pend.idx → ℝ)
    (S : TIx L bs → Finset Z.st.pend.idx) (Mt : TIx L bs → ℝ) (Bt : TIx L bs → Finset (Fin bs.length))
    (ρ : QUO2aRun.Bix → Fin bs.length → ℝ) (b : QUO2aRun.Bix) :
    ∑ x, stA (P := P) R' bs t cn ua upU S Mt Bt ρ b x =
      ∑ j, ua b j + ∑ τ, (∑ q ∈ S τ, upU b q +
        (if cn τ = true then 0 else 2 * Mt τ * ∑ k ∈ Bt τ, ρ b k)) := by
  have hsum : ∑ x, stA (P := P) R' bs t cn ua upU S Mt Bt ρ b x =
      ∑ j : {j // (QUO2aRun.stepDataT P Z R' bs t).asgA j = none}, ua b j.1 +
        ∑ τ, tabLB (P := P) R' bs t cn (ua b) (upU b) S Mt Bt (ρ b) τ :=
    Fintype.sum_sum_type _
  have hpart : ∑ j, ua b j = ∑ j : {j // (QUO2aRun.stepDataT P Z R' bs t).asgA j = none}, ua b j.1 +
      ∑ τ, ∑ j ∈ univ.filter (fun j => (QUO2aRun.stepDataT P Z R' bs t).asgA j = some τ), ua b j :=
    sum_atoms_asg (QUO2aRun.stepDataT P Z R' bs t).asgA (ua b)
  rw [hsum, hpart, add_assoc]
  congr 1
  refine Eq.trans ?_ Finset.sum_add_distrib
  refine Finset.sum_congr rfl fun τ _ => ?_
  unfold tabLB asgB
  have e : ∑ j, (if (QUO2aRun.stepDataT P Z R' bs t).asgA j = some τ then ua b j else 0) =
      ∑ j ∈ univ.filter (fun j => (QUO2aRun.stepDataT P Z R' bs t).asgA j = some τ), ua b j :=
    (Finset.sum_filter _ _).symm
  rw [e, add_assoc]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Iff.rfl

end Step

/-! ## 2. The per-kind loss, and what fits -/

/-- **Kind transfer costs up to a factor `2`** (exhibit): old atom and pending sectors at the bound `B`, every
pending record transferred to an atom: the new atom sector is `2 B`, above `(1 + θ) B` for every `θ < 1`. -/
theorem transfer_loss {B θ : ℝ} (hB : 0 < B) (hθ : θ < 1) : (1 + θ) * B < B + B := by nlinarith

/-- **The sector after a transfer**: old sector `≤ B`, transferred `≤ θ B`: the new sector is `≤ (1 + θ) B`. -/
theorem transfer_sector {old tr B θ : ℝ} (hold : old ≤ B) (htr : tr ≤ θ * B) : old + tr ≤ (1 + θ) * B := by
  linarith

/-- **The transferred coefficients through the envelope**: if each is within its envelope at `W` and the
weighted inventory of the transferred items is `≤ θ ε^{u P_b}`, they sum to `≤ θ W ε^{u P_b}`. -/
theorem transfer_of_env {ι' : Type*} (s : Finset ι') (up : ι' → ℝ) (α : ι' → ℝ) (p : ι' → ℕ) (φ : ι' → ℝ)
    {W ε u θ : ℝ} {Pb : ℕ} (hW : 0 ≤ W)
    (henv : ∀ q ∈ s, up q ≤ env W ε u (α q) (p q) Pb (φ q))
    (hinv : ∑ q ∈ s, |α q| * ε ^ (u * max (max (p q : ℝ) (Pb : ℝ)) (φ q)) ≤ θ * ε ^ (u * (Pb : ℝ))) :
    ∑ q ∈ s, up q ≤ θ * (W * ε ^ (u * (Pb : ℝ))) := by
  calc ∑ q ∈ s, up q ≤ ∑ q ∈ s, W * (|α q| * ε ^ (u * max (max (p q : ℝ) (Pb : ℝ)) (φ q))) :=
        Finset.sum_le_sum fun q hq => (henv q hq).trans (le_of_eq (by unfold env; ring))
    _ = W * ∑ q ∈ s, |α q| * ε ^ (u * max (max (p q : ℝ) (Pb : ℝ)) (φ q)) := by rw [Finset.mul_sum]
    _ ≤ W * (θ * ε ^ (u * (Pb : ℝ))) := mul_le_mul_of_nonneg_left hinv hW
    _ = θ * (W * ε ^ (u * (Pb : ℝ))) := by ring

end QPS2
