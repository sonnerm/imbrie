import imbrie.PXRunT5

/-! # PX · T6 along a run: a coarsening family of `PMLimit.StageOutputs`

`Run.stages'`: `PX.Local.stageOutputs` at every clock, with `parts := part.parts gate`
(`Partition.parts_*`, (J1).gate), `U := frameProduct clockU k = (R.st k).U` (`NRun.U_eq`), the error
from `Run.error` (the frame `S U` is `gates parts * U`), and the coarsening from (S1) (the weak pass
keeps the partition). Hypotheses: those of `Run.weak'` (the frozen `Run.stages` lacks the two
summability hypotheses for the same reason as `Run.weak`); `hL` is kept although unused. -/

noncomputable section
open scoped Classical
open Finset

namespace PX

open MBL ImbrieModel

variable {P : Params} {ω : Disorder} {o : ℤ} {L : ℕ}

/-- The cells of a state are carried into cells of the next state (S1). -/
theorem NRun.coarsen (R : NRun P ω o L) (k : ℕ) (c : Fin (R.st k).part.n) :
    ∃ c' : Fin (R.st (k + 1)).part.n, (R.st k).part.cell c ⊆ (R.st (k + 1)).part.cell c' := by
  have h := (R.strong k).coarsen c
  have e := R.next k
  revert h
  generalize R.st (k + 1) = Y at e ⊢
  subst e
  exact id

section RunLevel
variable (R : Run P ω o L) (θ0 : ℝ) (K : Count.Consts) (hP : P.Valid) (ha0 : P.a 0 = 1)
  (hS : P.Small θ0) (hK : P.Compat K) (hω : AJGood.UnitBox ω) (hflag : ∀ k, FlagOk (R.step k))
include hP ha0 hS hK hω hflag

set_option linter.unusedVariables false in
/-- **T6** (`Run.stages` with the summability hypotheses of `Run.weak'` and `hflag`): stage
outputs at every clock, with the run's frame and gates, error `δ_k(L)`, and coarsening parts. -/
theorem Run.stages' {lam β : ℝ}
    (hs1 : ∀ k, Summable fun p : ℕ => if P.ashell k ≤ p then 2 * P.Cph * p *
      Real.exp (lam * P.Cph * p) * Count.Psh (K.crowd P.cfac) p * P.qstar ^ p else 0)
    (hs2 : Summable fun k => ∑' p : ℕ, if P.ashell k ≤ p then 2 * P.Cph * p *
      Real.exp (lam * P.Cph * p) * Count.Psh (K.crowd P.cfac) p * P.qstar ^ p else 0)
    (hβ : (∑' k, ∑' p : ℕ, if P.ashell k ≤ p then 2 * P.Cph * p * Real.exp (lam * P.Cph * p) *
        Count.Psh (K.crowd P.cfac) p * P.qstar ^ p else 0) ≤ β)
    (hloc : 2 * β < lam) (hL : 0 < L) :
    ∃ st : ∀ k, PMLimit.StageOutputs (32 * Real.exp lam / (1 - Real.exp (-(lam - 2 * β))) ^ 2)
        (lam - 2 * β) (boxHam P.γ ω o L) (P.δk L k),
      (∀ k, (st k).U = (R.st k).U ∧ (st k).parts = (R.st k).part.parts (R.st k).gate) ∧
      PMLimit.Coarsening st := by
  have hs1' : ∀ k, Summable fun p => weakTerm P K lam k p := hs1
  have hs2' : Summable fun k => ∑' p, weakTerm P K lam k p := hs2
  have hβ' : (∑' k, ∑' p, weakTerm P K lam k p) ≤ β := hβ
  have hℓ0 : ∀ j, 0 ≤ ∑' p, weakTerm P K lam j p :=
    fun j => tsum_nonneg fun p => weakTerm_nonneg hP K hK lam j p
  have hβ0 : 0 ≤ β := (tsum_nonneg hℓ0).trans hβ'
  have hlam : 0 ≤ lam := by linarith
  have hsum : ∀ k, ∑ j ∈ range k, ∑' p, weakTerm P K lam j p ≤ β :=
    fun k => (hs2'.sum_le_tsum _ fun j _ => hℓ0 j).trans hβ'
  have hU : ∀ k, (R.st k).U = BoundedMBL.frameProduct (fun j => clockU P (R.st j)) k :=
    fun k => R.toNRun.U_eq k
  have herr : ∀ k, opNorm (PMLimit.offDiag (Imbrie.inEigenbasis
      (BHComponents.gates ((R.st k).part.parts (R.st k).gate) *
        BoundedMBL.frameProduct (fun j => clockU P (R.st j)) k) (boxHam P.γ ω o L))) ≤ P.δk L k :=
    fun k => by
      have := R.error θ0 K hP ha0 hS hK hω hflag k
      rw [State.work, State.frame, hU k] at this
      exact this
  refine ⟨fun k => Local.stageOutputs (boxHam P.γ ω o L) ((R.st k).part.parts (R.st k).gate)
    ((R.st k).part.parts_supported _ (R.wf θ0 K hP ha0 hS hK hω hflag k).j1.gate)
    ((R.st k).part.parts_interval _) ((R.st k).part.parts_pairwise _)
    ((R.st k).part.parts_cover _) ((R.st k).part.parts_nonempty _)
    (fun j => clockInter (R.st j) hP (R.wf θ0 K hP ha0 hS hK hω hflag j))
    (fun j => clockU P (R.st j)) (fun j => ∑' p, weakTerm P K lam j p) k hβ0 hloc (hsum k)
    (fun j _ x _ a ha b hb z hz =>
      accIx_interval (R.wf θ0 K hP ha0 hS hK hω hflag j) x a b z ha hb (mem_Icc.1 hz).1
        (mem_Icc.1 hz).2)
    (fun j _ => hℓ0 j)
    (fun j _ => R.bounded θ0 K hP ha0 hS hK hω hflag hlam j (hs1' j))
    (fun j _ => by rw [clockInter_total]; rfl)
    (fun j _ => by rw [clockInter_total]; exact Weak.gen_skew P (R.st j))
    (herr k), fun k => ⟨(hU k).symm, rfl⟩, ?_⟩
  intro k x hx
  obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hx
  obtain ⟨c', hc'⟩ := R.toNRun.coarsen k c
  exact ⟨((R.st (k + 1)).part.cell c', (R.st (k + 1)).gate c'), List.mem_ofFn.2 ⟨c', rfl⟩, hc'⟩

end RunLevel

end PX
