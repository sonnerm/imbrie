import imbrie.QATailSeed
import imbrie.QCurrentTailPending
import imbrie.QATailHull
import imbrie.QRM7W9R

/-! # Pulling the projected prebirth exclusion back to pending seeds -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS PX.RP

namespace QATail
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {Kc : Count.Consts} {L : ℕ}
  {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {σ : QPBXT.SInfo L}
local notation "T₀" => QPBXY.rootT F γ L ω j i
local notation "ρ₀" => QUY1Tree.rootCell (QPT2Cover.St F γ ω L j)
local notation "O₀" => QRM7.repF F γ L ω j i

theorem Inside.sites (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hω : AJGood.UnitBox ω) {y : Fin L} (hy : Inside T₀ ρ₀ O₀ σ y) :
    y.val ∈ QUBxTree.sitesN (QPT2Cover.St F γ ω L j) ((QPT2Cover.St F γ ω L j).ord.entry i).book := by
  have hm := hy.1
  rw [QRM7.rootCells_eq_book h hω] at hm
  obtain ⟨z,hz,hzy⟩ := Finset.mem_image.mp hm
  rw [QUY1Tree.rootCell, dite_eq_left y.isLt] at hzy
  refine Finset.mem_image.mpr ⟨y, ?_, rfl⟩
  rw [Partition.mem_phys]
  exact (Fin.ext hzy : z = (QPT2Cover.St F γ ω L j).part.cellOf y) ▸ hz

theorem retired {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} {τ : QPBXTC.CLEx L}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hf : QPT2Cover.CapFail F γ L ω j i t)
    (hnp : ¬ QRM7.psProj F γ L ω j i t τ σ)
    {K : Finset (Fin L)} (hin : ∀ y ∈ K, Inside T₀ ρ₀ O₀ σ y)
    {n m : ℕ} (hn : n < j) (hc : σ.clock ≤ n) (hm : m ≤ (F.Pr γ ω).a (n+2)) :
    Seed.Retired K m (safeDataZ (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
      (F.runAt γ ω L n).1 (F.runAt γ ω L n).2) := by
  let Pr := F.Pr γ ω
  let Y := (F.runAt γ ω L n).1
  let R := (F.runAt γ ω L n).2
  have sched : Sched Pr F.par := PX.SJ.withRq_sched F.bp (F.P γ) ω 0 h.sched
  have inter : InterWF Pr ω 0 (gpassZ Pr Y).inter := QPCI.passZ_interWF h hf.1 L n
  have pending : PendInter Pr (gpassZ Pr Y) := QPCI.passZ_pendInter h hf.1 L n
  have registry : RInv F.par Y R := (QPFacts.run_inv h hf.1 L n).2.1
  have hr : IsGated Pr (ruleDataG Pr F.par (F.D L) (F.gate γ ω L) (gpassZ Pr) Y R) :=
    rule_isGated_Z (F.D L) (F.gate γ ω L) sched inter pending registry
  intro p hp low
  change (safeDataZ Pr F.par (F.D L) (F.gate γ ω L) Y R).ret _ = true at hp
  simp only [safeDataZ, hr, ↓reduceIte] at hp
  refine QRM7.QCurrentTail.actual_low_retired_extent_disjoint h hf.1 i hn hc hnp
    (fun y hy => Inside.sites h hf.1 (hin y hy)) (fun y hy => ?_) p ?_ hp
  · simpa only [QRM7.piS, Int.toNat_natCast] using (hin y hy).2
  · change ((gpassZ Pr Y).st.pend.entry p).grade < Pr.a (Y.st.k + 1)
    have hclk : Y.st.k = 1 + n := runStW_clock _ _ _ _ _ _ n
    rw [hclk, show 1 + n + 1 = n + 2 by omega]
    exact lt_of_lt_of_le low hm

end QATail
