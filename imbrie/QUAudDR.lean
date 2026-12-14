import imbrie.QPDRL
import imbrie.QUDRPair

/-! # QUAudDR · audit of the late-clock statements of `dr`: one free pivot suffices

Round QA (against upstream), audit, prefix `QUAud`. Log: `QU_AUD_DR_log.md` (finding F3; the pad
arithmetic of finding F1 is in `QUAudPad.lean`).

`QPDRL.LateFreeStmt` asks the pairwise bound at EVERY changed free site of a row; the assembly
`QPDRL.late_rows` reads one. `LateFreeExStmt` (some changed free site, chosen by the prover, carries
the bound whenever one exists) is implied by the frozen statement (`lateFreeEx_of_lateFree`) and
suffices: `late_rows_ex`, `drT1HypPair_late_ex`, **`drT1HypPair_F3_ex`** (= `QPDRL.drT1HypPair_F3`
with `LateFreeExStmt` in place of `LateFreeStmt`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel

namespace QUAudDR

/-! ## 2. One pivot suffices: the existential form of `LateFreeStmt` -/

section Stmts
variable (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ)

/-- **`LateFreeStmt` with one pivot**: whenever the row has a changed free site, SOME changed free
site carries the pairwise bound (the frozen `QPDRL.LateFreeStmt` asks it at every one). -/
def LateFreeExStmt : Prop :=
  ∀ L e n (r : QPRLK.RowKey''), (QPRLK.rowBase'' F par' γ L e n r).Nonempty →
    QPT1Price.jOf F.par e ≠ 0 →
    (∃ d : Fin L, QPDRL.ChangedFree F par' γ L e n r d) →
    ∃ d : Fin L, QPDRL.ChangedFree F par' γ L e n r d ∧
      ∃ hd : ((d : ℕ) : ℤ) ∈ CD.box e,
        QPDRA2.PairLip (QPDRA.Ar (F.n γ).τ0 e r.1) {QUT1Zero.kOf e d hd} (fun _ => 2 / 5)
          (QPRLK.Dr'' F par' γ L e n r)
          (fun x => QUT1Ref.Fe F par' γ L e r.1 x - QUPreAe.aOf r.1 d * x (QUT1Zero.kOf e d hd))

/-- The frozen statement implies the existential one. -/
theorem lateFreeEx_of_lateFree (h : QPDRL.LateFreeStmt F par' γ) : LateFreeExStmt F par' γ := by
  intro L e n r hr h0 ⟨d, hd⟩
  obtain ⟨hdb, hp⟩ := h L e n r hr h0 d hd
  exact ⟨d, hd, hdb, hp⟩

end Stmts

section Assembly
variable {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **`QPDRL.late_rows` from the existential free statement.** -/
theorem late_rows_ex {C : I1BRun.Consts} {βB dstar CQ : ℝ}
    (hC : QPDRA.DRConsts C (F.P γ).ε βB dstar CQ F.bp.κB) (hext : QPDRL.ExtLateStmt F par' γ)
    (hfree : LateFreeExStmt F par' γ) (hcore : QPDRL.LateCoreStmt F par' γ C dstar CQ) :
    ∀ L e n (r : QPRLK.RowKey''), (QPRLK.rowBase'' F par' γ L e n r).Nonempty →
      QPT1Price.jOf F.par e ≠ 0 →
      Nonempty (QPDRAe.FreeRowAe F γ e r.1 (QPRLK.Dr'' F par' γ L e n r)
        (QPRLK.Fr'' F par' γ L e n r)) ∨
        Nonempty (QPDRAe.CoreRowAe F γ e n r.1 (QPRLK.Dr'' F par' γ L e n r)
          (QPRLK.Fr'' F par' γ L e n r)) := by
  intro L e n r hr h0
  have hx := hext L e n r hr h0
  by_cases hfr : ∃ d : Fin L, QPDRL.ChangedFree F par' γ L e n r d
  · obtain ⟨d, hd, hdb, hp⟩ := hfree L e n r hr h0 hfr
    left
    exact ⟨(QUDRPair.freeRowPair_of_Fe hx (QUT1Zero.kOf e d hdb) (QUPreAe.aOf r.1 d)
      (QUT1Zero.abs_spinSign_sub hd.1) hp).toAe (QPRLK.Dr''_sub F par' γ L e n r)⟩
  · have hno : ∀ d : Fin L, ¬ QPDRL.ChangedFree F par' γ L e n r d := fun d h => hfr ⟨d, h⟩
    obtain ⟨M, hm, hcard, hp⟩ := hcore L e n r hr h0 hno
    right
    exact ⟨(QPDRA2.CoreRowPair.ofRate C hC M.S M.S_ne M.m hm M.m_le M.d M.K M.K_herm M.K_hom M.ia
      M.ib M.N M.N_nonneg M.norm M.test hcard
      (QUDRPair.pair_congr (fun x hx' => by rw [hx x hx']) hp)).toAe
      (QPRLK.Dr''_sub F par' γ L e n r)⟩

/-- **`DRT1HypPair` from the first clock and the late statements with one free pivot.** -/
theorem drT1HypPair_late_ex {C : I1BRun.Consts} {βB dstar CQ : ℝ}
    (hC : QPDRA.DRConsts C (F.P γ).ε βB dstar CQ F.bp.κB) (h1 : QPDRL.FirstStmt F par' γ)
    (hext : QPDRL.ExtLateStmt F par' γ) (hfree : LateFreeExStmt F par' γ)
    (hcore : QPDRL.LateCoreStmt F par' γ C dstar CQ) : QPDRA2.DRT1HypPair F par' γ :=
  QPDRA2.DRT1HypAe.toPair (QUPreAe.drT1HypAe_of_clock0 h1 (late_rows_ex hC hext hfree hcore))

end Assembly

/-- **Upstream's `QPDRL.drT1HypPair_F3` with the existential free statement.** -/
theorem drT1HypPair_F3_ex {P : DisorderLaw} {q : QXFinal3.Par} (hS : 0 < q.S) {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) {C : I1BRun.Consts} {βB dstar : ℝ}
    (hK : QPDRL.RunConstStmt P q γ C βB dstar)
    (h1 : QPDRL.FirstStmt (QXFinal3.F3 P q) q.par1 γ)
    (hext : QPDRL.ExtLateStmt (QXFinal3.F3 P q) q.par1 γ)
    (hfree : LateFreeExStmt (QXFinal3.F3 P q) q.par1 γ)
    (hcore : QPDRL.LateCoreStmt (QXFinal3.F3 P q) q.par1 γ C dstar (q.CQ : ℝ)) :
    QPDRA2.DRT1HypPair (QXFinal3.F3 P q) q.par1 γ := by
  obtain ⟨h0, h6, hε, hd, hδ, hδ0⟩ := hK
  exact drT1HypPair_late_ex (QPDRA2.drConsts_F3 hS hγ C h0 h6 hε hd hδ hδ0) h1 hext hfree hcore

/-! ## The leading term of `LateCoreStmt` has a fixed sign (finding F4) -/

/-- **An eigenvalue difference at fixed sorted indices has a fixed sign**: `a ≤ b ⇒ eigΛ K a b ≥ 0`
(`eigenvalues₀` is antitone). So the leading term `Λ = eigΛ K ia ib` of a core row (any `CoreM4`,
the trivial one included) cannot follow a dependence of `Fe` that changes sign along a coordinate line:
the M4 data are trivially satisfiable, the pair bound is not. -/
theorem eigΛ_nonneg {κ : Type*} {d : ℕ} (K : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ)
    (hK : ∀ x, (K x).IsHermitian) {a b : Fin d} (hab : a ≤ b) (x : κ → ℝ) :
    0 ≤ QPDR.eigΛ K a b x := by
  unfold QPDR.eigΛ SmoothGate.lam
  rw [dite_eq_left (hK x), dite_eq_left (hK x)]
  have h := (hK x).eigenvalues₀_antitone
    (show Fin.cast (Fintype.card_fin d).symm a ≤ Fin.cast (Fintype.card_fin d).symm b from hab)
  linarith

theorem eigΛ_nonpos {κ : Type*} {d : ℕ} (K : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ)
    (hK : ∀ x, (K x).IsHermitian) {a b : Fin d} (hab : b ≤ a) (x : κ → ℝ) :
    QPDR.eigΛ K a b x ≤ 0 := by
  have h := eigΛ_nonneg K hK hab x
  unfold QPDR.eigΛ at h ⊢
  linarith

end QUAudDR
