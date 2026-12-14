import imbrie.FullVolume

/-! # The all-volume stretched conservation target (Fable §35.4) -/

noncomputable section
open MBL MeasureTheory Matrix
open scoped ENNReal Matrix.Norms.L2Operator

namespace ImbrieModel

/-- Physical LLA gives one common frame at error density exp(-exp(a t)),
with fixed spatial constants at all lengths and all sufficiently small couplings. -/
def StretchedStatement (P : DisorderLaw) : Prop :=
  ∀ ν C : ℝ, 0 < ν → ∃ a κ K T : ℝ, 0 < a ∧ 0 < κ ∧ 0 < K ∧ 0 < T ∧
    ∀ γ t : ℝ, T ≤ t → |γ| = Real.exp (-t) → LLA P γ ν C → ∀ (o : ℤ) (L : ℕ),
      LocalFrameAt P κ K γ (Real.exp (-Real.exp (a*t))) o L

/-- One exact eigenframe with the spatial tail law on the same dressed spins. -/
def ExactLocalFrameAt (P : DisorderLaw) (κ K γ : ℝ) (o : ℤ) (L : ℕ) : Prop :=
  ∃ V : Disorder → unitaryGroup (Config L) ℂ,
    (∀ ω, (Imbrie.inEigenbasis (V ω) (boxHam γ ω o L)).IsDiag) ∧
    ∀ (i : Fin L) (M : ℝ), 0 < M →
      law P {ω | ∃ a r, M < quasiWeight κ r * tail (V ω) i a r} ≤ ENNReal.ofReal (K/M)

theorem ExactLocalFrameAt.localFrameAt {P : DisorderLaw} {κ K γ ε : ℝ} {o : ℤ} {L : ℕ}
    (h : ExactLocalFrameAt P κ K γ o L) (hε : 0 ≤ ε) : LocalFrameAt P κ K γ ε o L := by
  obtain ⟨V, diag, tails⟩ := h
  refine ⟨V, Filter.Eventually.of_forall (fun ω => ⟨_,diag ω,?_⟩), ?_⟩
  · simpa only [sub_self, MFI.opNorm_eq, norm_zero] using mul_nonneg (Nat.cast_nonneg L) hε
  · intro i M pos
    refine ⟨?_,tails i M pos⟩
    apply (measure_mono (t := ∅) ?_).trans (by simp)
    intro ω hit
    have comm := (Anderson.commute_lbit_of_diagonal (V ω) _ (diag ω) i).eq
    change M*ε < opNorm (_-_) at hit
    rw [comm,sub_self,MFI.opNorm_eq,norm_zero] at hit
    exact (hit.not_ge (mul_nonneg pos.le hε)).elim

end ImbrieModel
