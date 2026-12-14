import imbrie.FrozenEpochTerminalTransport

/-! # One terminal frame for the box error and the two per-site laws -/

noncomputable section
open MBL MBL.Imbrie Matrix MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical ENNReal Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FrozenEpoch
open FiniteOrder LogCubedEpochRates LogSquaredSweep

variable {L : ℕ}

/-- Pointwise data for the same incoming and terminal frames. -/
structure TerminalCertificate (γ ε : ℝ) (o : ℤ) (ω : Disorder) (H : Hulls L)
    (U V : Frame L) : Prop where
  incoming : ∀ i a r, tail U i a r ≤ (2*Real.exp 2)*Real.exp (-(1/2)*(r:ℝ))
  repair : RepairLocal H V
  box : ∃ D : Op L, D.IsDiag ∧ ‖inEigenbasis (V*U) (boxHam γ ω o L)-D‖ ≤ (L:ℝ)*ε
  localBound : ∀ (i : Fin L) (m : ℕ), (∀ I ∈ H, i ∈ I → I.card ≤ m) →
    ‖boxHam γ ω o L*lbit (V*U) i 2-lbit (V*U) i 2*boxHam γ ω o L‖ ≤ 2*(2*(m:ℝ)+1)*ε

/-- The reached epoch and the original transport estimate give the pointwise
terminal data with the next-epoch exponential scale. -/
theorem stage_certificate {γ t A ν : ℝ} {o : ℤ} {ω : Disorder} {n w : ℕ} {marks : Region L}
    (x₀ : State γ t o ω L n n w) (first : Transport n n x₀.U)
    (x : Stage γ t o ω L A ν (rotations ν) marks
      (diagonal (fun s => (x₀.referenceEnergy s : ℂ))+x₀.P.total))
    (control : Control x₀.U x) (warm : 16 ≤ ν) (cold : 64 ≤ A)
    (r d : ℕ) (oldR : w ≤ r) (newR : width A ≤ r) (oldD : w ≤ d) (newD : width A ≤ d)
    (oldMarks : FiniteOrderHull.marks w t o L ω ⊆ marks) :
    ∃ V : Frame L, TerminalCertificate γ (Real.exp (-ν*A/1024)) o ω
      (FiniteOrderSettlement.paid r d marks) x.U V := by
  obtain ⟨V, repair, _, ⟨D, diag, box⟩, comm⟩ := settle_stage x₀ x control (by linarith only [warm])
    le_rfl r d oldR newR oldD newD oldMarks
  obtain ⟨V', product, second⟩ := control.product
  have price := terminal_mass warm cold
  refine ⟨V, ⟨?_, repair, ⟨D, diag, box.trans (mul_le_mul_of_nonneg_left price (Nat.cast_nonneg _))⟩, ?_⟩⟩
  · rw [product]
    exact transport_product_tail first second le_rfl
  · intro i m size
    exact (comm i m size).trans (mul_le_mul_of_nonneg_left price (by positivity))

/-- A square-logarithmic hull tail at rate `1/6` still gives a `K/M`
conservation law, with constants independent of the volume. -/
theorem conservation_law {P : DisorderLaw} (H : Disorder → Hulls L) {C ε : ℝ}
    (hC : 0 ≤ C) (hε : 0 < ε)
    (hull : ∀ (i : Fin L) (m : ℕ),
      law P {ω | ∃ I ∈ H ω, NearHull i I ∧ m ≤ I.card} ≤
        ENNReal.ofReal (C*Real.exp (-(1/6)*(1+Real.log (1+(m:ℝ))^2))))
    (E : Disorder → Fin L → ℝ)
    (localBound : ∀ᵐ ω ∂law P, ∀ (i : Fin L) (m : ℕ),
      (∀ I ∈ H ω, i ∈ I → I.card ≤ m) → E ω i ≤ 2*(2*(m:ℝ)+1)*ε)
    (i : Fin L) (M : ℝ) (hM : 0 < M) :
    law P {ω | M*ε < E ω i} ≤ ENNReal.ofReal (max 4 (8*C*Real.exp (4/3))/M) := by
  by_cases low : M ≤ 4
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact (le_div_iff₀ hM).mpr (by simpa using low.trans (le_max_left ..))
  let m := ⌊M/8⌋₊
  let n := m+1
  have small : (m:ℝ) ≤ M/8 := Nat.floor_le (by positivity)
  have large : M/8 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  apply (measure_mono_ae (t := {ω | ∃ I ∈ H ω, NearHull i I ∧ n ≤ I.card}) ?_).trans
    ((hull i n).trans ?_)
  · filter_upwards [localBound] with ω bd hit
    by_contra absent
    have card : ∀ I ∈ H ω, i ∈ I → I.card ≤ m := by
      intro I hI hi
      by_contra! big
      exact absent ⟨I, hI, ⟨i, hi, by simp [ball]⟩, big⟩
    exact hit.not_ge ((bd i m card).trans
      (mul_le_mul_of_nonneg_right (by linarith only [small, lt_of_not_ge low]) hε.le))
  · apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ hM).mpr
    let q : ℝ := 1+(n:ℝ)
    have q₀ : 0 < q := by dsimp [q]; positivity
    have cap : M ≤ 8*q := by
      dsimp only [q,n]
      push_cast
      linarith only [large]
    have price : q*Real.exp (-(1/6)*(1+Real.log q^2)) ≤ Real.exp (4/3) := by
      calc
        _ = Real.exp (Real.log q-(1/6)*(1+Real.log q^2)) := by
          simp only [neg_mul, Real.exp_sub, Real.exp_log q₀, Real.exp_neg, div_eq_mul_inv]
        _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg (Real.log q-3)])
    change C*Real.exp (-(1/6)*(1+Real.log q^2))*M ≤ _
    calc
      _ ≤ C*Real.exp (-(1/6)*(1+Real.log q^2))*(8*q) :=
        mul_le_mul_of_nonneg_left cap (by positivity)
      _ = 8*C*(q*Real.exp (-(1/6)*(1+Real.log q^2))) := by ring
      _ ≤ 8*C*Real.exp (4/3) := mul_le_mul_of_nonneg_left price (by positivity)
      _ ≤ _ := le_max_right ..

/-- A fixed anchored hull law promotes the pointwise certificates to the
three common-frame clauses of the logarithm-cubed target. -/
theorem terminal_frame_laws : ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧
    ∀ (P : DisorderLaw) (γ ε : ℝ) (o : ℤ) (L : ℕ) (H : Disorder → Hulls L), 0 < ε →
      (∀ᵐ ω ∂law P, ∃ U V, TerminalCertificate γ ε o ω (H ω) U V) →
      (∀ (i : Fin L) (m : ℕ),
        law P {ω | ∃ I ∈ H ω, NearHull i I ∧ m ≤ I.card} ≤
          ENNReal.ofReal ((10*Real.exp (9/2))*Real.exp (-(1/6)*(1+Real.log (1+(m:ℝ))^2)))) →
      ∃ U : Disorder → Frame L,
        (∀ᵐ ω ∂law P, ∃ D : Op L, D.IsDiag ∧
          opNorm (inEigenbasis (U ω) (boxHam γ ω o L)-D) ≤ (L:ℝ)*ε) ∧
        ∀ (i : Fin L) (M : ℝ), 0 < M →
          law P {ω | M*ε < opNorm (boxHam γ ω o L*lbit (U ω) i 2-lbit (U ω) i 2*boxHam γ ω o L)} ≤
            ENNReal.ofReal (K/M) ∧
          law P {ω | ∃ a r, M < quasiWeight κ r*tail (U ω) i a r} ≤ ENNReal.ofReal (K/M) := by
  let C := 10*Real.exp (9/2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨κ, K, hκ, hK, tails⟩ := terminal_repair_frame_law_for_frames (1/2) (2*Real.exp 2)
    (by norm_num) (1/6) C (by norm_num)
  let K' := max K (max 4 (8*C*Real.exp (4/3)))
  refine ⟨κ, K', hκ, hK.trans_le (le_max_left ..), ?_⟩
  intro P γ ε o L H hε pointwise hull
  have pick (ω : Disorder) : ∃ U V, (∃ U V, TerminalCertificate γ ε o ω (H ω) U V) →
      TerminalCertificate γ ε o ω (H ω) U V := by
    by_cases yes : ∃ U V, TerminalCertificate γ ε o ω (H ω) U V
    · obtain ⟨U, V, cert⟩ := yes
      exact ⟨U, V, fun _ => cert⟩
    · exact ⟨1, 1, fun h => (yes h).elim⟩
  choose U V cert using pick
  have together : ∀ᵐ ω ∂law P, TerminalCertificate γ ε o ω (H ω) (U ω) (V ω) :=
    pointwise.mono fun ω h => cert ω h
  let Z := fun ω => V ω*U ω
  let E := fun ω i => opNorm (boxHam γ ω o L*lbit (Z ω) i 2-lbit (Z ω) i 2*boxHam γ ω o L)
  have localBound : ∀ᵐ ω ∂law P, ∀ (i : Fin L) (m : ℕ),
      (∀ I ∈ H ω, i ∈ I → I.card ≤ m) → E ω i ≤ 2*(2*(m:ℝ)+1)*ε :=
    together.mono fun ω h => by simpa only [E, Z, MFI.opNorm_eq] using h.localBound
  refine ⟨Z, together.mono (fun ω h => by simpa only [Z, MFI.opNorm_eq] using h.box), ?_⟩
  intro i M hM
  refine ⟨?_, ?_⟩
  · apply (conservation_law H hC hε hull E localBound i M hM).trans
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_max_right ..) hM.le)
  · have spatial := tails U H V (together.mono fun ω h i a r _ => h.incoming i a r) hull
      (together.mono fun _ h => h.repair) i M hM
    rw [Real.rpow_neg_one, ← div_eq_mul_inv] at spatial
    exact spatial.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_max_left ..) hM.le))

end ImbrieModel.Multiscale.FrozenEpoch
