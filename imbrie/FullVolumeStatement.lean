import imbrie.FullVolumeFamily
import imbrie.LargeVolumeStatement
import imbrie.FrozenEpochTerminalLaw
import imbrie.LogPowerLocalStatement

/-! # All-volume conservation and the double-exponential volume cutoff -/

noncomputable section
open MBL MeasureTheory Filter
open scoped ENNReal

namespace ImbrieModel
open Multiscale.LogPower

/-- At one fixed coupling the conservation density is the same in every
finite volume. The box approximation and spatial estimates use that frame. -/
def FullVolumeIndependentStatement (P : DisorderLaw) : Prop :=
  ∃ κ K T : ℝ, 0 < κ ∧ 0 < K ∧ 0 < T ∧
    ∀ γ t : ℝ, T ≤ t → |γ| = Real.exp (-t) → ∀ (o : ℤ) (L : ℕ),
      LocalFrameAt P κ K γ (Real.exp (-fullExponent t (fullDepth t))) o L

/-- Fable §31.2. The dressed-spin conservation and spatial laws hold
through a double-exponential volume cutoff at fixed coupling. -/
def FullStageBStatement (P : DisorderLaw) : Prop :=
  ∃ a κ K T : ℝ, 0 < a ∧ 0 < κ ∧ 0 < K ∧ 0 < T ∧
    ∀ γ t : ℝ, T ≤ t → |γ| = Real.exp (-t) → ∀ (o : ℤ) (L : ℕ),
      1 ≤ L → (L:ℝ) ≤ Real.exp (Real.exp (a*Real.sqrt t)) →
      ∃ U : Disorder → Matrix.unitaryGroup (Config L) ℂ,
        (∀ᵐ ω ∂law P, ∃ D : Op L, D.IsDiag ∧
          opNorm (Imbrie.inEigenbasis (U ω) (boxHam γ ω o L)-D) ≤ 1/(L:ℝ)) ∧
        ∀ (i : Fin L) (M : ℝ), 0 < M →
          law P {ω | M/(L:ℝ)^2 < opNorm
            (boxHam γ ω o L*lbit (U ω) i 2-lbit (U ω) i 2*boxHam γ ω o L)} ≤
              ENNReal.ofReal (K/M) ∧
          law P {ω | ∃ a r, M < quasiWeight κ r*tail (U ω) i a r} ≤ ENNReal.ofReal (K/M)

private theorem full_collar_fits (t : ℝ) (k : ℕ) :
    fullInheritedCollar t k ≤ fullSpatialSize t k := by
  cases k with
  | zero =>
    simp only [fullInheritedCollar,fullSpatialSize,inheritedCollar,Multiscale.LogPowerHull.spatialSize]
    omega
  | succ k =>
    simp only [fullInheritedCollar,fullSpatialSize]
    omega

/-- The terminal anchor law gives one choice of spatial constants for the
physical families at the coupling-dependent depth, uniformly in the box. -/
theorem fullVolumeIndependentStatement_of_eventually_families (P : DisorderLaw)
    (families : ∀ᶠ t : ℝ in atTop, ∀ γ : ℝ, |γ| = Real.exp (-t) →
      ∀ (o : ℤ) (L k : ℕ), k ≤ fullDepth t →
        Nonempty (Multiscale.FullVolume.Family P γ t o L k)) :
    FullVolumeIndependentStatement P := by
  obtain ⟨κ,K,hκ,hK,terminal⟩ := Multiscale.FrozenEpoch.terminal_frame_laws
  obtain ⟨T,all⟩ := eventually_atTop.mp (families.and (eventually_full_history_law P))
  refine ⟨κ,K,max 1 T,hκ,hK,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro γ t ht size o L
  let k := fullDepth t
  obtain ⟨frames,hulls⟩ := all t ((le_max_right ..).trans ht)
  obtain ⟨f⟩ := frames γ size o L k le_rfl
  have collar := full_collar_fits t k
  have hull := hulls k le_rfl o L f.history f.spatial (fullInheritedReserve t k) (fullInheritedCollar t k)
    ((fullReserve_le_collar t k).trans collar) collar
  exact terminal P γ _ o L _ (Real.exp_pos _) (f.certificates f.weight_nonneg) hull

/-- Within the double-exponential cutoff the all-volume conservation
density buys whole-box error at most the reciprocal of the length. -/
theorem FullVolumeIndependentStatement.toFullStageBStatement {P : DisorderLaw}
    (h : FullVolumeIndependentStatement P) : FullStageBStatement P := by
  obtain ⟨κ,K,T,hκ,hK,hT,frames⟩ := h
  obtain ⟨T',growth⟩ := eventually_atTop.mp eventually_fullCutoff_growth
  refine ⟨1/80000000,κ,K,max T T',by norm_num,hκ,hK,hT.trans_le (le_max_left ..),?_⟩
  intro γ t ht size o L positive fits
  obtain ⟨U,box,localLaw⟩ := frames γ t ((le_max_left ..).trans ht) size o L
  have bound : (L:ℝ) ≤ fullCutoff t := by
    exact (fits.trans_eq (by congr 2; ring)).trans (growth t ((le_max_right ..).trans ht))
  obtain ⟨density,perSite⟩ := volume_error positive bound
  refine ⟨U,?_,?_⟩
  · filter_upwards [box] with ω h
    obtain ⟨D,diag,err⟩ := h
    exact ⟨D,diag,err.trans density⟩
  · intro i M hM
    obtain ⟨comm,tailLaw⟩ := localLaw i M hM
    refine ⟨(measure_mono ?_).trans comm,tailLaw⟩
    intro ω bad
    have threshold : M*Real.exp (-fullExponent t (fullDepth t)) ≤ M/(L:ℝ)^2 := by
      simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left perSite hM.le
    exact lt_of_le_of_lt threshold bad

end ImbrieModel
