import imbrie.QuasiEndgame
import imbrie.TerminalTailPrices
import imbrie.ext.bounded_mbl.ExteriorPull

/-! # Locality of a last exact rotation on paid intervals

A spin rotated by the terminal gates can spread across its paid footprint.
To pull it through the old frame, test the old hull law at every site of
one ball. One such test then controls all larger radii.
-/

noncomputable section
open MBL MBL.Imbrie MBL.LightCone Matrix MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale

/-- Each terminal spin can spread up to the size of the largest paid
interval containing its site. With no such interval the radius is zero. -/
def RepairLocal {L : ℕ} (H : Hulls L) (V : Frame L) : Prop :=
  ∀ i a m, (∀ I ∈ H, i ∈ I → I.card ≤ m) → MFI.SupportedOn (ball i m) (lbit V i a)

private def nearbyLarge {L : ℕ} (H : Hulls L) (i : Fin L) (m : ℕ) :=
  ∃ j ∈ ball i m, ∃ I ∈ H, NearHull j I ∧ m ≤ I.card

private theorem law_nearbyLarge {P : DisorderLaw} {L : ℕ}
    (H : ImbrieModel.Disorder → Hulls L) (price : ℕ → ℝ≥0∞)
    (hull : ∀ j m, law P {ω | ∃ I ∈ H ω, NearHull j I ∧ m ≤ I.card} ≤ price m)
    (i : Fin L) (m : ℕ) :
    law P {ω | nearbyLarge (H ω) i m} ≤ (2*m+1:ℕ) * price m := by
  apply (measure_mono (t := ⋃ j ∈ ball i m, {ω | ∃ I ∈ H ω, NearHull j I ∧ m ≤ I.card}) ?_).trans
  · apply (measure_biUnion_finset_le ..).trans
    apply (Finset.sum_le_sum (g := fun _ => price m) fun j _ => hull j m).trans
    simp only [Finset.sum_const, nsmul_eq_mul]
    gcongr
    exact MFI.card_ball_le i m
  · rintro ω ⟨j,hj,h⟩
    exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,h⟩⟩

/-- A radius clear for an enlarged collection is clear for the original
collection when every original hull is contained in an enlarged hull. -/
theorem clearAt_of_hull_cover {L : ℕ} {B H : Hulls L}
    (cover : ∀ I ∈ B, ∃ J ∈ H, I ⊆ J) {i : Fin L} {r : ℕ}
    (clear : ClearAt H i r) : ClearAt B i r := by
  intro I hI near
  obtain ⟨J, hJ, sub⟩ := cover I hI
  obtain ⟨j, hj, close⟩ := near
  have cards := Finset.card_le_card sub
  have near' : NearHull i J := ⟨j, sub hj, ball_subset_ball (by simpa using cards) close⟩
  exact (Nat.mul_le_mul_left 4 cards).trans (clear J hJ near')

private theorem repair_pull {L : ℕ} {H : Hulls L} {U V : Frame L} {b c : ℝ}
    (hb : 0 < b) (hc : 0 ≤ c) (locality : RepairLocal H V)
    (ext : ∀ i a r, ClearAt H i r → tail U i a r ≤ c*Real.exp (-b*r))
    (i : Fin L) (a : Fin 3) (m n : ℕ) (large : 8*m ≤ n)
    (good : ¬nearbyLarge H i (m+1)) :
    tail (V*U) i a n ≤ (8*c/(1-Real.exp (-b))) *
      ((2*(m:ℝ)+1)*Real.exp (-b)^(n-m)) := by
  let X := lbit V i a
  have clear (j : Fin L) (hj : j ∈ ball i m) (I) (hI : I ∈ H) (near : NearHull j I) :
      I.card ≤ m := by
    by_contra! huge
    exact good ⟨j,ball_subset_ball (by simp) hj,I,hI,near,huge⟩
  have supp : MFI.SupportedOn (ball i m) X := locality i a m fun I hI hi =>
    clear i (by simp [ball]) I hI ⟨i,hi,by simp [ball]⟩
  have small := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb)
  have pulled := pull_window_of_tails U i m n (by omega) X supp hc (Real.exp_pos (-b)).le small (by
    intro l hl j hj u
    have depth_ge : n-m ≤ depth l j 0 := by
      simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and] at hl hj
      unfold depth Nat.dist
      omega
    have h := ext l u (depth l j 0) (fun I hI near => by
      have := clear l hl I hI near
      omega)
    rwa [← Real.exp_nat_mul, mul_comm (depth l j 0 : ℝ)])
  have identify : lbit (V*U) i a = inEigenbasis (star U) X := by simp [X,lbit,inEigenbasis,mul_assoc]
  rw [tail, MFI.opNorm_eq, identify]
  apply pulled.trans
  have card : ((ball i m).card:ℝ) ≤ 2*(m:ℝ)+1 := by exact_mod_cast MFI.card_ball_le i m
  calc
    _ ≤ 8*1*c*(2*(m:ℝ)+1)*(Real.exp (-b)^(n-m)/(1-Real.exp (-b))) := by
      gcongr
      exact WeakLink.norm_lbit_le_one V i a
    _ = _ := by ring

/-- The terminal rotation preserves a polynomial prefactor law under the
same hull probabilities as the incoming scale. The old allowance is
needed at the sites of the rotated spin's support. -/
private theorem repair_law_of_prices (b c₀ : ℝ) (hb : 0 < b)
    {A C κ D E : ℝ} (hk : 0 < κ)
    (boxes : ∀ m : ℕ, (2*(m:ℝ)+1)*(2*quasiWeight κ (8*m))*
      Real.exp (-A*(1+Real.log (1+(m:ℝ))^2)) ≤ D)
    (pull : ∀ m n : ℕ, 8*m ≤ n → quasiWeight κ n *
      ((2*(m:ℝ)+1)*Real.exp (-b)^(n-m)) ≤ E) :
    ∃ K > (0:ℝ), ∀ {P : DisorderLaw} {L : ℕ} (U : Disorder → Frame L)
      (H : ImbrieModel.Disorder → Hulls L) (V : ImbrieModel.Disorder → Frame L),
      (∀ᵐ ω ∂law P, ∀ i a r, ClearAt (H ω) i r → tail (U ω) i a r ≤ c₀*Real.exp (-b*r)) →
      (∀ j m, law P {ω | ∃ I ∈ H ω, NearHull j I ∧ m ≤ I.card} ≤
        ENNReal.ofReal (C * Real.exp (-A * (1 + Real.log (1 + (m : ℝ))^2)))) →
      (∀ᵐ ω ∂law P, RepairLocal (H ω) (V ω)) → ∀ (i : Fin L) (M : ℝ), 0 < M →
      law P {ω | ∃ a r, M < quasiWeight κ r * tail (V ω * U ω) i a r} ≤
        ENNReal.ofReal (K*M^(-(1:ℝ))) := by
  let c := max 0 c₀
  have hc : 0 ≤ c := le_max_left ..
  let H₀ := max 0 C
  have hh : 0 ≤ H₀ := le_max_left ..
  let fee := 8*c/(1-Real.exp (-b))
  have hp : 0 < 1-Real.exp (-b) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb))
  have hf : 0 ≤ fee := div_nonneg (mul_nonneg (by norm_num) hc) hp.le
  let K := max 2 (max (fee*E) (H₀*D))
  have k2 : 2 ≤ K := le_max_left ..
  have kE : fee*E ≤ K := (le_max_left ..).trans (le_max_right ..)
  have kD : H₀*D ≤ K := (le_max_right ..).trans (le_max_right ..)
  refine ⟨K,by linarith,?_⟩
  intro P L U H V old hull_law vr i M pos
  rw [Real.rpow_neg_one, ← div_eq_mul_inv]
  by_cases low : M ≤ K
  · apply prob_le_one.trans
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ pos).mpr (by simpa using low))
  by_cases existsSize : ∃ j : ℕ, M < 2*quasiWeight κ (8*j)
  · let N := Nat.find existsSize
    have first : M < 2*quasiWeight κ (8*N) := Nat.find_spec existsSize
    have nz : N ≠ 0 := by
      intro z
      simp only [z,mul_zero,quasiWeight_zero,mul_one] at first
      exact low (first.le.trans k2)
    let m := N-1
    have next : m+1=N := by dsimp [m]; omega
    have prior : 2*quasiWeight κ (8*m) ≤ M := le_of_not_gt
      (Nat.find_min existsSize (show m < N by omega))
    apply (measure_mono_ae (t := {ω | nearbyLarge (H ω) i N}) ?_).trans
      ((law_nearbyLarge H _ hull_law i N).trans ?_)
    · filter_upwards [old, vr] with ω exterior loc
      rintro ⟨a,r,hit⟩
      by_contra good
      by_cases short : r ≤ 8*m
      · exact hit.not_ge ((mul_le_mul (quasiWeight_mono_radius hk.le short)
          (WeakLink.tail_le_two ..) (norm_nonneg _) (quasiWeight_pos ..).le).trans
          (by simpa [mul_comm] using prior))
      · have est := repair_pull hb hc loc (fun j u d cl => (exterior j u d cl).trans
            (by dsimp [c]; exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le))
            i a m r (by omega) (next ▸ good)
        have bound : quasiWeight κ r * tail (V ω*U ω) i a r ≤ fee*E := calc
          _ ≤ quasiWeight κ r * (fee*((2*(m:ℝ)+1)*Real.exp (-b)^(r-m))) :=
            mul_le_mul_of_nonneg_left est (quasiWeight_pos ..).le
          _ = fee*(quasiWeight κ r*((2*(m:ℝ)+1)*Real.exp (-b)^(r-m))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (pull m r (by omega)) hf
        exact low (hit.le.trans (bound.trans kE))
    · let e := Real.exp (-A*(1+Real.log (1+(N:ℝ))^2))
      have en : 0 ≤ e := (Real.exp_pos _).le
      have hull : ENNReal.ofReal (C*e) ≤ ENNReal.ofReal (H₀*e) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right (le_max_right ..) en
      apply (mul_le_mul_right hull _).trans
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      apply (le_div_iff₀ pos).mpr
      push_cast
      calc
        _ ≤ (2*(N:ℝ)+1)*(H₀*e)*(2*quasiWeight κ (8*N)) :=
          mul_le_mul_of_nonneg_left first.le (by positivity)
        _ = H₀*((2*(N:ℝ)+1)*(2*quasiWeight κ (8*N))*e) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (boxes N) hh).trans kD
  · apply (measure_mono (t := ∅) ?_).trans (by simp)
    rintro ω ⟨a,r,hit⟩
    exact existsSize ⟨r,hit.trans_le (by
      rw [mul_comm (2:ℝ)]
      exact mul_le_mul (quasiWeight_mono_radius hk.le (by omega)) (WeakLink.tail_le_two ..)
        (norm_nonneg _) (quasiWeight_pos ..).le)⟩

/-- A frame with an exponential exterior bound can be followed by a terminal
repair inside the priced hulls. The bound is uniform over all volumes and
origins whether the incoming frame is supplied directly or by a scale class. -/
theorem terminal_repair_frame_law_for_frames (b c₀ : ℝ) (hb : 0 < b) (A C : ℝ) (hA : 0 < A) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧ ∀ {P : DisorderLaw} {L : ℕ} (U : Disorder → Frame L)
      (H : ImbrieModel.Disorder → Hulls L) (V : ImbrieModel.Disorder → Frame L),
      (∀ᵐ ω ∂law P, ∀ i a r, ClearAt (H ω) i r → tail (U ω) i a r ≤ c₀*Real.exp (-b*r)) →
      (∀ j m, law P {ω | ∃ I ∈ H ω, NearHull j I ∧ m ≤ I.card} ≤
        ENNReal.ofReal (C * Real.exp (-A * (1 + Real.log (1 + (m : ℝ))^2)))) →
      (∀ᵐ ω ∂law P, RepairLocal (H ω) (V ω)) → ∀ (i : Fin L) (M : ℝ), 0 < M →
      law P {ω | ∃ a r, M < quasiWeight κ r * tail (V ω * U ω) i a r} ≤
        ENNReal.ofReal (K*M^(-(1:ℝ))) := by
  obtain ⟨κ,D,hκ,_,hull⟩ := terminal_hull_profile hA
  obtain ⟨E,_,pull⟩ := terminal_pull_profile hb hκ.le
  obtain ⟨K,hK,law⟩ := repair_law_of_prices b c₀ hb (C := C) hκ hull pull
  exact ⟨κ,K,hκ,hK,law⟩

/-- Terminal collars may be larger than the incoming paid hulls. The
terminal hull law pays for the new window sizes and their nearby anchors,
while the incoming exterior estimate still controls the pullback. -/
theorem terminal_repair_frame_law_of_enlargement {t : ℝ} (p : Prices t) (ht : 0 < t)
    (A C : ℝ) (hA : 0 < A) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧ ∀ {P γ o L k} (x : ScaleClass P γ t p o L k)
      (H : ImbrieModel.Disorder → Hulls L) (V : ImbrieModel.Disorder → Frame L),
      (∀ᵐ ω ∂law P, ∀ I ∈ x.paid ω, ∃ J ∈ H ω, I ⊆ J) →
      (∀ j m, law P {ω | ∃ I ∈ H ω, NearHull j I ∧ m ≤ I.card} ≤
        ENNReal.ofReal (C * Real.exp (-A * (1 + Real.log (1 + (m : ℝ))^2)))) →
      (∀ᵐ ω ∂law P, RepairLocal (H ω) (V ω)) →
      ∀ (i : Fin L) (M : ℝ), 0 < M →
        law P {ω | ∃ a r, M < quasiWeight κ r * tail (V ω * x.U ω) i a r} ≤
          ENNReal.ofReal (K*M^(-(1:ℝ))) := by
  obtain ⟨κ,K,hκ,hK,law⟩ := terminal_repair_frame_law_for_frames (p.exteriorRate*t) p.exteriorFactor
    (mul_pos p.exteriorRate_pos ht) A C hA
  refine ⟨κ,K,hκ,hK,?_⟩
  intro P γ o L k x H V covers hull_law localV
  apply law x.U H V _ hull_law localV
  filter_upwards [x.exterior,covers] with ω ext cover
  intro j u d clear
  simpa only [neg_mul] using ext j u d (clearAt_of_hull_cover cover clear)

theorem terminal_repair_frame_law {t : ℝ} (p : Prices t) (ht : 0 < t) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧ ∀ {P γ o L k} (x : ScaleClass P γ t p o L k)
      (V : ImbrieModel.Disorder → Frame L), (∀ᵐ ω ∂law P, RepairLocal (x.paid ω) (V ω)) →
      ∀ (i : Fin L) (M : ℝ), 0 < M →
      law P {ω | ∃ a r, M < quasiWeight κ r * tail (V ω * x.U ω) i a r} ≤
        ENNReal.ofReal (K*M^(-(1:ℝ))) := by
  obtain ⟨κ,K,hκ,hK,tails⟩ := terminal_repair_frame_law_of_enlargement p ht
    (p.hullRate * t) p.hullFactor (mul_pos p.hullRate_pos ht)
  refine ⟨κ,K,hκ,hK,?_⟩
  intro P γ o L k x V loc
  exact tails x x.paid V (.of_forall fun _ I hi => ⟨I, hi, le_rfl⟩)
    (fun j m => by simpa only [hullPrice, neg_mul] using x.hull_law j m) loc

end ImbrieModel.Multiscale
