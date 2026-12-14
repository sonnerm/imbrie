import imbrie.ext.bounded_mbl.OrbitalGapLaw
import imbrie.ext.bounded_mbl.OrbitalFlipLaw
import imbrie.ext.bounded_mbl.OrbitalFlipSize
import imbrie.ext.bounded_rg.GenerationBudget

/-! # A Jacobi visit to the physical XXZ Hamiltonian in its free orbital frame -/

open BoundedRG MBL Matrix Anderson MeasureTheory MBL.Imbrie MBL.LightCone BoundedRG.Jacobi
open scoped ENNReal Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.FreeRotation
variable {n : ℕ}

private theorem real_product {L : ℕ} {A B : Op L} (ha : realEntries A) (hb : realEntries B) :
    realEntries (A*B) := by
  unfold realEntries at ha hb
  intro s t
  simp [Matrix.mul_apply,Complex.im_sum,Complex.mul_im,ha,hb]

def orbitalStart (J Δ : ℝ) (ω : Disorder) (L : ℕ) : SweepState (BoundedMBL.hamiltonian J Δ L ω) where
  frame := spinDressing L (fun k => -J⁻¹*ω k)
  realH := by
    let U := spinDressing L (fun k => -J⁻¹*ω k)
    have adj : realEntries (star (U:Op L)) := by
      intro s t
      rw [show star (U:Op L) = star (dressing (fun j : Fin L => -J⁻¹*ω j.val):Op L) from rfl,dressing_adjoint_apply]
      rfl
    have realU : realEntries (U:Op L) := by
      intro s t
      have h := adj t s
      simpa [Matrix.star_apply,Complex.star_def] using h
    exact real_product (real_product realU (chain_real J Δ ω)) adj

def maskSites {L : ℕ} (m : Mask L) := Finset.univ.filter fun x => m.bits x=1

def firstVisit (J Δ g : ℝ) (ω : Disorder) (m : Mask (n+1)) :=
  SweepState.visit (H := BoundedMBL.hamiltonian J Δ (n+1) ω) (chainHam_isHermitian J Δ (n+1) ω) g m (orbitalStart J Δ ω (n+1))

/-- Failure cost for a fixed mask with k flipped orbitals, including its
possible orientations and arbitrary spectator configurations. -/
def maskCost (J Δ : ℝ) (k : ℕ) (ε t : ℝ) : ℝ≥0∞ :=
  2^k * ENNReal.ofReal ((4*(k:ℝ)+1)*((ε+t)/2)+(k:ℝ)*orbitalDrift J Δ/t)

theorem orbital_mask_window (J Δ : ℝ) (hJ : J≠0) (small : spinRate J≤1/4)
    (m : Mask (n+1)) (c ε t : ℝ) (he : 0≤ε) (ht : 0<t) :
    law {ω | ∃ s, |pivotGap (orbitalStart J Δ ω (n+1)).matrix s (m.swap s)-c|≤ε} ≤
      maskCost J Δ (maskSites m).card ε t := by
  classical
  let S := maskSites m
  let a (p : S → Fin 2) (i : Fin (n+1)) := if hi : i∈S then 2*spinSign (p ⟨i,hi⟩) else 0
  let E (p : S → Fin 2) := {ω : Disorder | ∃ s u : Config (n+1), (∀ k,k∉S → s k=u k) ∧
      (∀ k,spinSign (s k)-spinSign (u k)=a p k) ∧ |orbitalEnergyAt J Δ ω s-orbitalEnergyAt J Δ ω u-c|≤ε}
  have pivot (p : S → Fin 2) : |a p m.anchor|=2 := by
    have mem : m.anchor∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,m.flipped⟩
    rw [show a p m.anchor=2*spinSign (p ⟨_,mem⟩) from dite_eq_left mem]
    generalize p ⟨m.anchor,mem⟩=v
    fin_cases v <;> norm_num [spinSign]
  have cover : {ω | ∃ s, |pivotGap (orbitalStart J Δ ω (n+1)).matrix s (m.swap s)-c|≤ε} ⊆ ⋃ p,E p := by
    rintro ω ⟨s,h⟩
    refine Set.mem_iUnion.mpr ⟨fun i => s i, s,m.swap s,?_,?_,h⟩
    · intro k hk
      have zero : m.bits k=0 := by
        have : m.bits k≠1 := fun eq => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩)
        omega
      change s k=s k+m.bits k
      simp [zero]
    · intro k
      change spinSign (s k)-spinSign (s k+m.bits k)=a (fun i => s i.val) k
      by_cases hm : k∈S
      · have one := (Finset.mem_filter.mp hm).2
        simp only [a,dite_eq_left hm,one]
        generalize s k=v
        fin_cases v <;> norm_num [spinSign]
      · have zero : m.bits k=0 := by
          have : m.bits k≠1 := fun eq => hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩)
          omega
        simp [a,hm,zero]
  refine (measure_mono cover).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  have each (p : S → Fin 2) := spectator_gap_window J Δ hJ small S (a p) m.anchor (pivot p) c ε t he ht
  simpa [maskCost,S,Fintype.card_fun] using Finset.sum_le_sum (s := Finset.univ) (fun p _ => each p)

/-- One common physical unitary removes every entry of the chosen mask
outside a single sample event of volume-independent cost. -/
theorem firstVisit_residual_law (J Δ : ℝ) (hJ : J≠0) (small : spinRate J≤1/4)
    (m : Mask (n+1)) {g t : ℝ} (hg : 0<g) (ht : 0<t) :
    law {ω | ∃ s,(firstVisit J Δ g ω m).matrix s (m.swap s)≠0} ≤
      maskCost J Δ (maskSites m).card g t := by
  refine (measure_mono ?_).trans (orbital_mask_window J Δ hJ small m 0 g t hg.le ht)
  rintro ω ⟨s,nz⟩
  refine ⟨s,?_⟩
  let S := orbitalStart J Δ ω (n+1)
  have h := generation_residual m hg S.matrix (isHermitian_inEigenbasis (U := S.frame) (chainHam_isHermitian ..)) S.realH s
  have phys : (BoundedMBL.hamiltonian J Δ (n+1) ω).IsHermitian := chainHam_isHermitian ..
  have ent := congrArg (fun A : Op (n+1) => A s (m.swap s)) (SweepState.visit_matrix phys g m S)
  rw [sub_zero]
  exact (lt_of_not_ge fun hd => nz (ent.trans (h.1 hd))).le

private theorem flipped_bit (m : Mask (n+1)) (k : Fin (n+1)) (h : m.bits k=1)
    (v : Config (n+1)) : v k ≠ m.swap v k := by
  change v k ≠ v k + m.bits k
  rw [h]
  generalize v k=b
  fin_cases b <;> decide

private theorem next_window_of_amplitudes (J Δ : ℝ) (hJ : J≠0) (small : spinRate J≤1/4)
    (m m' : Mask (n+1)) (g u c ε t B : ℝ) (hg : 0<g) (hu : 0<u) (he : 0≤ε) (ht : 0<t)
    (M : Disorder → ℝ) (mi : Integrable M law) (nn : ∀ ω, 0≤M ω) (mean : (∫ ω,M ω ∂law)≤B)
    (src : ∀ ω v, |((orbitalStart J Δ ω (n+1)).matrix v (m.swap v)).re|≤M ω) :
    law {ω | ∃ s,|pivotGap (firstVisit J Δ g ω m).matrix s (m'.swap s)-c|≤ε} ≤
      maskCost J Δ (maskSites m').card (ε+6*u^2/g) t + ENNReal.ofReal (B/u) := by
  have mark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ nn) mi u
  have bad : law {ω | u≤M ω} ≤ ENNReal.ofReal (B/u) := by
    rw [← ofReal_measureReal (μ := law)]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hu).mpr (by linarith only [mark.trans mean]))
  have cover : {ω | ∃ s,|pivotGap (firstVisit J Δ g ω m).matrix s (m'.swap s)-c|≤ε} ⊆
      {ω | ∃ s,|pivotGap (orbitalStart J Δ ω (n+1)).matrix s (m'.swap s)-c|≤ε+6*u^2/g} ∪ {ω | u≤M ω} := by
    rintro ω ⟨s,hs⟩
    by_cases high : u≤M ω
    · exact Or.inr high
    left
    refine ⟨s,?_⟩
    let S := orbitalStart J Δ ω (n+1)
    have amp (v : Config (n+1)) : |(S.matrix v (m.swap v)).re| ≤ u :=
      (src ω v).trans (le_of_not_ge high)
    have move (v : Config (n+1)) :
        |((firstVisit J Δ g ω m).matrix v v).re-(S.matrix v v).re| ≤ 3*u^2/g := by
      refine (SweepState.diagonal_change (chainHam_isHermitian ..) hg m S v).trans ?_
      calc
        _ ≤ 3*(u/g)*u := by gcongr <;> exact amp v
        _ = _ := by ring
    have a := abs_le.mp (move s)
    have b := abs_le.mp (move (m'.swap s))
    dsimp only [S] at a b
    change |(_-_)-c|≤_ at hs ⊢
    rw [abs_le] at hs ⊢
    simp only [div_eq_mul_inv] at a b ⊢
    constructor <;> linarith only [a.1,a.2,b.1,b.2,hs.1,hs.2]
  exact (measure_mono cover).trans ((measure_union_le ..).trans (add_le_add
    (orbital_mask_window J Δ hJ small m' c _ t (by positivity) ht) bad))

/-- After an actual visit on mask m, test any mask m' in the new physical
frame. u bounds its predecessor's amplitude. The only extra probability
cost decays with the separation of two flipped labels of m. -/
theorem next_mask_window (J Δ : ℝ) (hJ : J≠0) (small : spinRate J≤1/4)
    {ρ : ℝ} (lo : 1/2≤ρ) (hi : ρ<1) (disorder : spinRate J≤ρ^4)
    (m m' : Mask (n+1)) (x y : Fin (n+1)) (hx : m.bits x=1) (hy : m.bits y=1)
    (r : ℕ) (far : 2*r+1 < Nat.dist x.val y.val)
    (g u c ε t : ℝ) (hg : 0<g) (hu : 0<u) (he : 0≤ε) (ht : 0<t) :
    law {ω | ∃ s,|pivotGap (firstVisit J Δ g ω m).matrix s (m'.swap s)-c|≤ε} ≤
      maskCost J Δ (maskSites m').card (ε+6*u^2/g) t +
      ENNReal.ofReal ((64*|Δ| * Real.sqrt (spinPrefactor J 0)*(1-ρ^4)⁻¹*(1-ρ)⁻¹*ρ^r)/u) := by
  obtain ⟨M,_,mi,dom,mean⟩ := free_frame_two_flip_law J Δ hJ lo hi disorder x y r far
  apply next_window_of_amplitudes J Δ hJ small m m' g u c ε t _ hg hu he ht M mi
    (fun ω => (norm_nonneg _).trans (dom ω)) mean
  intro ω v
  refine (Complex.abs_re_le_norm _).trans ?_
  have ent := entry_le_norm (flipPart x (flipPart y (orbitalStart J Δ ω (n+1)).matrix)) v (m.swap v)
  simp only [flipPart_apply,ite_eq_right (flipped_bit m x hx v),ite_eq_right (flipped_bit m y hy v)] at ent
  exact ent.trans (dom ω)

/-- After any prescribed first mask, the next window has a volume-independent
cost that tends to zero with the hopping at suitable resolutions. -/
theorem next_mask_window_uniform (J Δ : ℝ) (hJ : J≠0) (small : spinRate J≤1/4)
    (m m' : Mask (n+1)) (g u c ε t : ℝ) (hg : 0<g) (hu : 0<u) (he : 0≤ε) (ht : 0<t) :
    law {ω | ∃ s,|pivotGap (firstVisit J Δ g ω m).matrix s (m'.swap s)-c|≤ε} ≤
      maskCost J Δ (maskSites m').card (ε+6*u^2/g) t + ENNReal.ofReal (flipScale J Δ/u) := by
  obtain ⟨M,_,mi,dom,mean⟩ := free_frame_single_flip_law J Δ hJ small m.anchor
  apply next_window_of_amplitudes J Δ hJ small m m' g u c ε t _ hg hu he ht M mi
    (fun ω => (norm_nonneg _).trans (dom ω)) mean
  intro ω v
  refine (Complex.abs_re_le_norm _).trans ?_
  have ent := entry_le_norm (flipPart m.anchor (orbitalStart J Δ ω (n+1)).matrix) v (m.swap v)
  simp only [flipPart_apply,ite_eq_right (flipped_bit m m.anchor m.flipped v)] at ent
  exact ent.trans (dom ω)

def secondVisit (J Δ g₁ g₂ : ℝ) (ω : Disorder) (m m' : Mask (n+1)) :=
  SweepState.visit (H := BoundedMBL.hamiltonian J Δ (n+1) ω) (chainHam_isHermitian ..)
    g₂ m' (firstVisit J Δ g₁ ω m)

/-- Failure to remove the second prescribed mask in the twice-rotated physical frame. -/
theorem secondVisit_residual_law (J Δ : ℝ) (hJ : J≠0) (small : spinRate J≤1/4)
    (m m' : Mask (n+1)) (g₁ g₂ u t : ℝ) (hg₁ : 0<g₁) (hg₂ : 0<g₂) (hu : 0<u) (ht : 0<t) :
    law {ω | ∃ s,(secondVisit J Δ g₁ g₂ ω m m').matrix s (m'.swap s)≠0} ≤
      maskCost J Δ (maskSites m').card (g₂+6*u^2/g₁) t + ENNReal.ofReal (flipScale J Δ/u) := by
  refine (measure_mono ?_).trans (next_mask_window_uniform J Δ hJ small m m' g₁ u 0 g₂ t hg₁ hu hg₂.le ht)
  rintro ω ⟨s,nz⟩
  refine ⟨s,?_⟩
  let P := firstVisit J Δ g₁ ω m
  have phys : (BoundedMBL.hamiltonian J Δ (n+1) ω).IsHermitian := chainHam_isHermitian ..
  have h := generation_residual m' hg₂ P.matrix (isHermitian_inEigenbasis (U := P.frame) phys) P.realH s
  have ent := congrArg (fun A : Op (n+1) => A s (m'.swap s)) (SweepState.visit_matrix phys g₂ m' P)
  rw [sub_zero]
  exact (lt_of_not_ge fun hd => nz (ent.trans (h.1 hd))).le

/-- Once a prescribed mask vanishes in every row, every further rotation
of this same mask has zero angle, at every choice of cutoff. -/
private theorem revisit_fixed {L : ℕ} {H : Op L} (hh : H.IsHermitian) (m : Mask L)
    (S : SweepState H) (zero : ∀ s, S.matrix s (m.swap s)=0) (g : ℝ) :
    SweepState.visit hh g m S = S := by
  have rot : generationRotation m g S.matrix (isHermitian_inEigenbasis hh) = 1 := by
    apply Subtype.ext
    ext s t
    by_cases h : s=t <;>
      simp [generationRotation,pairRows,generationAngle,planeAngle,zero,h,eq_comm]
  cases S
  simp_all [SweepState.visit]

private theorem repeat_fixed {L : ℕ} {H : Op L} (hh : H.IsHermitian) (m : Mask L)
    (S : SweepState H) (zero : ∀ s, S.matrix s (m.swap s)=0) (g : ℝ) (j : ℕ) :
    SweepState.sweep hh g (List.replicate j m) S = S := by
  induction j with
  | zero => rfl
  | succ j ih => simpa only [List.replicate_succ,SweepState.sweep,revisit_fixed hh m S zero g] using ih

private theorem physical_hermitian (J Δ : ℝ) (L : ℕ) (ω : Disorder) :
    (BoundedMBL.hamiltonian J Δ L ω).IsHermitian := chainHam_isHermitian ..

/-- One event covers every number of consecutive revisits and every revisit
cutoff before testing another mask. Its cost counts the first failure once. -/
theorem window_after_revisits (J Δ : ℝ) (hJ : J≠0) (small : spinRate J≤1/4)
    (m m' : Mask (n+1)) (g u c ε t : ℝ) (hg : 0<g) (hu : 0<u) (he : 0≤ε) (ht : 0<t) :
    law {ω | ∃ (j : ℕ) (g' : ℝ) (s : Config (n+1)),
      let T := SweepState.sweep (H := BoundedMBL.hamiltonian J Δ (n+1) ω) (physical_hermitian J Δ (n+1) ω) g' (List.replicate j m) (firstVisit J Δ g ω m)
      |pivotGap T.matrix s (m'.swap s)-c|≤ε} ≤
      maskCost J Δ (maskSites m).card g t +
      (maskCost J Δ (maskSites m').card (ε+6*u^2/g) t + ENNReal.ofReal (flipScale J Δ/u)) := by
  let E := {ω | ∃ s, (firstVisit J Δ g ω m).matrix s (m.swap s)≠0}
  let F := {ω | ∃ s, |pivotGap (firstVisit J Δ g ω m).matrix s (m'.swap s)-c|≤ε}
  apply (measure_mono (t := E ∪ F) ?_).trans
    ((measure_union_le ..).trans (add_le_add (firstVisit_residual_law J Δ hJ small m hg ht)
      (next_mask_window_uniform J Δ hJ small m m' g u c ε t hg hu he ht)))
  rintro ω ⟨j,g',s,hs⟩
  by_cases bad : ω∈E
  · exact Or.inl bad
  · have zero v : (firstVisit J Δ g ω m).matrix v (m.swap v)=0 := by_contra fun nz => bad ⟨v,nz⟩
    change |pivotGap (SweepState.sweep (H := BoundedMBL.hamiltonian J Δ (n+1) ω) (physical_hermitian J Δ (n+1) ω) g'
      (List.replicate j m) (firstVisit J Δ g ω m)).matrix s (m'.swap s)-c|≤ε at hs
    rw [repeat_fixed _ m _ zero g' j] at hs
    exact Or.inr ⟨s,hs⟩

end BoundedMBL.FreeRotation
