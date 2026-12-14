import imbrie.ext.bounded_mbl.OrbitalHoppingCollar
import imbrie.ext.bounded_rg.FiniteRange

/-! # A strictly local first interacting orbital rotation, including degenerate pairs -/

open MBL Matrix Anderson MeasureTheory MBL.Imbrie MBL.LightCone BoundedRG BoundedRG.Jacobi
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.FreeRotation
variable {L n : ℕ}

def gapCollarCost (J Δ : ℝ) (k r : ℕ) :=
  (k:ℝ)*(32*|Δ|)*((2*(r:ℝ)+4)*(64*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J*(1/2:ℝ)^r))

def hoppingCollarCost (J Δ : ℝ) (r : ℕ) :=
  |Δ| *((2*(r:ℝ)+3)*1024+32)*Real.sqrt (32*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J)*(3/4:ℝ)^r

theorem frozen_hermitian {X : Op L} (hh : X.IsHermitian) (W : Finset (Fin L)) (ref : Config L) :
    (freeze W ref X).IsHermitian := by
  ext s t
  simp only [conjTranspose_apply,freeze_apply]
  by_cases same : ∀ i∉W,s i=t i
  · simp only [ite_eq_left same,ite_eq_left (fun i hi => (same i hi).symm)]
    exact hh.apply _ _
  · have ne : ¬∀ i∉W,t i=s i := fun a => same fun i hi => (a i hi).symm
    simp [same,ne]

private theorem local_pair_repair (m : Mask L) (W : Finset (Fin L)) (inside : insideMask m.bits W)
    (X : Op L) (herm : X.IsHermitian) (realX : realEntries X)
    {d v : ℝ} (v0 : 0≤v)
    (gap : ∀ s, |pivotGap X s (m.swap s)-pivotGap X (splice W s 0) (m.swap (splice W s 0))|≤d)
    (hop : ∀ s, ‖X s (m.swap s)-X (splice W s 0) (m.swap (splice W s 0))‖≤v) :
    ∃ U : unitaryGroup (Config L) ℂ, Paired m.bits U ∧ MFI.SupportedOn W (U:Op L) ∧
      ∀ s, ‖inEigenbasis U X s (m.swap s)‖≤d/2+v := by
  let C := centered m.bits X
  let A := freeze W 0 C
  have cp : Paired m.bits C := centered_paired m.bits X
  have ap : Paired m.bits A := freeze_paired inside cp 0
  have centered_entry (s : Config L) : C s s=((pivotGap X s (m.swap s)/2:ℝ):ℂ) := by
    rw [show C s s=_ from centered_diag m.bits X s]
    have entry (t : Config L) : X t t=((X t t).re:ℂ) := by
      exact Complex.ext rfl (realX t t)
    push_cast
    change (X s s-X (m.swap s) (m.swap s))/2=_
    rw [entry s,entry (m.swap s)]
    simp [pivotGap]
  have err : ‖C-A‖≤d/2+v := by
    apply norm_paired_le (d := m.bits) (fun s t ne => by simp [Matrix.sub_apply,cp _ _ ne,ap _ _ ne]) v0
    · intro s
      simp only [Matrix.sub_apply,A,freeze_apply,implies_true,ite_true,centered_entry,← Complex.ofReal_sub,
        ← sub_div,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact div_le_div_of_nonneg_right (gap s) (by norm_num)
    · intro s ne
      have out (i : Fin L) (hi : i∉W) : s i=(s+m.bits) i := by simp [inside i hi]
      simp only [Matrix.sub_apply,A,freeze_apply,ite_eq_left out,splice_add_mask inside]
      change ‖centered m.bits X s (s+m.bits)-centered m.bits X (splice W s 0) ((splice W s 0)+m.bits)‖≤v
      have moved : splice W s 0 ≠ splice W s 0 + m.bits := Ne.symm (m.moved _)
      rw [centered_off _ _ (Ne.symm ne),centered_off _ _ moved,ite_eq_left rfl,ite_eq_left rfl]
      exact hop s
  have loc : localize W A=A := lift_fixed W _
  obtain ⟨U,up,supported,diag⟩ := local_pair_gate m.bits W inside A (frozen_hermitian (centered_hermitian m.bits X herm) W 0) ap loc
  refine ⟨U,up,supported,?_⟩
  intro s
  have z := diag (Ne.symm (m.moved s))
  have eq := congrArg (fun H : Op L => H s (m.swap s)) (pinch_rotate m.bits U up X)
  have orig : pinch m.bits (inEigenbasis U X) s (m.swap s)=inEigenbasis U X s (m.swap s) := by
    simp [pinch,sectorPinch,pairLabel_eq,Mask.swap]
  change pinch m.bits (inEigenbasis U X) s (m.swap s)=_ at eq
  have corr : inEigenbasis U (C-A) s (m.swap s)=inEigenbasis U X s (m.swap s) := by
    rw [inEigenbasis_sub,Matrix.sub_apply,z,sub_zero,show C=pinch m.bits X-diagonal (pairMean m.bits X) from rfl,
      inEigenbasis_sub,mean_fixed m.bits X U up,Matrix.sub_apply,diagonal_apply_ne _ (Ne.symm (m.moved s)),sub_zero,← eq,orig]
  rw [← corr]
  exact (entry_le_norm ..).trans ((norm_inEigenbasis U (C-A)).le.trans err)

/-- A prescribed orbital mask has a spin unitary supported on its collar.
The surviving pivot norm in every row decays with the collar radius on a
single length-independent hopping interval. No spacing test is required. -/
theorem orbital_collar_gate_law (J Δ : ℝ) (hJ : J≠0) (small : spinRate J≤1/4)
    (m : Mask (n+1)) (r : ℕ) (W : Finset (Fin (n+1)))
    (collar : ∀ x∈maskSites m,ball x (2*r+1) ⊆ W) :
    ∃ E : Disorder → ℝ, Measurable E ∧ Integrable E law ∧
      (∀ ω, ∃ U : unitaryGroup (Config (n+1)) ℂ, Paired m.bits U ∧ MFI.SupportedOn W (U:Op (n+1)) ∧
        ∀ s, ‖inEigenbasis U (orbitalStart J Δ ω (n+1)).matrix s (m.swap s)‖ ≤ E ω) ∧
      (∫ ω,E ω ∂law) ≤ gapCollarCost J Δ (maskSites m).card r/2 + 2*hoppingCollarCost J Δ r := by
  obtain ⟨D,dm,di,_,dg,da⟩ := orbital_gap_spectator_tail J Δ hJ small m r
  obtain ⟨V,vm,vi,localV,va⟩ := local_hopping_law J Δ hJ small m.anchor r
  refine ⟨fun ω => D ω/2+2*V ω,(dm.div_const 2).add (measurable_const.mul vm),
    (di.div_const 2).add (vi.const_mul 2),?_,?_⟩
  · intro ω
    let S := orbitalStart J Δ ω (n+1)
    have herm : S.matrix.IsHermitian := isHermitian_inEigenbasis (U := S.frame) (chainHam_isHermitian ..)
    have inside : insideMask m.bits W := by
      intro i hi
      by_contra nz
      have bit : m.bits i=1 := by omega
      apply hi (collar i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,bit⟩) (by simp [ball]))
    have gap s := dg ω s (splice W s 0) (fun x hx k near => by
      have mem : k∈ball x (2*r+1) := by simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and,Nat.dist] at near ⊢; omega
      simp [splice,collar x hx mem])
    obtain ⟨A,supA,bd⟩ := localV ω
    have anchor : m.anchor∈maskSites m := Finset.mem_filter.mpr ⟨Finset.mem_univ _,m.flipped⟩
    have fixed := freeze_eq_of_supported (supA.mono (collar _ anchor)) (0 : Config (n+1))
    have err (s : Config (n+1)) : ‖S.matrix s (m.swap s)-A s (m.swap s)‖≤V ω := by
      have ne : s m.anchor≠m.swap s m.anchor := by simp [Mask.swap,m.flipped]
      have b := (entry_le_norm (flipPart m.anchor (S.matrix-A)) s (m.swap s)).trans bd
      simpa only [flipPart_apply,ite_eq_right ne,Matrix.sub_apply] using b
    apply local_pair_repair m W inside S.matrix herm S.realH (mul_nonneg (by norm_num) ((norm_nonneg _).trans bd)) gap
    intro s
    have agree : ∀ i∉W,s i=m.swap s i := by intro i hi; simp [Mask.swap,inside i hi]
    have ref := congrArg (fun X : Op (n+1) => X s (m.swap s)) fixed
    change freeze W 0 A s (m.swap s)=A s (m.swap s) at ref
    rw [freeze_apply,ite_eq_left agree,show splice W (m.swap s) 0=m.swap (splice W s 0) from splice_add_mask inside ..] at ref
    have h := norm_sub_le_norm_sub_add_norm_sub (S.matrix s (m.swap s)) (A s (m.swap s))
      (S.matrix (splice W s 0) (m.swap (splice W s 0)))
    have e := err (splice W s 0)
    rw [ref,norm_sub_rev] at e
    linarith only [h,err s,e]
  · rw [integral_add (di.div_const 2) (vi.const_mul 2),integral_div,integral_const_mul]
    exact add_le_add (div_le_div_of_nonneg_right da (by norm_num)) (mul_le_mul_of_nonneg_left va (by norm_num))

end BoundedMBL.FreeRotation
