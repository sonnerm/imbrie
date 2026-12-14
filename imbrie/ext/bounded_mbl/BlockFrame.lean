import imbrie.ext.bounded_mbl.FrameProduct
import imbrie.ext.bounded_mbl.IslandLaw

/-! # Products of small interval rotations and exact rotations inside islands -/

open MBL Matrix NormedSpace MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL

variable {L : ℕ}

/-- Conjugation by this frame preserves the support of operators on unions of
complete blocks. The exact island diagonalizers satisfy this property. -/
def PreservesBlocks (c : Composition L) (U : unitaryGroup (Config L) ℂ) :=
  ∀ S, BlockClosed c S → ∀ X, MFI.SupportedOn S X → MFI.SupportedOn S (inEigenbasis U X)

/-- Merging blocks preserves the property of being a union of old blocks. -/
theorem BlockClosed.of_coarsening {c d : Composition L} {S : Finset (Fin L)}
    (hs : BlockClosed d S) (merge : ∀ i j,c.index i=c.index j → d.index i=d.index j) :
    BlockClosed c S := by
  intro b
  by_cases meet : Disjoint (HeavyTail.blockSites c b) S
  · exact Or.inr meet
  obtain ⟨i,hi,si⟩ := Finset.not_disjoint_iff.mp meet
  have self : i ∈ HeavyTail.blockSites d (d.index i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have inside := (hs (d.index i)).resolve_right (fun dis => Finset.disjoint_left.mp dis self si)
  refine Or.inl fun j hj => inside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩)
  exact merge j i ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hi).2.symm)

private theorem preservesBlocks_prefix (c : ℕ → Composition L) (B : ℕ → unitaryGroup (Config L) ℂ)
    (pres : ∀ j,PreservesBlocks (c j) (B j))
    (merge : ∀ n i j,(c n).index i=(c n).index j → (c (n+1)).index i=(c (n+1)).index j)
    (n : ℕ) : PreservesBlocks (c n) (frameProduct B n) := by
  induction n with
  | zero => intro S _ X hx; simpa [frameProduct,inEigenbasis] using hx
  | succ n ih =>
    intro S closed X hx
    have old := closed.of_coarsening (merge n)
    have h := pres n S old _ (ih S old X hx)
    simpa only [frameProduct,inEigenbasis,Submonoid.coe_mul,star_mul,mul_assoc] using h

theorem PreservesBlocks.inverse {c : Composition L} {U : unitaryGroup (Config L) ℂ}
    (hu : PreservesBlocks c U) : PreservesBlocks c U⁻¹ := by
  intro S closed X hx k hk P
  let f := Unitary.conjStarAlgAut ℂ (Op L) U
  let T := HeavyTail.blockSites c (c.index k)
  have mem : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have hs : MFI.SupportedOn T (siteOp k P) := by
    intro j hj Q
    apply Anderson.siteOp_commute _ Q P
    rintro rfl
    exact hj mem
  have dis : Disjoint T S := (closed (c.index k)).resolve_left (fun inside => hk (inside mem))
  have h := (commute_supported_disjoint (hu T (block_closed c _) _ hs) hx dis).map f.symm.toRingEquiv.toRingHom
  change Commute (f.symm (f (siteOp k P))) (f.symm X) at h
  rw [f.symm_apply_apply] at h
  change Commute _ (star (U : Op L)*X*star (star (U : Op L)))
  rw [star_star]
  exact h

/-- Pull a labeled interaction through the inverse frame on its original
supports. Dead labels impose no block-closure condition. -/
def pullInteraction {ι : Type} (A : Interaction L ι) (c : Composition L)
    (U : unitaryGroup (Config L) ℂ) (pres : PreservesBlocks c U)
    (closed : ∀ x, A.term x≠0 → BlockClosed c (A.region x)) : Interaction L ι where
  region := A.region
  term x := inEigenbasis U⁻¹ (A.term x)
  supported x := by
    by_cases h : A.term x=0
    · simp [h,inEigenbasis,MFI.SupportedOn,Commute.zero_right]
    · exact pres.inverse _ (closed x h) _ (A.supported x)

private theorem product_factor (B S : ℕ → unitaryGroup (Config L) ℂ) (n : ℕ) :
    frameProduct (fun j => B j*S j) n = frameProduct B n *
      frameProduct (fun j => (frameProduct B j)⁻¹*S j*frameProduct B j) n := by
  induction n with
  | zero => simp [frameProduct]
  | succ n ih =>
    simp only [frameProduct] at ⊢
    rw [ih]
    group

set_option maxHeartbeats 800000 in
/-- Exact rotations inside successively coarser partitions can be interleaved at arbitrary
strength. The perturbative generators are measured on block-closed interval
supports. The initial observable is measured on a ball covering its blocks. -/
theorem blockFrame_expansion {κ : ℕ → Type} [∀ j,Fintype (κ j)] (c : ℕ → Composition L)
    (B S : ℕ → unitaryGroup (Config L) ℂ) (pres : ∀ j,PreservesBlocks (c j) (B j))
    (merge : ∀ n i j,(c n).index i=(c n).index j → (c (n+1)).index i=(c (n+1)).index j)
    (A : (j : ℕ) → Interaction L (κ j)) (closed : ∀ j x, BlockClosed (c j) ((A j).region x))
    (a : ℕ → ℝ) (n : ℕ) {μ ν : ℝ} (room : 2*(∑ j ∈ Finset.range n,a j)+ν ≤ μ) (hν : 0 ≤ ν)
    (ints : ∀ j < n,(A j).Intervals) (ha : ∀ j < n,0 ≤ a j)
    (bounds : ∀ j < n,(A j).Bounded μ (a j))
    (frame : ∀ j < n,(S j : Op L)=exp (A j).total)
    (skew : ∀ j < n,star (A j).total = -(A j).total)
    {T : Finset (Fin L)} (hT : BlockClosed (c n) T) (i : Fin L) (w : ℕ) (inside : T ⊆ ball i w)
    {X : Op L} (hx : MFI.SupportedOn T X) :
    let U := frameProduct (fun j => B j*S j) n
    Interaction.ObservableExpansion i ν (Real.exp (μ*(ball i w).card)*‖X‖)
      (star (U : Op L)*X*(U : Op L)) := by
  let V := frameProduct B
  let W j := (V j)⁻¹*S j*V j
  have keep j : PreservesBlocks (c j) (V j) := preservesBlocks_prefix c B pres merge j
  let G j := pullInteraction (A j) (c j) (V j) (keep j) (fun x _ => closed j x)
  have total j : (G j).total=inEigenbasis (V j)⁻¹ (A j).total := by
    simp [G,pullInteraction,Interaction.total,inEigenbasis,Finset.mul_sum,Finset.sum_mul]
  have gi j (hj : j < n) : (G j).Intervals := by
    intro x nz
    exact ints j hj x (fun h => nz (by simp [G,pullInteraction,h,inEigenbasis]))
  have gb j (hj : j < n) : (G j).Bounded μ (a j) := by
    simpa only [Interaction.Bounded,Interaction.weight,G,pullInteraction,norm_inEigenbasis] using bounds j hj
  have gs j (hj : j < n) : star (G j).total = -(G j).total := by
    rw [total]
    simp only [inEigenbasis,star_mul,star_star,skew j hj,neg_mul,mul_neg,mul_assoc]
  have fr j (hj : j < n) : (W j : Op L)=exp (G j).total := by
    let Q := (V j)⁻¹
    have inv : (Q : Op L)⁻¹ = star (Q : Op L) := Matrix.inv_eq_right_inv (Unitary.coe_mul_star_self Q)
    have e := Matrix.exp_conj (Q : Op L) (A j).total (Unitary.toUnits Q).isUnit
    rw [inv] at e
    rw [total]
    change (Q : Op L)*(S j : Op L)*(V j : Op L)=exp (inEigenbasis Q (A j).total)
    rw [frame j hj]
    have qs : star (Q : Op L) = (V j : Op L) := star_star _
    simpa only [inEigenbasis,qs] using e.symm
  let Y := inEigenbasis (V n)⁻¹ X
  have hy : MFI.SupportedOn (ball i w) Y := ((keep n).inverse T hT _ hx).mono inside
  have h := (frameProduct_expansion G W a n (Interaction.observableExpansion_ball i w hy μ)
    gi ha gb fr gs (by linarith only [room,hν])).weaken (show ν ≤ μ-2*(∑ j ∈ Finset.range n,a j) by linarith only [room])
  have yn : ‖Y‖=‖X‖ := norm_inEigenbasis .. 
  rw [yn] at h
  dsimp only
  rw [product_factor]
  have vinv : (((V n)⁻¹ : unitaryGroup (Config L) ℂ) : Op L) = star (V n : Op L) := rfl
  simpa only [Y,inEigenbasis,vinv,star_star,V,W,Submonoid.coe_mul,star_mul,mul_assoc] using h

/-- A spin in a final island of covering radius `w` has exponential tails
with a prefactor depending on that radius, at any finite product depth. -/
theorem blockFrame_lbit_tail {κ : ℕ → Type} [∀ j,Fintype (κ j)] (c : ℕ → Composition L)
    (B S : ℕ → unitaryGroup (Config L) ℂ) (pres : ∀ j,PreservesBlocks (c j) (B j))
    (merge : ∀ n i j,(c n).index i=(c n).index j → (c (n+1)).index i=(c (n+1)).index j)
    (A : (j : ℕ) → Interaction L (κ j)) (closed : ∀ j x, BlockClosed (c j) ((A j).region x))
    (a : ℕ → ℝ) (n : ℕ) {μ ν : ℝ} (room : 2*(∑ j ∈ Finset.range n,a j)+ν ≤ μ) (hν : 0 < ν)
    (ints : ∀ j < n,(A j).Intervals) (ha : ∀ j < n,0 ≤ a j)
    (bounds : ∀ j < n,(A j).Bounded μ (a j))
    (frame : ∀ j < n,(S j : Op L)=exp (A j).total)
    (skew : ∀ j < n,star (A j).total = -(A j).total)
    (i : Fin L) (w : ℕ) (inside : HeavyTail.blockSites (c n) ((c n).index i) ⊆ ball i w)
    (s : Fin 3) (r : ℕ) :
    tail (frameProduct (fun j => B j*S j) n) i s r ≤
      2*Real.exp (μ*(ball i w).card)*Real.exp (-ν*r) := by
  have loc : MFI.SupportedOn (HeavyTail.blockSites (c n) ((c n).index i)) (siteOp i (pauli s)) := by
    intro k hk P
    apply Anderson.siteOp_commute _ P (pauli s)
    rintro rfl
    exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
  have h := blockFrame_expansion c B S pres merge A closed a n room hν.le ints ha bounds frame skew
    (block_closed _ _) i w inside loc
  have t := Interaction.ObservableExpansion.lbit_tail (U := frameProduct (fun j => B j*S j) n) (s := s) h hν r
  refine t.trans ?_
  calc
    _ ≤ 2*Real.exp (-ν*r)*(Real.exp (μ*(ball i w).card)*1) := by gcongr; exact Anderson.norm_siteOp_pauli_le i s
    _ = _ := by ring

end BoundedMBL
