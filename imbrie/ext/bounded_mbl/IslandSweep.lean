import imbrie.ext.bounded_mbl.IslandLaw

/-! # Approximate integrals at every site after exact island diagonalization -/

open MBL Matrix MBL.Imbrie MBL.LightCone MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL

theorem spread_inverse {L ρ : ℕ} {U : unitaryGroup (Config L) ℂ} {i : Fin L}
    (hu : ∀ k P, MFI.SupportedOn (ball k ρ) (inEigenbasis U (siteOp k P)))
    {X : Op L} {r : ℕ} (hx : MFI.SupportedOn (ball i r) X) :
    MFI.SupportedOn (ball i (r+ρ)) ((Unitary.conjStarAlgAut ℂ (Op L) U).symm X) := by
  let f := Unitary.conjStarAlgAut ℂ (Op L) U
  intro k hk P
  have hd : Disjoint (ball k ρ) (ball i r) := by
    apply disjoint_ball
    simp [ball] at hk
    unfold Nat.dist
    omega
  have hh := (commute_supported_disjoint (hu k P) hx hd).map f.symm.toRingEquiv.toRingHom
  change Commute (f.symm (f (siteOp k P))) (f.symm X) at hh
  rwa [f.symm_apply_apply] at hh

/-- Transport block-supported conserved spins back through a finite-range
sweep and bound their physical commutators by the local remainder. -/
theorem spins_of_local_remainder {L ρ : ℕ} {H K : Op L} {U V : unitaryGroup (Config L) ℂ}
    {E : Fin L → Op L} {B : ℝ} (he : inEigenbasis U H = K+∑ k, E k)
    (hs : ∀ k P, MFI.SupportedOn (ball k ρ) (inEigenbasis U (siteOp k P)))
    (hE : ∀ k, MFI.SupportedOn (ball k ρ) (E k) ∧ ‖E k‖ ≤ B)
    (hd : (inEigenbasis V K).IsDiag) (i : Fin L) (r : ℕ) {Y : Finset (Fin L)}
    (hV : ∀ a, MFI.SupportedOn Y (lbit V i a)) (hblock : Y ⊆ ball i r) :
    (∀ a, MFI.SupportedOn (ball i (r+ρ)) (lbit (V*U) i a)) ∧
      ‖H*lbit (V*U) i 2-lbit (V*U) i 2*H‖ ≤ 2*((2*(r+ρ)+1 : ℕ) : ℝ)*B := by
  let f := Unitary.conjStarAlgAut ℂ (Op L) U
  have spin (i : Fin L) (a : Fin 3) : lbit (V*U) i a = f.symm (lbit V i a) := by
    change star ((V*U : unitaryGroup (Config L) ℂ) : Op L) * _ * _ =
      star (U : Op L) * lbit V i a * (U : Op L)
    simp only [lbit,Submonoid.coe_mul,star_mul,Matrix.mul_assoc]
  refine ⟨fun a => (spin i a) ▸ spread_inverse hs ((hV a).mono hblock),?_⟩
  let Z := lbit V i 2
  have hZ : inEigenbasis U (lbit (V*U) i 2) = Z := by
    rw [spin]; exact f.apply_symm_apply _
  have hc := Anderson.commute_lbit_of_diagonal V K hd i
  rw [← norm_inEigenbasis U,inEigenbasis_sub,inEigenbasis_mul,inEigenbasis_mul,hZ,he,add_mul,mul_add,
    show K * Z = Z * K from hc.eq,add_sub_add_left_eq_sub]
  exact local_commutator_le E i r (fun k => (hE k).1) (fun k => (hE k).2) Z
    ((hV 2).mono hblock) (WeakLink.norm_lbit_le_one ..)

/-- After rotating every island, the physical dressed spin has range at most
the island radius plus 24. Only quadratic errors within that distance enter
the conservation defect, even on sites incident to retained hoppings. -/
theorem physical_island_spins {J Δ δ : ℝ} (hδ : 0 < δ) (hsmall : 76*|J| ≤ δ)
    (ω : Disorder) (o L : ℕ) :
    ∃ W : unitaryGroup (Config L) ℂ, ∀ (i : Fin L) (r : ℕ),
      let c := islandPartition (Finset.univ \ goodHoppings J Δ ω o L δ)
      HeavyTail.blockSites c (c.index i) ⊆ ball i r →
      (∀ a, MFI.SupportedOn (ball i (r+24)) (lbit W i a)) ∧
      ‖boxHam J Δ ω o L * lbit W i 2 - lbit W i 2 * boxHam J Δ ω o L‖ ≤
        2*((2*(r+24)+1 : ℕ) : ℝ)*sweepError J δ := by
  let active := Finset.univ \ goodHoppings J Δ ω o L δ
  obtain ⟨U,E,he,hs,hE⟩ := physical_first_sweep_local (Δ := Δ) hδ hsmall ω o L
  obtain ⟨V,hd,hV⟩ := exists_island_dressing active J Δ ω o
  exact ⟨V*U,fun i r hi => spins_of_local_remainder he hs (fun k => ⟨(hE k).1,(hE k).2.1⟩)
    hd i r (hV i) hi⟩

/-- A single physical dressing at fixed hopping works at every site. At
radius `3*m+24`, failure of either compact support or the quadratic
commutator bound costs at most `2*(3/128)^m`, uniformly in chain length. -/
theorem LLA.physical_island_spins {J Δ ν C : ℝ} (lla : LLA J Δ ν C) (hν : 0 < ν)
    (hsmall : 76*|J| ≤ historyGap ν C 4) (o L : ℕ) :
    ∃ W : Disorder → unitaryGroup (Config L) ℂ, ∀ (i : Fin L) (m : ℕ),
      law {ω | (∃ a, ¬ MFI.SupportedOn (ball i (3*m+24)) (lbit (W ω) i a)) ∨
        2*((2*(3*m+24)+1 : ℕ) : ℝ)*sweepError J (historyGap ν C 4) <
          ‖boxHam J Δ ω o L * lbit (W ω) i 2 - lbit (W ω) i 2 * boxHam J Δ ω o L‖} ≤
        2*(ENNReal.ofReal (3/128))^m := by
  classical
  choose W hw using fun ω => BoundedMBL.physical_island_spins (Δ := Δ)
    (by unfold historyGap; positivity) hsmall ω o L
  refine ⟨W,fun i m => (measure_mono ?_).trans (lla.law_island_radius hν o L i m)⟩
  rintro ω (⟨a,hbad⟩ | hbad) hblock
  · exact hbad ((hw ω i (3*m) hblock).1 a)
  · exact hbad.not_ge (hw ω i (3*m) hblock).2

/-- Enlarge a region by every island it intersects. -/
def islandClosure {L : ℕ} (c : Composition L) (Y : Finset (Fin L)) : Finset (Fin L) :=
  Finset.univ.filter fun x => ∃ j ∈ Y, c.index j = c.index x

theorem closure_closed {L : ℕ} (c : Composition L) (Y : Finset (Fin L)) :
    BlockClosed c (islandClosure c Y) := by
  intro b
  by_cases h : ∃ j ∈ Y, c.index j = b
  · obtain ⟨j,hj,he⟩ := h
    exact Or.inl fun x hx => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,j,hj,he.trans (Finset.mem_filter.mp hx).2.symm⟩
  · right; apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,hj,he⟩ := (Finset.mem_filter.mp hy).2
    exact h ⟨j,hj,he.trans (Finset.mem_filter.mp hx).2⟩

/-- In the full physical Hamiltonian, the exact island rotation absorbs every
remaining linear hopping. Each surviving interaction keeps its quadratic norm
bound. Its support grows by the islands intersecting its original ball. -/
theorem physical_island_normal_form {J Δ δ : ℝ} (hδ : 0 < δ) (hsmall : 76*|J| ≤ δ)
    (ω : Disorder) (o L : ℕ) :
    ∃ (W : unitaryGroup (Config L) ℂ) (D : Op L) (R : Fin L → Op L),
      inEigenbasis W (boxHam J Δ ω o L) = D + ∑ k, R k ∧ D.IsDiag ∧ D.IsHermitian ∧
      ∀ k, let c := islandPartition (Finset.univ \ goodHoppings J Δ ω o L δ)
           MFI.SupportedOn (islandClosure c (ball k 24)) (R k) ∧ ‖R k‖ ≤ sweepError J δ ∧
             (R k).IsHermitian ∧ (k ∉ goodHoppings J Δ ω o L δ → R k = 0) := by
  let active := Finset.univ \ goodHoppings J Δ ω o L δ
  let c := islandPartition active
  obtain ⟨U,E,he,_,hE⟩ := physical_first_sweep_local (Δ := Δ) hδ hsmall ω o L
  obtain ⟨V,hd,hs⟩ := partialHam_island_basis active J Δ ω o c (islandPartition_cuts active)
  refine ⟨V*U,inEigenbasis V (partialHam J Δ ω o active),fun k => inEigenbasis V (E k),
    ?_,hd,isHermitian_inEigenbasis (partialHam_isHermitian ..),?_⟩
  · have frame (A : Op L) : inEigenbasis (V*U) A = inEigenbasis V (inEigenbasis U A) := by
      simp only [inEigenbasis,Submonoid.coe_mul,star_mul,Matrix.mul_assoc]
    rw [frame,he]
    simp only [active,inEigenbasis,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul]
  · intro k
    dsimp only
    have hin : ball k 24 ⊆ islandClosure c (ball k 24) := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,rfl⟩
    refine ⟨hs _ (closure_closed c _) _ ((hE k).1.mono hin),?_,
      isHermitian_inEigenbasis (hE k).2.2.1,?_⟩
    · simpa only [norm_inEigenbasis] using (hE k).2.1
    · intro hk; simp [(hE k).2.2.2 hk,inEigenbasis]

theorem law_closure_radius {L : ℕ} (c : Disorder → Composition L) (k : Fin L)
    (w r : ℕ) (q : ℝ≥0∞) (h : ∀ j : Fin L, law {ω | ¬ HeavyTail.blockSites (c ω) ((c ω).index j) ⊆ ball j r} ≤ q) :
    law {ω | ¬ islandClosure (c ω) (ball k w) ⊆ ball k (r+w)} ≤ (2*w+1 : ℕ)*q := by
  let bad (j : Fin L) := {ω | ¬ HeavyTail.blockSites (c ω) ((c ω).index j) ⊆ ball j r}
  refine ((measure_mono (t := ⋃ j ∈ ball k w, bad j) ?_).trans (measure_biUnion_finset_le ..)).trans ?_
  · intro ω hw
    obtain ⟨x,hx,hfar⟩ := Finset.not_subset.mp hw
    obtain ⟨j,hj,he⟩ := (Finset.mem_filter.mp hx).2
    refine Set.mem_iUnion₂.mpr ⟨j,hj,fun h => hfar ?_⟩
    have near := h (show x ∈ HeavyTail.blockSites (c ω) ((c ω).index j) from
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm⟩)
    simp [ball] at near hj ⊢
    omega
  · calc
      _ ≤ ∑ _j ∈ ball k w, q := Finset.sum_le_sum fun j _ => h j
      _ = ((ball k w).card : ℝ≥0∞)*q := by simp [nsmul_eq_mul]
      _ ≤ _ := by gcongr; exact_mod_cast MFI.card_ball_le k w

/-- Exponential range bound for each quadratic interaction in the normal form. -/
theorem LLA.law_islandClosure_radius {J Δ ν C : ℝ} (lla : LLA J Δ ν C) (hν : 0 < ν)
    (o L : ℕ) (k : Fin L) (m : ℕ) :
    law {ω | let c := islandPartition (Finset.univ \ goodHoppings J Δ ω o L (historyGap ν C 4))
             ¬ islandClosure c (ball k 24) ⊆ ball k (3*m+24)} ≤
      98 * (ENNReal.ofReal (3/128))^m := by
  convert law_closure_radius _ k 24 (3*m) _ (fun j => lla.law_island_radius hν o L j m) using 1
  push_cast
  ring

end BoundedMBL
