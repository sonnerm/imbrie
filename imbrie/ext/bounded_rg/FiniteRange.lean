import imbrie.ext.bounded_rg.WindowGate
import imbrie.ext.bounded_mbl.TransitionTail

/-! # Range propagation for repeated Jacobi rotations of a finite-range chain -/

open MBL MBL.Imbrie MBL.LightCone Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedRG.Jacobi
open BoundedMBL

variable {L : ℕ}

private theorem fixed_of_supported {W : Finset (Fin L)} {A : Op L} (h : MFI.SupportedOn W A) :
    localize W A=A := WeakLink.localize_eq_of_commute _ _ fun i hi P => (h i hi P).symm

theorem centered_diag (d : Config L) (A : Op L) (s : Config L) :
    centered d A s s=(A s s - A (s+d) (s+d))/2 := by
  simp [centered,pinch,sectorPinch,pairMean]
  ring

theorem centered_off (d : Config L) (A : Op L) {s t : Config L} (ne : s ≠ t) :
    centered d A s t = if t=s+d then A s t else 0 := by
  simp [centered,pinch,sectorPinch,pairLabel_eq,ne,Ne.symm ne,diagonal_apply_ne]

private theorem centered_sum {ι : Type*} [Fintype ι] (d : Config L) (A : ι → Op L) :
    centered d (∑ k, A k) = ∑ k, centered d (A k) := by
  ext s t
  rw [Matrix.sum_apply]
  by_cases ne : s=t
  · subst t
    simp only [centered_diag,Matrix.sum_apply]
    rw [← Finset.sum_div,Finset.sum_sub_distrib]
  · simp only [centered_off d _ ne,Matrix.sum_apply]
    split_ifs <;> simp

/-- A term on which the two configurations agree makes no contribution to
their energy difference or off-diagonal coupling. -/
private theorem centered_disjoint {S : Finset (Fin L)} {A : Op L} (supp : MFI.SupportedOn S A)
    {d : Config L} (away : ∀ i ∈ S, d i=0) : centered d A=0 := by
  have fix := fixed_of_supported supp
  have on (s : Config L) : ∀ i ∈ S, s i=(s+d) i := by intro i hi; simp [away i hi]
  ext s t
  by_cases st : s=t
  · subst t
    rw [centered_diag,fixed_apply_congr fix (on s) (on s) (fun _ _ => rfl) (fun _ _ => rfl),sub_self,zero_div,Matrix.zero_apply]
  · rw [centered_off d A st,Matrix.zero_apply]
    split_ifs with eq
    · subst t
      obtain ⟨i,hi⟩ := Function.ne_iff.mp st
      exact fixed_apply_eq_zero fix (fun h => hi (on s i h)) hi
    · rfl

private theorem centered_fixed {W : Finset (Fin L)} {d : Config L} (within : insideMask d W)
    {A : Op L} (supp : MFI.SupportedOn W A) : localize W (centered d A)=centered d A := by
  have fix := fixed_of_supported supp
  ext s t
  rw [localize,Matrix.of_apply]
  split_ifs with st
  · have on (s w : Config L) : ∀ i ∈ W, splice W s w i=s i := by intro i hi; simp [splice,hi]
    have out (s t w : Config L) : ∀ i ∉ W, splice W s w i=splice W t w i := by intro i hi; simp [splice,hi]
    have eqs (w : Config L) : splice W s w=splice W t w ↔ s=t := by
      refine ⟨fun h => funext fun i => ?_,fun h => h ▸ rfl⟩
      by_cases hi : i ∈ W
      · simpa [splice,hi] using congrFun h i
      · exact st i hi
    have addEq (w : Config L) : splice W t w=splice W s w+d ↔ t=s+d := by
      constructor <;> intro h <;> funext i <;> by_cases hi : i ∈ W
      · simpa [splice,hi] using congrFun h i
      · simpa [within i hi] using (st i hi).symm
      · simpa [splice,hi] using congrFun h i
      · simp [splice,hi,within i hi]
    have entry (w : Config L) : centered d A (splice W s w) (splice W t w)=centered d A s t := by
      by_cases same : s=t
      · subst t
        rw [centered_diag,centered_diag,fixed_apply_congr fix (on s w) (on s w) (fun _ _ => rfl) (fun _ _ => rfl)]
        have h : ∀ i ∈ W, (splice W s w+d) i=(s+d) i := by intro i hi; simp [on s w i hi]
        rw [fixed_apply_congr fix h h (fun _ _ => rfl) (fun _ _ => rfl)]
      · simp only [centered_off d A ((eqs w).not.mpr same),centered_off d A same,addEq,
          fixed_apply_congr fix (on s w) (on t w) (out s t w) st]
    simp only [entry,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
    push_cast
    rw [← mul_pow,inv_mul_cancel₀ two_ne_zero,one_pow,one_mul]
  · symm
    apply centered_paired
    intro eq
    apply st
    rcases (pairLabel_eq ..).mp eq with rfl | rfl
    · simp
    · intro i hi
      simp [within i hi]

/-- Each interaction touching the mask is wholly contained in the window.
All other interactions cancel from the centered pair blocks. -/
theorem centered_fixed_of_terms {ι : Type*} [Fintype ι] {H : Op L} {A : ι → Op L}
    (terms : H=∑ k, A k) {S : ι → Finset (Fin L)} (supp : ∀ k, MFI.SupportedOn (S k) (A k))
    {W : Finset (Fin L)} {d : Config L} (within : insideMask d W)
    (cover : ∀ k, S k ⊆ W ∨ ∀ i ∈ S k, d i=0) :
    localize W (centered d H)=centered d H := by
  rw [terms,centered_sum,localize_sum]
  apply Finset.sum_congr rfl
  intro k _
  rcases cover k with h | h
  · exact centered_fixed within ((supp k).mono h)
  · rw [centered_disjoint (supp k) h,localize_zero]

/-- A nearest-range interaction decomposition of the current, dressed Hamiltonian. -/
def RangeAt (H : Op L) (r : ℕ) : Prop :=
  ∃ A : Fin L → Op L, H=∑ k, A k ∧ ∀ k, MFI.SupportedOn (ball k r) (A k)

private theorem ball_interval (i : Fin L) (r : ℕ) : Interval (ball i r) := by
  intro a ha b hb j aj jb
  change a.val ≤ j.val at aj
  change j.val ≤ b.val at jb
  simp [ball] at ha hb ⊢
  omega

theorem active_mask_inside {H : Op L} {r : ℕ} (range : RangeAt H r) {d : Config L}
    (zero : pairedMass d H ≠ 0) : ∃ k : Fin L, insideMask d (ball k r) := by
  obtain ⟨A,terms,supp⟩ := range
  by_contra! none
  apply zero
  unfold pairedMass
  apply Finset.sum_eq_zero
  intro s _
  have z (k : Fin L) : A k s (s+d)=0 := by
    have bad := none k
    unfold insideMask at bad
    push Not at bad
    obtain ⟨i,hi,ne⟩ := bad
    apply fixed_apply_eq_zero (fixed_of_supported (supp k)) hi
    simpa using ne
  simp [offEntry,terms,Matrix.sum_apply,z]

/-- When the current interaction has range r, at most L times 2^(2r+1)
different masks carry mass. This replaces the full configuration count in
the one-step descent estimate. -/
theorem local_descent {H : Op L} (herm : H.IsHermitian) {r : ℕ} (range : RangeAt H r) :
    offMass H ≤ (L*2^(2*r+1) : ℕ) *
      (2*(offMass H-offMass (inEigenbasis (nextGate H herm).rotation H))) := by
  classical
  let masks (k : Fin L) := Finset.univ.filter fun d : Config L => insideMask d (ball k r)
  let allMasks := Finset.univ.biUnion masks
  have count (k : Fin L) : (masks k).card ≤ 2^(2*r+1) := by
    let W := ball k r
    let res (d : Config L) : ↥W → Fin 2 := fun i => d i
    have inj : Set.InjOn res (masks k) := by
      intro d hd e he eq
      have dh := (Finset.mem_filter.mp hd).2
      have eh := (Finset.mem_filter.mp he).2
      funext i
      by_cases hi : i ∈ W
      · exact congrFun eq ⟨i,hi⟩
      · exact (dh i hi).trans (eh i hi).symm
    have card := Finset.card_le_card_of_injOn res (fun d (_ : d ∈ masks k) => Finset.mem_univ (res d)) inj
    simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at card
    exact card.trans (Nat.pow_le_pow_right (by decide) (MFI.card_ball_le k r))
  have cnt : allMasks.card ≤ L*2^(2*r+1) := by
    apply (Finset.card_biUnion_le ..).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun k _ => count k)
  have eq : ∑ d ∈ allMasks, pairedMass d H = offMass H := by
    rw [← sum_pairedMass]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro d _ hd
    by_contra ne
    obtain ⟨k,inside⟩ := active_mask_inside range ne
    exact hd (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside⟩⟩)
  have bound := Finset.sum_le_sum (s := allMasks) fun d _ => le_peak H d
  rw [eq,Finset.sum_const,nsmul_eq_mul] at bound
  refine bound.trans (mul_le_mul (Nat.cast_le.mpr cnt) ?_ (peak_nonneg H) (by positivity))
  have step := nextGate_passes H herm
  unfold Passes at step
  linarith

/-- All exact pair data for a maximizing nonzero mask lie in one radius-3r
ball when the Hamiltonian has interaction radius r. -/
theorem nextGate_width_of_range (H : Op L) (herm : H.IsHermitian) {r : ℕ} (range : RangeAt H r) :
    (nextGate H herm).window.card ≤ 6*r+1 := by
  classical
  let d := peakMask H
  by_cases zero : pairedMass d H=0
  · have off : offMass H=0 := by
      apply le_antisymm _ (offMass_nonneg H)
      rw [← sum_pairedMass]
      exact Finset.sum_nonpos fun k _ => (le_peak H k).trans zero.le
    simp only [nextGate,off,ite_true]
    exact Nat.zero_le _
  obtain ⟨A,terms,supp⟩ := range
  obtain ⟨k,hit⟩ := active_mask_inside ⟨A,terms,supp⟩ zero
  let W := ball k (3*r)
  have within : insideMask d W := by
    intro i hi
    apply hit i
    intro h
    apply hi
    simp [W,ball] at h ⊢
    omega
  have cover (j : Fin L) : ball j r ⊆ W ∨ ∀ i ∈ ball j r, d i=0 := by
    by_cases far : ∀ i ∈ ball j r, d i=0
    · exact Or.inr far
    push Not at far
    obtain ⟨i,ij,di⟩ := far
    have ik : i ∈ ball k r := by_contra fun h => di (hit i h)
    left
    intro t tj
    simp [W,ball] at ij ik tj ⊢
    omega
  have fix := centered_fixed_of_terms terms supp within cover
  refine (nextGate_le_window H herm d W (ball_interval k (3*r)) within ?_).trans ?_
  · rw [fix,sub_self]
    simp [mass,d]
    linarith [peak_nonneg H]
  · exact (MFI.card_ball_le k (3*r)).trans (by omega)

private theorem interval_spread {W : Finset (Fin L)} (interval : Interval W)
    {a b : Fin L} (ha : a ∈ W) (hb : b ∈ W) : a.val ≤ b.val+W.card ∧ b.val ≤ a.val+W.card := by
  have h (i : Fin L) (hi : i ∈ W) (k : Fin L) (hk : k ∈ W) : (Finset.Icc i k).card ≤ W.card :=
    Finset.card_le_card fun j hj => interval i hi k hk j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
  have x := h a ha b hb
  have y := h b hb a ha
  rw [Fin.card_Icc] at x y
  omega

/-- Range transport through an accepted gate; disjoint terms are unchanged. -/
theorem range_after_gate {H : Op L} {r : ℕ} (range : RangeAt H r) (G : Gate L) {m : ℕ}
    (width : G.window.card ≤ m) : RangeAt (inEigenbasis G.rotation H) (r+m) := by
  obtain ⟨A,terms,supp⟩ := range
  refine ⟨fun k => inEigenbasis G.rotation (A k),by rw [terms,inEigenbasis_sum],?_⟩
  intro k
  have sub : ball k r ⊆ ball k (r+m) := by intro i hi; simp [ball] at hi ⊢; omega
  by_cases dis : Disjoint G.window (ball k r)
  · exact (supported_conjugate G.localized (supp k) (Or.inr dis)).mono sub
  obtain ⟨a,ha,ak⟩ := Finset.not_disjoint_iff.mp dis
  apply supported_conjugate G.localized ((supp k).mono sub) ∘ Or.inl
  intro b hb
  have dist := interval_spread G.interval ha hb
  simp [ball] at ak ⊢
  omega

/-- Worst-case interaction radius after n gates, independent of chain length. -/
def rangeBound (r : ℕ) : ℕ → ℕ
  | 0 => r
  | n+1 => rangeBound r n + (6*rangeBound r n+1)

theorem frames_range (H : Op L) (herm : H.IsHermitian) (U : unitaryGroup (Config L) ℂ)
    {r : ℕ} (start : RangeAt (inEigenbasis U H) r) (n : ℕ) :
    RangeAt (inEigenbasis (frames H herm U n) H) (rangeBound r n) := by
  induction n with
  | zero => exact start
  | succ n ih =>
    let K := inEigenbasis (frames H herm U n) H
    let G := nextGate K (isHermitian_inEigenbasis herm)
    have eq : inEigenbasis (frames H herm U (n+1)) H=inEigenbasis G.rotation K := by
      simp only [frames,G,K,inEigenbasis,Submonoid.coe_mul,star_mul,Matrix.mul_assoc]
    rw [eq]
    exact range_after_gate ih G (nextGate_width_of_range K _ ih)

/-- A deterministic width bound at every finite step of the interacting XXZ
iteration, for every choice of physical fields, hopping and interaction. -/
theorem xxz_gate_width (J Δ : ℝ) (ω : Disorder) (L n : ℕ) :
    let H := hamiltonian J Δ L ω
    let herm := chainHam_isHermitian J Δ L ω
    let K := inEigenbasis (frames H herm 1 n) H
    (nextGate K (isHermitian_inEigenbasis herm)).window.card ≤ 6*rangeBound 1 n+1 := by
  dsimp only
  apply nextGate_width_of_range
  apply frames_range
  let A := Interaction.physical J Δ ω 0 L
  refine ⟨A.term,?_,A.supported⟩
  simp [inEigenbasis,hamiltonian,chainHam,A,Interaction.physical,cutBond]

end BoundedRG.Jacobi
