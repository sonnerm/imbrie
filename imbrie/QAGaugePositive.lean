import imbrie.I1RLDefs
import imbrie.I1G1Aux

/-! # Positive atoms in the W6 readout

Group the atoms by the integral part of the maximum of grade and
spatial floor. Each shell contains at most linearly many allowed grades
and linearly many possible anchors under a radius estimate. J10 bounds
the total weight in an anchor-grade fibre. This gives a geometric tail
uniform in the volume and does not bound the number of atoms in a fibre.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW I1RLDefs

namespace QAGauge

section Shell

variable {ι : Type} {A : Finset ι} {grade shell : ι → ℕ} {site : ι → ℤ} {wt : ι → ℝ}
  {M : ℕ} {z : ℤ} {D : ℝ}

theorem shell_mass (hD : 1 ≤ D) (hw : ∀ j ∈ A, 0 ≤ wt j)
    (hreg : ∀ x p, ∑ j ∈ A.filter (fun j => (site j,grade j) = (x,p)), wt j ≤ D ^ p)
    (hg : ∀ j ∈ A, grade j ≤ shell j)
    (hr : ∀ j ∈ A, |site j - z| ≤ (↑M : ℤ) * (↑(shell j) + 1)) (n : ℕ) :
    ∑ j ∈ A.filter (fun j => shell j = n), wt j ≤ (2 * (M : ℝ) + 1) * (4 * D) ^ n := by
  let r : ℤ := M * (n + 1)
  let X := Finset.Icc (z-r) (z+r)
  let T := X ×ˢ Finset.range (n+1)
  let S := A.filter fun j => shell j = n
  have hf : ∀ j ∈ S, (site j,grade j) ∈ T := by
    intro j hj
    obtain ⟨ha,he⟩ := Finset.mem_filter.1 hj
    have h := hr j ha
    rw [he] at h
    change |site j - z| ≤ r at h
    obtain ⟨h₁,h₂⟩ := abs_le.1 h
    exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨by omega,by omega⟩,
      Finset.mem_range.2 (Nat.lt_succ_of_le ((hg j ha).trans_eq he))⟩
  have hx : X.card = 2 * M * (n+1) + 1 := by
    unfold X r
    rw [Int.card_Icc]
    have h : (z + (M : ℤ) * (n + 1) + 1 - (z - (M : ℤ) * (n + 1))) =
        ↑(2 * M * (n+1) + 1) := by push_cast; ring
    rw [h,Int.toNat_natCast]
  have ht : (T.card : ℝ) ≤ (2 * (M : ℝ) + 1) * 4 ^ n := by
    unfold T
    rw [Finset.card_product,hx,Finset.card_range]
    push_cast
    have hu : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast I1G1Aux.succ_le_two_pow n
    calc
      _ ≤ ((2 * (M : ℝ) + 1) * 2 ^ n) * 2 ^ n := by
        apply mul_le_mul _ hu (by positivity) (by positivity)
        exact le_trans (by linarith : _ ≤ (2 * (M : ℝ) + 1) * (n + 1))
          (mul_le_mul_of_nonneg_left hu (by positivity))
      _ = _ := by rw [mul_assoc,← mul_pow]; norm_num
  calc
    _ = ∑ t ∈ T, ∑ j ∈ S.filter (fun j => (site j, grade j) = t), wt j :=
      (Finset.sum_fiberwise_of_maps_to hf _).symm
    _ ≤ ∑ _t ∈ T, D ^ n := by
      refine Finset.sum_le_sum ?_
      rintro ⟨x,p⟩ ht'
      have hp : p ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_product.1 ht').2)
      refine le_trans ?_ ((hreg x p).trans (pow_le_pow_right₀ hD hp))
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j hj _ => hw j (Finset.mem_filter.1 hj).1)
      intro j hj
      obtain ⟨hs,he⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1,he⟩
    _ = (T.card : ℝ) * D ^ n := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_right ht (pow_nonneg (zero_le_one.trans hD) _)

end Shell

section Inventory

variable {L : ℕ}

def anchor {n : ℕ} (a : Atom L n) : ℤ :=
  match a.kind with
  | .pos _ s _ _ => s.val
  | _ => 0

def PosReg (X : State L) (A : Finset X.aIdx) (D : ℝ) : Prop :=
  ∀ x p, ∑ j ∈ A.filter (fun j => (anchor (X.atom j),(X.atom j).grade) = (x,p)),
    |(X.atom j).weight| ≤ D ^ p

theorem posReg_of_wf {P : PX.Params} {ω : Disorder} {o : ℤ} {X : State L}
    (hX : WellFormed P ω o X) (hH : GHist P ω o X) {A : Finset X.aIdx}
    (hA : ∀ j ∈ A, (X.atom j).IsPos) (hD : 0 ≤ P.Dprev X.k) :
    PosReg X A (P.Dprev X.k) := by
  intro x p
  let S := A.filter fun j => (anchor (X.atom j),(X.atom j).grade) = (x,p)
  by_cases h : S.Nonempty
  · obtain ⟨j,hj⟩ := h
    obtain ⟨ha,he⟩ := Finset.mem_filter.1 hj
    obtain ⟨q,s,α,I,hk⟩ := hA j ha
    simp only [anchor,Atom.grade,hk,Prod.mk.injEq] at he
    have hsub : S ⊆ Finset.univ.filter (fun i => ∃ α I, (X.atom i).kind = .pos p s α I) := by
      intro i hi
      obtain ⟨ha',he'⟩ := Finset.mem_filter.1 hi
      obtain ⟨q',s',α',I',hk'⟩ := hA i ha'
      simp only [anchor,Atom.grade,hk',Prod.mk.injEq] at he'
      have hs : s' = s := Fin.ext (by exact_mod_cast he'.1.trans he.1.symm)
      rw [hs,he'.2] at hk'
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,α',I',hk'⟩
    refine le_trans ?_ ((PX.PW.hist_posReg_inline P ω o hX.j0 hH s p).trans (hX.j10.Npos s p))
    rw [Finset.sum_congr (s₁ := S) rfl (g := fun i => (X.atom i).weight)
      (fun i _ => abs_of_nonneg (WeakA.atom_weight_pos ω o hX.j0 i).le)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => (WeakA.atom_weight_pos ω o hX.j0 i).le)
  · change ∑ j ∈ S, |(X.atom j).weight| ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.1 h,Finset.sum_empty]
    exact pow_nonneg hD p

/-- A local identification is enough to use the physical ledger on a set
of visible atoms. No statement about equality of the registers is needed. -/
theorem posReg_of_loc {P : PX.Params} {ω : Disorder} {o : ℤ} {Y Y' : GState L}
    (hX : WellFormed P ω o Y'.st) (hH : GHist P ω o Y'.st) {A : Finset Y.st.aIdx}
    (hA : ∀ j ∈ A, (Y.st.atom j).IsPos) (hD : 0 ≤ P.Dprev Y'.st.k)
    {K : Finset (Fin L)} (hK : ∀ j ∈ A, aSupp Y j ⊆ K) (E : LocIso K Y Y') :
    PosReg Y.st A (P.Dprev Y'.st.k) := by
  let B := Finset.univ.filter fun j => (Y'.st.atom j).IsPos
  have hB : PosReg Y'.st B (P.Dprev Y'.st.k) :=
    posReg_of_wf hX hH (fun j hj => (Finset.mem_filter.1 hj).2) hD
  intro x p
  let A' := A.filter fun j => (anchor (Y.st.atom j),(Y.st.atom j).grade) = (x,p)
  let β : A' → ASub K Y := fun j => ⟨j.1,hK j.1 (Finset.mem_filter.1 j.2).1⟩
  let e : A' → Y'.st.aIdx := fun j => (E.ea (β j)).1
  have he : Function.Injective e := by
    intro i j hij
    exact Subtype.ext (congrArg (fun a : ASub K Y => a.1) (E.ea.injective (Subtype.ext hij) : β i = β j))
  have hk : ∀ j : A', (Y'.st.atom (e j)).kind = (Y.st.atom j.1).kind := by
    intro j
    have hi : I1ZDefs.eraseρ (Y'.st.atom (e j)).kind = I1ZDefs.eraseρ (Y.st.atom j.1).kind :=
      E.ea_kind (β j)
    obtain ⟨p,s,α,I,h⟩ := hA j.1 (Finset.mem_filter.1 j.2).1
    rw [h] at hi ⊢
    cases h' : (Y'.st.atom (e j)).kind <;> rw [h'] at hi <;> simp [I1ZDefs.eraseρ] at hi ⊢
    exact hi
  refine le_trans ?_ (hB x p)
  calc
    _ = ∑ j ∈ Finset.univ.image e, |(Y'.st.atom j).weight| := by
      rw [Finset.sum_image he.injOn,← Finset.sum_coe_sort A']
      exact Finset.sum_congr rfl fun j _ => by simp only [Atom.weight,hk]
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => abs_nonneg _)
      intro j hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 hj
      obtain ⟨ha,heq⟩ := Finset.mem_filter.1 i.2
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,?_⟩,?_⟩
      · simpa only [Atom.IsPos,hk] using hA i ha
      · simpa only [anchor,Atom.grade,hk] using heq

theorem PosReg.mono {X : State L} {A B : Finset X.aIdx} {D D' : ℝ}
    (h : PosReg X A D) (hB : B ⊆ A) (hD : 0 ≤ D) (hDD : D ≤ D') :
    PosReg X B D' := by
  intro x p
  refine le_trans ?_ ((h x p).trans (pow_le_pow_left₀ hD hDD _))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hB)
    (fun j _ _ => abs_nonneg _)

end Inventory
end QAGauge
