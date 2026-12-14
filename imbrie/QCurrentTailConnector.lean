import imbrie.QCurrentTailAlgebra

/-!
# The actual connector numerator in the passive-tail induction

The source's `numD` is a list of differences of diagonal evaluations at
sitewise splices. Consequently its effective read support is the support
of the connector intersected with the configurations changed by the
principal. This proves the connector version of the first-extension
cancellation using the actual `numD`, without an independent port axiom.

It also proves that a connector with zero computational pinching has
identically zero numerator. These are operator facts; the path-to-tree
support alignment and the small zero-span sibling bound remain separate.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel BoundedMBL PX PX.PW PX.RS PX.RP QPRun
  QPBXM QPBXW QPBXT QPBXTC

namespace QRM7.QCurrentTail

variable {L : ℕ}

/-- A zero pinching forces every diagonal entry to vanish. -/
theorem diagonal_zero_of_zero_dephase {K : Finset (Fin L)} {A : Op L}
    (zero : dephase K A = 0) (u : Config L) : A u u = 0 := by
  have entry := congrFun (congrFun zero u) u
  simpa [dephase] using entry

/-- The source numerator reads only diagonal entries. Therefore a
connector carrying the zero-pinching invariant is killed exactly. -/
theorem numF_zero_of_zero_dephase {K : Finset (Fin L)} {A : Op L}
    (zero : dephase K A = 0) (d : NumD L) : numF d A = 0 := by
  funext u v
  have diag := diagonal_zero_of_zero_dephase zero
  simp [numF, numV, diag]

/-- Sitewise splices preserve agreement on any chosen set, including a
proper subset of their input window. -/
theorem zeta_preserves_agreement (X : State L) (i : X.ord.idx) (j : X.aIdx)
    (l r : ℕ) {S : Finset (Fin L)} {u v : Config L}
    (same : ∀ x ∈ S, u x = v x) :
    ∀ x ∈ S, zeta X i j l r u x = zeta X i j l r v x := by
  intro x hx
  unfold zeta QLShell.zc MBL.splice
  by_cases hb : x ∈ X.part.phys (X.atom j).book
  · by_cases hw : x ∈ wd X i l r
    · simp [hb, hw, same x hx]
    · simp [hb, hw]
  · simp [hb]

/-- Every reading point of the actual shell numerator preserves agreement
on the connector support. No enlargement to the whole shell window is
needed for this conclusion. -/
theorem numD_preserves_agreement (X : State L) (i : X.ord.idx)
    (t : ShellIx X.aIdx) (k : Fin t.conns.length)
    {S : Finset (Fin L)} {u v : Config L} (same : ∀ x ∈ S, u x = v x) :
    ∀ p ∈ numD X i t k, ∀ x ∈ S, p.2 u x = p.2 v x := by
  intro p hp
  unfold numD at hp
  have hd : ∀ d ∈ numDs X i t, ∀ p ∈ d, ∀ x ∈ S, p.2 u x = p.2 v x := by
    intro d hd p hp
    cases t with
    | base => simp [numDs] at hd
    | oneL l j =>
      simp only [numDs, List.mem_singleton] at hd
      subst hd
      simp only [dPair, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact zeta_preserves_agreement X i j _ _ same
    | oneR r j =>
      simp only [numDs, List.mem_singleton] at hd
      subst hd
      simp only [dPair, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact zeta_preserves_agreement X i j _ _ same
    | mixD l r j =>
      simp only [numDs, List.mem_singleton] at hd
      subst hd
      simp only [dQuad, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact zeta_preserves_agreement X i j _ _ same
    | mixBC l r j k' =>
      simp only [numDs, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;>
        simp only [dPair, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
        rcases hp with rfl | rfl <;> exact zeta_preserves_agreement X i _ _ _ same
    | mixBE l r j k' =>
      simp only [numDs, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;>
        simp only [dPair, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
        rcases hp with rfl | rfl <;> exact zeta_preserves_agreement X i _ _ _ same
  by_cases bound : k.val < (numDs X i t).length
  · rw [List.getD_eq_getElem _ _ bound] at hp
    exact hd _ (List.getElem_mem bound) p hp
  · rw [List.getD_eq_default _ _ (not_lt.mp bound)] at hp
    exact False.elim (List.not_mem_nil hp)

/-- The actual numerator vanishes when the two input configurations agree
on the connector's operator support. -/
theorem actual_numF_zero_of_agree_support (X : State L) (i : X.ord.idx)
    (t : ShellIx X.aIdx) (k : Fin t.conns.length)
    {S : Finset (Fin L)} {A : Op L} (support : MFI.SupportedOn S A)
    (u v : Config L) (same : ∀ x ∈ S, u x = v x) :
    numF (numD X i t k) A u v = 0 := by
  unfold numF numV
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  have eq := CrowdedRun.diagonal_reads support (p.2 u) (p.2 v)
    (numD_preserves_agreement X i t k same p hp)
  rw [eq]
  simp

/-- A kernel which kills all K-diagonal entries of its principal has zero
pinching after the actual antisymmetrized shell operation. -/
theorem shellHom_zero_dephase_of_entries (K : Finset (Fin L)) (c : ℝ)
    (κ : Config L → Config L → ℝ) (B : Op L)
    (zero : ∀ u v, (∀ x ∈ K, u x = v x) → (κ u v : ℂ) * B u v = 0) :
    dephase K (QPBXMono.shellHom c κ B) = 0 := by
  rw [dephase_shellHom]
  have entries : (Matrix.of fun u v => (κ u v : ℂ) * dephase K B u v) = (0 : Op L) := by
    ext u v
    by_cases same : ∀ x ∈ K, u x = v x
    · simpa [dephase, eq_true same] using zero u v same
    · simp [dephase, same]
  simp only [QPBXMono.shellHom, AddMonoidHom.mk'_apply]
  rw [entries]
  simp [PX.antisym]

/-- **The first-extension connector step.** With actual `numD`, if the
connector and principal supports overlap only in K, their shell has zero
pinching on K. Arbitrary additional factors of the scalar kernel are
allowed. This is the operator form of the effective-port requirement. -/
theorem actual_connector_first_extension_zero (X : State L) (i : X.ord.idx)
    (t : ShellIx X.aIdx) (k : Fin t.conns.length)
    {K S T : Finset (Fin L)} {A B : Op L}
    (supportA : MFI.SupportedOn S A) (supportB : MFI.SupportedOn T B)
    (overlap : S ∩ T ⊆ K) (c : ℝ) (κ : Config L → Config L → ℝ) :
    dephase K (QPBXMono.shellHom c (κ * numF (numD X i t k) A) B) = 0 := by
  apply shellHom_zero_dephase_of_entries
  intro u v same
  by_cases bz : B u v = 0
  · simp [bz]
  · have agree : ∀ x ∈ S, u x = v x := by
      intro x hx
      by_cases ht : x ∈ T
      · exact same x (overlap (Finset.mem_inter.mpr ⟨hx, ht⟩))
      · by_contra different
        exact bz (HeavyTail.apply_eq_zero_of_commute_z B x
          (supportB x ht (pauli 2)).symm u v different)
    have nz := actual_numF_zero_of_agree_support X i t k supportA u v agree
    simp [nz]

/-- A connector already carrying the zero-pinching invariant kills a
whole shell, independently of the principal or the other kernel factors. -/
theorem connector_zero_dephase_kills_shell {K : Finset (Fin L)} {A : Op L}
    (zero : dephase K A = 0) (d : NumD L) (c : ℝ)
    (κ : Config L → Config L → ℝ) (B : Op L) :
    QPBXMono.shellHom c (κ * numF d A) B = 0 := by
  rw [numF_zero_of_zero_dephase zero d, mul_zero]
  simp [QPBXMono.shellHom, PX.antisym]
  right
  ext u v
  simp

#print axioms numD_preserves_agreement
#print axioms actual_numF_zero_of_agree_support
#print axioms actual_connector_first_extension_zero
#print axioms connector_zero_dephase_kills_shell

end QRM7.QCurrentTail
