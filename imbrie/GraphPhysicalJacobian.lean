import imbrie.GraphPhysicalColumn

/-! # The physical tree-Jacobian remainder on a joint pivot fiber -/

noncomputable section
open MBL Finset Matrix
namespace ImbrieModel.GraphRotation
open GraphPivotReservation GraphReadWindowColumn Multiscale.JointWindow

variable {L n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- On a joint pivot fiber, take the nonlinear part of the installed
energy at the two rows of each flip and apply the laminar tree matrix. -/
def pivotRemainder (S : Finset ℤ) (γ : ℝ) (ω : Disorder) (o : ℤ) (N : ℕ) (div : Division)
    (sites : Fin n → Fin L) (rows : Fin n → Config L) (J : κ → Finset (Fin n)) (stage : κ → ℕ)
    (x : S → ℝ) : κ → ℝ :=
  let Ω := replacePivots S ω x
  let shift (u : κ) (s : Config L) := (snapshot γ Ω o L N div (stage u)).energy s - bareEnergy Ω o s
  GraphTreeJacobian.treeMatrix J *ᵥ fun u => ∑ j ∈ J u, (shift u (flip (rows j) (sites j)) - shift u (rows j))

/-- For path intervals the definition is the tree matrix applied to the
installed endpoint gaps minus their bare endpoint gaps. Each interval uses
its own snapshot at both endpoints. -/
theorem pivotRemainder_endpoints (S : Finset ℤ) (γ : ℝ) (ω : Disorder) (o : ℤ) (N : ℕ)
    (div : Division) (sites : Fin n → Fin L) (σ : ℕ → Config L)
    (path : ∀ j : Fin n, flip (σ j.val) (sites j) = σ (j.val+1))
    (lo hi stage : κ → ℕ) (ordered : ∀ u, lo u ≤ hi u) (fits : ∀ u, hi u ≤ n)
    (x : S → ℝ) :
    let J := fun u => (Ico (lo u) (hi u)).attachFin (fun _ hj => (mem_Ico.mp hj).2.trans_le (fits u))
    let Ω := replacePivots S ω x
    let E := fun u => (snapshot γ Ω o L N div (stage u)).energy
    pivotRemainder S γ ω o N div sites (fun j => σ j.val) J stage x =
      GraphTreeJacobian.treeMatrix J *ᵥ fun u =>
        (E u (σ (hi u)) - E u (σ (lo u))) - (bareEnergy Ω o (σ (hi u)) - bareEnergy Ω o (σ (lo u))) := by
  intro J Ω E
  apply congrArg (GraphTreeJacobian.treeMatrix J *ᵥ ·)
  funext u
  let f (j : ℕ) := E u (σ j) - bareEnergy Ω o (σ j)
  simp only [path]
  change (∑ j ∈ J u, (f (j.val+1) - f j.val)) = _
  have reindex := sum_map (J u) Fin.valEmbedding (fun j => f (j+1) - f j)
  rw [show (J u).map Fin.valEmbedding = Ico (lo u) (hi u) from map_valEmbedding_attachFin ..] at reindex
  change (∑ j ∈ Ico (lo u) (hi u), (f (j+1) - f j)) =
    ∑ j ∈ J u, (f (j.val+1) - f j.val) at reindex
  rw [← reindex, sum_Ico_eq_sub _ (ordered u), sum_range_sub, sum_range_sub]
  dsimp only [f]
  ring

theorem pivotRemainder_smooth (S : Finset ℤ) (γ ε : ℝ) (ω : Disorder) (o : ℤ) (N : ℕ)
    (sites : Fin n → Fin L) (rows : Fin n → Config L) (J : κ → Finset (Fin n)) (stage : κ → ℕ) :
    ContDiff ℝ 1 (pivotRemainder S γ ω o N (extended ε) sites rows J stage) := by
  classical
  let fields (x : S → ℝ) := (replacePivots S ω x).1
  have smooth (i : Fin L) : ContDiff ℝ 1 (fun x => fields x (o+i.val)) := by
    by_cases h : o+(i.val:ℤ) ∈ S
    · simpa only [fields,replacePivots,Function.updateFinset,h,↓reduceDIte] using
        (contDiff_apply ℝ (fun _ : S => ℝ) ⟨_,h⟩ (n := 1))
    · simp only [fields,replacePivots,Function.updateFinset,h,↓reduceDIte]
      exact contDiff_const
  have energy := fun k => (snapshot_contDiff γ ε ω o L N fields smooth k).1
  have sh (k : ℕ) (s : Config L) := (energy k s).sub (energy 0 s)
  apply contDiff_pi.mpr
  intro w
  apply ContDiff.sum
  intro u _
  exact contDiff_const.mul (ContDiff.sum (fun j _ => (sh (stage u) (flip (rows j) (sites j))).sub
    (sh (stage u) (rows j))))

private theorem resample_update (S : Finset ℤ) (ω : Disorder) (x : S → ℝ) (e : ↥S) (t : ℝ) :
    replacePivots S ω (Function.update x e t) = Multiscale.vary (replacePivots S ω x) e.val t := by
  classical
  refine Prod.ext ?_ rfl
  funext j
  by_cases eq : j = e.val
  · subst j
    simp [replacePivots,Multiscale.vary,Function.updateFinset,e.property]
  · by_cases mem : j ∈ S
    · have ne : (⟨j,mem⟩ : ↥S) ≠ e := fun h => eq (congrArg Subtype.val h)
      simp [replacePivots,Multiscale.vary,Function.updateFinset,mem,Function.update_of_ne,ne,eq]
    · simp [replacePivots,Multiscale.vary,Function.updateFinset,mem,Function.update_of_ne eq]

theorem passing_before (γ ε : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)
    {k K : ℕ} (h : k ≤ K) (pass : passing γ ω o L N ε K) : passing γ ω o L N ε k := by
  induction K with
  | zero => simpa [Nat.eq_zero_of_le_zero h] using pass
  | succ K ih =>
    rcases h.eq_or_lt with rfl|lt
    · exact pass
    · exact ih (by omega) pass.1

/-- The joint extension agrees in value with the uncapped physical
recursion on every sample passing through the last snapshot in use. The event `passing` is null in large boxes (`law_passing_two_zero`); use the `_nonzero` version. -/
theorem pivotRemainder_agrees (S : Finset ℤ) (γ ε : ℝ) (ω : Disorder) (o : ℤ) (N K : ℕ)
    (sites : Fin n → Fin L) (rows : Fin n → Config L) (J : κ → Finset (Fin n)) (stage : κ → ℕ)
    (stages : ∀ u, stage u ≤ K) (he : 0 < ε) (x : S → ℝ)
    (pass : passing γ (replacePivots S ω x) o L N ε K) :
    pivotRemainder S γ ω o N (extended ε) sites rows J stage x =
      pivotRemainder S γ ω o N physical sites rows J stage x := by
  have agree (u : κ) := snapshot_agrees γ (replacePivots S ω x) o L N he (stage u)
    (passing_before γ ε _ o L N (stages u) pass)
  simp only [pivotRemainder,agree]

/-- Agreement on the event that tests only nonzero physical rows. -/
theorem pivotRemainder_agrees_nonzero (S : Finset ℤ) (γ ε : ℝ) (ω : Disorder) (o : ℤ) (N K : ℕ)
    (sites : Fin n → Fin L) (rows : Fin n → Config L) (J : κ → Finset (Fin n)) (stage : κ → ℕ)
    (stages : ∀ u, stage u ≤ K) (he : 0 < ε) (x : S → ℝ)
    (pass : passingNonzero γ (replacePivots S ω x) o L N ε K) :
    pivotRemainder S γ ω o N (extended ε) sites rows J stage x =
      pivotRemainder S γ ω o N physical sites rows J stage x := by
  have agree (u : κ) := snapshot_agrees_nonzero γ (replacePivots S ω x) o L N he (stage u)
    (passingNonzero_before γ _ o L N ε (stages u) pass)
  simp only [pivotRemainder,agree]

/-- The column hypothesis of the tree-Jacobian rectangle estimate for
the physical installed-energy remainder, on the actual joint pivot fiber.
The pivot constant and smallness threshold are independent of all finite
sizes. Every surviving pivot has a column strictly below two. -/
theorem physical_jacobian_column (S : Finset ℤ) (γ ε : ℝ) (ω : Disorder) (o : ℤ) (N K : ℕ)
    (sites : Fin n → Fin L) (rows : Fin n → Config L) (J : κ → Finset (Fin n)) (stage : κ → ℕ)
    (stages : ∀ u, stage u ≤ K) (lam : ∀ u v, Disjoint (J u) (J v) ∨ J u ⊆ J v ∨ J v ⊆ J u)
    (inj : Function.Injective J) (nested : ∀ u v, J u ⊂ J v → stage u ≤ stage v)
    (he : 0 < ε) (small : ε ≤ 1) (seed : ∀ i : Fin L, |γ * transverse ω (o+i.val)| ≤ ε^19)
    (x : S → ℝ) (e : ↥S) :
    let t := 22*countBase*ε^17
    let r := 1568*t
    let v := fun j => o+(sites j).val
    let R := pivotRemainder S γ ω o N (extended ε) sites rows J stage
    r < 1/100 → e.val ∈ onceVisited v \ overloadedWith v (kernel (cut K) (fun m => 24*m^5) t)
      (r/(1-r)) 32 →
    HasFDerivAt R (fderiv ℝ R x) x ∧
      (∑ w, |fderiv ℝ R x (Pi.single e 1) w|) ≤ 198*(r/(1-r)) ∧ 198*(r/(1-r)) < 2 := by
  intro t r v R room good
  obtain ⟨j,_,atSite⟩ := mem_image.mp (mem_filter.mp (mem_sdiff.mp good).1).1
  let z := sites j
  change o+(z.val : ℤ) = e.val at atSite
  let Ω := replacePivots S ω x
  have hD := ((pivotRemainder_smooth S γ ε ω o N sites rows J stage).differentiable (by norm_num) x).hasFDerivAt
  change HasFDerivAt R (fderiv ℝ R x) x at hD
  have hD' : HasFDerivAt R (fderiv ℝ R x) (Function.update x e (x e)) := by rwa [Function.update_eq_self]
  have along := hD'.comp_hasDerivAt (x e) (hasDerivAt_update x e (x e))
  have line (w : κ) : (fun t => R (Function.update x e t) w) =
      treeRemainder γ ε Ω o N z sites rows J stage w := by
    funext u
    simp only [R,pivotRemainder,resample_update,treeRemainder,energyShift,Ω,atSite]
  have eq (w : κ) : fderiv ℝ R x (Pi.single e 1) w =
      deriv (treeRemainder γ ε Ω o N z sites rows J stage w) (x e) := by
    rw [← line w]
    exact ((hasDerivAt_pi.mp along) w).deriv.symm
  simp only [eq]
  exact ⟨hD,physical_column γ ε Ω o z sites rows J stage stages lam inj nested he small seed
    room (atSite ▸ good) (x e)⟩

/-- One coupling threshold gives a smooth physical extension on every
joint pivot fiber and controls all surviving columns of its Jacobian. The event `passing` is null in large boxes (`law_passing_two_zero`); use the `_nonzero` version. -/
theorem full_multiset_V : ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {L n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
      (S : Finset ℤ) (γ ε : ℝ) (ω : Disorder) (o : ℤ) (N K : ℕ)
      (sites : Fin n → Fin L) (rows : Fin n → Config L) (J : κ → Finset (Fin n)) (stage : κ → ℕ),
    0 < ε → ε < ε₀ → (∀ i : Fin L, |γ * transverse ω (o+i.val)| ≤ ε^19) →
    (∀ u, stage u ≤ K) → (∀ u v, Disjoint (J u) (J v) ∨ J u ⊆ J v ∨ J v ⊆ J u) →
    Function.Injective J → (∀ u v, J u ⊂ J v → stage u ≤ stage v) →
    let t := 22*countBase*ε^17
    let r := 1568*t
    let v := fun j => o+(sites j).val
    let good := onceVisited v \ overloadedWith v (kernel (cut K) (fun m => 24*m^5) t) (r/(1-r)) 32
    ∃ R : (S → ℝ) → κ → ℝ, ContDiff ℝ 1 R ∧
      (∀ x, passing γ (replacePivots S ω x) o L N ε K →
        R x = pivotRemainder S γ ω o N physical sites rows J stage x) ∧
      198*(r/(1-r)) < 2 ∧ ∀ x (e : ↥S), e.val ∈ good →
        (∑ w, |fderiv ℝ R x (Pi.single e 1) w|) ≤ 198*(r/(1-r)) := by
  obtain ⟨ε₀,pos,threshold⟩ := uniform_column_threshold
  refine ⟨ε₀,pos,?_⟩
  intro L n κ _ _ S γ ε ω o N K sites rows J stage he lt seed stages lam inj nested t r v good
  obtain ⟨small,room⟩ := threshold ε he lt
  refine ⟨pivotRemainder S γ ω o N (extended ε) sites rows J stage,
    pivotRemainder_smooth .., pivotRemainder_agrees S γ ε ω o N K sites rows J stage stages he,
    GraphFloorResponse.column_lt_two room,?_⟩
  intro x e usable
  exact (physical_jacobian_column S γ ε ω o N K sites rows J stage stages lam inj nested
    he small seed x e room usable).2.1

/-- The same with agreement on the larger event that tests only nonzero
physical rows. One coupling threshold gives a smooth physical extension on every
joint pivot fiber and controls all surviving columns of its Jacobian. -/
theorem full_multiset_V_nonzero : ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {L n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
      (S : Finset ℤ) (γ ε : ℝ) (ω : Disorder) (o : ℤ) (N K : ℕ)
      (sites : Fin n → Fin L) (rows : Fin n → Config L) (J : κ → Finset (Fin n)) (stage : κ → ℕ),
    0 < ε → ε < ε₀ → (∀ i : Fin L, |γ * transverse ω (o+i.val)| ≤ ε^19) →
    (∀ u, stage u ≤ K) → (∀ u v, Disjoint (J u) (J v) ∨ J u ⊆ J v ∨ J v ⊆ J u) →
    Function.Injective J → (∀ u v, J u ⊂ J v → stage u ≤ stage v) →
    let t := 22*countBase*ε^17
    let r := 1568*t
    let v := fun j => o+(sites j).val
    let good := onceVisited v \ overloadedWith v (kernel (cut K) (fun m => 24*m^5) t) (r/(1-r)) 32
    ∃ R : (S → ℝ) → κ → ℝ, ContDiff ℝ 1 R ∧
      (∀ x, passingNonzero γ (replacePivots S ω x) o L N ε K →
        R x = pivotRemainder S γ ω o N physical sites rows J stage x) ∧
      198*(r/(1-r)) < 2 ∧ ∀ x (e : ↥S), e.val ∈ good →
        (∑ w, |fderiv ℝ R x (Pi.single e 1) w|) ≤ 198*(r/(1-r)) := by
  obtain ⟨ε₀,pos,threshold⟩ := uniform_column_threshold
  refine ⟨ε₀,pos,?_⟩
  intro L n κ _ _ S γ ε ω o N K sites rows J stage he lt seed stages lam inj nested t r v good
  obtain ⟨small,room⟩ := threshold ε he lt
  refine ⟨pivotRemainder S γ ω o N (extended ε) sites rows J stage,
    pivotRemainder_smooth .., pivotRemainder_agrees_nonzero S γ ε ω o N K sites rows J stage stages he,
    GraphFloorResponse.column_lt_two room,?_⟩
  intro x e usable
  exact (physical_jacobian_column S γ ε ω o N K sites rows J stage stages lam inj nested
    he small seed x e room usable).2.1

end ImbrieModel.GraphRotation
