import imbrie.GraphSnapshotGaps
import imbrie.GraphIncrementColumn

/-! # The tree column of the actually installed snapshot energies -/

noncomputable section
open MBL Finset Matrix
namespace ImbrieModel.GraphRotation
open GraphFloorResponse GraphReadWindowColumn GraphPivotReservation
attribute [local instance] Classical.propDecidable

variable {L N : ℕ}

/-- Sites that can change the value of an extended row, either by a spin
flip or by varying one longitudinal field. The set is fixed before
sampling. In particular an identically zero row has empty support. -/
def supportSites (a : InstallKey L N) : Finset (Fin L) :=
  univ.filter fun i => ∃ (γ ε : ℝ) (ω : Disorder) (o : ℤ) (s : Config L),
    keyRow γ ω o (extended ε) a (flip s i) ≠ keyRow γ ω o (extended ε) a s ∨
      ∃ x y, lineRow γ ε ω o i a s x ≠ lineRow γ ε ω o i a s y

private theorem spin_eq {a : InstallKey L N} {i : Fin L} (miss : i ∉ supportSites a)
    (γ ε : ℝ) (ω : Disorder) (o : ℤ) (s : Config L) :
    keyRow γ ω o (extended ε) a (flip s i) = keyRow γ ω o (extended ε) a s := by
  by_contra ne
  exact miss (mem_filter.mpr ⟨mem_univ _, γ, ε, ω, o, s, Or.inl ne⟩)

theorem lineRow_deriv_of_notMem {a : InstallKey L N} {z : Fin L} (miss : z ∉ supportSites a)
    (γ ε : ℝ) (ω : Disorder) (o : ℤ) (s : Config L) (x : ℝ) :
    deriv (lineRow γ ε ω o z a s) x = 0 := by
  have flat : lineRow γ ε ω o z a s = fun _ => lineRow γ ε ω o z a s 0 := by
    funext t
    by_contra ne
    exact miss (mem_filter.mpr ⟨mem_univ _, γ, ε, ω, o, s, Or.inr ⟨t,0,ne⟩⟩)
  rw [flat, deriv_const]

def siteKeys (L N K n : ℕ) (i : Fin L) :=
  (degreeKeys L N K n).filter fun a => i ∈ supportSites a

variable (γ ε : ℝ) (ω : Disorder) (o : ℤ)

/-- Nonlinear energy at one spin row. The bare field contribution has
already been removed. -/
def energyShift (N k : ℕ) (s : Config L) :=
  (snapshot γ ω o L N (extended ε) k).energy s - bareEnergy ω o s

private theorem shift_flip {K k : ℕ} (hk : k ≤ K) (i z : Fin L) (s : Config L) (x : ℝ) :
    let Ω := Multiscale.vary ω (o+z.val) x
    energyShift γ ε Ω o N k (flip s i) - energyShift γ ε Ω o N k s =
      ∑ j ∈ bands K k, ∑ a ∈ siteKeys L N K (j.val+1) i,
        (lineRow γ ε ω o z a (flip s i) x - lineRow γ ε ω o z a s x) := by
  dsimp only
  simp only [energyShift, energy_bands γ _ o _ hk, add_sub_cancel_left, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  symm
  apply sum_subset (filter_subset ..)
  intro a ha miss
  have hi : i ∉ supportSites a := fun h => miss (mem_filter.mpr ⟨ha,h⟩)
  exact sub_eq_zero.mpr (spin_eq hi γ ε _ o s)

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}

/-- The nonlinear tree-subtracted column map on a longitudinal field line.
For an interval of a spin path, its inner sum telescopes the energy shifts
between the two endpoints using that interval's own snapshot. -/
def treeRemainder (N : ℕ) (z : Fin L) (sites : Fin n → Fin L) (rows : Fin n → Config L)
    (J : κ → Finset (Fin n)) (stage : κ → ℕ) (w : κ) (x : ℝ) :=
  let Ω := Multiscale.vary ω (o+z.val) x
  (GraphTreeJacobian.treeMatrix J *ᵥ fun u => ∑ j ∈ J u,
    (energyShift γ ε Ω o N (stage u) (flip (rows j) (sites j)) -
      energyShift γ ε Ω o N (stage u) (rows j))) w

/-- The physical column estimate from two geometric bounds on the actual
installed keys. All analytic inputs, the hereditary degree prefixes and
the representation of the remainder are derived from the snapshots. -/
theorem snapshot_column (N K : ℕ) (z : Fin L) (sites : Fin n → Fin L)
    (rows : Fin n → Config L) (J : κ → Finset (Fin n)) (stage : κ → ℕ)
    (stages : ∀ u, stage u ≤ K)
    (lam : ∀ u v, Disjoint (J u) (J v) ∨ J u ⊆ J v ∨ J v ⊆ J u)
    (inj : Function.Injective J) (nested : ∀ u v, J u ⊂ J v → stage u ≤ stage v)
    (he : 0 < ε) (small : ε ≤ 1) (seed : ∀ i : Fin L, |γ * transverse ω (o+i.val)| ≤ ε^19)
    (R : ℕ → ℕ) {A P : ℝ} (hA : 0 ≤ A) (hP : 1 ≤ P)
    (count : ∀ m, ((siteKeys L N K m z).card : ℝ) ≤ A^m)
    (diam : ∀ m a, a ∈ degreeKeys L N K m → ∀ i ∈ supportSites a,
      z ∈ supportSites a → |(i.val : ℤ) - z.val| ≤ R m)
    (width : ∀ m ≥ 1, (2*(R m)+1 : ℝ) ≤ P^m) (room : P*(22*A*ε^17) < 1/100)
    (good : (o+z.val) ∈ onceVisited (fun j => o+(sites j).val) \
      overloadedWith (fun j => o+(sites j).val) (kernel (cut K) R (22*A*ε^17))
        (P*(22*A*ε^17)/(1-P*(22*A*ε^17))) 32) (x : ℝ) :
    (∑ w, |deriv (treeRemainder γ ε ω o N z sites rows J stage w) x|) ≤
      198*(P*(22*A*ε^17)/(1-P*(22*A*ε^17))) := by
  classical
  let v (j : Fin n) : ℤ := o+(sites j).val
  let S (i : Fin (cut K)) (j : Fin n) := siteKeys L N K (i.val+1) (sites j)
  let reads (i : Fin (cut K)) (j : Fin n) := (S i j).filter (fun a => z ∈ supportSites a)
  let f (j : Fin n) (a : InstallKey L N) := lineRow γ ε ω o z a (rows j)
  let g (j : Fin n) (a : InstallKey L N) := lineRow γ ε ω o z a (flip (rows j) (sites j))
  let U (u : κ) := bands K (stage u)
  let old := priorGap γ ε ω o (o+z.val) L N K
  have slope : 22*A*ε^17 ≤ 1/7 := by
    have h := le_mul_of_one_le_left (by positivity : 0 ≤ 22*A*ε^17) hP
    linarith
  have gaps : ∀ D, old D → ContDiff ℝ 1 D ∧ ∀ t, |deriv D t| ≤ 3 := by
    rintro _ ⟨r,hr,b,s,rfl⟩
    exact snapshot_gap_slope γ ε ω o z N he small hA slope seed K
      (fun m => siteKeys L N K m z)
      (fun _ _ ha miss => lineRow_deriv_of_notMem (fun h => miss (mem_filter.mpr ⟨ha,h⟩)) γ ε ω o)
      (fun m => (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (count m))
      r hr.le s (s+(families L N r).flip b.val)
  have word (i : Fin (cut K)) (j : Fin n) (a : InstallKey L N) (ha : a ∈ S i j)
      (s : Config L) : ClassWord ε old (i.val+1) 0 (lineRow γ ε ω o z a s) := by
    obtain ⟨key,_⟩ := mem_filter.mp ha
    obtain ⟨mem,deg⟩ := mem_filter.mp key
    have hr := ((mem_prefix ..).mp mem).1
    have w := snapshot_word γ ε ω o (o+z.val) L N seed a.1 a.2 s
    change keyDegree L N a = i.val+1 at deg
    rw [← deg]
    exact w.mono (fun _ ⟨r,h,b,t,eq⟩ => ⟨r,h.trans hr,b,t,eq⟩)
  have window (i : Fin (cut K)) (j : Fin n) (far : (R (i.val+1) : ℤ) < |v j - (o+z.val)|) :
      reads i j = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨change, pivot⟩ := mem_filter.mp ha
    obtain ⟨mem,site⟩ := mem_filter.mp change
    exact (not_le.mpr far) (by simpa [v] using diam _ a mem _ site pivot)
  have col := increment_column v (o+z.val) R he small hA (zero_le_one.trans hP) gaps
    S reads (fun _ => f) (fun _ => g)
    (fun i j a ha => word i j a ha _) (fun i j a ha => word i j a ha _)
    (fun i j => by
      apply le_trans _ (count (i.val+1))
      apply Nat.cast_le.mpr (card_le_card ?_)
      intro a ha
      obtain ⟨hs,hr⟩ := mem_inter.mp ha
      exact mem_filter.mpr ⟨(mem_filter.mp hs).1,(mem_filter.mp hr).2⟩)
    window (fun i j a ha miss t => by
      have hz : z ∉ supportSites a := fun h => miss (mem_filter.mpr ⟨ha,h⟩)
      exact ⟨lineRow_deriv_of_notMem hz γ ε ω o _ t, lineRow_deriv_of_notMem hz γ ε ω o _ t⟩)
    width (by linarith) good J lam inj U (fun u v sub i hi => mem_filter.mpr
      ⟨mem_univ _, (mem_filter.mp hi).2.trans_le (monotone_nat_of_le_succ cut_mono (nested u v sub))⟩) x
  let F (i : Fin (cut K)) (j : Fin n) (t : ℝ) := ∑ a ∈ S i j, (g j a t - f j a t)
  have dF (i : Fin (cut K)) (j : Fin n) : HasDerivAt (F i j) (deriv (F i j) x) x := by
    apply DifferentiableAt.hasDerivAt
    apply DifferentiableAt.fun_sum
    intro a ha
    have diff (s : Config L) := ((word i j a ha s).response he small
      (by norm_num : (0:ℝ) ≤ 3) gaps).smooth.differentiable (by norm_num) x
    exact (diff _).sub (diff _)
  have repr (w : κ) : treeRemainder γ ε ω o N z sites rows J stage w =
      fun t => ∑ u, GraphTreeJacobian.treeMatrix J w u *
        ∑ i ∈ U u, ∑ j ∈ J u, F i j t := by
    funext t
    apply sum_congr rfl
    intro u _
    congr 1
    rw [sum_comm]
    exact sum_congr rfl (fun j _ => shift_flip γ ε ω o (stages u) (sites j) z (rows j) t)
  have deriv_eq (w : κ) := (HasDerivAt.fun_sum fun (u : κ) (_ : u ∈ univ) =>
    (HasDerivAt.fun_sum fun i (_ : i ∈ U u) =>
      HasDerivAt.fun_sum fun j (_ : j ∈ J u) => dF i j).const_mul (GraphTreeJacobian.treeMatrix J w u)).deriv
  simpa only [repr, deriv_eq, Matrix.mulVec, dotProduct, F] using col

/-- For a fixed box and finite prefix the column is strictly below two
under an explicit smallness condition, with no geometric hypotheses.
These crude constants depend on the volume and the working prefix. -/
theorem finite_snapshot_column (N K : ℕ) (z : Fin L) (sites : Fin n → Fin L)
    (rows : Fin n → Config L) (J : κ → Finset (Fin n)) (stage : κ → ℕ)
    (stages : ∀ u, stage u ≤ K)
    (lam : ∀ u v, Disjoint (J u) (J v) ∨ J u ⊆ J v ∨ J v ⊆ J u)
    (inj : Function.Injective J) (nested : ∀ u v, J u ⊂ J v → stage u ≤ stage v)
    (he : 0 < ε) (small : ε ≤ 1) (seed : ∀ i : Fin L, |γ * transverse ω (o+i.val)| ≤ ε^19) :
    let A : ℝ := (installedPrefix L N K).card+1
    let P : ℝ := 2*L+1
    let t := 22*A*ε^17
    let v := fun j => o+(sites j).val
    P*t < 1/100 → (o+z.val) ∈ onceVisited v \
      overloadedWith v (kernel (cut K) (fun _ => L) t) (P*t/(1-P*t)) 32 →
    ∀ x, (∑ w, |deriv (treeRemainder γ ε ω o N z sites rows J stage w) x|) < 2 := by
  intro A P t v room good x
  have a1 : 1 ≤ A := by dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) (installedPrefix L N K).card]
  have p1 : 1 ≤ P := by dsimp [P]; linarith [Nat.cast_nonneg (α := ℝ) L]
  apply (snapshot_column γ ε ω o N K z sites rows J stage stages lam inj nested he small seed
    (fun _ => L) (zero_le_one.trans a1) p1 ?_ ?_ ?_ room good x).trans_lt (column_lt_two room)
  · intro m
    rcases m with _ | m
    · have hz : degreeKeys L N K 0 = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        obtain ⟨mem,eq⟩ := mem_filter.mp ha
        exact (Nat.ne_of_gt (prefix_degree L N K mem).1) eq
      simp [siteKeys, hz]
    · have sub : siteKeys L N K (m+1) z ⊆ installedPrefix L N K :=
        (filter_subset ..).trans (filter_subset ..)
      calc
        _ ≤ ((installedPrefix L N K).card : ℝ) := Nat.cast_le.mpr (card_le_card sub)
        _ ≤ A := by dsimp [A]; linarith
        _ ≤ A^(m+1) := by simpa using pow_le_pow_right₀ a1 (Nat.le_add_left 1 m)
  · intro _ _ _ i _ _
    rw [abs_le]
    have hi := i.isLt
    have hz := z.isLt
    constructor <;> omega
  · intro m hm
    simpa using pow_le_pow_right₀ p1 hm

end ImbrieModel.GraphRotation
