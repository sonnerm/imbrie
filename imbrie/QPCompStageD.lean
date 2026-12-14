import imbrie.PPDefs
import imbrie.QPCompStageB

/-! # QPCompStageD · COMP1: the plan state after G1

Package COMP1 (`QP_workorder.md`), CP2-R §§2, 4: the initial plans. Every old operational root is an
atom; every fresh (deduplicated, nonzero) seed interval `I` is one machine seed `(own, ⟨I, b, wait⟩)`,
joined at gap 0 with the old exposed cores that `I` hides ("an exposed core contained in a freshly
inserted seed is joined to that seed at gap zero before it is hidden"). A core inside several seed
intervals is given to the first of them (`asgOf`). -/

set_option autoImplicit false

noncomputable section

namespace QPCompStage

open ImbrieModel PP

/-- The fresh seed intervals of G1 (nonzero, identical intervals identified). -/
def seedIvs (seeds : List Seed) : List Iv :=
  ((seeds.filter (fun s => s.nz)).map Seed.iv).foldl
    (fun acc I => if I ∈ acc then acc else acc ++ [I]) []

theorem mem_seedIvs (seeds : List Seed) (I : Iv) :
    I ∈ seedIvs seeds ↔ ∃ s ∈ seeds, s.nz = true ∧ s.iv = I := by
  unfold seedIvs
  rw [A4a.mem_dedup]
  simp only [List.not_mem_nil, false_or, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨s, ⟨hs, hnz⟩, rfl⟩; exact ⟨s, hs, hnz, rfl⟩
  · rintro ⟨s, hs, hnz, rfl⟩; exact ⟨s, ⟨hs, hnz⟩, rfl⟩

theorem g1_waiting (c : StepCfg) (R : Reg) (seeds : List Seed) :
    (R.g1 c seeds).waiting = R.waiting ++ (seedIvs seeds).map (fun I => (⟨I, c.b⟩ : Wait)) := rfl

@[simp] theorem g1_cores (c : StepCfg) (R : Reg) (seeds : List Seed) :
    (R.g1 c seeds).cores = R.cores := rfl

/-- The machine object of a fresh seed interval. -/
def seedObj (b : ℕ) (I : Iv) : CD.Object := QPRun.waitObj ⟨I, b⟩

/-- The interval of a machine object. -/
def ivOfObj (z : CD.Object) : Iv := ⟨z.lo, z.hi, z.ordered⟩

theorem ivOfObj_seedObj (b : ℕ) (I : Iv) : ivOfObj (seedObj b I) = I := rfl

/-- The seed interval a hidden old core is given to. -/
def asgOf (SI : List Iv) (P : Core) : Option Iv := SI.find? (fun J => decide (P.iv.Sub J))

/-- The old exposed cores given to `I`, as atoms. -/
def asgPlans (R : Reg) (SI : List Iv) (I : Iv) : List UPlan :=
  (R.exposedCores.filter (fun P => decide (asgOf SI P = some I))).map
    (fun P => .atom (Sum.inl (QPRun.coreObj P)))

theorem mem_asgPlans (R : Reg) (SI : List Iv) (I : Iv) (p : UPlan) :
    p ∈ asgPlans R SI I ↔ ∃ P ∈ R.exposedCores, asgOf SI P = some I ∧
      p = .atom (Sum.inl (QPRun.coreObj P)) := by
  unfold asgPlans
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨P, ⟨h1, h2⟩, rfl⟩; exact ⟨P, h1, h2, rfl⟩
  · rintro ⟨P, h1, h2, rfl⟩; exact ⟨P, ⟨h1, h2⟩, rfl⟩

/-- The inputs used after G1: the old roots and one seed per fresh interval. -/
def used0 (R : Reg) (b : ℕ) (own : CD.Object → CD.Key) (SI : List Iv) : Finset CD.Unit' :=
  (objs R).image Sum.inl ∪ (SI.map (fun I => (Sum.inr (own (seedObj b I), seedObj b I) : CD.Unit'))).toFinset

/-- The plans after G1. -/
def pl0 (R : Reg) (b : ℕ) (own : CD.Object → CD.Key) (SI : List Iv) (z : CD.Object) : UPlan :=
  if z ∈ SI.map (seedObj b) then
    foldJ (.atom (Sum.inr (own z, z))) (asgPlans R SI (ivOfObj z))
  else .atom (Sum.inl z)

/-- **The plan state after G1** (CP2-R §§2, 4). -/
theorem planInv_g1 (g : CD.Geometry) (c : StepCfg) (R : Reg) (seeds : List Seed)
    (own : CD.Object → CD.Key)
    (htag : ∀ P ∈ R.cores, P.tag < c.b) (hreq : ∀ w ∈ R.waiting, w.req < c.b) :
    PlanInv g (R.g1 c seeds) (used0 R c.b own (seedIvs seeds))
      (pl0 R c.b own (seedIvs seeds)) := by
  set SI := seedIvs seeds with hSI
  set b := c.b
  set X0 := R.g1 c seeds
  have hseedmem : ∀ z, z ∈ SI.map (seedObj b) ↔ ∃ I ∈ SI, z = seedObj b I := by
    intro z; simp only [List.mem_map]
    constructor
    · rintro ⟨I, hI, rfl⟩; exact ⟨I, hI, rfl⟩
    · rintro ⟨I, hI, rfl⟩; exact ⟨I, hI, rfl⟩
  -- exposed cores of `X0`
  have hexp : ∀ P, P ∈ X0.exposedCores ↔ P ∈ R.exposedCores ∧ ∀ I ∈ SI, ¬ P.iv.Sub I := by
    intro P
    rw [API.mem_exposedCores_iff, API.mem_exposedCores_iff]
    simp only [X0, g1_cores, g1_waiting, List.mem_append, List.mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun w hw => h2 w (Or.inl hw)⟩, fun I hI hs => h2 ⟨I, b⟩ (Or.inr ⟨I, hI, rfl⟩) hs⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, ?_⟩
      rintro w (hw | ⟨I, hI, rfl⟩)
      · exact h2 w hw
      · exact h3 I hI
  have hmemX0 : ∀ z, z ∈ objs X0 ↔ (∃ w ∈ R.waiting, z = QPRun.waitObj w) ∨
      (∃ I ∈ SI, z = seedObj b I) ∨
      (∃ P ∈ R.exposedCores, (∀ I ∈ SI, ¬ P.iv.Sub I) ∧ z = QPRun.coreObj P) := by
    intro z
    rw [mem_objs]
    simp only [X0, g1_waiting, List.mem_append, List.mem_map, hexp]
    constructor
    · rintro (⟨w, hw | ⟨I, hI, rfl⟩, rfl⟩ | ⟨P, ⟨h1, h2⟩, rfl⟩)
      · exact Or.inl ⟨w, hw, rfl⟩
      · exact Or.inr (Or.inl ⟨I, hI, rfl⟩)
      · exact Or.inr (Or.inr ⟨P, h1, h2, rfl⟩)
    · rintro (⟨w, hw, rfl⟩ | ⟨I, hI, rfl⟩ | ⟨P, h1, h2, rfl⟩)
      · exact Or.inl ⟨w, Or.inl hw, rfl⟩
      · exact Or.inl ⟨⟨I, b⟩, Or.inr ⟨I, hI, rfl⟩, rfl⟩
      · exact Or.inr ⟨P, ⟨h1, h2⟩, rfl⟩
  have hnotseed_w : ∀ w ∈ R.waiting, QPRun.waitObj w ∉ SI.map (seedObj b) := by
    intro w hw hm
    obtain ⟨I, _, he⟩ := (hseedmem _).mp hm
    have := congrArg CD.Object.req he
    have := hreq w hw
    simp only [QPRun.waitObj, seedObj] at *
    omega
  have hnotseed_c : ∀ P : Core, QPRun.coreObj P ∉ SI.map (seedObj b) := by
    intro P hm
    obtain ⟨I, _, he⟩ := (hseedmem _).mp hm
    have := congrArg CD.Object.wait he
    simp [QPRun.coreObj, seedObj, QPRun.waitObj] at this
  have hpl_atom : ∀ z, z ∉ SI.map (seedObj b) → pl0 R b own SI z = .atom (Sum.inl z) :=
    fun z hz => by simp [pl0, hz]
  have hpl_seed : ∀ I ∈ SI, pl0 R b own SI (seedObj b I) =
      foldJ (.atom (Sum.inr (own (seedObj b I), seedObj b I))) (asgPlans R SI I) := by
    intro I hI
    have : seedObj b I ∈ SI.map (seedObj b) := List.mem_map_of_mem hI
    simp only [pl0, this, ↓reduceIte, ivOfObj_seedObj]
  -- facts about the assigned cores
  have hasg : ∀ P I, asgOf SI P = some I → I ∈ SI ∧ P.iv.Sub I := by
    intro P I h
    unfold asgOf at h
    exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
  have hasg_iv : ∀ P Q : Core, P.iv = Q.iv → asgOf SI P = asgOf SI Q := by
    intro P Q h; unfold asgOf; rw [h]
  have hseedAtoms : ∀ I ∈ SI, ∀ u, u ∈ (pl0 R b own SI (seedObj b I)).atoms ↔
      u = Sum.inr (own (seedObj b I), seedObj b I) ∨
        ∃ P ∈ R.exposedCores, asgOf SI P = some I ∧ u = Sum.inl (QPRun.coreObj P) := by
    intro I hI u
    rw [hpl_seed I hI, mem_foldJ_atoms]
    simp only [CD.Plan.atoms, Finset.mem_singleton]
    constructor
    · rintro (h | ⟨p, hp, hu⟩)
      · exact Or.inl h
      · obtain ⟨P, hP, ha, rfl⟩ := (mem_asgPlans R SI I p).mp hp
        simp only [CD.Plan.atoms, Finset.mem_singleton] at hu
        exact Or.inr ⟨P, hP, ha, hu⟩
    · rintro (h | ⟨P, hP, ha, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨_, (mem_asgPlans R SI I _).mpr ⟨P, hP, ha, rfl⟩, by simp [CD.Plan.atoms]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- eval
    intro z hz
    rcases (hmemX0 z).mp hz with ⟨w, hw, rfl⟩ | ⟨I, hI, rfl⟩ | ⟨P, _, _, rfl⟩
    · rw [hpl_atom _ (hnotseed_w w hw)]; rfl
    · rw [hpl_seed I hI]
      obtain ⟨r, hr1, hr2, -, hr4⟩ := foldJ_eval CD.uobj (asgPlans R SI I)
        (.atom (Sum.inr (own (seedObj b I), seedObj b I))) (seedObj b I) rfl rfl
        (by
          intro p hp
          obtain ⟨P, _, ha, rfl⟩ := (mem_asgPlans R SI I p).mp hp
          exact (hasg P I ha).2)
      have hrb : r = b := by
        rcases hr4 with h | ⟨p, hp, h⟩
        · exact h
        · obtain ⟨P, hP, _, rfl⟩ := (mem_asgPlans R SI I p).mp hp
          have h1 : (seedObj b I).req ≤ r := hr2
          have h2 := htag P ((API.mem_exposedCores R P).mp hP).1
          change r = P.tag at h
          change b ≤ r at h1
          omega
      rw [hr1, hrb]; rfl
    · rw [hpl_atom _ (hnotseed_c _)]; rfl
  · -- legal
    intro z hz
    rcases (hmemX0 z).mp hz with ⟨w, hw, rfl⟩ | ⟨I, hI, rfl⟩ | ⟨P, _, _, rfl⟩
    · rw [hpl_atom _ (hnotseed_w w hw)]; trivial
    · rw [hpl_seed I hI]
      refine foldJ_legal g CD.uobj _ _ (seedObj b I) trivial (.refl _) rfl ?_ ?_ ?_
      · intro p hp
        obtain ⟨P, _, _, rfl⟩ := (mem_asgPlans R SI I p).mp hp
        trivial
      · intro p hp
        obtain ⟨P, _, ha, rfl⟩ := (mem_asgPlans R SI I p).mp hp
        exact (hasg P I ha).2
      · intro p hp _
        obtain ⟨P, hP, ha, rfl⟩ := (mem_asgPlans R SI I p).mp hp
        change ((QPRun.coreObj P).mass : ℝ) ≤ g.G * (seedObj b I).mass
        have hlen : P.iv.len ≤ I.len := A4a.len_le_of_sub (hasg P I ha).2
        have hm : (QPRun.coreObj P).mass ≤ (seedObj b I).mass := by
          rw [QPRun.coreObj_mass]
          change max P.iv.len P.tag ≤ max I.len b
          have := htag P ((API.mem_exposedCores R P).mp hP).1
          exact max_le (hlen.trans (le_max_left _ _)) ((Nat.le_of_lt this).trans (le_max_right _ _))
        have hm' : ((QPRun.coreObj P).mass : ℝ) ≤ (seedObj b I).mass := by exact_mod_cast hm
        exact hm'.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) g.hG)
    · rw [hpl_atom _ (hnotseed_c _)]; trivial
  · -- atoms
    intro z hz u hu
    rcases (hmemX0 z).mp hz with ⟨w, hw, rfl⟩ | ⟨I, hI, rfl⟩ | ⟨P, hP, _, rfl⟩
    · rw [hpl_atom _ (hnotseed_w w hw)] at hu
      simp only [CD.Plan.atoms, Finset.mem_singleton] at hu
      subst hu
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
        ((mem_objs R _).mpr (Or.inl ⟨w, hw, rfl⟩)))
    · rcases (hseedAtoms I hI u).mp hu with rfl | ⟨P, hP, _, rfl⟩
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hI))
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
          ((mem_objs R _).mpr (Or.inr ⟨P, hP, rfl⟩)))
    · rw [hpl_atom _ (hnotseed_c _)] at hu
      simp only [CD.Plan.atoms, Finset.mem_singleton] at hu
      subst hu
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
        ((mem_objs R _).mpr (Or.inr ⟨P, hP, rfl⟩)))
  · -- cover
    intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
      rcases (mem_objs R z).mp hz with ⟨w, hw, rfl⟩ | ⟨P, hP, rfl⟩
      · refine ⟨_, (hmemX0 _).mpr (Or.inl ⟨w, hw, rfl⟩), ?_⟩
        rw [hpl_atom _ (hnotseed_w w hw)]; simp [CD.Plan.atoms]
      · by_cases hall : ∀ I ∈ SI, ¬ P.iv.Sub I
        · refine ⟨_, (hmemX0 _).mpr (Or.inr (Or.inr ⟨P, hP, hall, rfl⟩)), ?_⟩
          rw [hpl_atom _ (hnotseed_c _)]; simp [CD.Plan.atoms]
        · push Not at hall
          obtain ⟨I0, hI0, hsub0⟩ := hall
          cases ha : asgOf SI P with
          | none =>
            exfalso
            unfold asgOf at ha
            have := List.find?_eq_none.mp ha I0 hI0
            simp only [decide_eq_true_eq] at this
            exact this hsub0
          | some I =>
            have hI := (hasg P I ha).1
            refine ⟨seedObj b I, (hmemX0 _).mpr (Or.inr (Or.inl ⟨I, hI, rfl⟩)), ?_⟩
            exact (hseedAtoms I hI _).mpr (Or.inr ⟨P, hP, ha, rfl⟩)
    · obtain ⟨I, hI, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
      exact ⟨seedObj b I, (hmemX0 _).mpr (Or.inr (Or.inl ⟨I, hI, rfl⟩)),
        (hseedAtoms I hI _).mpr (Or.inl rfl)⟩
  · -- disjoint
    -- the atoms of each kind of object
    have hatomsOf : ∀ z ∈ objs X0, ∀ u ∈ (pl0 R b own SI z).atoms,
        (z ∉ SI.map (seedObj b) ∧ u = Sum.inl z) ∨
        (∃ I ∈ SI, z = seedObj b I ∧ (u = Sum.inr (own (seedObj b I), seedObj b I) ∨
          ∃ P ∈ R.exposedCores, asgOf SI P = some I ∧ u = Sum.inl (QPRun.coreObj P))) := by
      intro z hz u hu
      by_cases hs : z ∈ SI.map (seedObj b)
      · obtain ⟨I, hI, rfl⟩ := (hseedmem z).mp hs
        exact Or.inr ⟨I, hI, rfl, (hseedAtoms I hI u).mp hu⟩
      · rw [hpl_atom z hs] at hu
        simp only [CD.Plan.atoms, Finset.mem_singleton] at hu
        exact Or.inl ⟨hs, hu⟩
    intro z1 hz1 z2 hz2 hne
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    -- a non-seed object `coreObj P` of `X0` is not given to any seed interval
    have hnonseed_core : ∀ z ∈ objs X0, z ∉ SI.map (seedObj b) → ∀ P ∈ R.exposedCores,
        ∀ I, asgOf SI P = some I → z ≠ QPRun.coreObj P := by
      intro z hz hs P _ I ha e
      rcases (hmemX0 z).mp hz with ⟨w, _, rfl⟩ | ⟨J, hJ, rfl⟩ | ⟨Q, _, hQ, rfl⟩
      · have := congrArg CD.Object.wait e; simp [QPRun.waitObj, QPRun.coreObj] at this
      · exact hs (List.mem_map_of_mem hJ)
      · have hiv : Q.iv = P.iv :=
          iv_eq_of (congrArg CD.Object.lo e) (congrArg CD.Object.hi e)
        exact hQ I (hasg P I ha).1 (hiv ▸ (hasg P I ha).2)
    have A1 := hatomsOf z1 hz1 u hu1
    have A2 := hatomsOf z2 hz2 u hu2
    rcases A1 with ⟨hs1, e1⟩ | ⟨I1, hI1, rfl, h1⟩ <;>
      rcases A2 with ⟨hs2, e2⟩ | ⟨I2, hI2, rfl, h2⟩
    · exact hne (Sum.inl.inj (e1.symm.trans e2))
    · rcases h2 with h2 | ⟨P, hP, ha, h2⟩
      · rw [e1] at h2; cases h2
      · exact hnonseed_core z1 hz1 hs1 P hP I2 ha (Sum.inl.inj (e1.symm.trans h2))
    · rcases h1 with h1 | ⟨P, hP, ha, h1⟩
      · rw [h1] at e2; cases e2
      · rw [h1] at e2
        exact hnonseed_core z2 hz2 hs2 P hP I1 ha (Sum.inl.inj e2).symm
    · rcases h1 with h1 | ⟨P, hP, ha, h1⟩ <;> rcases h2 with h2 | ⟨Q, hQ, hb, h2⟩
      · rw [h1] at h2
        have := congrArg Prod.snd (Sum.inr.inj h2)
        exact hne this
      · rw [h1] at h2; cases h2
      · rw [h1] at h2; cases h2
      · rw [h1] at h2
        have e := Sum.inl.inj h2
        have hiv : P.iv = Q.iv :=
          iv_eq_of (congrArg CD.Object.lo e) (congrArg CD.Object.hi e)
        rw [hasg_iv P Q hiv, hb] at ha
        cases ha
        exact hne rfl

end QPCompStage
