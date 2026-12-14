import imbrie.PPDefs
import imbrie.QPRun

/-! # QPCompStageA · COMP1, generic part: objects, gaps, zero-gap plan folds, owners

Package COMP1 of `QP_workorder.md` (Theorem R for one register step). This file has the pieces that
do not look at the register step:

* `ivObj`, `objOf`: register objects as machine objects (`QPRun.waitObj`, `QPRun.coreObj`);
* `gap_ivObj`: the machine gap (`PR.gapI`) is the register gap (`Iv.gap`);
* `legal_of_mergeLegal`: `PP.MergeLegal` (A5) gives `CD.Object.Legal` under `Ageom ≤ M.Ag`,
  `G ≤ M.G`, `M.p = par.p`;
* `foldJ`: a plan joined, one at a time, with further plans inside its interval (the zero-gap joins
  of CP2-R §4);
* `exists_owners`: the deletion-minimal retained family and the owner reassignment of CP2-R §2. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QPCompStage

open ImbrieModel PP

/-! ## Register objects as machine objects -/

/-- The machine object with the interval `I`, requirement `r` and flag `w`. -/
def ivObj (I : Iv) (r : ℕ) (w : Bool) : CD.Object := ⟨I.lo, I.hi, I.le, r, w⟩

theorem waitObj_eq (w : Wait) : QPRun.waitObj w = ivObj w.iv w.req true := rfl

theorem coreObj_eq (P : Core) : QPRun.coreObj P = ivObj P.iv P.tag false := rfl

/-- An operational object of the register as a machine object. -/
def objOf : Obj → CD.Object
  | .wait w => QPRun.waitObj w
  | .core P => QPRun.coreObj P

theorem obj_ext {a b : CD.Object} (h1 : a.lo = b.lo) (h2 : a.hi = b.hi) (h3 : a.req = b.req)
    (h4 : a.wait = b.wait) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; cases h4; rfl

theorem ivObj_len (I : Iv) (r : ℕ) (w : Bool) : (ivObj I r w).len = I.len := rfl

theorem ivObj_mass (I : Iv) (r : ℕ) (w : Bool) : (ivObj I r w).mass = max I.len r := rfl

theorem objOf_mass (x : Obj) : (objOf x).mass = x.mass := by
  cases x <;> rfl

theorem objOf_lo (x : Obj) : (objOf x).lo = x.iv.lo := by cases x <;> rfl

theorem objOf_hi (x : Obj) : (objOf x).hi = x.iv.hi := by cases x <;> rfl

theorem objOf_wait (x : Obj) : (objOf x).wait = x.isWait := by cases x <;> rfl

/-- The machine gap of two interval objects is the register gap. -/
theorem gap_ivObj (I J : Iv) (r r' : ℕ) (w w' : Bool) :
    (ivObj I r w).gap (ivObj J r' w') = (I.gap J : ℤ) := by
  have hI := I.le
  have hJ := J.le
  unfold CD.Object.gap PR.gapI Iv.gap ivObj
  simp only
  rw [Int.toNat_of_nonneg (le_max_left _ _)]
  omega

theorem gap_objOf (x y : Obj) : (objOf x).gap (objOf y) = (x.iv.gap y.iv : ℤ) := by
  cases x <;> cases y <;> exact gap_ivObj _ _ _ _ _ _

/-- **A5's legality is the machine's** (CP2-R §5): `MergeLegal` with `A_geom`, `G` gives
`Object.Legal` for `M.Ag ≥ A_geom`, `M.G ≥ G`, `M.p = p`. -/
theorem legal_of_mergeLegal (M : CD.Params) (par : RegParams) (hp : M.p = par.p)
    (hAg : par.Ageom ≤ M.Ag) (hG : par.G ≤ M.G) {x y : Obj} (h : MergeLegal par x y) :
    CD.Object.Legal M.toGeometry (objOf x) (objOf y) := by
  obtain ⟨hw, hgap, hl, hr⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [objOf_wait, objOf_wait]; exact hw
  · rw [gap_objOf, objOf_mass, objOf_mass]
    have h1 : ((x.iv.gap y.iv : ℤ) : ℝ) = (x.iv.gap y.iv : ℝ) := by push_cast; rfl
    rw [h1]
    change _ ≤ M.Ag * _ ^ M.p
    rw [hp]
    refine hgap.trans (mul_le_mul_of_nonneg_right hAg ?_)
    exact Real.rpow_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
  · intro hx
    rw [objOf_wait] at hx
    rw [objOf_mass, objOf_mass]
    refine (hl hx).trans (mul_le_mul_of_nonneg_right hG (Nat.cast_nonneg _))
  · intro hy
    rw [objOf_wait] at hy
    rw [objOf_mass, objOf_mass]
    refine (hr hy).trans (mul_le_mul_of_nonneg_right hG (Nat.cast_nonneg _))

/-! ## Zero-gap folds of plans -/

/-- Join `b` with the plans of `L`, one at a time, the accumulated plan on the left. -/
def foldJ {ι : Type*} (b : CD.Plan ι) (L : List (CD.Plan ι)) : CD.Plan ι :=
  L.foldl (fun acc p => .join acc p) b

theorem foldJ_cons {ι : Type*} (b p : CD.Plan ι) (L : List (CD.Plan ι)) :
    foldJ b (p :: L) = foldJ (.join b p) L := rfl

theorem foldJ_atoms {ι : Type*} [DecidableEq ι] (L : List (CD.Plan ι)) :
    ∀ b : CD.Plan ι, (foldJ b L).atoms = b.atoms ∪ L.foldr (fun p s => p.atoms ∪ s) ∅ := by
  induction L with
  | nil => intro b; exact (Finset.union_empty _).symm
  | cons p L ih =>
    intro b
    rw [foldJ_cons, ih]
    simp only [CD.Plan.atoms, List.foldr_cons]
    ext u
    simp only [Finset.mem_union]
    tauto

theorem mem_foldr_atoms {ι : Type*} [DecidableEq ι] (L : List (CD.Plan ι)) (u : ι) :
    u ∈ L.foldr (fun p s => p.atoms ∪ s) ∅ ↔ ∃ p ∈ L, u ∈ p.atoms := by
  induction L with
  | nil => simp only [List.foldr_nil, Finset.notMem_empty, List.not_mem_nil, false_and, exists_false]
  | cons p L ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨q, hq, h⟩)
      · exact ⟨p, Or.inl rfl, h⟩
      · exact ⟨q, Or.inr hq, h⟩
    · rintro ⟨q, rfl | hq, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, hq, h⟩

theorem mem_foldJ_atoms {ι : Type*} [DecidableEq ι] (b : CD.Plan ι) (L : List (CD.Plan ι))
    (u : ι) : u ∈ (foldJ b L).atoms ↔ u ∈ b.atoms ∨ ∃ p ∈ L, u ∈ p.atoms := by
  rw [foldJ_atoms, Finset.mem_union, mem_foldr_atoms]

/-- The value of a zero-gap fold: the interval and flag of the base (waiting), the requirement the
largest one. -/
theorem foldJ_eval {ι : Type*} (old : ι → CD.Object) (L : List (CD.Plan ι)) :
    ∀ (b : CD.Plan ι) (A : CD.Object), b.eval old = A → A.wait = true →
      (∀ p ∈ L, A.lo ≤ (p.eval old).lo ∧ (p.eval old).hi ≤ A.hi) →
      ∃ r : ℕ, (foldJ b L).eval old = ivObj ⟨A.lo, A.hi, A.ordered⟩ r true ∧ A.req ≤ r ∧
        (∀ p ∈ L, (p.eval old).req ≤ r) ∧ (r = A.req ∨ ∃ p ∈ L, r = (p.eval old).req) := by
  induction L with
  | nil =>
    intro b A hb hw _
    refine ⟨A.req, ?_, le_rfl, (fun _ h => nomatch h), Or.inl rfl⟩
    rw [foldJ, List.foldl_nil, hb]
    exact obj_ext rfl rfl rfl hw
  | cons p L ih =>
    intro b A hb hw hin
    have hp := hin p List.mem_cons_self
    set A' : CD.Object := (b.join p).eval old with hA'
    have hA'e : A' = ivObj ⟨A.lo, A.hi, A.ordered⟩ (max A.req (p.eval old).req) true := by
      rw [hA']
      simp only [CD.Plan.eval, hb, CD.Object.join, ivObj]
      apply obj_ext <;> simp only
      · exact min_eq_left hp.1
      · exact max_eq_left hp.2
    obtain ⟨r, h1, h2, h3, h4⟩ := ih (b.join p) A' rfl (by rw [hA'e]; rfl)
      (fun q hq => by rw [hA'e]; exact hin q (List.mem_cons_of_mem _ hq))
    have e1 : A'.req = max A.req (p.eval old).req := by rw [hA'e]; rfl
    refine ⟨r, ?_, ?_, ?_, ?_⟩
    · rw [foldJ_cons, h1, hA'e]; rfl
    · rw [e1] at h2; exact (le_max_left _ _).trans h2
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · rw [e1] at h2; exact (le_max_right _ _).trans h2
      · exact h3 q hq
    · rcases h4 with h4 | ⟨q, hq, h4⟩
      · rw [h4, e1]
        rcases max_choice A.req (p.eval old).req with h5 | h5
        · rw [h5]; exact Or.inl rfl
        · rw [h5]; exact Or.inr ⟨p, List.mem_cons_self, rfl⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, h4⟩

/-- Two objects, the second inside the interval of the first: the machine gap is `0`. -/
theorem gap_zero_of_inside {a b : CD.Object} (h1 : a.lo ≤ b.lo) (h2 : b.hi ≤ a.hi) :
    a.gap b = 0 := by
  have := a.ordered
  have := b.ordered
  unfold CD.Object.gap PR.gapI
  omega

/-- A zero-gap fold is legal: every join has gap `0`, the accumulated side is waiting, and each
processed addition has mass at most `G` times the base. -/
theorem foldJ_legal {ι : Type*} (g : CD.Geometry) (old : ι → CD.Object) (L : List (CD.Plan ι)) :
    ∀ (b : CD.Plan ι) (A : CD.Object), b.Legal g old → (b.eval old).Represents A →
      (b.eval old).wait = true →
      (∀ p ∈ L, p.Legal g old) →
      (∀ p ∈ L, A.lo ≤ (p.eval old).lo ∧ (p.eval old).hi ≤ A.hi) →
      (∀ p ∈ L, (p.eval old).wait = false → ((p.eval old).mass : ℝ) ≤ g.G * A.mass) →
      (foldJ b L).Legal g old := by
  induction L with
  | nil => intro b A hb _ _ _ _ _; exact hb
  | cons p L ih =>
    intro b A hb hrep hw hL hin hmix
    rw [foldJ_cons]
    have hp := hin p List.mem_cons_self
    have hjr : ((b.join p).eval old).Represents A := by
      change ((b.eval old).join (p.eval old)).Represents A
      exact (CD.Object.join_left _ _).trans hrep
    refine ih (b.join p) A ⟨hb, hL p List.mem_cons_self, ?_⟩ hjr rfl
      (fun q hq => hL q (List.mem_cons_of_mem _ hq)) (fun q hq => hin q (List.mem_cons_of_mem _ hq))
      (fun q hq => hmix q (List.mem_cons_of_mem _ hq))
    refine ⟨Or.inl hw, ?_, (fun h => by rw [hw] at h; cases h), ?_⟩
    · rw [gap_zero_of_inside (hrep.lo.trans hp.1) (hp.2.trans hrep.hi)]
      simp only [Int.cast_zero]
      exact mul_nonneg g.hAg (Real.rpow_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
    · intro hpw
      refine (hmix p List.mem_cons_self hpw).trans ?_
      have hG : (0 : ℝ) ≤ g.G := zero_le_one.trans g.hG
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hrep.mass) hG

/-! ## The retained family and the owners (CP2-R §2) -/

/-- **Deletion-minimal retained family with reassigned owners** (CP2-R §2). Every member `x` of a
finite family has an original owner `f x` (a nonempty box meeting the interval of `x`). There is a
subfamily `ret` of the original owners with the same union of boxes, deletion-minimal
(`CertificatePly.Minimal`), and owners `own x ∈ ret` meeting the interval of `x`, such that every
retained key owns some member (an original owner keeps its members). -/
theorem exists_owners {X : Type*} (S : Finset X) (f : X → CD.Key) (xl xh : X → ℤ)
    (hx : ∀ x ∈ S, xl x ≤ xh x) (hf : ∀ x ∈ S, CD.lo (f x) ≤ CD.hi (f x))
    (hmeet : ∀ x ∈ S, xl x ≤ CD.hi (f x) ∧ CD.lo (f x) ≤ xh x) :
    ∃ (ret : Finset CD.Key) (own : X → CD.Key), ret ⊆ S.image f ∧
      CertificatePly.Minimal ret CD.lo CD.hi ∧
      (∀ x ∈ S, own x ∈ ret ∧ xl x ≤ CD.hi (own x) ∧ CD.lo (own x) ≤ xh x) ∧
      (∀ e ∈ ret, ∃ x ∈ S, own x = e) := by
  set E := S.image f
  let U : Finset CD.Key → Finset ℤ := fun T => T.biUnion (fun j => Finset.Icc (CD.lo j) (CD.hi j))
  let C := E.powerset.filter (fun T => U T = U E)
  have hE : E ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self E, rfl⟩
  obtain ⟨ret, hretC, hmin⟩ := Finset.exists_min_image C Finset.card ⟨E, hE⟩
  obtain ⟨hsub, hU⟩ := Finset.mem_filter.mp hretC
  rw [Finset.mem_powerset] at hsub
  have hMin : CertificatePly.Minimal ret CD.lo CD.hi := by
    intro i hi heq
    have hmem : ret.erase i ∈ C := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset i ret).trans hsub), heq.trans hU⟩
    have := hmin _ hmem
    rw [Finset.card_erase_of_mem hi] at this
    have hpos : 0 < ret.card := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  -- the point of `box (f x) ∩ I_x`
  have hpt : ∀ x ∈ S, ∃ r ∈ ret, CD.lo r ≤ max (xl x) (CD.lo (f x)) ∧
      max (xl x) (CD.lo (f x)) ≤ CD.hi r := by
    intro x hxS
    have hz : max (xl x) (CD.lo (f x)) ∈ U E := by
      refine Finset.mem_biUnion.mpr ⟨f x, Finset.mem_image_of_mem f hxS, ?_⟩
      rw [Finset.mem_Icc]
      exact ⟨le_max_right _ _, max_le (hmeet x hxS).1 (hf x hxS)⟩
    rw [← hU] at hz
    obtain ⟨r, hr, hzr⟩ := Finset.mem_biUnion.mp hz
    exact ⟨r, hr, (Finset.mem_Icc.mp hzr).1, (Finset.mem_Icc.mp hzr).2⟩
  let own : X → CD.Key := fun x =>
    if f x ∈ ret then f x else
      if h : ∃ r ∈ ret, CD.lo r ≤ max (xl x) (CD.lo (f x)) ∧ max (xl x) (CD.lo (f x)) ≤ CD.hi r
      then h.choose else f x
  refine ⟨ret, own, hsub, hMin, ?_, ?_⟩
  · intro x hxS
    by_cases h1 : f x ∈ ret
    · have e : own x = f x := by simp only [own]; rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      rw [e]
      exact ⟨h1, (hmeet x hxS).1, (hmeet x hxS).2⟩
    · have h2 := hpt x hxS
      simp only [own, h1, ↓reduceIte, h2, ↓reduceDIte]
      obtain ⟨hm, hlo, hhi⟩ := h2.choose_spec
      refine ⟨hm, (le_max_left _ _).trans hhi, hlo.trans (max_le (hx x hxS) (hmeet x hxS).2)⟩
  · intro e he
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp (hsub he)
    exact ⟨x, hxS, by simp only [own]; rw [ite_eq_left_of_eq_true _ _ (eq_true he)]⟩

end QPCompStage
