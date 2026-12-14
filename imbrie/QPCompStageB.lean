import imbrie.PPDefs
import imbrie.QPCompStageA

/-! # QPCompStageB · COMP1: the plan state of a register and its two moves

Package COMP1 (`QP_workorder.md`), CP2-R §4 ("binary plans faithfully record every register move").

A **plan state** of an intermediate register `X` is a map `pl` from machine objects to plans over the
stage's inputs (`CD.Unit'`: old roots and seeds) such that, on the operational objects of `X`
(`objs X`, the roots of `QPRun.compile X`):

* `eval`: the plan of `x` evaluates to `x` (faithful: interval, requirement and flag);
* `legal`: every join of the plan is `Object.Legal`;
* `atoms`/`cover`: the atoms of the plans are exactly the inputs used so far (`Used`);
* `disj`: plans of different objects have disjoint atoms.

`planInv_merge` and `planInv_raise` carry a plan state over `Reg.merge` (the chosen pair first,
then every object inside the hull at gap 0) and over `Reg.raise` (the old plan joined with the
raise seed `⟨C, b, wait⟩`). The requirement of a merge is matched exactly under the **closure
hypothesis** `MergeClosed`: every hidden core inside the hull has a waiting object inside the hull
with requirement at least its tag. `HiddenTag` (CP2_Judge_Register point 4) plus geometry gives it
(`mergeClosed_of_disjoint` for the rounds; the G2 case is in `QPCompStageC`). -/

set_option autoImplicit false

noncomputable section

namespace QPCompStage

open ImbrieModel PP

/-! ## The objects of a register -/

/-- The operational objects of a register as machine objects. -/
def objs (X : Reg) : Finset CD.Object := (QPRun.compile X).roots

theorem mem_objs (X : Reg) (z : CD.Object) :
    z ∈ objs X ↔ (∃ w ∈ X.waiting, z = QPRun.waitObj w) ∨
      (∃ P ∈ X.exposedCores, z = QPRun.coreObj P) := by
  unfold objs QPRun.compile
  simp only [List.mem_toFinset, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨w, hw, rfl⟩ | ⟨P, hP, rfl⟩)
    · exact Or.inl ⟨w, hw, rfl⟩
    · exact Or.inr ⟨P, hP, rfl⟩
  · rintro (⟨w, hw, rfl⟩ | ⟨P, hP, rfl⟩)
    · exact Or.inl ⟨w, hw, rfl⟩
    · exact Or.inr ⟨P, hP, rfl⟩

theorem mem_objs_iff_ops (X : Reg) (z : CD.Object) : z ∈ objs X ↔ ∃ y ∈ X.ops, z = objOf y := by
  rw [mem_objs]
  constructor
  · rintro (⟨w, hw, rfl⟩ | ⟨P, hP, rfl⟩)
    · exact ⟨.wait w, (API.mem_ops X _).mpr (Or.inl ⟨w, hw, rfl⟩), rfl⟩
    · exact ⟨.core P, (API.mem_ops X _).mpr (Or.inr ⟨P, hP, rfl⟩), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rcases (API.mem_ops X y).mp hy with ⟨w, hw, rfl⟩ | ⟨P, hP, rfl⟩
    · exact Or.inl ⟨w, hw, rfl⟩
    · exact Or.inr ⟨P, hP, rfl⟩

theorem objOf_mem {X : Reg} {y : Obj} (hy : y ∈ X.ops) : objOf y ∈ objs X :=
  (mem_objs_iff_ops X _).mpr ⟨y, hy, rfl⟩

/-- The object lies inside the interval `h`. -/
def InIv (z : CD.Object) (h : Iv) : Prop := h.lo ≤ z.lo ∧ z.hi ≤ h.hi

instance (z : CD.Object) (h : Iv) : Decidable (InIv z h) := by unfold InIv; infer_instance

theorem iv_eq_of {I J : Iv} (h1 : I.lo = J.lo) (h2 : I.hi = J.hi) : I = J := by
  cases I; cases J; cases h1; cases h2; rfl

/-! ## Plan states -/

abbrev UPlan := CD.Plan CD.Unit'

/-- **The plan state** of an intermediate register (see the module doc). -/
structure PlanInv (g : CD.Geometry) (X : Reg) (Used : Finset CD.Unit') (pl : CD.Object → UPlan) :
    Prop where
  eval : ∀ x ∈ objs X, (pl x).eval CD.uobj = x
  legal : ∀ x ∈ objs X, (pl x).Legal g CD.uobj
  atoms : ∀ x ∈ objs X, (pl x).atoms ⊆ Used
  cover : ∀ u ∈ Used, ∃ x ∈ objs X, u ∈ (pl x).atoms
  disj : ∀ x ∈ objs X, ∀ y ∈ objs X, x ≠ y → Disjoint (pl x).atoms (pl y).atoms

/-! ## The hidden-tag invariant and the closure of a merge -/

/-- **The hidden-tag invariant** (CP2_Judge_Register point 4): the requirement of a waiting object
dominates the tag of every core inside it. -/
def HiddenTag (R : Reg) : Prop :=
  ∀ w ∈ R.waiting, ∀ P ∈ R.cores, P.iv.Sub w.iv → P.tag ≤ w.req

/-- Every waiting requirement is at most `n`. -/
def ReqLe (n : ℕ) (R : Reg) : Prop := ∀ w ∈ R.waiting, w.req ≤ n

/-- **Closure of a merge hull**: every hidden core inside the hull has a waiting object inside the
hull whose requirement is at least its tag. Then the plan join of the objects inside the hull has
the physical requirement `mergeReq` (which reads every core inside the hull, hidden or not). -/
def MergeClosed (X : Reg) (h : Iv) : Prop :=
  ∀ P ∈ X.cores, P.iv.Sub h → X.hiddenB P = true → ∃ w ∈ X.waiting, w.iv.Sub h ∧ P.tag ≤ w.req

theorem mergeClosed_of_sub (X : Reg) (h : Iv) (hHT : HiddenTag X)
    (hsub : ∀ P ∈ X.cores, P.iv.Sub h → ∀ w ∈ X.waiting, P.iv.Sub w.iv → w.iv.Sub h) :
    MergeClosed X h := by
  intro P hP hPh hhid
  obtain ⟨w, hw, hPw⟩ := (API.hiddenB_eq_true_iff X P).mp hhid
  exact ⟨w, hw, hsub P hP hPh w hw hPw, hHT w hw P hP hPw⟩

/-- An interval meeting `h` and not inside it contains an end of `h`. -/
theorem end_mem_of_meets {w h : Iv} (hm : w.Meets h) (hn : ¬ w.Sub h) :
    (w.lo ≤ h.lo ∧ h.lo ≤ w.hi) ∨ (w.lo ≤ h.hi ∧ h.hi ≤ w.hi) := by
  unfold Iv.Meets at hm
  unfold Iv.Sub at hn
  have := h.le
  omega

/-- **Closure in a round** (CP2-R §4, the stops): waiting intervals pairwise disjoint, (K4), the
hidden-tag invariant, and the hull of two operational objects. -/
theorem mergeClosed_of_disjoint (X : Reg) (hHT : HiddenTag X) (hK4 : X.K4)
    (hd : X.waiting.Pairwise (fun w w' => ¬ w.iv.Meets w'.iv)) (x y : Obj) (hx : x ∈ X.ops)
    (hy : y ∈ X.ops) : MergeClosed X (x.iv.hull y.iv) := by
  apply mergeClosed_of_sub X _ hHT
  intro P hP hPh w hw hPw
  by_contra hn
  have hdsym : ∀ w1 ∈ X.waiting, ∀ w2 ∈ X.waiting, w1 ≠ w2 → ¬ w1.iv.Meets w2.iv := by
    have : Std.Symm (fun w w' : Wait => ¬ w.iv.Meets w'.iv) :=
      ⟨fun a b hab hm => hab ⟨hm.2, hm.1⟩⟩
    intro w1 h1 w2 h2 hne
    exact hd.forall h1 h2 hne
  have hm : w.iv.Meets (x.iv.hull y.iv) := by
    have := P.iv.le
    unfold Iv.Sub at hPh hPw
    unfold Iv.Meets
    omega
  -- the end of the hull inside `w` belongs to `x` or `y`
  have hxin : x.iv.Sub (x.iv.hull y.iv) := A1Fuel.Sub_hull_left _ _
  have hyin : y.iv.Sub (x.iv.hull y.iv) := A1Fuel.Sub_hull_right _ _
  have key : ∀ z ∈ X.ops, z.iv.Sub (x.iv.hull y.iv) → w.iv.Meets z.iv → False := by
    intro z hz hzs hwz
    rcases (API.mem_ops X z).mp hz with ⟨v, hv, rfl⟩ | ⟨Q, hQ, rfl⟩
    · by_cases hvw : w = v
      · subst hvw; exact hn hzs
      · exact hdsym w hw v hv hvw hwz
    · obtain ⟨hQc, hQe⟩ := (API.mem_exposedCores X Q).mp hQ
      have hsub : Q.iv.Sub w.iv := hK4 w hw Q hQc ⟨hwz.2, hwz.1⟩
      have : X.hiddenB Q = true := (API.hiddenB_eq_true_iff X Q).mpr ⟨w, hw, hsub⟩
      rw [hQe] at this
      cases this
  rcases end_mem_of_meets hm hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- `h.lo` is the left end of `x` or of `y`
    have hlo : (x.iv.hull y.iv).lo = min x.iv.lo y.iv.lo := rfl
    rcases min_choice x.iv.lo y.iv.lo with e | e
    · refine key x hx hxin ⟨?_, ?_⟩ <;> · have := x.iv.le; omega
    · refine key y hy hyin ⟨?_, ?_⟩ <;> · have := y.iv.le; omega
  · have hhi : (x.iv.hull y.iv).hi = max x.iv.hi y.iv.hi := rfl
    rcases max_choice x.iv.hi y.iv.hi with e | e
    · refine key x hx hxin ⟨?_, ?_⟩ <;> · have := x.iv.le; omega
    · refine key y hy hyin ⟨?_, ?_⟩ <;> · have := y.iv.le; omega

theorem hiddenTag_merge (X : Reg) (h : Iv) (hHT : HiddenTag X) : HiddenTag (X.merge h) := by
  intro w hw P hP hPw
  rw [API.merge_cores] at hP
  rcases (API.mem_merge_waiting X h w).mp hw with ⟨hw', _⟩ | rfl
  · exact hHT w hw' P hP hPw
  · exact API.le_mergeReq_core hP hPw

theorem hiddenTag_raise (X : Reg) (C : Iv) (b : ℕ) (hHT : HiddenTag X)
    (htag : ∀ P ∈ X.cores, P.tag ≤ b) : HiddenTag (X.raise C b) := by
  intro w hw P hP hPw
  rw [API.raise_cores] at hP
  rcases (API.mem_raise_waiting X C b w).mp hw with ⟨v, hv, _, rfl⟩ | ⟨v, hv, _, rfl⟩
  · exact hHT w hv P hP hPw
  · exact htag P hP

/-! ## The merge move -/

/-- The objects of a merged register: the new waiting object, and the old ones not inside the hull. -/
theorem mem_objs_merge (X : Reg) (h : Iv) (z : CD.Object) :
    z ∈ objs (X.merge h) ↔
      z = QPRun.waitObj ⟨h, API.mergeReq X h⟩ ∨ (z ∈ objs X ∧ ¬ InIv z h) := by
  rw [mem_objs, mem_objs]
  constructor
  · rintro (⟨w, hw, rfl⟩ | ⟨P, hP, rfl⟩)
    · rcases (API.mem_merge_waiting X h w).mp hw with ⟨hw', hs⟩ | rfl
      · exact Or.inr ⟨Or.inl ⟨w, hw', rfl⟩, hs⟩
      · exact Or.inl rfl
    · obtain ⟨hP', hs⟩ := (API.mem_exposedCores_merge X h P).mp hP
      exact Or.inr ⟨Or.inr ⟨P, hP', rfl⟩, hs⟩
  · rintro (rfl | ⟨⟨w, hw, rfl⟩ | ⟨P, hP, rfl⟩, hs⟩)
    · exact Or.inl ⟨_, API.merge_mem_new X h, rfl⟩
    · exact Or.inl ⟨w, API.mem_merge_waiting_of_not_sub hw hs, rfl⟩
    · exact Or.inr ⟨P, (API.mem_exposedCores_merge X h P).mpr ⟨hP, hs⟩, rfl⟩

/-- **The merge move** (CP2-R §4): join the plans of the chosen pair, then every object inside the
hull at gap 0. Needs the legality of the chosen pair (A5), a core inside the hull lighter than the
waiting member (`hfloor`, from (K5) and (W)), and the closure of the hull. -/
theorem planInv_merge (g : CD.Geometry) (X : Reg) (Used : Finset CD.Unit')
    (pl : CD.Object → UPlan) (hI : PlanInv g X Used pl) (x y : Obj) (hx : x ∈ X.ops)
    (hy : y ∈ X.ops) (hw : x.isWait = true ∨ y.isWait = true)
    (hlegal : CD.Object.Legal g (objOf x) (objOf y))
    (hfloor : ∀ P ∈ X.cores, ∀ w ∈ X.waiting, P.tag < w.mass)
    (hcl : MergeClosed X (x.iv.hull y.iv)) :
    ∃ pl' : CD.Object → UPlan, PlanInv g (X.merge (x.iv.hull y.iv)) Used pl' := by
  set h := x.iv.hull y.iv with hh
  set newObj := QPRun.waitObj ⟨h, API.mergeReq X h⟩ with hnew
  set J := (objs X).filter (fun z => InIv z h) with hJ
  set base : UPlan := .join (pl (objOf x)) (pl (objOf y)) with hbase
  set joined : UPlan := foldJ base (J.toList.map pl) with hjoined
  have hxo := objOf_mem hx
  have hyo := objOf_mem hy
  have hxin : x.iv.Sub h := A1Fuel.Sub_hull_left _ _
  have hyin : y.iv.Sub h := A1Fuel.Sub_hull_right _ _
  have hxJ : InIv (objOf x) h := by
    unfold InIv; rw [objOf_lo, objOf_hi]; exact hxin
  have hyJ : InIv (objOf y) h := by
    unfold InIv; rw [objOf_lo, objOf_hi]; exact hyin
  have hmemJ : ∀ p ∈ J.toList.map pl, ∃ z ∈ J, p = pl z := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
    exact ⟨z, Finset.mem_toList.mp hz, rfl⟩
  have hJsub : ∀ z ∈ J, z ∈ objs X ∧ InIv z h := fun z hz => Finset.mem_filter.mp hz
  -- the value of the base
  set A : CD.Object := (objOf x).join (objOf y) with hA
  have hbaseEval : base.eval CD.uobj = A := by
    simp only [hbase, CD.Plan.eval, hI.eval _ hxo, hI.eval _ hyo, hA]
  have hAlo : A.lo = h.lo := by
    simp only [hA, CD.Object.join, objOf_lo]; rfl
  have hAhi : A.hi = h.hi := by
    simp only [hA, CD.Object.join, objOf_hi]; rfl
  have hinJ : ∀ p ∈ J.toList.map pl, A.lo ≤ (p.eval CD.uobj).lo ∧ (p.eval CD.uobj).hi ≤ A.hi := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := hmemJ p hp
    rw [hI.eval z (hJsub z hz).1, hAlo, hAhi]
    exact (hJsub z hz).2
  -- the requirement of the joined plan
  obtain ⟨r, hr1, hr2, hr3, hr4⟩ := foldJ_eval CD.uobj (J.toList.map pl) base A hbaseEval rfl hinJ
  have hreqx : ∀ z ∈ objs X, InIv z h → z.req ≤ API.mergeReq X h := by
    intro z hz hzi
    rcases (mem_objs X z).mp hz with ⟨w, hw', rfl⟩ | ⟨P, hP, rfl⟩
    · exact API.le_mergeReq_wait hw' hzi
    · exact API.le_mergeReq_core ((API.mem_exposedCores X P).mp hP).1 hzi
  have hr_le : r ≤ API.mergeReq X h := by
    rcases hr4 with e | ⟨p, hp, e⟩
    · rw [e]
      exact max_le (hreqx _ hxo hxJ) (hreqx _ hyo hyJ)
    · obtain ⟨z, hz, rfl⟩ := hmemJ p hp
      rw [e, hI.eval z (hJsub z hz).1]
      exact hreqx z (hJsub z hz).1 (hJsub z hz).2
  have hzJ : ∀ z ∈ objs X, InIv z h → z.req ≤ r := by
    intro z hz hzi
    have hzJ' : z ∈ J := Finset.mem_filter.mpr ⟨hz, hzi⟩
    have := hr3 (pl z) (List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hzJ', rfl⟩)
    rwa [hI.eval z hz] at this
  have hle_r : API.mergeReq X h ≤ r := by
    apply API.mergeReq_le
    · intro w hw' hws
      exact hzJ (QPRun.waitObj w) ((mem_objs X _).mpr (Or.inl ⟨w, hw', rfl⟩)) hws
    · intro P hP hPs
      cases hhid : X.hiddenB P
      · exact hzJ (QPRun.coreObj P)
          ((mem_objs X _).mpr (Or.inr ⟨P, (API.mem_exposedCores X P).mpr ⟨hP, hhid⟩, rfl⟩)) hPs
      · obtain ⟨w, hw', hws, ht⟩ := hcl P hP hPs hhid
        exact ht.trans (hzJ (QPRun.waitObj w) ((mem_objs X _).mpr (Or.inl ⟨w, hw', rfl⟩)) hws)
  have hjoinedEval : joined.eval CD.uobj = newObj := by
    rw [hjoined, hr1, le_antisymm hr_le hle_r, hnew, waitObj_eq]
    congr 1
    exact iv_eq_of hAlo hAhi
  -- `newObj` is inside the hull
  have hnewIn : InIv newObj h := ⟨le_rfl, le_rfl⟩
  -- the atoms of the joined plan
  have hjat : ∀ u, u ∈ joined.atoms ↔ ∃ z ∈ J, u ∈ (pl z).atoms := by
    intro u
    rw [hjoined, mem_foldJ_atoms]
    constructor
    · rintro (hu | ⟨p, hp, hu⟩)
      · simp only [hbase, CD.Plan.atoms, Finset.mem_union] at hu
        rcases hu with hu | hu
        · exact ⟨objOf x, Finset.mem_filter.mpr ⟨hxo, hxJ⟩, hu⟩
        · exact ⟨objOf y, Finset.mem_filter.mpr ⟨hyo, hyJ⟩, hu⟩
      · obtain ⟨z, hz, rfl⟩ := hmemJ p hp
        exact ⟨z, hz, hu⟩
    · rintro ⟨z, hz, hu⟩
      exact Or.inr ⟨pl z, List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hz, rfl⟩, hu⟩
  let pl' : CD.Object → UPlan := fun z => if z = newObj then joined else pl z
  have hpl'new : pl' newObj = joined := by simp only [pl', ↓reduceIte]
  have hpl'old : ∀ z, z ≠ newObj → pl' z = pl z := fun z hz => by simp only [pl', hz, ↓reduceIte]
  refine ⟨pl', ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · -- eval
    intro z hz
    rcases (mem_objs_merge X h z).mp hz with rfl | ⟨hz', hzi⟩
    · rw [hpl'new, hjoinedEval]
    · have hne : z ≠ newObj := fun e => hzi (e ▸ hnewIn)
      rw [hpl'old z hne]; exact hI.eval z hz'
  · -- legal
    intro z hz
    rcases (mem_objs_merge X h z).mp hz with rfl | ⟨hz', hzi⟩
    · rw [hpl'new]
      have hbl : base.Legal g CD.uobj := by
        refine ⟨hI.legal _ hxo, hI.legal _ hyo, ?_⟩
        rw [hI.eval _ hxo, hI.eval _ hyo]
        exact hlegal
      -- a waiting member of the pair is heavier than every core tag
      have hAmass : ∀ P ∈ X.cores, P.tag < A.mass := by
        intro P hP
        have hxm : (objOf x).mass ≤ A.mass := (CD.Object.join_left _ _).mass
        have hym : (objOf y).mass ≤ A.mass := (CD.Object.join_right _ _).mass
        rcases hw with hw | hw
        · rcases (API.mem_ops X x).mp hx with ⟨w, hw', rfl⟩ | ⟨Q, _, rfl⟩
          · exact (hfloor P hP w hw').trans_le (by rw [objOf_mass] at hxm; exact hxm)
          · cases hw
        · rcases (API.mem_ops X y).mp hy with ⟨w, hw', rfl⟩ | ⟨Q, _, rfl⟩
          · exact (hfloor P hP w hw').trans_le (by rw [objOf_mass] at hym; exact hym)
          · cases hw
      refine foldJ_legal g CD.uobj _ base A hbl (by rw [hbaseEval]; exact .refl _)
        (by rw [hbaseEval]; rfl) ?_ hinJ ?_
      · intro p hp
        obtain ⟨z, hz, rfl⟩ := hmemJ p hp
        exact hI.legal z (hJsub z hz).1
      · intro p hp hpw
        obtain ⟨z, hz, rfl⟩ := hmemJ p hp
        rw [hI.eval z (hJsub z hz).1] at hpw ⊢
        rcases (mem_objs X z).mp (hJsub z hz).1 with ⟨w, _, rfl⟩ | ⟨P, hP, rfl⟩
        · cases hpw
        · have hPc := ((API.mem_exposedCores X P).mp hP).1
          have hzi := (hJsub _ hz).2
          have hlen : P.iv.len ≤ A.len := by
            have : A.len = h.len := by
              unfold CD.Object.len Iv.len; rw [hAlo, hAhi]
            rw [this]
            exact A4a.len_le_of_sub hzi
          have hmass : P.mass ≤ A.mass :=
            max_le (hlen.trans (le_max_left _ _)) (hAmass P hPc).le
          change ((QPRun.coreObj P).mass : ℝ) ≤ g.G * A.mass
          rw [QPRun.coreObj_mass]
          exact (Nat.cast_le.mpr hmass).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) g.hG)
    · have hne : z ≠ newObj := fun e => hzi (e ▸ hnewIn)
      rw [hpl'old z hne]; exact hI.legal z hz'
  · -- atoms
    intro z hz u hu
    rcases (mem_objs_merge X h z).mp hz with rfl | ⟨hz', hzi⟩
    · rw [hpl'new] at hu
      obtain ⟨z', hz', hu'⟩ := (hjat u).mp hu
      exact hI.atoms z' (hJsub z' hz').1 hu'
    · have hne : z ≠ newObj := fun e => hzi (e ▸ hnewIn)
      rw [hpl'old z hne] at hu
      exact hI.atoms z hz' hu
  · -- cover
    intro u hu
    obtain ⟨z, hz, hu'⟩ := hI.cover u hu
    by_cases hzi : InIv z h
    · refine ⟨newObj, (mem_objs_merge X h _).mpr (Or.inl rfl), ?_⟩
      rw [hpl'new]
      exact (hjat u).mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hzi⟩, hu'⟩
    · have hne : z ≠ newObj := fun e => hzi (e ▸ hnewIn)
      refine ⟨z, (mem_objs_merge X h z).mpr (Or.inr ⟨hz, hzi⟩), ?_⟩
      rw [hpl'old z hne]; exact hu'
  · -- disjoint
    have hnewdisj : ∀ z ∈ objs X, ¬ InIv z h → Disjoint joined.atoms (pl z).atoms := by
      intro z hz hzi
      rw [Finset.disjoint_left]
      intro u hu hu2
      obtain ⟨z', hz', hu'⟩ := (hjat u).mp hu
      have hne : z' ≠ z := fun e => hzi (e ▸ (hJsub z' hz').2)
      exact Finset.disjoint_left.mp (hI.disj z' (hJsub z' hz').1 z hz hne) hu' hu2
    intro z1 hz1 z2 hz2 hne
    rcases (mem_objs_merge X h z1).mp hz1 with rfl | ⟨hz1', hzi1⟩ <;>
      rcases (mem_objs_merge X h z2).mp hz2 with rfl | ⟨hz2', hzi2⟩
    · exact absurd rfl hne
    · have hne2 : z2 ≠ newObj := fun e => hzi2 (e ▸ hnewIn)
      rw [hpl'new, hpl'old z2 hne2]
      exact hnewdisj z2 hz2' hzi2
    · have hne1 : z1 ≠ newObj := fun e => hzi1 (e ▸ hnewIn)
      rw [hpl'new, hpl'old z1 hne1]
      exact (hnewdisj z1 hz1' hzi1).symm
    · have hne1 : z1 ≠ newObj := fun e => hzi1 (e ▸ hnewIn)
      have hne2 : z2 ≠ newObj := fun e => hzi2 (e ▸ hnewIn)
      rw [hpl'old z1 hne1, hpl'old z2 hne2]
      exact hI.disj z1 hz1' z2 hz2' hne

/-! ## The raise move -/

/-- **The raise move** (CP2-R §4): `ν_U := b` for the waiting object `U` (mass `< b`), with the
raise seed `(s, ⟨C_U, b, wait⟩)` as a new input. The seed is fresh: an input of requirement `b`
already used lies in a waiting object of mass `≥ b` containing `C_U`, which would meet `U`. -/
theorem planInv_raise (g : CD.Geometry) (X : Reg) (Used : Finset CD.Unit')
    (pl : CD.Object → UPlan) (hI : PlanInv g X Used pl) (U : Wait) (hU : U ∈ X.waiting)
    (b : ℕ) (hUb : U.mass < b) (hd : X.waiting.Pairwise (fun w w' => ¬ w.iv.Meets w'.iv))
    (s : CD.Key) :
    ∃ pl' : CD.Object → UPlan, PlanInv g (X.raise U.iv b)
      (insert (Sum.inr (s, QPRun.waitObj ⟨U.iv, b⟩)) Used) pl' := by
  set C := U.iv with hC
  set ru : CD.Unit' := Sum.inr (s, QPRun.waitObj ⟨C, b⟩) with hru
  set newObj := QPRun.waitObj ⟨C, b⟩ with hnew
  have hdsym : ∀ w1 ∈ X.waiting, ∀ w2 ∈ X.waiting, w1 ≠ w2 → ¬ w1.iv.Meets w2.iv := by
    have : Std.Symm (fun w w' : Wait => ¬ w.iv.Meets w'.iv) :=
      ⟨fun a b hab hm => hab ⟨hm.2, hm.1⟩⟩
    intro w1 h1 w2 h2 hne
    exact hd.forall h1 h2 hne
  have hUreq : U.req < b := lt_of_le_of_lt (le_max_right _ _) hUb
  -- the only waiting object with interval `C` is `U`
  have huniq : ∀ w ∈ X.waiting, w.iv = C → w = U := by
    intro w hw hwC
    by_contra hne
    exact hdsym w hw U hU hne (by rw [hwC]; exact ⟨U.iv.le, U.iv.le⟩)
  have hUo : QPRun.waitObj U ∈ objs X := (mem_objs X _).mpr (Or.inl ⟨U, hU, rfl⟩)
  -- freshness of the raise seed
  have hfresh : ru ∉ Used := by
    intro hu
    obtain ⟨z, hz, hu'⟩ := hI.cover ru hu
    have hrep := CD.Plan.eval_represents (pl z) CD.uobj ru hu'
    rw [hI.eval z hz] at hrep
    have hzw : z.wait = true := hrep.waiting rfl
    rcases (mem_objs X z).mp hz with ⟨w, hw, rfl⟩ | ⟨P, _, rfl⟩
    · have hlo : w.iv.lo ≤ C.lo := hrep.lo
      have hhi : C.hi ≤ w.iv.hi := hrep.hi
      have hm : max C.len b ≤ w.mass := hrep.mass
      have hne : w ≠ U := by
        intro e; rw [e] at hm; have := le_max_right C.len b; omega
      have hCle := C.le
      exact hdsym w hw U hU hne ⟨by rw [← hC]; omega, by rw [← hC]; omega⟩
    · cases hzw
  have hnewNot : newObj ∉ objs X := by
    intro hn
    rcases (mem_objs X _).mp hn with ⟨w, hw, hwe⟩ | ⟨P, _, hPe⟩
    · have h1 : w.iv.lo = C.lo := (congrArg CD.Object.lo hwe).symm
      have h2 : w.iv.hi = C.hi := (congrArg CD.Object.hi hwe).symm
      have h3 : w.req = b := (congrArg CD.Object.req hwe).symm
      have := huniq w hw (iv_eq_of h1 h2)
      subst this
      omega
    · have := congrArg CD.Object.wait hPe
      cases this
  have hmem : ∀ z, z ∈ objs (X.raise C b) ↔ z = newObj ∨ (z ∈ objs X ∧ z ≠ QPRun.waitObj U) := by
    intro z
    rw [mem_objs, mem_objs, API.raise_exposedCores]
    constructor
    · rintro (⟨w, hw, rfl⟩ | ⟨P, hP, rfl⟩)
      · rcases (API.mem_raise_waiting X C b w).mp hw with ⟨v, hv, hvC, rfl⟩ | ⟨v, hv, hvC, rfl⟩
        · refine Or.inr ⟨Or.inl ⟨w, hv, rfl⟩, ?_⟩
          intro e
          have : w.iv = U.iv := iv_eq_of (congrArg CD.Object.lo e) (congrArg CD.Object.hi e)
          exact hvC this
        · left; rw [hvC]
      · refine Or.inr ⟨Or.inr ⟨P, hP, rfl⟩, fun e => ?_⟩
        have := congrArg CD.Object.wait e
        cases this
    · rintro (rfl | ⟨⟨w, hw, rfl⟩ | ⟨P, hP, rfl⟩, hne⟩)
      · exact Or.inl ⟨⟨C, b⟩, API.raise_mem_of_eq hU rfl, rfl⟩
      · refine Or.inl ⟨w, API.raise_mem_of_ne hw ?_, rfl⟩
        intro hwC
        exact hne (by rw [huniq w hw hwC])
      · exact Or.inr ⟨P, hP, rfl⟩
  set joined : UPlan := .join (pl (QPRun.waitObj U)) (.atom ru) with hjoined
  have hjoinedEval : joined.eval CD.uobj = newObj := by
    show ((pl (QPRun.waitObj U)).eval CD.uobj).join (CD.uobj ru) = newObj
    rw [hI.eval _ hUo]
    rw [hru, hnew, hC]
    apply obj_ext
    · exact min_self _
    · exact max_self _
    · exact max_eq_right hUreq.le
    · rfl
  let pl' : CD.Object → UPlan := fun z => if z = newObj then joined else pl z
  have hpl'new : pl' newObj = joined := by simp only [pl', ↓reduceIte]
  have hpl'old : ∀ z, z ≠ newObj → pl' z = pl z := fun z hz => by simp only [pl', hz, ↓reduceIte]
  have hold : ∀ z ∈ objs X, z ≠ newObj := fun z hz e => hnewNot (e ▸ hz)
  refine ⟨pl', ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    rcases (hmem z).mp hz with rfl | ⟨hz', _⟩
    · rw [hpl'new, hjoinedEval]
    · rw [hpl'old z (hold z hz')]; exact hI.eval z hz'
  · intro z hz
    rcases (hmem z).mp hz with rfl | ⟨hz', _⟩
    · rw [hpl'new]
      refine ⟨hI.legal _ hUo, trivial, ?_⟩
      rw [hI.eval _ hUo]
      refine ⟨Or.inl rfl, ?_, (fun e => by cases e), (fun e => by cases e)⟩
      have : (QPRun.waitObj U).gap (CD.Plan.eval CD.uobj (.atom ru)) = 0 := by
        simp only [CD.Plan.eval, hru, CD.uobj]
        exact gap_zero_of_inside le_rfl le_rfl
      rw [this]
      simp only [Int.cast_zero]
      exact mul_nonneg g.hAg (Real.rpow_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
    · rw [hpl'old z (hold z hz')]; exact hI.legal z hz'
  · intro z hz u hu
    rcases (hmem z).mp hz with rfl | ⟨hz', _⟩
    · rw [hpl'new] at hu
      simp only [hjoined, CD.Plan.atoms, Finset.mem_union, Finset.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact Finset.mem_insert_of_mem (hI.atoms _ hUo hu)
      · exact Finset.mem_insert_self _ _
    · rw [hpl'old z (hold z hz')] at hu
      exact Finset.mem_insert_of_mem (hI.atoms z hz' hu)
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · refine ⟨newObj, (hmem _).mpr (Or.inl rfl), ?_⟩
      rw [hpl'new]
      simp only [hjoined, CD.Plan.atoms, Finset.mem_union, Finset.mem_singleton, or_true]
    · obtain ⟨z, hz, hu'⟩ := hI.cover u hu
      by_cases hzU : z = QPRun.waitObj U
      · subst hzU
        refine ⟨newObj, (hmem _).mpr (Or.inl rfl), ?_⟩
        rw [hpl'new]
        simp only [hjoined, CD.Plan.atoms, Finset.mem_union]
        exact Or.inl hu'
      · refine ⟨z, (hmem z).mpr (Or.inr ⟨hz, hzU⟩), ?_⟩
        rw [hpl'old z (hold z hz)]; exact hu'
  · have hnewdisj : ∀ z ∈ objs X, z ≠ QPRun.waitObj U → Disjoint joined.atoms (pl z).atoms := by
      intro z hz hzU
      rw [Finset.disjoint_left]
      intro u hu hu2
      simp only [hjoined, CD.Plan.atoms, Finset.mem_union, Finset.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact Finset.disjoint_left.mp (hI.disj _ hUo z hz (Ne.symm hzU)) hu hu2
      · exact hfresh (hI.atoms z hz hu2)
    intro z1 hz1 z2 hz2 hne
    rcases (hmem z1).mp hz1 with rfl | ⟨hz1', hU1⟩ <;> rcases (hmem z2).mp hz2 with rfl | ⟨hz2', hU2⟩
    · exact absurd rfl hne
    · rw [hpl'new, hpl'old z2 (hold z2 hz2')]; exact hnewdisj z2 hz2' hU2
    · rw [hpl'new, hpl'old z1 (hold z1 hz1')]; exact (hnewdisj z1 hz1' hU1).symm
    · rw [hpl'old z1 (hold z1 hz1'), hpl'old z2 (hold z2 hz2')]
      exact hI.disj z1 hz1' z2 hz2' hne

end QPCompStage
