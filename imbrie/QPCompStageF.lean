import imbrie.PPDefs
import imbrie.PPA5Legal
import imbrie.QPCompStageD

/-! # QPCompStageF · COMP1: the final commit of a register step

Package COMP1 (`QP_workorder.md`), CP2-R §§5, 6: the `done` round on the stable register `Rl`
(after the final G2 pass) as seen by the machine.

* `final_commit`: the commit at register level — every eligible object has its candidate, the
  cores and waiting objects of `R'` are described by the eligible objects of `Rl`;
* `final_stage`: from a plan state on `Rl` whose inputs are exactly the stage units, and the owner
  data, the machine stage `compile R → compile R'` (stability after the final G2 pass, births via
  Theorem K). -/

set_option autoImplicit false

noncomputable section

namespace QPCompStage

open ImbrieModel PP

/-! ## Register side -/

theorem same_iv {X : Reg} (hd : X.waiting.Pairwise (fun w w' => ¬ w.iv.Meets w'.iv)) {v w : Wait}
    (hv : v ∈ X.waiting) (hw : w ∈ X.waiting) (h : v.iv = w.iv) : v = w := by
  rw [← A5Legal.waitOf_self hd hv, ← A5Legal.waitOf_self hd hw, h]

theorem mem_eligible_of (c : StepCfg) (X : Reg)
    (hd : X.waiting.Pairwise (fun w w' => ¬ w.iv.Meets w'.iv)) {w : Wait} (hw : w ∈ X.waiting)
    (hm : w.mass ≤ c.a) : w ∈ X.eligible c := by
  unfold Reg.eligible
  dsimp only
  refine List.mem_map.mpr ⟨w.iv, (A6.mem_sortIvs _ _).mpr (List.mem_map.mpr
    ⟨w, List.mem_filter.mpr ⟨hw, decide_eq_true hm⟩, rfl⟩), A5Legal.waitOf_self hd hw⟩

theorem pw_mem {α : Type*} {r : α → α → Prop} (hs : ∀ a b, r a b → r b a) {l : List α}
    (h : l.Pairwise r) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : r a b := by
  induction h with
  | nil => simp at ha
  | @cons x l hx _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hne
      · exact hx b hb'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact hs _ _ (hx a ha')
      · exact ih ha' hb'

/-- The candidate interval of a waiting object. -/
def bOf (c : StepCfg) (X : Reg) (w : Wait) : Iv := candIv c X w.iv

/-- The core born from a waiting object. -/
def newCore (c : StepCfg) (o : Oracle) (X : Reg) (w : Wait) : Core :=
  ⟨bOf c X w, c.a, o.guard (bOf c X w)⟩

/-- **The final commit at register level** (CP2-R §6). -/
theorem final_commit (par : RegParams) (k : ℕ) (o : Oracle) (Rl R' : Reg) (evs2 : List Event)
    (hWF : WFReg par k Rl) (hO : o.Admissible (par.cfg k) Rl)
    (hr : Rl.round (par.cfg k) o = .done R' evs2) :
    (∀ w ∈ Rl.waiting, w.mass ≤ par.a (k + 1) →
      Rl.cand (par.cfg k) w.iv = .ok (bOf (par.cfg k) Rl w)) ∧
    (∀ Q, Q ∈ R'.cores ↔
      (Q ∈ Rl.cores ∧ ∀ w ∈ Rl.waiting, w.mass ≤ par.a (k + 1) →
          ¬ Q.iv.Sub (bOf (par.cfg k) Rl w)) ∨
        ∃ w ∈ Rl.waiting, w.mass ≤ par.a (k + 1) ∧ Q = newCore (par.cfg k) o Rl w) ∧
    (∀ v, v ∈ R'.waiting ↔ v ∈ Rl.waiting ∧ ¬ v.mass ≤ par.a (k + 1)) ∧
    (∀ w ∈ Rl.waiting, w.mass ≤ par.a (k + 1) → ∀ w' ∈ Rl.waiting, w'.mass ≤ par.a (k + 1) →
      w ≠ w' → ¬ (bOf (par.cfg k) Rl w).gap (bOf (par.cfg k) Rl w') ≤
        (par.cfg k).sep (par.cfg k).a) := by
  set c := par.cfg k with hc
  have hd := hWF.wait_disjoint
  obtain ⟨cs, hcs, hpw, hR'⟩ := A4c.done_cs c o Rl R' evs2 hr
  obtain ⟨hpass, -, -⟩ := A6_commit c o Rl R' evs2 hr
  have hel : ∀ w, w ∈ Rl.eligible c ↔ w ∈ Rl.waiting ∧ w.mass ≤ par.a (k + 1) := fun w =>
    ⟨A5Legal.elig_wait par k Rl hWF w, fun h => mem_eligible_of c Rl hd h.1 h.2⟩
  have hok : ∀ w ∈ Rl.waiting, w.mass ≤ par.a (k + 1) → Rl.cand c w.iv = .ok (bOf c Rl w) := by
    intro w hw hm
    obtain ⟨B, hB⟩ := hpass.1 w ((hel w).mpr ⟨hw, hm⟩)
    have : bOf c Rl w = B := by simp only [bOf, candIv, hB]
    rw [this, hB]
  have hcsm : ∀ q, q ∈ cs ↔ ∃ w ∈ Rl.waiting, w.mass ≤ par.a (k + 1) ∧ q = (w.iv, bOf c Rl w) := by
    intro q
    rw [hcs, List.mem_map]
    constructor
    · rintro ⟨U, hU, rfl⟩
      exact ⟨U, ((hel U).mp hU).1, ((hel U).mp hU).2, rfl⟩
    · rintro ⟨w, hw, hm, rfl⟩
      exact ⟨w, (hel w).mpr ⟨hw, hm⟩, rfl⟩
  have hPQ : ∀ q ∈ cs, Rl.cand c q.1 = .ok q.2 ∧ ∃ w ∈ Rl.waiting, w.iv = q.1 := by
    intro q hq
    obtain ⟨w, hw, hm, rfl⟩ := (hcsm q).mp hq
    exact ⟨hok w hw hm, w, hw, rfl⟩
  obtain ⟨-, -, hbd, -, -⟩ := A4d.commit_guards par k Rl hWF o hO cs hPQ hpw
  refine ⟨hok, ?_, ?_, ?_⟩
  · intro Q
    rw [hR', A4d.mem_cores_iff c o Rl cs hbd Q]
    constructor
    · rintro (⟨hQ, hall⟩ | ⟨q, hq, rfl⟩)
      · exact Or.inl ⟨hQ, fun w hw hm => hall _ ((hcsm _).mpr ⟨w, hw, hm, rfl⟩)⟩
      · obtain ⟨w, hw, hm, rfl⟩ := (hcsm q).mp hq
        exact Or.inr ⟨w, hw, hm, rfl⟩
    · rintro (⟨hQ, hall⟩ | ⟨w, hw, hm, rfl⟩)
      · refine Or.inl ⟨hQ, fun q hq => ?_⟩
        obtain ⟨w, hw, hm, rfl⟩ := (hcsm q).mp hq
        exact hall w hw hm
      · exact Or.inr ⟨_, (hcsm _).mpr ⟨w, hw, hm, rfl⟩, rfl⟩
  · intro v
    rw [hR', A4d.mem_waiting_iff c o Rl cs v]
    constructor
    · rintro ⟨hv, hall⟩
      refine ⟨hv, fun hm => hall _ ((hcsm _).mpr ⟨v, hv, hm, rfl⟩) rfl⟩
    · rintro ⟨hv, hm⟩
      refine ⟨hv, fun q hq he => ?_⟩
      obtain ⟨w, hw, hm', rfl⟩ := (hcsm q).mp hq
      exact hm (same_iv hd hv hw he ▸ hm')
  · intro w hw hm w' hw' hm' hne
    generalize c.sep c.a = s at hpw ⊢
    have hsym : ∀ a b : Iv × Iv, ¬ a.2.gap b.2 ≤ s → ¬ b.2.gap a.2 ≤ s :=
      fun a b h => by rwa [A4a.gap_comm]
    have h1 : (w.iv, bOf c Rl w) ∈ cs := (hcsm _).mpr ⟨w, hw, hm, rfl⟩
    have h2 : (w'.iv, bOf c Rl w') ∈ cs := (hcsm _).mpr ⟨w', hw', hm', rfl⟩
    have h3 : (w.iv, bOf c Rl w) ≠ (w'.iv, bOf c Rl w') := by
      intro he
      have : w.iv = w'.iv := congrArg Prod.fst he
      exact hne (same_iv hd hw hw' this)
    generalize bOf c Rl w = B at h1 h3 ⊢
    generalize bOf c Rl w' = B' at h2 h3 ⊢
    have h4 := pw_mem (r := fun q q' : Iv × Iv => ¬ q.2.gap q'.2 ≤ s) hsym hpw h1 h2 h3
    exact h4

/-! ## Small geometry -/

theorem apart_of_gap_pos {I J : Iv} (h : 0 < I.gap J) : I.hi < J.lo ∨ J.hi < I.lo := by
  by_contra hc
  have hm : I.Meets J := by unfold Iv.Meets; omega
  rw [A2.gap_eq_zero_of_meets hm] at h
  exact absurd h (lt_irrefl 0)

theorem not_sub_of_gap_pos {I J : Iv} (h : 0 < I.gap J) : ¬ J.Sub I := by
  intro hs
  have := J.le
  unfold Iv.Sub at hs
  rcases apart_of_gap_pos h with h1 | h1 <;> omega

theorem not_sub_of_gap_pos' {I J : Iv} (h : 0 < I.gap J) : ¬ I.Sub J := by
  intro hs
  have := I.le
  unfold Iv.Sub at hs
  rcases apart_of_gap_pos h with h1 | h1 <;> omega

theorem ivOfObj_waitObj (w : Wait) : ivOfObj (QPRun.waitObj w) = w.iv := rfl

/-- Two distinct members of a list appear in it in one order or the other. -/
theorem pair_sublist {α : Type*} {x y : α} (hne : x ≠ y) :
    ∀ {l : List α}, x ∈ l → y ∈ l → [x, y].Sublist l ∨ [y, x].Sublist l := by
  intro l
  induction l with
  | nil => intro hx; simp at hx
  | cons a t ih =>
    intro hx hy
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd rfl hne
      · exact Or.inl (List.Sublist.cons_cons _ (List.singleton_sublist.mpr hy'))
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inr (List.Sublist.cons_cons _ (List.singleton_sublist.mpr hx'))
      · rcases ih hx' hy' with h | h
        · exact Or.inl (h.cons _)
        · exact Or.inr (h.cons _)

/-! ## Machine side -/

/-- The born core of a plan's object (the machine's `out`). -/
def outOf (c : StepCfg) (o : Oracle) (X : Reg) (z : CD.Object) : CD.Object :=
  QPRun.coreObj ⟨candIv c X (ivOfObj z), c.a, o.guard (candIv c X (ivOfObj z))⟩

theorem outOf_waitObj (c : StepCfg) (o : Oracle) (X : Reg) (w : Wait) :
    outOf c o X (QPRun.waitObj w) = QPRun.coreObj (newCore c o X w) := by
  unfold outOf newCore bOf
  rw [ivOfObj_waitObj]

theorem eligible_obj (M : CD.Params) (par : RegParams) (hsched : ∀ n, M.a n = par.a n) (k : ℕ)
    (X : Reg) (z : CD.Object) (hz : z ∈ objs X) :
    CD.Eligible M (k + 1) z ↔ ∃ w ∈ X.waiting, w.mass ≤ par.a (k + 1) ∧ z = QPRun.waitObj w := by
  rcases (mem_objs X z).mp hz with ⟨w, hw, rfl⟩ | ⟨P, hP, rfl⟩
  · constructor
    · rintro ⟨-, -, hm⟩
      refine ⟨w, hw, ?_, rfl⟩
      rw [← hsched]; exact hm
    · rintro ⟨v, hv, hm, he⟩
      refine ⟨by omega, rfl, ?_⟩
      have : w = v := by
        obtain ⟨⟨a1, b1, c1⟩, r1⟩ := w
        obtain ⟨⟨a2, b2, c2⟩, r2⟩ := v
        simp only [QPRun.waitObj, CD.Object.mk.injEq] at he
        obtain ⟨h1, h2, h3, -⟩ := he
        subst h1 h2 h3
        rfl
      subst this
      show w.mass ≤ M.a (k + 1)
      rw [hsched]; exact hm
  · constructor
    · rintro ⟨-, h, -⟩; cases h
    · rintro ⟨v, -, -, he⟩
      have := congrArg CD.Object.wait he
      simp [QPRun.waitObj, QPRun.coreObj] at this

/-- **Stability after the final G2 pass** (CP2-R §6): two distinct waiting roots of the stable
register are farther apart than `A min(m,m')^p`. -/
theorem stable_obj (M : CD.Params) (par : RegParams) (hp : M.p = par.p) (hA : M.A ≤ par.A)
    (k : ℕ) (X : Reg) (hS : X.Stable (par.cfg k)) (z z' : CD.Object) (hz : z ∈ objs X)
    (hz' : z' ∈ objs X) (hne : z ≠ z') (hw : z.wait = true) (hw' : z'.wait = true) :
    M.A * (min (z.mass : ℝ) z'.mass) ^ M.p < (z.gap z' : ℝ) := by
  have hwait : ∀ y ∈ objs X, y.wait = true → ∃ v ∈ X.waiting, y = QPRun.waitObj v := by
    intro y hy hyw
    rcases (mem_objs X y).mp hy with h | ⟨P, -, rfl⟩
    · exact h
    · simp [QPRun.coreObj] at hyw
  obtain ⟨v, hv, rfl⟩ := hwait z hz hw
  obtain ⟨v', hv', rfl⟩ := hwait z' hz' hw'
  have hvne : Obj.wait v ≠ Obj.wait v' := fun h => hne (by cases h; rfl)
  have hp1 := A1Fuel.sortObjs_perm X.ops
  have key : ∀ x y : Wait, [Obj.wait x, Obj.wait y].Sublist (Reg.sortObjs X.ops) →
      par.A * (min (x.mass : ℝ) y.mass) ^ par.p < (x.iv.gap y.iv : ℝ) := by
    intro x y hs
    have h := A4a.findPair_none_spec _ X hS _ _ hs (Or.inl rfl)
    have h2 : ⌊par.A * ((min x.mass y.mass : ℕ) : ℝ) ^ par.p⌋₊ < x.iv.gap y.iv := h
    have hpos : 0 ≤ par.A * ((min x.mass y.mass : ℕ) : ℝ) ^ par.p :=
      mul_nonneg (A5Constants.A_pos par).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have h3 := (Nat.floor_lt hpos).mp h2
    rw [Nat.cast_min] at h3
    exact h3
  have hmain : par.A * (min (v.mass : ℝ) v'.mass) ^ par.p < (v.iv.gap v'.iv : ℝ) := by
    rcases pair_sublist hvne (hp1.mem_iff.mpr ((API.mem_ops _ _).mpr (Or.inl ⟨_, hv, rfl⟩)))
        (hp1.mem_iff.mpr ((API.mem_ops _ _).mpr (Or.inl ⟨_, hv', rfl⟩))) with hs | hs
    · exact key v v' hs
    · have := key v' v hs
      rw [min_comm, A4a.gap_comm]; exact this
  rw [waitObj_eq, waitObj_eq, gap_ivObj, ivObj_mass, ivObj_mass, hp]
  have hm1 : max v.iv.len v.req = v.mass := rfl
  have hm2 : max v'.iv.len v'.req = v'.mass := rfl
  rw [hm1, hm2]
  have hx : (0 : ℝ) ≤ (min (v.mass : ℝ) v'.mass) ^ par.p :=
    Real.rpow_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
  push_cast
  calc M.A * (min (v.mass : ℝ) v'.mass) ^ par.p ≤ par.A * (min (v.mass : ℝ) v'.mass) ^ par.p :=
        mul_le_mul_of_nonneg_right hA hx
    _ < _ := hmain

/-- **The geometry of a birth** (CP2-R §6, via the candidate of phase C and Theorem K's guard
facts): the candidate contains the object, has length `≤ G a`, and is at positive gap from every
other waiting object and from every core it does not contain. -/
theorem born_geom (par : RegParams) (k : ℕ) (o : Oracle) (Rl R' : Reg) (evs2 : List Event)
    (hWF : WFReg par k Rl) (hO : o.Admissible (par.cfg k) Rl)
    (hr : Rl.round (par.cfg k) o = .done R' evs2) (w : Wait) (hw : w ∈ Rl.waiting)
    (hm : w.mass ≤ par.a (k + 1)) :
    w.iv.Sub (bOf (par.cfg k) Rl w) ∧ ((bOf (par.cfg k) Rl w).len : ℝ) ≤ par.G * par.a (k + 1) ∧
      (∀ v ∈ Rl.waiting, v ≠ w → 0 < (bOf (par.cfg k) Rl w).gap v.iv) ∧
      (∀ P ∈ Rl.cores, ¬ P.iv.Sub (bOf (par.cfg k) Rl w) → 0 < (bOf (par.cfg k) Rl w).gap P.iv) := by
  have hcand := (final_commit par k o Rl R' evs2 hWF hO hr).1 w hw hm
  generalize bOf (par.cfg k) Rl w = B at hcand ⊢
  obtain ⟨hsub, hq⟩ := (A5c.cand_loop _ Rl hWF.cells_disjoint w.iv).1 B hcand
  obtain ⟨hf1, hf2⟩ := A4c.cand_far _ Rl w.iv B hcand
  refine ⟨hsub, A5c.len_le par k Rl hWF B hq, ?_, ?_⟩
  · intro v hv hne
    have := hf1 v hv (fun he => hne (same_iv hWF.wait_disjoint hv hw he))
    omega
  · intro P hP hn
    have := hf2 P hP hn
    omega

/-- **The closed state after the commit** (CP2-R §6): `nextSt` of the plans is `compile R'`. The
roots and cores of the next state are given through `bornCores` (the born cores of the eligible
objects) and the non-eligible roots of `Rl` not swallowed by them. -/
theorem nextSt_roots (par : RegParams) (k : ℕ) (o : Oracle) (Rl R' : Reg) (evs2 : List Event)
    (hWF : WFReg par k Rl) (hO : o.Admissible (par.cfg k) Rl)
    (hr : Rl.round (par.cfg k) o = .done R' evs2) (x : CD.Object) :
    x ∈ (QPRun.compile R').roots ↔
      (x ∈ objs Rl ∧ ¬ (∃ w ∈ Rl.waiting, w.mass ≤ par.a (k + 1) ∧ x = QPRun.waitObj w) ∧
        ∀ w ∈ Rl.waiting, w.mass ≤ par.a (k + 1) →
          ¬ CD.Inside x (QPRun.coreObj (newCore (par.cfg k) o Rl w))) ∨
      ∃ w ∈ Rl.waiting, w.mass ≤ par.a (k + 1) ∧ x = QPRun.coreObj (newCore (par.cfg k) o Rl w) := by
  obtain ⟨-, hcores, hwait, -⟩ := final_commit par k o Rl R' evs2 hWF hO hr
  have hg := born_geom par k o Rl R' evs2 hWF hO hr
  have hd := hWF.wait_disjoint
  have hinsC : ∀ (Q : Core) (w : Wait), CD.Inside (QPRun.coreObj Q)
      (QPRun.coreObj (newCore (par.cfg k) o Rl w)) ↔ Q.iv.Sub (bOf (par.cfg k) Rl w) :=
    fun Q w => Iff.rfl
  have hinsW : ∀ (v : Wait) (w : Wait), CD.Inside (QPRun.waitObj v)
      (QPRun.coreObj (newCore (par.cfg k) o Rl w)) ↔ v.iv.Sub (bOf (par.cfg k) Rl w) :=
    fun v w => Iff.rfl
  have hcomp : x ∈ (QPRun.compile R').roots ↔ x ∈ objs R' := Iff.rfl
  rw [hcomp, mem_objs]
  constructor
  · rintro (⟨v, hv, rfl⟩ | ⟨Q, hQ, rfl⟩)
    · obtain ⟨hv, hvm⟩ := (hwait v).mp hv
      refine Or.inl ⟨(mem_objs _ _).mpr (Or.inl ⟨v, hv, rfl⟩), ?_, ?_⟩
      · rintro ⟨w, hw, hm, he⟩
        have : v = w := by
          have h1 := congrArg CD.Object.lo he
          have h2 := congrArg CD.Object.hi he
          have h3 := congrArg CD.Object.req he
          obtain ⟨⟨a1, b1, c1⟩, r1⟩ := v
          obtain ⟨⟨a2, b2, c2⟩, r2⟩ := w
          simp only [QPRun.waitObj] at h1 h2 h3
          subst h1 h2 h3
          rfl
        exact hvm (this ▸ hm)
      · intro w hw hm hin
        rw [hinsW] at hin
        have hne : v ≠ w := fun h => hvm (h ▸ hm)
        exact not_sub_of_gap_pos ((hg w hw hm).2.2.1 v hv hne) hin
    · rw [API.mem_exposedCores_iff] at hQ
      obtain ⟨hQc, hQe⟩ := hQ
      rcases (hcores Q).mp hQc with ⟨hQl, hall⟩ | ⟨w, hw, hm, rfl⟩
      · refine Or.inl ⟨(mem_objs _ _).mpr (Or.inr ⟨Q, ?_, rfl⟩), ?_, ?_⟩
        · rw [API.mem_exposedCores_iff]
          refine ⟨hQl, fun v hv hs => ?_⟩
          by_cases hvm : v.mass ≤ par.a (k + 1)
          · exact hall v hv hvm (A2.sub_trans hs (hg v hv hvm).1)
          · exact hQe v ((hwait v).mpr ⟨hv, hvm⟩) hs
        · rintro ⟨w, -, -, he⟩
          have := congrArg CD.Object.wait he
          simp [QPRun.waitObj, QPRun.coreObj] at this
        · intro w hw hm hin
          exact hall w hw hm ((hinsC Q w).mp hin)
      · exact Or.inr ⟨w, hw, hm, rfl⟩
  · rintro (⟨hx, hne, hnin⟩ | ⟨w, hw, hm, rfl⟩)
    · rcases (mem_objs _ _).mp hx with ⟨v, hv, rfl⟩ | ⟨Q, hQ, rfl⟩
      · have hvm : ¬ v.mass ≤ par.a (k + 1) := fun h => hne ⟨v, hv, h, rfl⟩
        exact Or.inl ⟨v, (hwait v).mpr ⟨hv, hvm⟩, rfl⟩
      · rw [API.mem_exposedCores_iff] at hQ
        obtain ⟨hQc, hQe⟩ := hQ
        refine Or.inr ⟨Q, ?_, rfl⟩
        rw [API.mem_exposedCores_iff]
        refine ⟨(hcores Q).mpr (Or.inl ⟨hQc, fun w hw hm hs => hnin w hw hm ((hinsC Q w).mpr hs)⟩),
          fun v hv hs => hQe v ((hwait v).mp hv).1 hs⟩
    · refine Or.inr ⟨newCore (par.cfg k) o Rl w, ?_, rfl⟩
      rw [API.mem_exposedCores_iff]
      refine ⟨(hcores _).mpr (Or.inr ⟨w, hw, hm, rfl⟩), fun v hv hs => ?_⟩
      obtain ⟨hv', hvm⟩ := (hwait v).mp hv
      have hne : v ≠ w := fun h => hvm (h ▸ hm)
      exact not_sub_of_gap_pos' ((hg w hw hm).2.2.1 v hv' hne) hs

theorem apart_of_pos {I J : Iv} (h : 0 < I.gap J) (r r' : ℕ) (b b' : Bool) :
    CD.Apart (ivObj I r b) (ivObj J r' b') := apart_of_gap_pos h

/-- **The machine stage from the final plan state** (CP2-R §6). The plans are those of the roots of
the stable register `Rl`; `out` is the born core of the candidate. -/
theorem final_stage (M : CD.Params) (par : RegParams) (occ : CD.Key → Prop) (k : ℕ)
    (hsched : ∀ n, M.a n = par.a n) (hp : M.p = par.p) (hA : M.A ≤ par.A) (hG : par.G ≤ M.G)
    (o : Oracle) (R Rl R' : Reg) (evs2 : List Event)
    (hWF : WFReg par k Rl) (hS : Rl.Stable (par.cfg k)) (hO : o.Admissible (par.cfg k) Rl)
    (hr : Rl.round (par.cfg k) o = .done R' evs2) (hcores : Rl.cores = R.cores)
    (ret : Finset CD.Key) (seeds : Finset (CD.Key × CD.Object)) (pl : CD.Object → UPlan)
    (hI : PlanInv M.toGeometry Rl (CD.units (QPRun.compile R) seeds) pl)
    (hmin : CertificatePly.Minimal ret CD.lo CD.hi)
    (hkey : ∀ e ∈ ret, CD.KeyOK M (k + 1) e ∧ occ e)
    (hsok : ∀ s ∈ seeds, CD.SeedOK M (k + 1) ret s) (hsd : ∀ e ∈ ret, ∃ s ∈ seeds, s.1 = e) :
    CD.Stage M occ (k + 1) (QPRun.compile R) (QPRun.compile R') := by
  set c := par.cfg k with hc
  set plans : Finset UPlan := (objs Rl).image pl with hplans
  set out : UPlan → CD.Object := fun P => outOf c o Rl (P.eval CD.uobj) with hout
  obtain ⟨-, hcoresR', hwaitR', hpwB⟩ := final_commit par k o Rl R' evs2 hWF hO hr
  have hg := born_geom par k o Rl R' evs2 hWF hO hr
  have hev := hI.eval
  have hmemP : ∀ P, P ∈ plans ↔ ∃ z ∈ objs Rl, pl z = P := fun P => Finset.mem_image
  have hinj : ∀ z ∈ objs Rl, ∀ z' ∈ objs Rl, pl z = pl z' → z = z' := by
    intro z hz z' hz' he
    rw [← hev z hz, ← hev z' hz', he]
  -- eligible plans
  have hwobj : ∀ w ∈ Rl.waiting, QPRun.waitObj w ∈ objs Rl := fun w hw =>
    (mem_objs _ _).mpr (Or.inl ⟨w, hw, rfl⟩)
  have helig : ∀ P, P ∈ CD.eligPlans M (k + 1) plans ↔
      ∃ w ∈ Rl.waiting, w.mass ≤ par.a (k + 1) ∧ P = pl (QPRun.waitObj w) := by
    intro P
    unfold CD.eligPlans
    rw [Finset.mem_filter, hmemP]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, he⟩
      rw [hev z hz] at he
      obtain ⟨w, hw, hm, rfl⟩ := (eligible_obj M par hsched k Rl z hz).mp he
      exact ⟨w, hw, hm, rfl⟩
    · rintro ⟨w, hw, hm, rfl⟩
      refine ⟨⟨_, hwobj w hw, rfl⟩, ?_⟩
      rw [hev _ (hwobj w hw)]
      exact (eligible_obj M par hsched k Rl _ (hwobj w hw)).mpr ⟨w, hw, hm, rfl⟩
  have hout_w : ∀ w ∈ Rl.waiting, out (pl (QPRun.waitObj w)) = QPRun.coreObj (newCore c o Rl w) := by
    intro w hw
    show outOf c o Rl ((pl (QPRun.waitObj w)).eval CD.uobj) = _
    rw [hev _ (hwobj w hw), outOf_waitObj]
  have hborn : ∀ x, x ∈ CD.bornCores M (k + 1) plans out ↔
      ∃ w ∈ Rl.waiting, w.mass ≤ par.a (k + 1) ∧ x = QPRun.coreObj (newCore c o Rl w) := by
    intro x
    unfold CD.bornCores
    rw [Finset.mem_image]
    constructor
    · rintro ⟨P, hP, rfl⟩
      obtain ⟨w, hw, hm, rfl⟩ := (helig P).mp hP
      exact ⟨w, hw, hm, hout_w w hw⟩
    · rintro ⟨w, hw, hm, rfl⟩
      exact ⟨_, (helig _).mpr ⟨w, hw, hm, rfl⟩, hout_w w hw⟩
  -- the next state
  have hnext : CD.nextSt M (k + 1) (QPRun.compile R) plans out = QPRun.compile R' := by
    have hroots : (CD.nextSt M (k + 1) (QPRun.compile R) plans out).roots =
        (QPRun.compile R').roots := by
      ext x
      rw [nextSt_roots par k o Rl R' evs2 hWF hO hr x]
      show x ∈ CD.survivors M (k + 1) plans out ∪ CD.bornCores M (k + 1) plans out ↔ _
      rw [Finset.mem_union, hborn]
      unfold CD.survivors
      rw [Finset.mem_filter, Finset.mem_image]
      apply or_congr_left
      constructor
      · rintro ⟨⟨P, hP, he⟩, hall⟩
        rw [Finset.mem_filter, hmemP] at hP
        obtain ⟨⟨z, hz, rfl⟩, hne⟩ := hP
        rw [hev z hz] at hne he
        subst he
        refine ⟨hz, fun h => hne ((eligible_obj M par hsched k Rl _ hz).mpr h), ?_⟩
        intro w hw hm
        exact hall _ ((hborn _).mpr ⟨w, hw, hm, rfl⟩)
      · rintro ⟨hx, hne, hall⟩
        refine ⟨⟨pl x, ?_, hev x hx⟩, ?_⟩
        · rw [Finset.mem_filter, hmemP, hev x hx]
          exact ⟨⟨x, hx, rfl⟩, fun h => hne ((eligible_obj M par hsched k Rl _ hx).mp h)⟩
        · intro c' hc'
          obtain ⟨w, hw, hm, rfl⟩ := (hborn c').mp hc'
          exact hall w hw hm
    have hcs : (CD.nextSt M (k + 1) (QPRun.compile R) plans out).cores =
        (QPRun.compile R').cores := by
      ext x
      change _ ↔ x ∈ (R'.cores.map QPRun.coreObj).toFinset
      simp only [CD.nextSt]
      rw [Finset.mem_union, Finset.mem_filter, hborn, List.mem_toFinset, List.mem_map]
      have hR : x ∈ (QPRun.compile R).cores ↔ ∃ Q ∈ Rl.cores, QPRun.coreObj Q = x := by
        show x ∈ (R.cores.map QPRun.coreObj).toFinset ↔ _
        rw [List.mem_toFinset, List.mem_map, hcores]
      rw [hR]
      constructor
      · rintro (⟨⟨Q, hQ, rfl⟩, hall⟩ | ⟨w, hw, hm, rfl⟩)
        · refine ⟨Q, (hcoresR' Q).mpr (Or.inl ⟨hQ, fun w hw hm hs => ?_⟩), rfl⟩
          exact hall _ ((hborn _).mpr ⟨w, hw, hm, rfl⟩) hs
        · exact ⟨_, (hcoresR' _).mpr (Or.inr ⟨w, hw, hm, rfl⟩), rfl⟩
      · rintro ⟨Q, hQ, rfl⟩
        rcases (hcoresR' Q).mp hQ with ⟨hQl, hall⟩ | ⟨w, hw, hm, rfl⟩
        · refine Or.inl ⟨⟨Q, hQl, rfl⟩, fun c' hc' hs => ?_⟩
          obtain ⟨w, hw, hm, rfl⟩ := (hborn c').mp hc'
          exact hall w hw hm hs
        · exact Or.inr ⟨w, hw, hm, rfl⟩
    cases hn : CD.nextSt M (k + 1) (QPRun.compile R) plans out
    rw [hn] at hroots hcs
    cases hc' : QPRun.compile R'
    rw [hc'] at hroots hcs
    simp only at hroots hcs
    rw [hroots, hcs]
  -- the plan of a root
  have hcoreQ : ∀ z ∈ objs Rl, z.wait = false → ∃ Q ∈ Rl.cores, z = QPRun.coreObj Q := by
    intro z hz hzw
    rcases (mem_objs _ _).mp hz with ⟨v, -, rfl⟩ | ⟨Q, hQ, rfl⟩
    · simp [QPRun.waitObj] at hzw
    · exact ⟨Q, ((API.mem_exposedCores_iff _ _).mp hQ).1, rfl⟩
  have hwaitV : ∀ z ∈ objs Rl, z.wait = true → ∃ v ∈ Rl.waiting, z = QPRun.waitObj v := by
    intro z hz hzw
    rcases (mem_objs _ _).mp hz with h | ⟨Q, -, rfl⟩
    · exact h
    · simp [QPRun.coreObj] at hzw
  -- a born core against a core of `Rl`
  have hvsCore : ∀ w ∈ Rl.waiting, w.mass ≤ par.a (k + 1) → ∀ Q ∈ Rl.cores,
      CD.Apart (QPRun.coreObj (newCore c o Rl w)) (QPRun.coreObj Q) ∨
        CD.Inside (QPRun.coreObj Q) (QPRun.coreObj (newCore c o Rl w)) := by
    intro w hw hm Q hQ
    by_cases hs : Q.iv.Sub (bOf c Rl w)
    · exact Or.inr hs
    · exact Or.inl (apart_of_pos ((hg w hw hm).2.2.2 Q hQ hs) _ _ _ _)
  refine ⟨⟨ret, seeds, plans, out, hmin, hkey, hsok, hsd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩, hnext⟩
  · -- inside
    intro P hP
    obtain ⟨z, hz, rfl⟩ := (hmemP P).mp hP
    exact hI.atoms z hz
  · -- cover
    intro u hu
    obtain ⟨z, hz, hu'⟩ := hI.cover u hu
    exact ⟨pl z, (hmemP _).mpr ⟨z, hz, rfl⟩, hu'⟩
  · -- unique
    intro P hP P' hP' u h1 h2
    obtain ⟨z, hz, rfl⟩ := (hmemP P).mp hP
    obtain ⟨z', hz', rfl⟩ := (hmemP P').mp hP'
    by_contra hne
    have hzz : z ≠ z' := fun h => hne (h ▸ rfl)
    exact Finset.disjoint_left.mp (hI.disj z hz z' hz' hzz) h1 h2
  · -- legal
    intro P hP
    obtain ⟨z, hz, rfl⟩ := (hmemP P).mp hP
    exact hI.legal z hz
  · -- stable
    intro P hP P' hP' hne hw
    obtain ⟨z, hz, rfl⟩ := (hmemP P).mp hP
    obtain ⟨z', hz', rfl⟩ := (hmemP P').mp hP'
    rw [hev z hz, hev z' hz'] at hw ⊢
    exact stable_obj M par hp hA k Rl hS z z' hz hz' (fun h => hne (h ▸ rfl)) hw.1 hw.2
  · -- born_proc
    intro P hP
    obtain ⟨w, hw, hm, rfl⟩ := (helig P).mp hP
    rw [hout_w w hw]; rfl
  · -- born_tag
    intro P hP
    obtain ⟨w, hw, hm, rfl⟩ := (helig P).mp hP
    rw [hout_w w hw, hsched]; rfl
  · -- born_lo
    intro P hP
    obtain ⟨w, hw, hm, rfl⟩ := (helig P).mp hP
    rw [hout_w w hw, hev _ (hwobj w hw)]
    exact (hg w hw hm).1.1
  · -- born_hi
    intro P hP
    obtain ⟨w, hw, hm, rfl⟩ := (helig P).mp hP
    rw [hout_w w hw, hev _ (hwobj w hw)]
    exact (hg w hw hm).1.2
  · -- born_len
    intro P hP
    obtain ⟨w, hw, hm, rfl⟩ := (helig P).mp hP
    rw [hout_w w hw, coreObj_eq, ivObj_len, hsched]
    have h1 := (hg w hw hm).2.1
    have h2 : par.G * (par.a (k + 1) : ℝ) ≤ M.G * par.a (k + 1) :=
      mul_le_mul_of_nonneg_right hG (Nat.cast_nonneg _)
    exact h1.trans h2
  · -- born_apart
    intro P hP P' hP' hne
    obtain ⟨w, hw, hm, rfl⟩ := (helig P).mp hP
    obtain ⟨w', hw', hm', rfl⟩ := (helig P').mp hP'
    rw [hout_w w hw, hout_w w' hw']
    have hww : w ≠ w' := fun h => hne (h ▸ rfl)
    have h := hpwB w hw hm w' hw' hm' hww
    generalize (par.cfg k).sep (par.cfg k).a = s at h
    exact apart_of_pos (lt_of_le_of_lt (Nat.zero_le _) (not_le.mp h)) _ _ _ _
  · -- born_wait
    intro P hP P' hP' hne hw'
    obtain ⟨w, hw, hm, rfl⟩ := (helig P).mp hP
    obtain ⟨z', hz', rfl⟩ := (hmemP P').mp hP'
    rw [hev z' hz'] at hw' ⊢
    rw [hout_w w hw]
    obtain ⟨v, hv, rfl⟩ := hwaitV z' hz' hw'
    have hvw : v ≠ w := fun h => hne (h ▸ rfl)
    exact apart_of_pos ((hg w hw hm).2.2.1 v hv hvw) _ _ _ _
  · -- born_swallow
    intro P hP P' hP' hne hw'
    obtain ⟨w, hw, hm, rfl⟩ := (helig P).mp hP
    obtain ⟨z', hz', rfl⟩ := (hmemP P').mp hP'
    rw [hev z' hz'] at hw' ⊢
    rw [hout_w w hw]
    obtain ⟨Q, hQ, rfl⟩ := hcoreQ z' hz' hw'
    exact hvsCore w hw hm Q hQ
  · -- born_cores
    intro P hP x hx
    obtain ⟨w, hw, hm, rfl⟩ := (helig P).mp hP
    rw [hout_w w hw]
    have hx' : x ∈ (R.cores.map QPRun.coreObj).toFinset := hx
    rw [List.mem_toFinset, List.mem_map, ← hcores] at hx'
    obtain ⟨Q, hQ, rfl⟩ := hx'
    exact hvsCore w hw hm Q hQ
  · -- born_sep
    intro P hP x hx hne
    obtain ⟨w, hw, hm, rfl⟩ := (helig P).mp hP
    rw [hout_w w hw] at hne ⊢
    rw [hnext] at hx
    have hx' : x ∈ (R'.cores.map QPRun.coreObj).toFinset := hx
    rw [List.mem_toFinset, List.mem_map] at hx'
    obtain ⟨Q, hQ, rfl⟩ := hx'
    have hN : newCore c o Rl w ∈ R'.cores := (hcoresR' _).mpr (Or.inr ⟨w, hw, hm, rfl⟩)
    have hQN : Q ≠ newCore c o Rl w := fun h => hne (h ▸ rfl)
    have hK1 := (A4_round_done par k Rl o hWF hS hO R' evs2 hr).k1
    have hsym : ∀ X Y : Core, par.A * ((min X.tag Y.tag : ℕ) : ℝ) ^ par.p < (X.iv.gap Y.iv : ℝ) →
        par.A * ((min Y.tag X.tag : ℕ) : ℝ) ^ par.p < (Y.iv.gap X.iv : ℝ) := by
      intro X Y h
      rwa [min_comm, A4a.gap_comm]
    have h := pw_mem (r := fun X Y : Core =>
      par.A * ((min X.tag Y.tag : ℕ) : ℝ) ^ par.p < (X.iv.gap Y.iv : ℝ)) hsym hK1 hQ hN hQN
    generalize newCore c o Rl w = N at h ⊢
    rw [coreObj_eq, coreObj_eq, gap_ivObj]
    show M.A * (min (Q.tag : ℝ) (N.tag : ℝ)) ^ M.p < (((Q.iv.gap N.iv : ℕ) : ℤ) : ℝ)
    rw [Nat.cast_min] at h
    rw [hp]
    have hx : (0 : ℝ) ≤ (min (Q.tag : ℝ) (N.tag : ℝ)) ^ par.p :=
      Real.rpow_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
    push_cast
    calc M.A * (min (Q.tag : ℝ) (N.tag : ℝ)) ^ par.p ≤ par.A * (min (Q.tag : ℝ) (N.tag : ℝ)) ^ par.p :=
          mul_le_mul_of_nonneg_right hA hx
      _ < _ := h

end QPCompStage
