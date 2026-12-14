import imbrie.PPDefs
import imbrie.PPA1Order
import imbrie.QPCompStageB

/-! # QPCompStageC · COMP1: the closure of a G2 merge

Package COMP1 (`QP_workorder.md`), CP2-R §4. During G2 (after G1) waiting intervals may overlap
(a seed over an old waiting object), so the round argument `mergeClosed_of_disjoint` does not apply.
Here the closure of the G2 hull (`MergeClosed`) is proved from the **selection rule** of
`Reg.findPair`: the chosen pair minimizes (number of objects between, endpoint order). Any two
overlapping operational objects with a waiting member give an adjacent pair at gap `0`, so the chosen
pair is adjacent, and a waiting object sticking out of the hull while containing a hidden core of
the hull would give a pair strictly earlier in the selection order. -/

set_option autoImplicit false

noncomputable section

namespace QPCompStage

open PP

/-! ## The list of pairs -/

theorem mem_withDist (x : Obj) (ys : List Obj) :
    ∀ (d : ℕ) (q : ℕ × Obj × Obj),
      q ∈ Reg.withDist x d ys ↔ ∃ j, ∃ hj : j < ys.length, q = (d + j, x, ys[j]) := by
  induction ys with
  | nil => intro d q; simp [Reg.withDist]
  | cons y ys ih =>
    intro d q
    simp only [Reg.withDist, List.mem_cons, ih, List.length_cons]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨j + 1, by omega, by simp only [List.getElem_cons_succ]; congr 1; omega⟩
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero => left; simp
      | succ j =>
        right
        exact ⟨j, by omega, by simp only [List.getElem_cons_succ]; congr 1; omega⟩

theorem mem_allPairs (l : List Obj) :
    ∀ q : ℕ × Obj × Obj, q ∈ Reg.allPairs l ↔
      ∃ i j, ∃ hi : i < l.length, ∃ hj : j < l.length, i < j ∧ q = (j - i, l[i], l[j]) := by
  induction l with
  | nil => intro q; simp [Reg.allPairs]
  | cons x xs ih =>
    intro q
    simp only [Reg.allPairs, List.mem_append, mem_withDist, ih, List.length_cons]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨i, j, hi, hj, hij, rfl⟩)
      · exact ⟨0, j + 1, by omega, by omega, by omega, by
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]; congr 1; omega⟩
      · exact ⟨i + 1, j + 1, by omega, by omega, by omega, by
          simp only [List.getElem_cons_succ]; congr 1; omega⟩
    · rintro ⟨i, j, hi, hj, hij, rfl⟩
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j =>
          left
          exact ⟨j, by omega, by simp only [List.getElem_cons_succ, List.getElem_cons_zero]; congr 1; omega⟩
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          right
          exact ⟨i, j, by omega, by omega, by omega, by simp only [List.getElem_cons_succ]; congr 1; omega⟩

/-! ## The selection order -/

theorem iv_eq_iff (I J : Iv) : I = J ↔ I.lo = J.lo ∧ I.hi = J.hi :=
  ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => iv_eq_of h.1 h.2⟩

theorem pairLT_iff (p q : ℕ × Obj × Obj) :
    Reg.pairLT p q = true ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧
      (p.2.1.iv.lo < q.2.1.iv.lo ∨ (p.2.1.iv.lo = q.2.1.iv.lo ∧ p.2.1.iv.hi < q.2.1.iv.hi) ∨
        (p.2.1.iv.lo = q.2.1.iv.lo ∧ p.2.1.iv.hi = q.2.1.iv.hi ∧
          (p.2.2.iv.lo < q.2.2.iv.lo ∨
            (p.2.2.iv.lo = q.2.2.iv.lo ∧ p.2.2.iv.hi < q.2.2.iv.hi))))) := by
  unfold Reg.pairLT Iv.lexLT
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, iv_eq_iff, or_assoc, and_assoc]

theorem pairLT_trans {p q r : ℕ × Obj × Obj} (h1 : Reg.pairLT p q = true)
    (h2 : Reg.pairLT q r = true) : Reg.pairLT p r = true := by
  rw [pairLT_iff] at h1 h2 ⊢
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · exact Or.inl (Nat.lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · right; refine ⟨e1.trans e2, ?_⟩
    rcases h1 with h1 | ⟨e3, h1⟩ | ⟨e3, e4, h1⟩ <;> rcases h2 with h2 | ⟨e5, h2⟩ | ⟨e5, e6, h2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (e5 ▸ h1)
    · exact Or.inl (e5 ▸ h1)
    · exact Or.inl (e3.symm ▸ h2)
    · exact Or.inr (Or.inl ⟨e3.trans e5, lt_trans h1 h2⟩)
    · exact Or.inr (Or.inl ⟨e3.trans e5, e6 ▸ h1⟩)
    · exact Or.inl (e3.symm ▸ h2)
    · exact Or.inr (Or.inl ⟨e3.trans e5, e4.symm ▸ h2⟩)
    · right; right; refine ⟨e3.trans e5, e4.trans e6, ?_⟩
      rcases h1 with h1 | ⟨e7, h1⟩ <;> rcases h2 with h2 | ⟨e8, h2⟩
      · exact Or.inl (lt_trans h1 h2)
      · exact Or.inl (e8 ▸ h1)
      · exact Or.inl (e7.symm ▸ h2)
      · exact Or.inr ⟨e7.trans e8, lt_trans h1 h2⟩

theorem pairLT_irrefl (p : ℕ × Obj × Obj) : Reg.pairLT p p = false := by
  cases h : Reg.pairLT p p
  · rfl
  · rw [pairLT_iff] at h
    rcases h with h | ⟨-, h | ⟨-, h⟩ | ⟨-, -, h | ⟨-, h⟩⟩⟩ <;> exact (lt_irrefl _ h).elim

/-- The fold of `findPair` returns a minimum. -/
theorem foldMin (l : List (ℕ × Obj × Obj)) :
    ∀ (init : Option (ℕ × Obj × Obj)) (r : ℕ × Obj × Obj),
      l.foldl (fun best q => match best with
        | none => some q
        | some r => if Reg.pairLT q r then some q else best) init = some r →
      (r ∈ l ∨ init = some r) ∧ (∀ r0, init = some r0 → r = r0 ∨ Reg.pairLT r r0 = true) ∧
        ∀ q ∈ l, Reg.pairLT q r = false := by
  induction l with
  | nil =>
    intro init r h
    simp only [List.foldl_nil] at h
    subst h
    exact ⟨Or.inr rfl, fun r0 h0 => Or.inl (Option.some.inj h0.symm ▸ rfl), by simp⟩
  | cons q l ih =>
    intro init r h
    simp only [List.foldl_cons] at h
    cases init with
    | none =>
      obtain ⟨h1, h2, h3⟩ := ih _ r h
      have hq := h2 q rfl
      refine ⟨?_, (fun r0 h0 => by cases h0), ?_⟩
      · rcases h1 with h1 | h1
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inl (by rw [Option.some.inj h1]; exact List.mem_cons_self)
      · intro q' hq'
        rcases List.mem_cons.mp hq' with rfl | hq'
        · rcases hq with rfl | hq
          · exact pairLT_irrefl _
          · cases hc : Reg.pairLT q' r
            · rfl
            · have := pairLT_trans hc hq; rw [pairLT_irrefl] at this; cases this
        · exact h3 q' hq'
    | some r0 =>
      by_cases hlt : Reg.pairLT q r0 = true
      · simp only [hlt, ↓reduceIte] at h
        obtain ⟨h1, h2, h3⟩ := ih _ r h
        have hq := h2 q rfl
        refine ⟨?_, ?_, ?_⟩
        · rcases h1 with h1 | h1
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inl (by rw [Option.some.inj h1]; exact List.mem_cons_self)
        · intro r1 hr1
          obtain rfl := Option.some.inj hr1
          rcases hq with rfl | hq
          · exact Or.inr hlt
          · exact Or.inr (pairLT_trans hq hlt)
        · intro q' hq'
          rcases List.mem_cons.mp hq' with rfl | hq'
          · rcases hq with rfl | hq
            · exact pairLT_irrefl _
            · cases hc : Reg.pairLT q' r
              · rfl
              · have := pairLT_trans hc hq; rw [pairLT_irrefl] at this; cases this
          · exact h3 q' hq'
      · simp only [hlt] at h
        obtain ⟨h1, h2, h3⟩ := ih _ r h
        have hq := h2 r0 rfl
        refine ⟨?_, ?_, ?_⟩
        · rcases h1 with h1 | h1
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr h1
        · intro r1 hr1
          obtain rfl := Option.some.inj hr1
          exact hq
        · intro q' hq'
          rcases List.mem_cons.mp hq' with rfl | hq'
          · cases hc : Reg.pairLT q' r
            · rfl
            · rcases hq with rfl | hq
              · exact absurd hc hlt
              · exact absurd (pairLT_trans hc hq) hlt
          · exact h3 q' hq'

/-- The candidate pairs of G2. -/
def psOf (c : StepCfg) (X : Reg) : List (ℕ × Obj × Obj) :=
  (Reg.allPairs (Reg.sortObjs X.ops)).filter (fun q => (q.2.1.isWait || q.2.2.isWait) &&
    decide (q.2.1.iv.gap q.2.2.iv ≤ c.sep (min q.2.1.tag q.2.2.tag)))

theorem findPair_min (c : StepCfg) (X : Reg) (x y : Obj) (h : X.findPair c = some (x, y)) :
    ∃ d, (d, x, y) ∈ psOf c X ∧ ∀ q ∈ psOf c X, Reg.pairLT q (d, x, y) = false := by
  unfold Reg.findPair at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨r, hr, hre⟩ := h
  obtain ⟨h1, -, h3⟩ := foldMin _ none r hr
  obtain ⟨d, x', y'⟩ := r
  simp only [Prod.mk.injEq] at hre
  obtain ⟨rfl, rfl⟩ := hre
  rcases h1 with h1 | h1
  · exact ⟨d, h1, h3⟩
  · cases h1

/-! ## The closure of a G2 merge -/

theorem lexLE_unfold {I J : Iv} (h : I.lexLE J = true) : I.lo < J.lo ∨ (I.lo = J.lo ∧ I.hi ≤ J.hi) := by
  unfold Iv.lexLE at h
  simpa using h

/-- **The closure of a G2 hull** (CP2-R §4 with the selection rule of G2). -/
theorem mergeClosed_findPair (par : RegParams) (k : ℕ) (X : Reg) (hWP : A4a.WFPre par k X)
    (hHT : HiddenTag X) (x y : Obj) (hxy : X.findPair (par.cfg k) = some (x, y)) :
    MergeClosed X (x.iv.hull y.iv) := by
  set c := par.cfg k
  set s := Reg.sortObjs X.ops with hs
  obtain ⟨hperm, hsorted⟩ := A1Order.sortObjs_spec X.ops
  have hsortedG : ∀ a b (ha : a < s.length) (hb : b < s.length), a < b →
      s[a].iv.lexLE s[b].iv = true := by
    intro a b ha hb hab
    exact List.pairwise_iff_getElem.mp hsorted a b ha hb hab
  have hmemS : ∀ a (ha : a < s.length), s[a] ∈ X.ops :=
    fun a ha => hperm.mem_iff.mp (List.getElem_mem ha)
  obtain ⟨d, hdmem, hmin⟩ := findPair_min c X x y hxy
  obtain ⟨hdall, -⟩ := List.mem_filter.mp hdmem
  obtain ⟨i, j, hi, hj, hij, hq⟩ := (mem_allPairs s _).mp hdall
  simp only [Prod.mk.injEq] at hq
  obtain ⟨hd, hxi0, hyj0⟩ := hq
  have hxi : s[i] = x := hxi0.symm
  have hyj : s[j] = y := hyj0.symm
  -- adjacency: an overlapping pair with a waiting member gives an adjacent valid pair
  have adj : ∀ a b (ha : a < s.length) (hb : b < s.length), a < b → s[a].iv.Meets s[b].iv →
      (s[a].isWait = true ∨ s[b].isWait = true) →
      ∃ ha1 : a + 1 < s.length, (1, s[a], s[a + 1]) ∈ psOf c X := by
    intro a b ha hb hab hm hw
    have ha1 : a + 1 < s.length := by omega
    refine ⟨ha1, List.mem_filter.mpr ⟨(mem_allPairs s _).mpr ⟨a, a + 1, ha, ha1, by omega, by
      simp⟩, ?_⟩⟩
    have hwa : s[a].isWait = true := by
      rcases hw with hw | hw
      · exact hw
      · rcases (API.mem_ops X _).mp (hmemS a ha) with ⟨v, _, hv⟩ | ⟨Q, hQ, hQe⟩
        · rw [hv]; rfl
        · exfalso
          rcases (API.mem_ops X _).mp (hmemS b hb) with ⟨v, hv, hve⟩ | ⟨Q', _, hQe'⟩
          · obtain ⟨hQc, hQx⟩ := (API.mem_exposedCores X Q).mp hQ
            rw [hQe, hve] at hm
            have hsub : Q.iv.Sub v.iv := hWP.k4 v hv Q hQc hm
            have : X.hiddenB Q = true := (API.hiddenB_eq_true_iff X Q).mpr ⟨v, hv, hsub⟩
            rw [hQx] at this; cases this
          · rw [hQe'] at hw; cases hw
    have hlo1 := lexLE_unfold (hsortedG a (a + 1) ha ha1 (by omega))
    have hlo2 : s[a + 1].iv.lo ≤ s[b].iv.lo := by
      rcases Nat.lt_or_ge (a + 1) b with h | h
      · rcases lexLE_unfold (hsortedG (a + 1) b ha1 hb h) with h' | h' <;> omega
      · have : a + 1 = b := by omega
        subst this; exact le_rfl
    have hmeet : s[a].iv.Meets s[a + 1].iv := by
      have := s[a + 1].iv.le
      unfold Iv.Meets at hm ⊢
      constructor <;> omega
    simp only [hwa, Bool.true_or, Bool.true_and, decide_eq_true_eq]
    rw [A2.gap_eq_zero_of_meets hmeet]
    exact Nat.zero_le _
  have minAdj : ∀ a (ha : a < s.length) (ha1 : a + 1 < s.length),
      (1, s[a], s[a + 1]) ∈ psOf c X → d = 1 ∧ ¬ (s[a].iv.lo < x.iv.lo) := by
    intro a ha ha1 hmem
    have := hmin _ hmem
    have hc : ¬ (Reg.pairLT (1, s[a], s[a + 1]) (d, x, y) = true) := by rw [this]; simp
    rw [pairLT_iff] at hc
    have hd1 : d = 1 := by
      by_contra hne
      exact hc (Or.inl (by omega))
    exact ⟨hd1, fun hlt => hc (Or.inr ⟨hd1.symm, Or.inl hlt⟩)⟩
  have hxlo : x.iv.lo ≤ y.iv.lo := by
    have := lexLE_unfold (hsortedG i j hi hj hij)
    rw [hxi, hyj] at this; omega
  have hhlo : (x.iv.hull y.iv).lo = x.iv.lo := by
    show min x.iv.lo y.iv.lo = x.iv.lo; exact min_eq_left hxlo
  have hhhi : (x.iv.hull y.iv).hi = max x.iv.hi y.iv.hi := rfl
  -- the main argument
  intro P hP hPh hhid
  obtain ⟨w, hw, hPw⟩ := (API.hiddenB_eq_true_iff X P).mp hhid
  -- `P` inside an operational object inside the hull gives the waiting object
  have viaOp : ∀ z ∈ X.ops, z.iv.Sub (x.iv.hull y.iv) → P.iv.Sub z.iv →
      ∃ w' ∈ X.waiting, w'.iv.Sub (x.iv.hull y.iv) ∧ P.tag ≤ w'.req := by
    intro z hz hzh hPz
    rcases (API.mem_ops X z).mp hz with ⟨v, hv, rfl⟩ | ⟨Q, hQ, rfl⟩
    · exact ⟨v, hv, hzh, hHT v hv P hP hPz⟩
    · exfalso
      obtain ⟨hQc, hQx⟩ := (API.mem_exposedCores X Q).mp hQ
      by_cases hPQ : P = Q
      · subst hPQ; rw [hQx] at hhid; cases hhid
      · exact A2.k1_not_meets par X hWP.k1 hP hQc hPQ (A1Stuck.meets_of_sub hPz)
  by_cases hwh : w.iv.Sub (x.iv.hull y.iv)
  · exact ⟨w, hw, hwh, hHT w hw P hP hPw⟩
  have hwops : Obj.wait w ∈ X.ops := (API.mem_ops X _).mpr (Or.inl ⟨w, hw, rfl⟩)
  obtain ⟨l, hl, hsl⟩ := List.mem_iff_getElem.mp (hperm.mem_iff.mpr hwops)
  have hxin : x.iv.Sub (x.iv.hull y.iv) := A1Fuel.Sub_hull_left _ _
  have hyin : y.iv.Sub (x.iv.hull y.iv) := A1Fuel.Sub_hull_right _ _
  have hli : l ≠ i := by
    intro e; subst e
    have hxw : x.iv = w.iv := by rw [← hxi, hsl]; rfl
    exact hwh (hxw ▸ hxin)
  have hlj : l ≠ j := by
    intro e; subst e
    have hyw : y.iv = w.iv := by rw [← hyj, hsl]; rfl
    exact hwh (hyw ▸ hyin)
  have hPl := P.iv.le
  unfold Iv.Sub at hPh hPw hwh
  rw [hhlo, hhhi] at hPh hwh
  have hwl : s[l].iv = w.iv := by rw [hsl]; rfl
  by_cases hA : w.iv.lo < x.iv.lo
  · -- `w` sticks out on the left: it comes before `x` and meets it
    have hli' : l < i := by
      rcases Nat.lt_or_ge l i with h | h
      · exact h
      · have := lexLE_unfold (hsortedG i l hi hl (by omega))
        rw [hxi, hwl] at this; omega
    obtain ⟨ha1, hmem⟩ := adj l i hl hi hli' (by
      rw [hwl, hxi]; unfold Iv.Meets; have := x.iv.le; constructor <;> omega)
      (Or.inl (by rw [hsl]; rfl))
    have := (minAdj l hl ha1 hmem).2
    rw [hwl] at this
    exact (this hA).elim
  · -- `w` sticks out on the right; it meets the member reaching the right end
    have hwr : max x.iv.hi y.iv.hi < w.iv.hi := by omega
    have hd1 : d = 1 := by
      rcases le_total x.iv.hi y.iv.hi with hxy' | hxy'
      · -- the member is `y`
        have hmeet : w.iv.Meets y.iv := by
          unfold Iv.Meets; have := y.iv.le; constructor <;> omega
        rcases Nat.lt_or_ge l j with h | h
        · obtain ⟨ha1, hmem⟩ := adj l j hl hj h (by rw [hwl, hyj]; exact hmeet)
            (Or.inl (by rw [hsl]; rfl))
          exact (minAdj l hl ha1 hmem).1
        · have hjl : j < l := by omega
          obtain ⟨ha1, hmem⟩ := adj j l hj hl hjl
            (by rw [hwl, hyj]; exact ⟨hmeet.2, hmeet.1⟩) (Or.inr (by rw [hsl]; rfl))
          exact (minAdj j hj ha1 hmem).1
      · have hmeet : w.iv.Meets x.iv := by
          unfold Iv.Meets; have := x.iv.le; constructor <;> omega
        rcases Nat.lt_or_ge l i with h | h
        · obtain ⟨ha1, hmem⟩ := adj l i hl hi h (by rw [hwl, hxi]; exact hmeet)
            (Or.inl (by rw [hsl]; rfl))
          exact (minAdj l hl ha1 hmem).1
        · have hil : i < l := by omega
          obtain ⟨ha1, hmem⟩ := adj i l hi hl hil
            (by rw [hwl, hxi]; exact ⟨hmeet.2, hmeet.1⟩) (Or.inr (by rw [hsl]; rfl))
          exact (minAdj i hi ha1 hmem).1
    have hji : j = i + 1 := by omega
    rcases Nat.lt_or_ge l i with h | h
    · have := lexLE_unfold (hsortedG l i hl hi h)
      rw [hwl, hxi] at this
      exfalso; omega
    · have hjl : j < l := by omega
      have hyw := lexLE_unfold (hsortedG j l hj hl hjl)
      rw [hwl, hyj] at hyw
      rcases le_total x.iv.hi y.iv.hi with hxy' | hxy'
      · exact viaOp y (hyj ▸ hmemS j hj) hyin ⟨by omega, by omega⟩
      · exact viaOp x (hxi ▸ hmemS i hi) hxin ⟨by omega, by omega⟩

end QPCompStage
