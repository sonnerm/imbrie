import imbrie.QUBxTree

/-! # QUTreeConn · consecutive bookings meeting `Σ_g` lie in the principal's context `ctxG` (the 12-cell collar)

Round QA against upstream (2026-12-07), task TREE. Log: `imbrie/QU_TREE_log.md` §4.

At a state `(X, R)` with register coherence `RS.PCoh X R` and pairwise disjoint stored cells, a
consecutive booking `A` meeting `Σ_g` with `|A| ≤ 12 a_k` cells lies in
`ctxG = PP.preimage R.cells (ivOf I(Σ_g)) (12 a_k)`: the register's quotient takes one step per
partition cell (`stepR_ge`, `iterR_ge`, `stepL_le`, `iterL_le`). A connector `C` of a shell of `g`
is a positive atom whose booking is consecutive, meets `Σ_g`, and has `|Σ_C| ≤ s a_k` cells
(`conn_facts`, from (J2), `Weak.conn`, (J3), (J4)).

**Proved:** `sites_in_ctx` (one state, the geometric statement) and `conn_facts`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset
open ImbrieModel PX PX.RS PX.RP QUBxTree

namespace QUTreeConn

variable {L : ℕ}

/-! ## The register's quotient: one step per partition cell -/

theorem meets_of_mem {d e : PP.Iv} {x : ℤ} (hd : d.lo ≤ x ∧ x ≤ d.hi) (he : e.lo ≤ x ∧ x ≤ e.hi) :
    d.Meets e :=
  ⟨by linarith [hd.1, he.2], by linarith [he.1, hd.2]⟩

/-- Two stored cells of a pairwise disjoint list that meet are equal. -/
theorem eq_of_meets {l : List PP.Iv} (hd : l.Pairwise (fun c c' => ¬ c.Meets c')) {a b : PP.Iv}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a.Meets b) : a = b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hd
    rcases List.mem_cons.1 ha with hax | hax
    · rcases List.mem_cons.1 hb with hbx | hbx
      · rw [hax, hbx]
      · rw [hax] at hab
        exact absurd hab (hd.1 b hbx)
    · rcases List.mem_cons.1 hb with hbx | hbx
      · rw [hbx] at hab
        exact absurd ⟨hab.2, hab.1⟩ (hd.1 a hax)
      · exact ih hd.2 hax hbx

/-- **One quotient step to the right** from `h` (`h + 1` the site `y`) reaches every site of the cell
of `y`. -/
theorem stepR_ge {X : State L} {R : PP.Reg} (hP : PCoh X R)
    (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c')) {h : ℤ} {y : Fin L} (hy : (y : ℤ) = h + 1)
    {z : Fin L} (hz : z ∈ X.part.cell (X.part.cellOf y)) : (z : ℤ) ≤ PP.stepR R.cells h := by
  cases hc : X.isPart (X.part.cellOf y) with
  | true =>
    obtain ⟨d0, hd0, he⟩ := hP.stored _ hc
    have hy0 : y ∈ clip L d0 := by rw [← he]; exact X.part.mem_cellOf y
    have hz0 : z ∈ clip L d0 := by rw [← he]; exact hz
    rw [mem_clip] at hy0 hz0
    unfold PP.stepR
    split
    · rename_i d hf
      have h1 := List.find?_some hf
      have h2 := List.mem_of_find?_eq_some hf
      simp only [decide_eq_true_eq] at h1
      have e : d = d0 := eq_of_meets hd h2 hd0 (meets_of_mem h1 ⟨by omega, by omega⟩)
      subst e
      omega
    · rename_i hf
      have := List.find?_eq_none.1 hf d0 hd0
      simp only [decide_eq_true_eq, not_and, not_le] at this
      have := this (by omega)
      omega
  | false =>
    obtain ⟨i0, hi0, -⟩ := hP.free _ hc
    have hy0 : y = i0 := by
      have := X.part.mem_cellOf y
      rw [hi0] at this
      simpa using this
    have hz0 : z = i0 := by rw [hi0] at hz; simpa using hz
    have hgt := PP.stepR_gt R.cells h
    have : (z : ℤ) = h + 1 := by rw [hz0, ← hy0]; exact hy
    omega

/-- **One quotient step to the left** from `l` (`l − 1` the site `y`) reaches every site of the cell
of `y`. -/
theorem stepL_le {X : State L} {R : PP.Reg} (hP : PCoh X R)
    (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c')) {l : ℤ} {y : Fin L} (hy : (y : ℤ) = l - 1)
    {z : Fin L} (hz : z ∈ X.part.cell (X.part.cellOf y)) : PP.stepL R.cells l ≤ (z : ℤ) := by
  cases hc : X.isPart (X.part.cellOf y) with
  | true =>
    obtain ⟨d0, hd0, he⟩ := hP.stored _ hc
    have hy0 : y ∈ clip L d0 := by rw [← he]; exact X.part.mem_cellOf y
    have hz0 : z ∈ clip L d0 := by rw [← he]; exact hz
    rw [mem_clip] at hy0 hz0
    unfold PP.stepL
    split
    · rename_i d hf
      have h1 := List.find?_some hf
      have h2 := List.mem_of_find?_eq_some hf
      simp only [decide_eq_true_eq] at h1
      have e : d = d0 := eq_of_meets hd h2 hd0 (meets_of_mem h1 ⟨by omega, by omega⟩)
      subst e
      omega
    · rename_i hf
      have := List.find?_eq_none.1 hf d0 hd0
      simp only [decide_eq_true_eq, not_and, not_le] at this
      have := this (by omega)
      omega
  | false =>
    obtain ⟨i0, hi0, -⟩ := hP.free _ hc
    have hy0 : y = i0 := by
      have := X.part.mem_cellOf y
      rw [hi0] at this
      simpa using this
    have hz0 : z = i0 := by rw [hi0] at hz; simpa using hz
    have hlt := PP.stepL_lt R.cells l
    have : (z : ℤ) = l - 1 := by rw [hz0, ← hy0]; exact hy
    omega

/-- The number of cells of `X` meeting the integer interval `[u, x]`. -/
def ncells (X : State L) (u x : ℤ) : ℕ :=
  (univ.filter fun c : Fin X.part.n => ∃ z ∈ X.part.cell c, u ≤ (z : ℤ) ∧ (z : ℤ) ≤ x).card

theorem ncells_mono (X : State L) {u u' x x' : ℤ} (hu : u ≤ u') (hx : x' ≤ x) :
    ncells X u' x' ≤ ncells X u x := by
  apply card_le_card
  intro c hc
  obtain ⟨z, hz, h1, h2⟩ := (mem_filter.1 hc).2
  exact mem_filter.2 ⟨mem_univ _, z, hz, by omega, by omega⟩

/-- **`m` quotient steps to the right reach every site `x` whose interval from `h + 1` meets at most
`m` cells.** -/
theorem iterR_ge {X : State L} {R : PP.Reg} (hP : PCoh X R)
    (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c')) (x : Fin L) :
    ∀ (m : ℕ) (h : ℤ), -1 ≤ h → ncells X (h + 1) x ≤ m → (x : ℤ) ≤ PP.iterR R.cells m h := by
  intro m
  induction m with
  | zero =>
    intro h _ hn
    show (x : ℤ) ≤ h
    by_contra hx
    push Not at hx
    have : 0 < ncells X (h + 1) x :=
      card_pos.2 ⟨X.part.cellOf x, mem_filter.2 ⟨mem_univ _, x, X.part.mem_cellOf x, by omega,
        le_rfl⟩⟩
    omega
  | succ m ih =>
    intro h hh hn
    by_cases hx : (x : ℤ) ≤ h
    · exact hx.trans (PP.le_iterR R.cells (m + 1) h)
    · push Not at hx
      have hyL : (h + 1).toNat < L := by have := x.isLt; omega
      set y : Fin L := ⟨(h + 1).toNat, hyL⟩ with hydef
      have hy : (y : ℤ) = h + 1 := by simp only [hydef]; omega
      have hgt := PP.stepR_gt R.cells h
      have key : ncells X (PP.stepR R.cells h + 1) x ≤ m := by
        have hsub : (univ.filter fun c : Fin X.part.n =>
            ∃ z ∈ X.part.cell c, PP.stepR R.cells h + 1 ≤ (z : ℤ) ∧ (z : ℤ) ≤ x) ⊆
            (univ.filter fun c : Fin X.part.n =>
              ∃ z ∈ X.part.cell c, h + 1 ≤ (z : ℤ) ∧ (z : ℤ) ≤ x).erase (X.part.cellOf y) := by
          intro c hc
          obtain ⟨z, hz, h1, h2⟩ := (mem_filter.1 hc).2
          refine mem_erase.2 ⟨?_, mem_filter.2 ⟨mem_univ _, z, hz, by omega, h2⟩⟩
          rintro rfl
          have := stepR_ge hP hd hy hz
          omega
        have hmem : X.part.cellOf y ∈ (univ.filter fun c : Fin X.part.n =>
            ∃ z ∈ X.part.cell c, h + 1 ≤ (z : ℤ) ∧ (z : ℤ) ≤ x) :=
          mem_filter.2 ⟨mem_univ _, y, X.part.mem_cellOf y, by omega, by omega⟩
        have := card_le_card hsub
        rw [card_erase_of_mem hmem] at this
        unfold ncells at hn ⊢
        omega
      exact ih (PP.stepR R.cells h) (by omega) key

/-- **`m` quotient steps to the left reach every site `x` whose interval up to `l − 1` meets at most
`m` cells.** -/
theorem iterL_le {X : State L} {R : PP.Reg} (hP : PCoh X R)
    (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c')) (x : Fin L) :
    ∀ (m : ℕ) (l : ℤ), l ≤ L → ncells X x (l - 1) ≤ m → PP.iterL R.cells m l ≤ (x : ℤ) := by
  intro m
  induction m with
  | zero =>
    intro l _ hn
    show l ≤ (x : ℤ)
    by_contra hx
    push Not at hx
    have : 0 < ncells X x (l - 1) :=
      card_pos.2 ⟨X.part.cellOf x, mem_filter.2 ⟨mem_univ _, x, X.part.mem_cellOf x, le_rfl,
        by omega⟩⟩
    omega
  | succ m ih =>
    intro l hl hn
    by_cases hx : l ≤ (x : ℤ)
    · exact (PP.iterL_le R.cells (m + 1) l).trans hx
    · push Not at hx
      have hy0 : 0 ≤ l - 1 := by omega
      have hyL : (l - 1).toNat < L := by omega
      set y : Fin L := ⟨(l - 1).toNat, hyL⟩ with hydef
      have hy : (y : ℤ) = l - 1 := by simp only [hydef]; omega
      have hlt := PP.stepL_lt R.cells l
      have key : ncells X x (PP.stepL R.cells l - 1) ≤ m := by
        have hsub : (univ.filter fun c : Fin X.part.n =>
            ∃ z ∈ X.part.cell c, (x : ℤ) ≤ (z : ℤ) ∧ (z : ℤ) ≤ PP.stepL R.cells l - 1) ⊆
            (univ.filter fun c : Fin X.part.n =>
              ∃ z ∈ X.part.cell c, (x : ℤ) ≤ (z : ℤ) ∧ (z : ℤ) ≤ l - 1).erase (X.part.cellOf y) := by
          intro c hc
          obtain ⟨z, hz, h1, h2⟩ := (mem_filter.1 hc).2
          refine mem_erase.2 ⟨?_, mem_filter.2 ⟨mem_univ _, z, hz, h1, by omega⟩⟩
          rintro rfl
          have := stepL_le hP hd hy hz
          omega
        have hmem : X.part.cellOf y ∈ (univ.filter fun c : Fin X.part.n =>
            ∃ z ∈ X.part.cell c, (x : ℤ) ≤ (z : ℤ) ∧ (z : ℤ) ≤ l - 1) :=
          mem_filter.2 ⟨mem_univ _, y, X.part.mem_cellOf y, by omega, by omega⟩
        have := card_le_card hsub
        rw [card_erase_of_mem hmem] at this
        unfold ncells at hn ⊢
        omega
      exact ih (PP.stepL R.cells l) (by omega) key

/-! ## A consecutive booking meeting `Σ_g` lies in the collar -/

/-- Cells meeting the sites right of `I(Σ_g)` up to a site of `A` lie in `A` (both consecutive). -/
theorem cells_right_sub {X : State L} {B A : Finset (Fin X.part.n)} (hA : X.part.IsBooking A)
    {c0 : Fin X.part.n} (hc0A : c0 ∈ A) (hc0B : c0 ∈ B) {M : ℤ}
    (hM : ∀ u ∈ X.part.phys B, (u : ℤ) ≤ M) {z : Fin L} (hz : z ∈ X.part.phys A) :
    (univ.filter fun c : Fin X.part.n => ∃ w ∈ X.part.cell c, M + 1 ≤ (w : ℤ) ∧ (w : ℤ) ≤ z) ⊆
      A := by
  intro c hc
  obtain ⟨w, hw, h1, h2⟩ := (mem_filter.1 hc).2
  have hzA : X.part.cellOf z ∈ A := (Partition.mem_phys X.part).1 hz
  have hlo : c0 ≤ c := by
    by_contra hlt
    push Not at hlt
    obtain ⟨u, hu⟩ := X.part.cell_nonempty c0
    have := X.part.cell_lt hlt hw hu
    have hu' := hM u (X.part.cell_subset_phys hc0B hu)
    have : (w : ℤ) < (u : ℤ) := by exact_mod_cast this
    omega
  have hhi : c ≤ X.part.cellOf z := by
    by_contra hlt
    push Not at hlt
    have := X.part.cell_lt hlt (X.part.mem_cellOf z) hw
    have : (z : ℤ) < (w : ℤ) := by exact_mod_cast this
    omega
  exact hA.2 _ _ _ hc0A hzA hlo hhi

/-- The mirror of `cells_right_sub`. -/
theorem cells_left_sub {X : State L} {B A : Finset (Fin X.part.n)} (hA : X.part.IsBooking A)
    {c0 : Fin X.part.n} (hc0A : c0 ∈ A) (hc0B : c0 ∈ B) {M : ℤ}
    (hM : ∀ u ∈ X.part.phys B, M ≤ (u : ℤ)) {z : Fin L} (hz : z ∈ X.part.phys A) :
    (univ.filter fun c : Fin X.part.n => ∃ w ∈ X.part.cell c, (z : ℤ) ≤ (w : ℤ) ∧ (w : ℤ) ≤ M - 1)
      ⊆ A := by
  intro c hc
  obtain ⟨w, hw, h1, h2⟩ := (mem_filter.1 hc).2
  have hzA : X.part.cellOf z ∈ A := (Partition.mem_phys X.part).1 hz
  have hhi : c ≤ c0 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨u, hu⟩ := X.part.cell_nonempty c0
    have := X.part.cell_lt hlt hu hw
    have hu' := hM u (X.part.cell_subset_phys hc0B hu)
    have : (u : ℤ) < (w : ℤ) := by exact_mod_cast this
    omega
  have hlo : X.part.cellOf z ≤ c := by
    by_contra hlt
    push Not at hlt
    have := X.part.cell_lt hlt hw (X.part.mem_cellOf z)
    have : (w : ℤ) < (z : ℤ) := by exact_mod_cast this
    omega
  exact hA.2 _ _ _ hzA hc0A hlo hhi

/-- **A consecutive booking `A` meeting `Σ_g` with at most `12 a_k` cells lies in `ctxG`** (under
`PCoh` and disjoint stored cells). -/
theorem sites_in_ctx (P : Params) {X : State L} {R : PP.Reg} (hP : PCoh X R)
    (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c')) (i : X.ord.idx)
    (hB : X.part.IsBooking (X.ord.entry i).book) {A : Finset (Fin X.part.n)}
    (hA : X.part.IsBooking A) (hAB : ∃ c ∈ A, c ∈ (X.ord.entry i).book)
    (hcard : A.card ≤ 12 * P.a X.k) {y : ℕ} (hy : y ∈ sitesN X A) :
    (ctxG P R X i).lo ≤ (y : ℤ) ∧ (y : ℤ) ≤ (ctxG P R X i).hi := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨c0, hc0A, hc0B⟩ := hAB
  set S := X.part.phys (X.ord.entry i).book with hSdef
  have hS : S.Nonempty := X.part.phys_nonempty hB.1
  have hIlo : (ivOf S).lo = ((S.min' hS : Fin L) : ℤ) := by
    unfold ivOf
    split_ifs
    rfl
  have hIhi : (ivOf S).hi = ((S.max' hS : Fin L) : ℤ) := by
    unfold ivOf
    split_ifs
    rfl
  have hmax : ∀ u ∈ S, (u : ℤ) ≤ ((S.max' hS : Fin L) : ℤ) := fun u hu => by
    have := Fin.le_def.1 (S.le_max' u hu); exact_mod_cast this
  have hmin : ∀ u ∈ S, ((S.min' hS : Fin L) : ℤ) ≤ (u : ℤ) := fun u hu => by
    have := Fin.le_def.1 (S.min'_le u hu); exact_mod_cast this
  have hmnL : ((S.min' hS : Fin L) : ℤ) < L := by have := (S.min' hS).isLt; omega
  have hmx0 : (0 : ℤ) ≤ ((S.max' hS : Fin L) : ℤ) := by positivity
  -- the collar
  have hctx : ctxG P R X i = PP.preimage R.cells (ivOf S) (12 * P.a X.k) := rfl
  have hsl0 : (PP.snap R.cells (ivOf S)).lo ≤ (ivOf S).lo :=
    PP.foldl_min_le ((R.cells).filter (fun c => decide (c.Meets (ivOf S)))) _
  have hsh0 : (ivOf S).hi ≤ (PP.snap R.cells (ivOf S)).hi :=
    PP.le_foldl_max ((R.cells).filter (fun c => decide (c.Meets (ivOf S)))) _
  have hsl : (PP.snap R.cells (ivOf S)).lo ≤ ((S.min' hS : Fin L) : ℤ) := hsl0.trans hIlo.le
  have hsh : ((S.max' hS : Fin L) : ℤ) ≤ (PP.snap R.cells (ivOf S)).hi := hIhi.symm.le.trans hsh0
  have hlo1 : (ctxG P R X i).lo ≤ (PP.snap R.cells (ivOf S)).lo := by
    rw [hctx]; exact PP.iterL_le R.cells _ _
  have hhi1 : (PP.snap R.cells (ivOf S)).hi ≤ (ctxG P R X i).hi := by
    rw [hctx]; exact PP.le_iterR R.cells _ _
  refine ⟨?_, ?_⟩
  · by_cases hz1 : ((S.min' hS : Fin L) : ℤ) ≤ (z : ℤ)
    · exact hlo1.trans (hsl.trans hz1)
    · push Not at hz1
      have hzL : (PP.snap R.cells (ivOf S)).lo ≤ (L : ℤ) := by omega
      have h1 : ncells X z ((PP.snap R.cells (ivOf S)).lo - 1) ≤
          ncells X z (((S.min' hS : Fin L) : ℤ) - 1) := ncells_mono X le_rfl (by omega)
      have h2 : ncells X z (((S.min' hS : Fin L) : ℤ) - 1) ≤ A.card :=
        card_le_card (cells_left_sub hA hc0A hc0B hmin hz)
      have hn : ncells X z ((PP.snap R.cells (ivOf S)).lo - 1) ≤ 12 * P.a X.k := by omega
      rw [hctx]
      exact iterL_le hP hd z (12 * P.a X.k) _ hzL hn
  · by_cases hz1 : (z : ℤ) ≤ ((S.max' hS : Fin L) : ℤ)
    · exact (hz1.trans hsh).trans hhi1
    · push Not at hz1
      have hh : -1 ≤ (PP.snap R.cells (ivOf S)).hi := by omega
      have h1 : ncells X ((PP.snap R.cells (ivOf S)).hi + 1) z ≤
          ncells X (((S.max' hS : Fin L) : ℤ) + 1) z := ncells_mono X (by omega) le_rfl
      have h2 : ncells X (((S.max' hS : Fin L) : ℤ) + 1) z ≤ A.card :=
        card_le_card (cells_right_sub hA hc0A hc0B hmax hz)
      have hn : ncells X ((PP.snap R.cells (ivOf S)).hi + 1) z ≤ 12 * P.a X.k := by omega
      rw [hctx]
      exact iterR_ge hP hd z (12 * P.a X.k) _ hh hn

/-! ## On the run -/

/-- **A connector** (of a shell of `g` in a well-formed state): a positive atom whose booking is
consecutive, meets `Σ_g`, and has at most `s a_k` cells ((J2), `Weak.conn`, (J3), (J4)). -/
theorem conn_facts {P : Params} {ω : Disorder} {o : ℤ} {X : State L} (hW : WellFormed P ω o X)
    {i : X.ord.idx} {t : ShellIx X.aIdx} (ht : t ∈ Weak.shells X i) {a : X.aIdx}
    (ha : a ∈ t.conns) :
    X.part.IsBooking (X.atom a).book ∧ (∃ c ∈ (X.atom a).book, c ∈ (X.ord.entry i).book) ∧
      (X.atom a).book.card ≤ P.s * P.a X.k := by
  have hc : a ∈ Weak.conn X i := PX.conns_mem ht ha
  unfold Weak.conn PV.Frame.conn State.posSet at hc
  obtain ⟨-, hpos, c, hc1, hc2⟩ := Finset.mem_filter.1 hc
  obtain ⟨p, x, α, I0, hk⟩ := hpos
  have hBi : X.part.IsBooking (X.ord.entry i).book := (hW.j2.ord i).2.2
  have hP : (Weak.frame X i).P = (X.ord.entry i).book := State.pvFrame_P X hBi
  refine ⟨(hW.j2.pos a p x α I0 hk).2.2.1, ⟨c, hc1, ?_⟩, ?_⟩
  · have : c ∈ (Weak.frame X i).P := hc2
    rwa [hP] at this
  · have h3 := hW.j3.pos a p x α I0 hk
    have h4 := hW.j4.pos a p x α I0 hk
    exact h3.trans (Nat.mul_le_mul_left _ h4.le)

end QUTreeConn
