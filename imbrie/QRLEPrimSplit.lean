import imbrie.QRLE
import imbrie.I1FTens
import imbrie.I1WRun
import imbrie.I1RLDefs
import imbrie.I1RPVal

/-! # QRLEPrimSplit · the split half of `LocPrimStmt`, part 1: conjugation by the cell gates

`S = ∏_c S_c` is a list product (`BHComponents.gates (parts gate)`), in cell order. For an operator supported on
`T`, with `H` the cell hull of `T`, the gates of the cells missing `T` commute with every operator supported on `H`
(their support is the cell plus the outside of the zone), so the conjugation keeps only the cells meeting `T`;
these have disjoint supports, hence commute, and a list of such gates is determined by the finite set of its
(cell, gate) pairs. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS I1FTens

namespace QRLE
open I1WRun I1RLDefs I1RPVal

variable {L : ℕ}

/-! ## 1. Lists of gates -/

abbrev Cmp (L : ℕ) := Finset (Fin L) × Matrix.unitaryGroup (Config L) ℂ

/-- The product of the gates of a list, as an operator. -/
def prodG (xs : List (Cmp L)) : Op L := ((xs.map Prod.snd).prod : Matrix.unitaryGroup (Config L) ℂ)

theorem prodG_nil : prodG ([] : List (Cmp L)) = 1 := by simp [prodG]

theorem prodG_cons (a : Cmp L) (xs : List (Cmp L)) : prodG (a :: xs) = (a.2 : Op L) * prodG xs := by
  simp [prodG]

theorem star_mul_g (g : Matrix.unitaryGroup (Config L) ℂ) : star (g : Op L) * (g : Op L) = 1 :=
  Matrix.UnitaryGroup.star_mul_self g

theorem mul_star_g (g : Matrix.unitaryGroup (Config L) ℂ) : (g : Op L) * star (g : Op L) = 1 :=
  g.2.2

theorem loc_star {X : Finset (Fin L)} {A : Op L} (h : Loc X A) : Loc X (star A) := by
  rw [Matrix.star_eq_conjTranspose]; exact h.conjTranspose

/-- The hypotheses on a list of (cell, gate) pairs: the support of a gate is its cell plus the outside of the
zone; a cell meeting `T` lies in `H` and carries its gate exactly; a cell meeting `H` meets `T`. -/
structure GOK (Zn H T : Finset (Fin L)) (xs : List (Cmp L)) : Prop where
  sup : ∀ a ∈ xs, Loc (a.1 ∪ Znᶜ) (a.2 : Op L)
  rel : ∀ a ∈ xs, (a.1 ∩ T).Nonempty → a.1 ⊆ H ∧ Loc a.1 (a.2 : Op L)
  hull : ∀ a ∈ xs, (a.1 ∩ T).Nonempty ∨ Disjoint a.1 H
  pw : xs.Pairwise (fun a b => Disjoint a.1 b.1)
  ne : ∀ a ∈ xs, a.1.Nonempty

/-- The cells meeting `T`. -/
def pT (T : Finset (Fin L)) (a : Cmp L) : Bool := decide (a.1 ∩ T).Nonempty

theorem GOK.commute {Zn H T : Finset (Fin L)} {xs : List (Cmp L)} (h : GOK Zn H T xs) (hH : H ⊆ Zn)
    {a : Cmp L} (ha : a ∈ xs) (hm : ¬ (a.1 ∩ T).Nonempty) {A : Op L} (hA : Loc H A) :
    Commute (a.2 : Op L) A := by
  have hd : Disjoint a.1 H := (h.hull a ha).resolve_left hm
  refine (h.sup a ha).commute hA ?_
  rw [Finset.disjoint_union_left]
  refine ⟨hd, ?_⟩
  rw [Finset.disjoint_left]
  intro i hi hiH
  exact (Finset.mem_compl.1 hi) (hH hiH)

theorem GOK.tail {Zn H T : Finset (Fin L)} {a : Cmp L} {xs : List (Cmp L)} (h : GOK Zn H T (a :: xs)) :
    GOK Zn H T xs :=
  ⟨fun b hb => h.sup b (List.mem_cons_of_mem _ hb), fun b hb => h.rel b (List.mem_cons_of_mem _ hb),
    fun b hb => h.hull b (List.mem_cons_of_mem _ hb), (List.pairwise_cons.1 h.pw).2,
    fun b hb => h.ne b (List.mem_cons_of_mem _ hb)⟩

theorem locProd {Zn H T : Finset (Fin L)} {xs : List (Cmp L)} (h : GOK Zn H T xs) :
    Loc H (prodG (xs.filter (pT T))) := by
  induction xs with
  | nil => simpa [prodG_nil] using loc_one H
  | cons a xs ih =>
    by_cases hm : (a.1 ∩ T).Nonempty
    · rw [List.filter_cons_of_pos (by simpa [pT] using hm), prodG_cons]
      obtain ⟨h1, h2⟩ := h.rel a List.mem_cons_self hm
      exact (h2.mono h1).mul (ih h.tail)
    · rw [List.filter_cons_of_neg (by simpa [pT] using hm)]
      exact ih h.tail

theorem conjL_cons (a : Cmp L) (xs : List (Cmp L)) (A : Op L) :
    star (prodG (a :: xs)) * A * prodG (a :: xs) =
      star (prodG xs) * (star (a.2 : Op L) * A * (a.2 : Op L)) * prodG xs := by
  rw [prodG_cons, star_mul]; simp only [mul_assoc]

theorem conjR_cons (a : Cmp L) (xs : List (Cmp L)) (A : Op L) :
    prodG (a :: xs) * A * star (prodG (a :: xs)) =
      (a.2 : Op L) * (prodG xs * A * star (prodG xs)) * star (a.2 : Op L) := by
  rw [prodG_cons, star_mul]; simp only [mul_assoc]

theorem conjL_filter {Zn H T : Finset (Fin L)} (hH : H ⊆ Zn) :
    ∀ (xs : List (Cmp L)), GOK Zn H T xs → ∀ A : Op L, Loc H A →
      star (prodG xs) * A * prodG xs =
        star (prodG (xs.filter (pT T))) * A * prodG (xs.filter (pT T)) := by
  intro xs
  induction xs with
  | nil => intro _ A _; simp [prodG_nil]
  | cons a xs ih =>
    intro h A hA
    by_cases hm : (a.1 ∩ T).Nonempty
    · rw [List.filter_cons_of_pos (by simpa [pT] using hm), conjL_cons, conjL_cons]
      obtain ⟨h1, h2⟩ := h.rel a List.mem_cons_self hm
      have hg : Loc H (a.2 : Op L) := h2.mono h1
      exact ih h.tail _ (((loc_star hg).mul hA).mul hg)
    · rw [List.filter_cons_of_neg (by simpa [pT] using hm), conjL_cons]
      have hc := h.commute hH List.mem_cons_self hm hA
      have : star (a.2 : Op L) * A * (a.2 : Op L) = A := by
        rw [mul_assoc, ← hc.eq, ← mul_assoc, star_mul_g, one_mul]
      rw [this]
      exact ih h.tail A hA

theorem conjR_filter {Zn H T : Finset (Fin L)} (hH : H ⊆ Zn) :
    ∀ (xs : List (Cmp L)), GOK Zn H T xs → ∀ A : Op L, Loc H A →
      prodG xs * A * star (prodG xs) =
        prodG (xs.filter (pT T)) * A * star (prodG (xs.filter (pT T))) := by
  intro xs
  induction xs with
  | nil => intro _ A _; simp [prodG_nil]
  | cons a xs ih =>
    intro h A hA
    by_cases hm : (a.1 ∩ T).Nonempty
    · rw [List.filter_cons_of_pos (by simpa [pT] using hm), conjR_cons, conjR_cons, ih h.tail A hA]
    · rw [List.filter_cons_of_neg (by simpa [pT] using hm), conjR_cons, ih h.tail A hA]
      have hB : Loc H (prodG (xs.filter (pT T)) * A * star (prodG (xs.filter (pT T)))) :=
        ((locProd h.tail).mul hA).mul (loc_star (locProd h.tail))
      have hc := h.commute hH List.mem_cons_self hm hB
      generalize prodG (xs.filter (pT T)) * A * star (prodG (xs.filter (pT T))) = B at hc ⊢
      rw [hc.eq, mul_assoc, mul_star_g, mul_one]

theorem filter_nodup {Zn H T : Finset (Fin L)} {xs : List (Cmp L)} (h : GOK Zn H T xs) :
    (xs.filter (pT T)).Nodup := by
  refine List.Pairwise.imp_of_mem (fun {a b} ha hb hd hab => ?_) (h.pw.filter (pT T))
  subst hab
  have hne := h.ne a (List.mem_filter.1 ha).1
  obtain ⟨i, hi⟩ := hne
  exact Finset.disjoint_left.1 hd hi hi

theorem filter_pairwise_commute {Zn H T : Finset (Fin L)} {xs : List (Cmp L)} (h : GOK Zn H T xs) :
    ((xs.filter (pT T)).map Prod.snd).Pairwise Commute := by
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem (fun {a b} ha hb hd => ?_) (h.pw.filter (pT T))
  have ha' := List.mem_filter.1 ha
  have hb' := List.mem_filter.1 hb
  have hma : (a.1 ∩ T).Nonempty := by simpa [pT] using ha'.2
  have hmb : (b.1 ∩ T).Nonempty := by simpa [pT] using hb'.2
  have hc := ((h.rel a ha'.1 hma).2).commute (h.rel b hb'.1 hmb).2 hd
  exact Subtype.ext (by simpa using hc.eq)

/-- **The gates of the cells meeting `T`** determine the conjugation: two lists with the same filtered pairs
have the same filtered product. -/
theorem prodG_filter_eq {Zn Zn' H H' T : Finset (Fin L)} {xs ys : List (Cmp L)} (hx : GOK Zn H T xs)
    (hy : GOK Zn' H' T ys) (heq : (xs.filter (pT T)).toFinset = (ys.filter (pT T)).toFinset) :
    prodG (xs.filter (pT T)) = prodG (ys.filter (pT T)) := by
  have hp := List.perm_of_nodup_nodup_toFinset_eq (filter_nodup hx) (filter_nodup hy) heq
  unfold prodG
  rw [((hp.map Prod.snd).prod_eq' (filter_pairwise_commute hx))]

/-! ## 2. The cell hull and the gates of a state -/

section Hull
variable {Km K Zn : Finset (Fin L)}

theorem mem_cellHull {X : State L} {U : Finset (Fin L)} {i : Fin L} :
    i ∈ cellHull X U ↔ i ∈ U ∨ ∃ c, (X.part.cell c ∩ U).Nonempty ∧ i ∈ X.part.cell c := by
  unfold cellHull
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]

theorem subset_cellHull (X : State L) (U : Finset (Fin L)) : U ⊆ cellHull X U := fun _ h =>
  mem_cellHull.2 (Or.inl h)

theorem cell_sub_cellHull {X : State L} {U : Finset (Fin L)} {c : Fin X.part.n}
    (h : (X.part.cell c ∩ U).Nonempty) : X.part.cell c ⊆ cellHull X U := fun _ hi =>
  mem_cellHull.2 (Or.inr ⟨c, h, hi⟩)

theorem cellHull_mono (X : State L) {U V : Finset (Fin L)} (h : U ⊆ V) : cellHull X U ⊆ cellHull X V := by
  intro i hi
  rcases mem_cellHull.1 hi with hi | ⟨c, ⟨t, ht⟩, hic⟩
  · exact subset_cellHull X V (h hi)
  · exact mem_cellHull.2 (Or.inr ⟨c, ⟨t, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 ht).1,
      h (Finset.mem_inter.1 ht).2⟩⟩, hic⟩)

/-- A cell meeting the hull meets the set. -/
theorem cell_meets_of_hull {X : State L} {U : Finset (Fin L)} {c : Fin X.part.n}
    (h : (X.part.cell c ∩ cellHull X U).Nonempty) : (X.part.cell c ∩ U).Nonempty := by
  obtain ⟨i, hi⟩ := h
  rw [Finset.mem_inter] at hi
  rcases mem_cellHull.1 hi.2 with h1 | ⟨c2, hc2, hi2⟩
  · exact ⟨i, Finset.mem_inter.2 ⟨hi.1, h1⟩⟩
  · by_cases hc : c = c2
    · subst hc; exact hc2
    · exact absurd hi2 (Finset.disjoint_left.1 (X.part.cell_disjoint hc) hi.1)

theorem K_sub_Zn {x : WSt L} (ps : PrimSide Km K Zn x) : K ⊆ Zn := by
  intro i hi
  have h := ps.cellIn (x.Y.st.part.cellOf i) ⟨i, Finset.mem_inter.2 ⟨x.Y.st.part.mem_cellOf i, hi⟩⟩
  exact h (x.Y.st.part.mem_cellOf i)

theorem gok_of_ps {x : WSt L} (ps : PrimSide Km K Zn x) {T : Finset (Fin L)} (hT : T ⊆ K)
    (_hH : cellHull x.Y.st T ⊆ K) :
    GOK Zn (cellHull x.Y.st T) T (x.Y.st.part.parts x.Y.st.gate) where
  sup := by
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
    exact ps.gsup j
  rel := by
    intro a ha hm
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
    refine ⟨cell_sub_cellHull hm, ?_⟩
    obtain ⟨i, hi⟩ := hm
    have hZ : x.Y.st.part.cell j ⊆ Zn := ps.cellIn j ⟨i, Finset.mem_inter.2
      ⟨(Finset.mem_inter.1 hi).1, hT (Finset.mem_inter.1 hi).2⟩⟩
    exact ps.gsupIn j hZ
  hull := by
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
    by_cases h : (x.Y.st.part.cell j ∩ cellHull x.Y.st T).Nonempty
    · exact Or.inl (cell_meets_of_hull h)
    · exact Or.inr (Finset.not_nonempty_iff_eq_empty.1 h |> Finset.disjoint_iff_inter_eq_empty.2)
  pw := x.Y.st.part.parts_pairwise _
  ne := x.Y.st.part.parts_nonempty _

end Hull

/-! ## 3. Two related states -/

section Two
variable {Km K Zn Zn' : Finset (Fin L)} {x x' : WSt L}

theorem cell_counterpart (e : LocIso K x.Y x'.Y) (cg : CellGt K x.Y x'.Y) {c : Fin x.Y.st.part.n}
    (hc : x.Y.st.part.cell c ⊆ K) :
    ∃ c', x'.Y.st.part.cell c' = x.Y.st.part.cell c ∧ x'.Y.st.gate c' = x.Y.st.gate c := by
  obtain ⟨c', h1, -⟩ := (e.cells _ hc (x.Y.st.isPart c)).1 ⟨c, rfl, rfl⟩
  exact ⟨c', h1, cg c c' hc h1⟩

theorem cell_counterpart' (e : LocIso K x.Y x'.Y) (cg : CellGt K x.Y x'.Y) {c' : Fin x'.Y.st.part.n}
    (hc : x'.Y.st.part.cell c' ⊆ K) :
    ∃ c, x.Y.st.part.cell c = x'.Y.st.part.cell c' ∧ x'.Y.st.gate c' = x.Y.st.gate c := by
  obtain ⟨c, h1, -⟩ := (e.cells _ hc (x'.Y.st.isPart c')).2 ⟨c', rfl, rfl⟩
  exact ⟨c, h1, cg c c' (h1 ▸ hc) h1.symm⟩

theorem hull_transfer (e : LocIso K x.Y x'.Y) (cg : CellGt K x.Y x'.Y) {T : Finset (Fin L)} (_hT : T ⊆ K)
    (hH : cellHull x.Y.st T ⊆ K) : cellHull x'.Y.st T = cellHull x.Y.st T := by
  ext i
  constructor
  · intro hi
    rcases mem_cellHull.1 hi with hi | ⟨c', ⟨t, ht⟩, hic⟩
    · exact subset_cellHull _ _ hi
    · rw [Finset.mem_inter] at ht
      have htc : t ∈ x.Y.st.part.cell (x.Y.st.part.cellOf t) := x.Y.st.part.mem_cellOf t
      have hsub := cell_sub_cellHull (X := x.Y.st) (U := T) (c := x.Y.st.part.cellOf t) ⟨t, Finset.mem_inter.2 ⟨htc, ht.2⟩⟩
      obtain ⟨c'', h1, -⟩ := cell_counterpart e cg (hsub.trans hH)
      have htc'' : t ∈ x'.Y.st.part.cell c'' := h1 ▸ htc
      have hcc : c'' = c' := by
        by_contra hne
        exact Finset.disjoint_left.1 (x'.Y.st.part.cell_disjoint hne) htc'' ht.1
      subst hcc
      exact hsub (h1 ▸ hic)
  · intro hi
    rcases mem_cellHull.1 hi with hi | ⟨c, ⟨t, ht⟩, hic⟩
    · exact subset_cellHull _ _ hi
    · rw [Finset.mem_inter] at ht
      have hsub := cell_sub_cellHull (X := x.Y.st) (U := T) (c := c) ⟨t, Finset.mem_inter.2 ht⟩
      obtain ⟨c', h1, -⟩ := cell_counterpart e cg (hsub.trans hH)
      exact mem_cellHull.2 (Or.inr ⟨c', ⟨t, Finset.mem_inter.2 ⟨h1 ▸ ht.1, ht.2⟩⟩, h1 ▸ hic⟩)

theorem filter_pairs_eq (e : LocIso K x.Y x'.Y) (cg : CellGt K x.Y x'.Y) {T : Finset (Fin L)} (hT : T ⊆ K)
    (hH : cellHull x.Y.st T ⊆ K) :
    ((x.Y.st.part.parts x.Y.st.gate).filter (pT T)).toFinset =
      ((x'.Y.st.part.parts x'.Y.st.gate).filter (pT T)).toFinset := by
  have hH' := hull_transfer e cg hT hH
  ext a
  simp only [List.mem_toFinset, List.mem_filter, pT, decide_eq_true_eq]
  constructor
  · rintro ⟨ha, hm⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
    obtain ⟨c', h1, h2⟩ := cell_counterpart e cg ((cell_sub_cellHull hm).trans hH)
    refine ⟨List.mem_ofFn.2 ⟨c', ?_⟩, hm⟩
    simp only [h1, h2]
  · rintro ⟨ha, hm⟩
    obtain ⟨j', rfl⟩ := List.mem_ofFn.1 ha
    obtain ⟨c, h1, h2⟩ := cell_counterpart' e cg ((cell_sub_cellHull hm).trans (hH'.le.trans hH))
    refine ⟨List.mem_ofFn.2 ⟨c, ?_⟩, hm⟩
    simp only [h1, h2]

variable (ps : PrimSide Km K Zn x) (ps' : PrimSide Km K Zn' x')
include ps ps'

theorem conjL_eq (e : LocIso K x.Y x'.Y) (cg : CellGt K x.Y x'.Y) {T : Finset (Fin L)} (hT : T ⊆ K)
    (hH : cellHull x.Y.st T ⊆ K) {A : Op L} (hA : Loc T A) :
    star (x'.Y.st.S : Op L) * A * (x'.Y.st.S : Op L) = star (x.Y.st.S : Op L) * A * (x.Y.st.S : Op L) := by
  have hH' := hull_transfer e cg hT hH
  have hx := gok_of_ps ps hT hH
  have hy := gok_of_ps ps' hT (hH'.le.trans hH)
  have e1 := conjL_filter ((hH.trans (K_sub_Zn ps))) _ hx A (hA.mono (subset_cellHull _ _))
  have e2 := conjL_filter (((hH'.le.trans hH).trans (K_sub_Zn ps'))) _ hy A
    (hA.mono (subset_cellHull _ _))
  have e3 := prodG_filter_eq hx hy (filter_pairs_eq e cg hT hH)
  show star (prodG _) * A * prodG _ = star (prodG _) * A * prodG _
  rw [e1, e2, e3]

theorem conjR_eq (e : LocIso K x.Y x'.Y) (cg : CellGt K x.Y x'.Y) {T : Finset (Fin L)} (hT : T ⊆ K)
    (hH : cellHull x.Y.st T ⊆ K) {A : Op L} (hA : Loc T A) :
    (x'.Y.st.S : Op L) * A * star (x'.Y.st.S : Op L) = (x.Y.st.S : Op L) * A * star (x.Y.st.S : Op L) := by
  have hH' := hull_transfer e cg hT hH
  have hx := gok_of_ps ps hT hH
  have hy := gok_of_ps ps' hT (hH'.le.trans hH)
  have e1 := conjR_filter ((hH.trans (K_sub_Zn ps))) _ hx A (hA.mono (subset_cellHull _ _))
  have e2 := conjR_filter (((hH'.le.trans hH).trans (K_sub_Zn ps'))) _ hy A
    (hA.mono (subset_cellHull _ _))
  have e3 := prodG_filter_eq hx hy (filter_pairs_eq e cg hT hH)
  show prodG _ * A * star (prodG _) = prodG _ * A * star (prodG _)
  rw [e1, e2, e3]

end Two

/-! ## 4. The read set of a core, single state -/

section Single
variable {Km K Zn : Finset (Fin L)} {x : WSt L}

theorem loc_conjL_near (ps : PrimSide Km K Zn x) {T : Finset (Fin L)} (hT : T ⊆ K)
    (hH : cellHull x.Y.st T ⊆ K) {A : Op L} (hA : Loc T A) :
    Loc (cellHull x.Y.st T) (star (x.Y.st.S : Op L) * A * (x.Y.st.S : Op L)) := by
  have hx := gok_of_ps ps hT hH
  have e1 := conjL_filter (hH.trans (K_sub_Zn ps)) _ hx A (hA.mono (subset_cellHull _ _))
  show Loc _ (star (prodG _) * A * prodG _)
  rw [e1]
  exact ((loc_star (locProd hx)).mul (hA.mono (subset_cellHull _ _))).mul (locProd hx)

end Single

/-- The sites read by the tables with core `B`. -/
def Asup (Y : GState L) (B : Finset (Fin L)) : Finset (Fin L) :=
  (Finset.univ.filter fun j => I1TCover.IsTabOf Y.st j B).biUnion (aSupp Y)

/-- The read set of a core with block `B` (`coreRd`). -/
def rdB (Y : GState L) (B : Finset (Fin L)) : Finset (Fin L) := B ∪ cellHull Y.st (Asup Y B)

theorem coreRd_eq (Y : GState L) (c : I1FRun.Core L) : coreRd Y c = rdB Y c.B := rfl

theorem aSupp_sub_Asup {Y : GState L} {j : Y.st.aIdx} {B : Finset (Fin L)} (h : I1TCover.IsTabOf Y.st j B) :
    aSupp Y j ⊆ Asup Y B :=
  Finset.subset_biUnion_of_mem (aSupp Y) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

theorem Asup_sub_rd (Y : GState L) (B : Finset (Fin L)) : Asup Y B ⊆ rdB Y B :=
  (subset_cellHull _ _).trans Finset.subset_union_right

theorem B_sub_rd (Y : GState L) (B : Finset (Fin L)) : B ⊆ rdB Y B := Finset.subset_union_left

section TwoRd
variable {K : Finset (Fin L)} {Y Y' : GState L}

theorem isTabOf_iff (e : LocIso K Y Y') (j : ASub K Y) {B : Finset (Fin L)} :
    I1TCover.IsTabOf Y'.st (e.ea j).1 B ↔ I1TCover.IsTabOf Y.st j.1 B := by
  have h := e.ea_kind j
  unfold I1TCover.IsTabOf
  generalize (Y'.st.atom (e.ea j).1).kind = k' at h ⊢
  generalize (Y.st.atom j.1).kind = k at h ⊢
  cases k <;> cases k' <;> simp [I1ZDefs.eraseρ] at h ⊢
  all_goals simp [h]

theorem cell_counterpart0 (e : LocIso K Y Y') {c : Fin Y.st.part.n} (hc : Y.st.part.cell c ⊆ K) :
    ∃ c', Y'.st.part.cell c' = Y.st.part.cell c := by
  obtain ⟨c', h1, -⟩ := (e.cells _ hc (Y.st.isPart c)).1 ⟨c, rfl, rfl⟩
  exact ⟨c', h1⟩

theorem rd_mono (e : LocIso K Y Y') {B : Finset (Fin L)} (hR : rdB Y B ⊆ K) :
    rdB Y B ⊆ rdB Y' B := by
  have hA : Asup Y B ⊆ K := (Asup_sub_rd _ _).trans hR
  have hAA : Asup Y B ⊆ Asup Y' B := by
    intro i hi
    obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.1 hi
    have hjt := (Finset.mem_filter.1 hj).2
    have hjK : aSupp Y j ⊆ K := (aSupp_sub_Asup hjt).trans hA
    have h2 := (isTabOf_iff e ⟨j, hjK⟩ (B := B)).2 hjt
    have h3 := aSupp_sub_Asup h2
    rw [e.aSupp_ea ⟨j, hjK⟩] at h3
    exact h3 hij
  intro i hi
  rcases Finset.mem_union.1 hi with hi | hi
  · exact B_sub_rd _ _ hi
  · refine Finset.mem_union_right _ ?_
    rcases mem_cellHull.1 hi with hi | ⟨c, ⟨t, ht⟩, hic⟩
    · exact subset_cellHull _ _ (hAA hi)
    · rw [Finset.mem_inter] at ht
      have hsub : Y.st.part.cell c ⊆ K := (cell_sub_cellHull (X := Y.st) ⟨t, Finset.mem_inter.2 ht⟩).trans
        (Finset.subset_union_right.trans hR)
      obtain ⟨c', h1⟩ := cell_counterpart0 e hsub
      exact mem_cellHull.2 (Or.inr ⟨c', ⟨t, Finset.mem_inter.2 ⟨h1 ▸ ht.1, hAA ht.2⟩⟩, h1 ▸ hic⟩)

end TwoRd

/-! ## 5. The table of a core -/

/-- Operators that commute with every operator supported on `Hs`, or are supported on `Hs`. -/
theorem loc_conjL_gen {Hs : Finset (Fin L)} :
    ∀ (xs : List (Cmp L)), (∀ a ∈ xs, Loc Hs (a.2 : Op L) ∨ ∀ B : Op L, Loc Hs B → Commute (a.2 : Op L) B) →
      ∀ A : Op L, Loc Hs A → Loc Hs (star (prodG xs) * A * prodG xs) := by
  intro xs
  induction xs with
  | nil => intro _ A hA; simpa [prodG_nil] using hA
  | cons a xs ih =>
    intro h A hA
    rw [conjL_cons]
    have h1 : Loc Hs (star (a.2 : Op L) * A * (a.2 : Op L)) := by
      rcases h a List.mem_cons_self with hg | hc
      · exact ((loc_star hg).mul hA).mul hg
      · have : star (a.2 : Op L) * A * (a.2 : Op L) = A := by
          rw [mul_assoc, ← (hc A hA).eq, ← mul_assoc, star_mul_g, one_mul]
        rw [this]; exact hA
    exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) _ h1

/-- The cells not inside the zone, and the outside of the zone. -/
def Zout (Zn : Finset (Fin L)) (X : State L) : Finset (Fin L) :=
  Znᶜ ∪ (Finset.univ.filter fun c : Fin X.part.n => ¬ X.part.cell c ⊆ Zn).biUnion X.part.cell

section Tab
variable {Km K Zn : Finset (Fin L)} {x : WSt L}

/-- The conjugation of an operator supported on `T ∪ Znᶜ` stays inside the hull of `T`, the outside of the zone
and the cells meeting it. -/
theorem loc_conjL_far (ps : PrimSide Km K Zn x) {T : Finset (Fin L)} {A : Op L} (hA : Loc (T ∪ Znᶜ) A) :
    Loc (cellHull x.Y.st T ∪ Zout Zn x.Y.st) (star (x.Y.st.S : Op L) * A * (x.Y.st.S : Op L)) := by
  show Loc _ (star (prodG (x.Y.st.part.parts x.Y.st.gate)) * A * prodG (x.Y.st.part.parts x.Y.st.gate))
  refine loc_conjL_gen _ ?_ A (hA.mono ?_)
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
    by_cases hZ : x.Y.st.part.cell j ⊆ Zn
    · by_cases hm : (x.Y.st.part.cell j ∩ T).Nonempty
      · left
        exact (ps.gsupIn j hZ).mono ((cell_sub_cellHull hm).trans Finset.subset_union_left)
      · right
        intro B hB
        refine Loc.commute (ps.gsupIn j hZ) hB ?_
        rw [Finset.disjoint_union_right]
        constructor
        · rw [Finset.disjoint_left]
          intro i hi hiH
          rcases mem_cellHull.1 hiH with h1 | ⟨c, hc, hic⟩
          · exact hm ⟨i, Finset.mem_inter.2 ⟨hi, h1⟩⟩
          · by_cases hcj : c = j
            · subst hcj; exact hm hc
            · exact Finset.disjoint_left.1 (x.Y.st.part.cell_disjoint hcj) hic hi
        · rw [Finset.disjoint_left]
          intro i hi hiZ
          rcases Finset.mem_union.1 hiZ with h1 | h1
          · exact (Finset.mem_compl.1 h1) (hZ hi)
          · obtain ⟨c, hc, hic⟩ := Finset.mem_biUnion.1 h1
            have hcj : c ≠ j := fun h => (Finset.mem_filter.1 hc).2 (h ▸ hZ)
            exact Finset.disjoint_left.1 (x.Y.st.part.cell_disjoint hcj) hic hi
    · left
      refine (ps.gsup j).mono ?_
      intro i hi
      rcases Finset.mem_union.1 hi with h1 | h1
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hZ⟩, h1⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ h1)
  · intro i hi
    rcases Finset.mem_union.1 hi with h1 | h1
    · exact Finset.mem_union_left _ (subset_cellHull _ _ h1)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h1)

theorem tabSum_def (X : State L) (B : Finset (Fin L)) :
    I1TCover.tabSum X B = ∑ j ∈ Finset.univ.filter (fun j => I1TCover.IsTabOf X j B),
      star (X.S : Op L) * (X.atom j).op * (X.S : Op L) := rfl

theorem tabSum_loc_far (ps : PrimSide Km K Zn x) (hz : QUSv.ZInv Zn x.Y.st) (B : Finset (Fin L)) :
    Loc (rdB x.Y B ∪ Zout Zn x.Y.st) (I1TCover.tabSum x.Y.st B) := by
  rw [tabSum_def]
  refine loc_sum _ _ fun j hj => ?_
  have hjt := (Finset.mem_filter.1 hj).2
  have h1 := loc_conjL_far ps (T := x.Y.st.part.phys (x.Y.st.atom j).book) (A := (x.Y.st.atom j).op)
    (hz.atom j)
  refine h1.mono (Finset.union_subset_union ?_ subset_rfl)
  refine (cellHull_mono x.Y.st ?_).trans Finset.subset_union_right
  exact (Finset.subset_union_left.trans (aSupp_sub_Asup hjt) : _)

theorem tabSum_herm (ps : PrimSide Km K Zn x) (B : Finset (Fin L)) :
    star (I1TCover.tabSum x.Y.st B) = I1TCover.tabSum x.Y.st B := by
  rw [tabSum_def, star_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjt := I1TCover.isTable_of_isTabOf (Finset.mem_filter.1 hj).2
  have h := ps.herm j hjt
  have h' : star (x.Y.st.atom j).op = (x.Y.st.atom j).op := h
  simp only [star_mul, star_star, h', mul_assoc]

theorem tabSum_loc_near (ps : PrimSide Km K Zn x) (hz : QUSv.ZInv Zn x.Y.st) {B : Finset (Fin L)}
    (hR : rdB x.Y B ⊆ K) : Loc (rdB x.Y B) (I1TCover.tabSum x.Y.st B) := by
  rw [tabSum_def]
  refine loc_sum _ _ fun j hj => ?_
  have hjt := (Finset.mem_filter.1 hj).2
  have hja : aSupp x.Y j ⊆ K := (aSupp_sub_Asup hjt).trans ((Asup_sub_rd _ _).trans hR)
  have hT : x.Y.st.part.phys (x.Y.st.atom j).book ⊆ K := Finset.subset_union_left.trans hja
  have hHT : cellHull x.Y.st (x.Y.st.part.phys (x.Y.st.atom j).book) ⊆ rdB x.Y B :=
    (cellHull_mono x.Y.st (Finset.subset_union_left.trans (aSupp_sub_Asup hjt))).trans
      Finset.subset_union_right
  exact (loc_conjL_near ps hT (hHT.trans hR) (hz.atomIn j (hT.trans (K_sub_Zn ps)))).mono hHT

end Tab

section TabTwo
variable {Km K Zn Zn' : Finset (Fin L)} {x x' : WSt L}

theorem aSupp_sub_K (_hz : True) {Y : GState L} {B : Finset (Fin L)} {K : Finset (Fin L)}
    (hR : rdB Y B ⊆ K) {j : Y.st.aIdx} (hj : I1TCover.IsTabOf Y.st j B) : aSupp Y j ⊆ K :=
  (aSupp_sub_Asup hj).trans ((Asup_sub_rd _ _).trans hR)

theorem tabSum_eq (e : LocIso K x.Y x'.Y) (hva : ValAgree e) (cg : CellGt K x.Y x'.Y)
    (ps : PrimSide Km K Zn x) (ps' : PrimSide Km K Zn' x') (hz : QUSv.ZInv Zn x.Y.st) {B : Finset (Fin L)}
    (hR : rdB x.Y B ⊆ K) (hR' : rdB x'.Y B ⊆ K) :
    I1TCover.tabSum x'.Y.st B = I1TCover.tabSum x.Y.st B := by
  rw [tabSum_def, tabSum_def]
  refine Finset.sum_bij (fun j' hj' => (e.ea.symm ⟨j', aSupp_sub_K trivial hR'
    (Finset.mem_filter.1 hj').2⟩).1) ?_ ?_ ?_ ?_
  · intro j' hj'
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have h := isTabOf_iff e (e.ea.symm ⟨j', aSupp_sub_K trivial hR' (Finset.mem_filter.1 hj').2⟩) (B := B)
    rw [Equiv.apply_symm_apply] at h
    exact h.1 (Finset.mem_filter.1 hj').2
  · intro a ha b hb hab
    have := e.ea.symm.injective (Subtype.ext hab)
    exact congrArg Subtype.val this
  · intro j hj
    have hjt := (Finset.mem_filter.1 hj).2
    have hjK := aSupp_sub_K trivial hR hjt
    refine ⟨(e.ea ⟨j, hjK⟩).1, Finset.mem_filter.2 ⟨Finset.mem_univ _, (isTabOf_iff e ⟨j, hjK⟩).2 hjt⟩, ?_⟩
    simp
  · intro j' hj'
    have hjt' := (Finset.mem_filter.1 hj').2
    set a : ASub K x'.Y := ⟨j', aSupp_sub_K trivial hR' hjt'⟩ with ha
    have hjt : I1TCover.IsTabOf x.Y.st (e.ea.symm a).1 B := by
      have h := isTabOf_iff e (e.ea.symm a) (B := B)
      rw [Equiv.apply_symm_apply] at h
      exact h.1 hjt'
    have hjK := aSupp_sub_K trivial hR hjt
    have hT : x.Y.st.part.phys (x.Y.st.atom (e.ea.symm a).1).book ⊆ K := Finset.subset_union_left.trans hjK
    have hHT : cellHull x.Y.st (x.Y.st.part.phys (x.Y.st.atom (e.ea.symm a).1).book) ⊆ K :=
      ((cellHull_mono x.Y.st (Finset.subset_union_left.trans (aSupp_sub_Asup hjt))).trans
        Finset.subset_union_right).trans hR
    have hop := hva.atom (e.ea.symm a)
    rw [Equiv.apply_symm_apply] at hop
    show star (x'.Y.st.S : Op L) * (x'.Y.st.atom j').op * (x'.Y.st.S : Op L) =
      star (x.Y.st.S : Op L) * (x.Y.st.atom (e.ea.symm a).1).op * (x.Y.st.S : Op L)
    have ha1 : (a : ASub K x'.Y).1 = j' := rfl
    rw [← ha1, hop]
    exact conjL_eq ps ps' e cg hT hHT (hz.atomIn _ (hT.trans (K_sub_Zn ps)))

end TabTwo

theorem chainS_sub (Y : GState L) : ∀ (cs : List (I1FRun.Core L)) (U : Finset (Fin L)), U ⊆ chainS Y cs U := by
  intro cs
  induction cs with
  | nil => intro U; exact subset_rfl
  | cons c cs ih =>
    intro U
    refine Finset.Subset.trans ?_ (ih _)
    split_ifs
    · exact Finset.subset_union_left
    · exact subset_rfl

theorem Tcore_far (par : I1FRun.Params) (P : I1FRun.Core L) (hKh : star P.K = P.K) {U : Finset (Fin L)}
    {W : Op L} (hW : Loc U W) (hc : Commute W P.K) (hBU : Disjoint P.B U) : I1FRun.Tcore par P W = W := by
  unfold I1FRun.Tcore
  rw [I1FSplit.adFun_of_commute _ hKh hc, tau_eq_self (hW.mono fun j hj => Finset.mem_compl.mpr
    fun hjB => Finset.disjoint_left.mp hBU hjB hj)]
  simp only [zero_div, par.ψ_zero, Complex.ofReal_one, one_smul]
  rw [← add_smul, Complex.ofReal_sub, Complex.ofReal_one, add_sub_cancel, one_smul]

section Chain
variable {Km K Zn Zn' : Finset (Fin L)} {x x' : WSt L}

theorem disjoint_Zout (ps : PrimSide Km K Zn x) {U : Finset (Fin L)} (hU : U ⊆ K) :
    Disjoint U (Zout Zn x.Y.st) := by
  rw [Finset.disjoint_right]
  intro i hi hiU
  rcases Finset.mem_union.1 hi with h | h
  · exact (Finset.mem_compl.1 h) (K_sub_Zn ps (hU hiU))
  · obtain ⟨c, hc, hic⟩ := Finset.mem_biUnion.1 h
    exact (Finset.mem_filter.1 hc).2 (ps.cellIn c ⟨i, Finset.mem_inter.2 ⟨hic, hU hiU⟩⟩)

/-- A core whose read set misses the current support acts as the identity. -/
theorem core_far (par : I1FRun.Params) (ps : PrimSide Km K Zn x) (hz : QUSv.ZInv Zn x.Y.st)
    (gt : PP.Iv → ℝ × ℝ) (Pc : PP.Core) {U : Finset (Fin L)} {W : Op L} (hU : U ⊆ K) (hW : Loc U W)
    (hm : ¬ (rdB x.Y (clip L Pc.iv) ∩ U).Nonempty) :
    I1FRun.Tcore par (I1TCover.coreOfReg x.Y.st gt Pc) W = W := by
  refine Tcore_far par _ (tabSum_herm ps _) hW ?_ ?_
  · refine Loc.commute hW (tabSum_loc_far ps hz (clip L Pc.iv)) ?_
    rw [Finset.disjoint_union_right]
    refine ⟨?_, disjoint_Zout ps hU⟩
    rw [Finset.disjoint_left]
    intro i hiU hiR
    exact hm ⟨i, Finset.mem_inter.2 ⟨hiR, hiU⟩⟩
  · rw [Finset.disjoint_left]
    intro i hiB hiU
    exact hm ⟨i, Finset.mem_inter.2 ⟨B_sub_rd _ _ hiB, hiU⟩⟩

/-- **The chain**: along the register cores, the two sides' splits agree, the supports agree, and the support
stays inside the chain set. -/
theorem chain_eq (par : I1FRun.Params) (e : LocIso K x.Y x'.Y) (hva : ValAgree e) (cg : CellGt K x.Y x'.Y)
    (ps : PrimSide Km K Zn x) (ps' : PrimSide Km K Zn' x') (hz : QUSv.ZInv Zn x.Y.st)
    (hz' : QUSv.ZInv Zn' x'.Y.st) (gt gt' : PP.Iv → ℝ × ℝ) (hgt : GtEq K gt gt') :
    ∀ (l : List PP.Core), (∀ Pc ∈ l, (clip L Pc.iv).Nonempty) →
      ∀ (U : Finset (Fin L)) (W : Op L), U ⊆ K → Loc U W →
      chainS x.Y (l.map (I1TCover.coreOfReg x.Y.st gt)) U ⊆ K →
      chainS x'.Y (l.map (I1TCover.coreOfReg x'.Y.st gt')) U ⊆ K →
      chainS x'.Y (l.map (I1TCover.coreOfReg x'.Y.st gt')) U =
          chainS x.Y (l.map (I1TCover.coreOfReg x.Y.st gt)) U ∧
        I1FRun.Tlist par (l.map (I1TCover.coreOfReg x'.Y.st gt')) W =
          I1FRun.Tlist par (l.map (I1TCover.coreOfReg x.Y.st gt)) W ∧
        Loc (chainS x.Y (l.map (I1TCover.coreOfReg x.Y.st gt)) U)
          (I1FRun.Tlist par (l.map (I1TCover.coreOfReg x.Y.st gt)) W) := by
  intro l
  induction l with
  | nil =>
    intro _ U W _ hW _ _
    exact ⟨rfl, rfl, hW⟩
  | cons Pc l ih =>
    intro hl U W hU hW hK hK'
    have hne : (clip L Pc.iv).Nonempty := hl Pc List.mem_cons_self
    have hl' : ∀ Q ∈ l, (clip L Q.iv).Nonempty := fun Q hQ => hl Q (List.mem_cons_of_mem _ hQ)
    have hBd : ∀ (X : State L) (g : PP.Iv → ℝ × ℝ), (I1TCover.coreOfReg X g Pc).B = clip L Pc.iv :=
      fun _ _ => rfl
    simp only [List.map_cons, chainS, coreRd_eq, hBd] at hK hK' ⊢
    show _ = _ ∧ _ = _ ∧ _
    by_cases hm : (rdB x.Y (clip L Pc.iv) ∩ U).Nonempty
    · -- a near core
      have hK1 : chainS x.Y (l.map (I1TCover.coreOfReg x.Y.st gt)) (U ∪ rdB x.Y (clip L Pc.iv)) ⊆ K := by
        simpa [hm] using hK
      have hR : rdB x.Y (clip L Pc.iv) ⊆ K :=
        Finset.subset_union_right.trans ((chainS_sub _ _ _).trans hK1)
      have hmm : (rdB x'.Y (clip L Pc.iv) ∩ U).Nonempty := by
        obtain ⟨i, hi⟩ := hm
        exact ⟨i, Finset.mem_inter.2 ⟨rd_mono e hR (Finset.mem_inter.1 hi).1, (Finset.mem_inter.1 hi).2⟩⟩
      have hK1' : chainS x'.Y (l.map (I1TCover.coreOfReg x'.Y.st gt')) (U ∪ rdB x'.Y (clip L Pc.iv)) ⊆ K := by
        simpa [hmm] using hK'
      have hR' : rdB x'.Y (clip L Pc.iv) ⊆ K :=
        Finset.subset_union_right.trans ((chainS_sub _ _ _).trans hK1')
      have hRR : rdB x'.Y (clip L Pc.iv) = rdB x.Y (clip L Pc.iv) :=
        Finset.Subset.antisymm (rd_mono e.symm hR') (rd_mono e hR)
      have htab := tabSum_eq e hva cg ps ps' hz hR (hRR ▸ hR)
      have hcore : I1TCover.coreOfReg x'.Y.st gt' Pc = I1TCover.coreOfReg x.Y.st gt Pc := by
        have hg : gt' Pc.iv = gt Pc.iv := hgt Pc.iv (by
          obtain ⟨i, hi⟩ := hne
          exact ⟨i, Finset.mem_inter.2 ⟨hi, hR (B_sub_rd _ _ hi)⟩⟩)
        simp only [I1TCover.coreOfReg, htab, hg]
      simp only [hm, hRR, ↓reduceIte] at hK1' ⊢
      have hU1 : U ∪ rdB x.Y (clip L Pc.iv) ⊆ K := Finset.union_subset hU hR
      have hKl : Loc (rdB x.Y (clip L Pc.iv)) (I1TCover.coreOfReg x.Y.st gt Pc).K :=
        tabSum_loc_near ps hz hR
      have hW1 : Loc (U ∪ rdB x.Y (clip L Pc.iv))
          (I1FRun.Tcore par (I1TCover.coreOfReg x.Y.st gt Pc) W) :=
        I1FSplit.Tcore_loc par _ (hKl.mono Finset.subset_union_right) (hW.mono Finset.subset_union_left)
      obtain ⟨a, b, c⟩ := ih hl' _ _ hU1 hW1 hK1 hK1'
      refine ⟨a, ?_, ?_⟩
      · simp only [I1FRun.Tlist, hcore]
        exact b
      · simp only [I1FRun.Tlist]
        exact c
    · have hmm : ¬ (rdB x'.Y (clip L Pc.iv) ∩ U).Nonempty := by
        intro hmm
        have hK1' : chainS x'.Y (l.map (I1TCover.coreOfReg x'.Y.st gt')) (U ∪ rdB x'.Y (clip L Pc.iv)) ⊆ K := by
          simpa [hmm] using hK'
        have hR' : rdB x'.Y (clip L Pc.iv) ⊆ K :=
          Finset.subset_union_right.trans ((chainS_sub _ _ _).trans hK1')
        obtain ⟨i, hi⟩ := hmm
        exact hm ⟨i, Finset.mem_inter.2 ⟨rd_mono e.symm hR' (Finset.mem_inter.1 hi).1,
          (Finset.mem_inter.1 hi).2⟩⟩
      simp only [hm, hmm, ↓reduceIte] at hK hK' ⊢
      have f1 := core_far par ps hz gt Pc hU hW hm
      have f2 := core_far par ps' hz' gt' Pc hU hW hmm
      simp only [I1FRun.Tlist, f1, f2]
      exact ih hl' U W hU hW hK hK'

theorem freeL_eq (F : PP.Reg) (X X' : State L) (gt gt' : PP.Iv → ℝ × ℝ) :
    I1TCover.freeL (I1TCover.coreList X F gt) = I1TCover.freeL (I1TCover.coreList X' F gt') := by
  unfold I1TCover.freeL I1TCover.coreList
  ext i
  simp [I1TCover.coreOfReg]

/-- **The split half of PRIM**: the completed splits of the principal agree. -/
theorem split_eq (par : I1FRun.Params) (e : LocIso K x.Y x'.Y) (hva : ValAgree e) (cg : CellGt K x.Y x'.Y)
    (ps : PrimSide Km K Zn x) (ps' : PrimSide Km K Zn' x') (hz : QUSv.ZInv Zn x.Y.st)
    (hz' : QUSv.ZInv Zn' x'.Y.st) (hKm : Km ⊆ K) (hZ : Km ⊆ Zn) (hF : x'.F = x.F) (hgt : GtEq K x.gt x'.gt)
    (g : OSub K x.Y) (hg : x.Y.st.part.phys (x.Y.st.ord.entry g.1).book ⊆ Km) :
    I1WTRun.splitT par x'.Y.st x'.F x'.gt (x'.Y.st.ord.entry (e.eo g).1).op =
      I1WTRun.splitT par x.Y.st x.F x.gt (x.Y.st.ord.entry g.1).op := by
  set T0 := x.Y.st.part.phys (x.Y.st.ord.entry g.1).book with hT0d
  have hT0 : T0 ⊆ K := hg.trans hKm
  have hW : Loc T0 (x.Y.st.ord.entry g.1).op := hz.ordIn g.1 (hg.trans hZ)
  have hop : (x'.Y.st.ord.entry (e.eo g).1).op = (x.Y.st.ord.entry g.1).op := hva.ord g
  have hsplit := ps.split g.1 hg
  have hH0 : cellHull x.Y.st T0 ⊆ K := by
    refine Finset.Subset.trans ?_ hsplit
    exact (chainS_sub _ _ _).trans (subset_cellHull _ _)
  have hH0' : cellHull x'.Y.st T0 = cellHull x.Y.st T0 := hull_transfer e cg hT0 hH0
  have hsplit' := ps'.split (e.eo g).1 (by rw [e.eo_book]; exact hg)
  rw [e.eo_book] at hsplit'
  unfold splitRd at hsplit hsplit'
  rw [hH0'] at hsplit'
  have hchain : chainS x.Y (I1TCover.coreList x.Y.st x.F x.gt) (cellHull x.Y.st T0) ⊆ K :=
    (subset_cellHull _ _).trans hsplit
  have hchain' : chainS x'.Y (I1TCover.coreList x'.Y.st x'.F x'.gt) (cellHull x.Y.st T0) ⊆ K :=
    (subset_cellHull _ _).trans hsplit'
  have hV : star (x'.Y.st.S : Op L) * (x'.Y.st.ord.entry (e.eo g).1).op * (x'.Y.st.S : Op L) =
      star (x.Y.st.S : Op L) * (x.Y.st.ord.entry g.1).op * (x.Y.st.S : Op L) := by
    rw [hop]; exact conjL_eq ps ps' e cg hT0 hH0 hW
  have hVloc : Loc (cellHull x.Y.st T0)
      (star (x.Y.st.S : Op L) * (x.Y.st.ord.entry g.1).op * (x.Y.st.S : Op L)) :=
    loc_conjL_near ps hT0 hH0 hW
  have hfree := freeL_eq x.F x.Y.st x'.Y.st x.gt x'.gt
  have hreg : ∀ Pc : PP.Core, Pc ∈ I1TCover.regIn (L := L) x.F ↔ _ := fun Pc => I1TCover.mem_regIn
  obtain ⟨c1, c2, c3⟩ := chain_eq par e hva cg ps ps' hz hz' x.gt x'.gt hgt (I1TCover.regIn x.F)
    (fun Pc hPc => ((hreg Pc).1 hPc).2) (cellHull x.Y.st T0)
    (I1FTens.pinch (I1TCover.freeL (I1TCover.coreList x.Y.st x.F x.gt))
      (star (x.Y.st.S : Op L) * (x.Y.st.ord.entry g.1).op * (x.Y.st.S : Op L)))
    hH0 (hVloc.pinch_mem) hchain (by rw [hF] at hchain'; exact hchain')
  have hU1 : cellHull x.Y.st (chainS x.Y (I1TCover.coreList x.Y.st x.F x.gt) (cellHull x.Y.st T0)) ⊆ K :=
    hsplit
  have hTloc := c3
  have hTeq : I1TCover.TmapL par (I1TCover.coreList x'.Y.st x'.F x'.gt)
      (star (x'.Y.st.S : Op L) * (x'.Y.st.ord.entry (e.eo g).1).op * (x'.Y.st.S : Op L)) =
      I1TCover.TmapL par (I1TCover.coreList x.Y.st x.F x.gt)
        (star (x.Y.st.S : Op L) * (x.Y.st.ord.entry g.1).op * (x.Y.st.S : Op L)) := by
    rw [hV]
    unfold I1TCover.TmapL
    rw [hF, ← hfree]
    exact c2
  unfold I1WTRun.splitT I1OpPhys.phys
  rw [hTeq]
  exact conjR_eq ps ps' e cg (T := chainS x.Y (I1TCover.coreList x.Y.st x.F x.gt) (cellHull x.Y.st T0))
    ((subset_cellHull _ _).trans hU1) hU1 hTloc

end Chain

end QRLE
