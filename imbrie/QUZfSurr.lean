import imbrie.QUZfDefs
import imbrie.I1FTens
import imbrie.I1TCover
import imbrie.I1H5Core
import imbrie.I1WRun

/-! # QUZfSurr · the zeroed surrogate: F1 (it is exact), F2 (its frame resolution), F3 (physical values)

Paper plan `imbrie/QU_PLAN_COLLAR.md` §4 F1–F3; log `imbrie/QU_ZF_log.md`.

* `F.conjL_loc`, `F.conjL_eq`: conjugation by a product of unitaries keeps a support `W` when every
  factor acts inside `W` or outside it; two such products agree on operators local on `U` when they agree
  at the factors acting inside `U` and act outside `U` elsewhere;
* **F3 `phys_zero`**: for `M` local on the cells `U = phys bk ⊆ Z`, the physical values of `M` in `X` and
  in its surrogate agree (and are local on `U`), from `FAZ` alone; `physLocZ`, `physOutZ`: the physical
  value of an operator local on `U` (on `Uᶜ`) is local there, from `FAZ`;
* **F1 `exact_zero`**: from `ZC Z x` and the register facts `RegF x`, the surrogate satisfies globally
  `FA`, `FC`, `HermSt`, `FBf`, `TabLoc`, `GapInv` (with `gtZ`) and `FrameInv`;
* **F2 `frameRes_zero`**: upstream's `PX.DT.frameRes_of` at the surrogate. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZ

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1FTens I1TCover I1H5Core I1WRun

variable {L : ℕ}

namespace F

/-! ## 1. The surrogate, field by field -/

section Basic
variable (Z : Finset (Fin L)) (X : PX.State L)

theorem zero_gate (c : Fin X.part.n) :
    (zero Z X).gate c = if X.part.cell c ⊆ Z then X.gate c else 1 := rfl

theorem zero_atom_kind (j : X.aIdx) : ((zero Z X).atom j).kind = (X.atom j).kind := by
  show (if X.part.phys (X.atom j).book ⊆ Z then X.atom j else { X.atom j with op := 0 }).kind = _
  split_ifs <;> rfl

theorem zero_atom_op (j : X.aIdx) :
    ((zero Z X).atom j).op = if X.part.phys (X.atom j).book ⊆ Z then (X.atom j).op else 0 := by
  show (if X.part.phys (X.atom j).book ⊆ Z then X.atom j else { X.atom j with op := 0 }).op = _
  split_ifs <;> rfl

theorem zero_ord_op (i : X.ord.idx) :
    ((zero Z X).ord.entry i).op =
      if X.part.phys (X.ord.entry i).book ⊆ Z then (X.ord.entry i).op else 0 := by
  show (if X.part.phys (X.ord.entry i).book ⊆ Z then X.ord.entry i
    else { X.ord.entry i with op := 0 }).op = _
  split_ifs <;> rfl

theorem zero_pend_op (q : X.pend.idx) :
    ((zero Z X).pend.entry q).op =
      if X.part.phys (X.pend.entry q).base ⊆ Z then (X.pend.entry q).op else 0 := by
  show (if X.part.phys (X.pend.entry q).base ⊆ Z then X.pend.entry q
    else { X.pend.entry q with op := 0 }).op = _
  split_ifs <;> rfl

theorem isTabOf_zero (j : X.aIdx) (K : Finset (Fin L)) :
    IsTabOf (zero Z X) j K ↔ IsTabOf X j K := by
  unfold IsTabOf
  rw [zero_atom_kind]

/-- The working table of the surrogate: the kept table atoms of the core. -/
theorem wtab_zero (K : Finset (Fin L)) :
    PX.DT.wtab (zero Z X) K = ∑ j ∈ univ.filter (fun j => IsTabOf X j K),
      (if X.part.phys (X.atom j).book ⊆ Z then (X.atom j).op else 0) := by
  unfold PX.DT.wtab
  exact Finset.sum_congr (Finset.filter_congr fun j _ => isTabOf_zero Z X j K)
    fun j _ => zero_atom_op Z X j

/-- The frame of the surrogate: the product of the kept gates. -/
theorem S_zero : ((zero Z X).S : Op L) =
    ((List.finRange X.part.n).map fun c => ((if X.part.cell c ⊆ Z then X.gate c else 1 :
      unitaryGroup (Config L) ℂ) : Op L)).prod :=
  I1VCompose.S_eq_prod (zero Z X)

end Basic

/-! ## 2. Conjugation by a product of unitaries -/

section Conj
variable {ι : Type*}

theorem prod_cons_star (u : ι → unitaryGroup (Config L) ℂ) (c : ι) (l : List ι) (A : Op L) :
    star (((c :: l).map fun c => (u c : Op L)).prod) * A * ((c :: l).map fun c => (u c : Op L)).prod =
      star ((l.map fun c => (u c : Op L)).prod) * (star (u c : Op L) * A * (u c : Op L)) *
        (l.map fun c => (u c : Op L)).prod := by
  simp only [List.map_cons, List.prod_cons, star_mul, mul_assoc]

theorem conj_fix (u : unitaryGroup (Config L) ℂ) {A : Op L} (h : Commute (u : Op L) A) :
    star (u : Op L) * A * (u : Op L) = A := by
  rw [mul_assoc, ← h.eq, ← mul_assoc, u.property.1, one_mul]

/-- **Conjugation by a product of unitaries keeps a support `W`** when every factor acts inside `W` or
outside it. -/
theorem conjL_loc (u : ι → unitaryGroup (Config L) ℂ) (W : Finset (Fin L)) :
    ∀ l : List ι, (∀ c ∈ l, Loc W (u c : Op L) ∨ Loc Wᶜ (u c : Op L)) → ∀ A : Op L, Loc W A →
      Loc W (star ((l.map fun c => (u c : Op L)).prod) * A * (l.map fun c => (u c : Op L)).prod)
  | [], _, A, hA => by simpa using hA
  | c :: l, h, A, hA => by
    rw [prod_cons_star]
    refine conjL_loc u W l (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) _ ?_
    rcases h c List.mem_cons_self with hc | hc
    · exact (Loc.mul (IntervalAverage.SupportedOn.star' hc) hA).mul hc
    · rw [conj_fix _ (hc.commute hA disjoint_compl_left)]
      exact hA

/-- **Two products of unitaries conjugate an operator local on `U` alike** when, factor by factor, they
agree and act inside `U`, or both act outside `U`. -/
theorem conjL_eq (u u' : ι → unitaryGroup (Config L) ℂ) (U : Finset (Fin L)) :
    ∀ l : List ι, (∀ c ∈ l, (u c = u' c ∧ Loc U (u c : Op L)) ∨
        (Loc Uᶜ (u c : Op L) ∧ Loc Uᶜ (u' c : Op L))) → ∀ A : Op L, Loc U A →
      star ((l.map fun c => (u c : Op L)).prod) * A * (l.map fun c => (u c : Op L)).prod =
        star ((l.map fun c => (u' c : Op L)).prod) * A * (l.map fun c => (u' c : Op L)).prod
  | [], _, A, _ => rfl
  | c :: l, h, A, hA => by
    rw [prod_cons_star, prod_cons_star]
    have h' := fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    rcases h c List.mem_cons_self with ⟨he, hc⟩ | ⟨hc, hc'⟩
    · rw [← he]
      exact conjL_eq u u' U l h' _ ((Loc.mul (IntervalAverage.SupportedOn.star' hc) hA).mul hc)
    · rw [conj_fix _ (hc.commute hA disjoint_compl_left), conj_fix _ (hc'.commute hA disjoint_compl_left)]
      exact conjL_eq u u' U l h' A hA

end Conj

/-! ## 3. F3: physical values in the zone -/

section Phys
variable {Z : Finset (Fin L)} {X : PX.State L}

theorem phys_eq_conjL (X : PX.State L) (A : Op L) :
    I1OpPhys.phys X A = star (((List.finRange X.part.n).map fun c => (X.gate c : Op L)).prod) * A *
      ((List.finRange X.part.n).map fun c => (X.gate c : Op L)).prod := by
  show star (X.S : Op L) * A * (X.S : Op L) = _
  rw [I1VCompose.S_eq_prod]

theorem cell_disj_compl {Z U : Finset (Fin L)} (hUZ : U ⊆ Z) {c : Fin X.part.n}
    (hc : Disjoint (X.part.cell c) U) : X.part.cell c ∪ Zᶜ ⊆ Uᶜ := by
  intro y hy
  rcases Finset.mem_union.1 hy with hy | hy
  · exact Finset.mem_compl.2 fun hU => Finset.disjoint_left.1 hc hy hU
  · exact Finset.mem_compl.2 fun hU => (Finset.mem_compl.1 hy) (hUZ hU)

/-- Under `FAZ Z`, every gate acts inside the cells `U = phys bk ⊆ Z` (its cell is in `bk`) or outside. -/
theorem gate_dich (hA : FAZ Z X) (bk : Finset (Fin X.part.n)) (hbk : X.part.phys bk ⊆ Z)
    (c : Fin X.part.n) :
    (c ∈ bk ∧ Loc (X.part.phys bk) (X.gate c : Op L)) ∨
      (c ∉ bk ∧ Loc (X.part.phys bk)ᶜ (X.gate c : Op L)) := by
  by_cases hc : c ∈ bk
  · have hcU := X.part.cell_subset_phys hc
    exact Or.inl ⟨hc, ((hA c).2 (hcU.trans hbk)).mono hcU⟩
  · exact Or.inr ⟨hc, (hA c).1.mono (cell_disj_compl hbk (I1MPass.disj_cell_phys _ hc))⟩

/-- **(F3, locality)** Under `FAZ Z`, the physical value of an operator local on the cells
`U = phys bk ⊆ Z` is local on `U`. -/
theorem physLocZ (hA : FAZ Z X) (bk : Finset (Fin X.part.n)) (hbk : X.part.phys bk ⊆ Z) {M : Op L}
    (hM : Loc (X.part.phys bk) M) : Loc (X.part.phys bk) (I1OpPhys.phys X M) := by
  rw [phys_eq_conjL]
  refine conjL_loc X.gate _ _ (fun c _ => ?_) M hM
  rcases gate_dich hA bk hbk c with ⟨-, h⟩ | ⟨-, h⟩
  · exact Or.inl h
  · exact Or.inr h

/-- Under `FAZ Z`, the physical value of an operator acting off the cells `U = phys bk ⊆ Z` acts off
`U`. -/
theorem physOutZ (hA : FAZ Z X) (bk : Finset (Fin X.part.n)) (hbk : X.part.phys bk ⊆ Z) {M : Op L}
    (hM : Loc (X.part.phys bk)ᶜ M) : Loc (X.part.phys bk)ᶜ (I1OpPhys.phys X M) := by
  rw [phys_eq_conjL]
  refine conjL_loc X.gate _ _ (fun c _ => ?_) M hM
  rcases gate_dich hA bk hbk c with ⟨-, h⟩ | ⟨-, h⟩
  · right
    rw [compl_compl]
    exact h
  · exact Or.inl h

/-- The surrogate satisfies `FAZ Z` (in fact `FA`, `fa_zero`) when `X` does. -/
theorem faz_zero (hA : FAZ Z X) : FAZ Z (zero Z X) := by
  intro c
  show SuppZ Z (X.part.cell c) (((if X.part.cell c ⊆ Z then X.gate c else 1 :
    unitaryGroup (Config L) ℂ)) : Op L)
  split_ifs with h
  · exact hA c
  · simp only [OneMemClass.coe_one]
    exact ⟨IntervalAverage.supportedOn_one _, fun h' => absurd h' h⟩

/-- **F3. Physical values agree in the zone.** For `M` local on the cells `U = phys bk` with `U ⊆ Z`,
the physical values of `M` in `X` and in its surrogate `zero Z X` are equal, given `FAZ Z X`. -/
theorem phys_zero (hA : FAZ Z X) (bk : Finset (Fin X.part.n)) (hbk : X.part.phys bk ⊆ Z) {M : Op L}
    (hM : Loc (X.part.phys bk) M) : I1OpPhys.phys X M = I1OpPhys.phys (zero Z X) M := by
  rw [phys_eq_conjL, phys_eq_conjL]
  refine conjL_eq X.gate (zero Z X).gate _ _ (fun c _ => ?_) M hM
  rcases gate_dich hA bk hbk c with ⟨hc, h⟩ | ⟨hc, h⟩
  · left
    have hcZ : X.part.cell c ⊆ Z := (X.part.cell_subset_phys hc).trans hbk
    refine ⟨?_, h⟩
    simp [zero_gate, hcZ]
  · right
    refine ⟨h, ?_⟩
    rcases gate_dich (faz_zero hA) bk hbk c with ⟨hc', -⟩ | ⟨-, h'⟩
    · exact absurd hc' hc
    · exact h'

end Phys

/-! ## 4. Register bookkeeping -/

section Reg
variable {x : WSt L}

/-- Under `RegDisj`, a register core is determined by its quantum interval. -/
theorem core_eq_of_iv {F : PP.Reg} (hd : RegDisj F) {P Q : PP.Core} (hP : P ∈ F.cores)
    (hQ : Q ∈ F.cores) (he : P.iv = Q.iv) : P = Q := by
  by_contra hne
  have : Std.Symm (fun a b : PP.Core => ¬ a.iv.Meets b.iv) := ⟨fun a b h hm => h ⟨hm.2, hm.1⟩⟩
  have := List.Pairwise.forall hd hP hQ hne
  apply this
  rw [he]
  exact ⟨Q.iv.le, Q.iv.le⟩

/-- **The tables of a register core are booked inside the cell containing its guard**
(`QUGSep.TabBook` with `I1TAdm.StoredOK` and (K3)). -/
theorem tab_book_cell (hr : RegF x) {Pc : PP.Core} (hPc : Pc ∈ regIn (L := L) x.F)
    {c : Fin x.Y.st.part.n} (hc : clip L Pc.guard ⊆ x.Y.st.part.cell c) {j : x.Y.st.aIdx}
    (hj : IsTabOf x.Y.st j (clip L Pc.iv)) :
    x.Y.st.part.phys (x.Y.st.atom j).book ⊆ x.Y.st.part.cell c := by
  obtain ⟨hPcF, ⟨i, hi⟩⟩ := mem_regIn.mp hPc
  obtain ⟨ρ, hk⟩ := hj
  obtain ⟨d, hd, hKd, hbd⟩ := hr.tabBook j _ ρ hk
  have hcell := hr.stored d hd i (hKd hi)
  have hic : i ∈ x.Y.st.part.cell c := hc (clip_mono (hr.K3 Pc hPcF) hi)
  rw [x.Y.st.part.cellOf_eq hic] at hcell
  rw [hcell]
  exact hbd

/-- A booking inside one cell `c` and inside `Z` is empty unless the cell lies in `Z`. -/
theorem book_cases {X : PX.State L} {Z : Finset (Fin L)} {bk : Finset (Fin X.part.n)}
    {c : Fin X.part.n} (h1 : X.part.phys bk ⊆ X.part.cell c) (h2 : X.part.phys bk ⊆ Z) :
    X.part.cell c ⊆ Z ∨ X.part.phys bk = ∅ := by
  rcases bk.eq_empty_or_nonempty with he | ⟨c', hc'⟩
  · right
    rw [he]
    rfl
  · left
    obtain ⟨y, hy⟩ := X.part.cell_nonempty c'
    have hyb := X.part.cell_subset_phys hc' hy
    have e : c' = c := by
      rw [← X.part.cellOf_eq hy, X.part.cellOf_eq (h1 hyb)]
    subst e
    exact (X.part.cell_subset_phys hc').trans h2

/-- The working table of the surrogate at a core whose cell lies in `Z` is the true one. -/
theorem wtab_zero_eq (hr : RegF x) {Z : Finset (Fin L)} {Pc : PP.Core}
    (hPc : Pc ∈ regIn (L := L) x.F) {c : Fin x.Y.st.part.n}
    (hc : clip L Pc.guard ⊆ x.Y.st.part.cell c) (hcZ : x.Y.st.part.cell c ⊆ Z) :
    PX.DT.wtab (zero Z x.Y.st) (clip L Pc.iv) = PX.DT.wtab x.Y.st (clip L Pc.iv) := by
  rw [wtab_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp [(tab_book_cell hr hPc hc (Finset.mem_filter.1 hj).2).trans hcZ]

/-- The cell containing the guard of a core meeting `Λ`. -/
theorem cellIn_iff (hr : RegF x) {Z : Finset (Fin L)} {Pc : PP.Core}
    (hPc : Pc ∈ regIn (L := L) x.F) {c : Fin x.Y.st.part.n}
    (hc : clip L Pc.guard ⊆ x.Y.st.part.cell c) :
    CellIn Z x.Y.st (clip L Pc.guard) ↔ x.Y.st.part.cell c ⊆ Z := by
  obtain ⟨hPcF, ⟨i, hi⟩⟩ := mem_regIn.mp hPc
  have hig : i ∈ clip L Pc.guard := clip_mono (hr.K3 Pc hPcF) hi
  constructor
  · intro h
    have := h i hig
    rwa [x.Y.st.part.cellOf_eq (hc hig)] at this
  · intro h y hy
    rw [x.Y.st.part.cellOf_eq (hc hy)]
    exact h

end Reg

/-! ## 5. F1: the surrogate is exact -/

section F1
variable {Z : Finset (Fin L)} {x : WSt L}

theorem fa_zero (h : ZC Z x) : I1VFrame.FA (zero Z x.Y.st) := by
  intro c
  show MFI.SupportedOn (x.Y.st.part.cell c) (((if x.Y.st.part.cell c ⊆ Z then x.Y.st.gate c else 1 :
    unitaryGroup (Config L) ℂ)) : Op L)
  split_ifs with hc
  · exact (h.fa c).2 hc
  · rw [OneMemClass.coe_one]
    exact IntervalAverage.supportedOn_one _

theorem fc_zero (h : ZC Z x) : I1VFrame.FC (zero Z x.Y.st) := by
  intro j
  rw [zero_atom_op Z x.Y.st j]
  split_ifs with hj
  · exact h.dg j hj
  · exact Matrix.isDiag_zero

theorem herm_zero (hr : RegF x) : I1WHerm.HermSt (zero Z x.Y.st) where
  ord := fun i => by
    rw [zero_ord_op Z x.Y.st i]
    split_ifs
    · exact hr.herm.ord i
    · exact star_zero _
  pend := fun q => by
    rw [zero_pend_op Z x.Y.st q]
    split_ifs
    · exact hr.herm.pend q
    · exact star_zero _
  atom := fun j => by
    rw [zero_atom_op Z x.Y.st j]
    split_ifs
    · exact hr.herm.atom j
    · exact star_zero _

theorem fbf_zero (hr : RegF x) : I1VFrame.FBf (zero Z x.Y.st) x.F := by
  intro c i hi
  show Commute (((if x.Y.st.part.cell c ⊆ Z then x.Y.st.gate c else 1 :
    unitaryGroup (Config L) ℂ)) : Op L) (Zs i)
  split_ifs
  · exact hr.fbf c i hi
  · rw [OneMemClass.coe_one]
    exact Commute.one_left _

theorem tabLoc_zero (h : ZC Z x) (hr : RegF x) : PX.DT.TabLoc (zero Z x.Y.st) x.F := by
  intro Pc hPc
  obtain ⟨hPcF, hne⟩ := mem_regIn.mp hPc
  obtain ⟨c, hc⟩ := hr.gcell Pc hPcF hne
  by_cases hcZ : x.Y.st.part.cell c ⊆ Z
  · rw [wtab_zero_eq hr hPc hc hcZ]
    exact h.tab Pc hPc (hc.trans hcZ)
  · rw [wtab_zero]
    refine IntervalAverage.SupportedOn.sum' _ fun j hj => ?_
    split_ifs with hjZ
    · have hb := tab_book_cell hr hPc hc (Finset.mem_filter.1 hj).2
      rcases book_cases hb hjZ with h' | h'
      · exact absurd h' hcZ
      · have := h.s.atomIn j hjZ
        rw [h'] at this
        exact this.mono (Finset.empty_subset _)
    · exact IntervalAverage.supportedOn_zero _

theorem gapInv_zero (h : ZC Z x) (hr : RegF x) :
    PX.DT.GapInv (zero Z x.Y.st) x.F (gtZ Z x.Y.st x.F x.gt) := by
  intro Pc hPc hχ
  obtain ⟨hPcF, hne⟩ := mem_regIn.mp hPc
  unfold gtZ at hχ ⊢
  split_ifs at hχ ⊢ with hex
  · obtain ⟨Pc', hPc', he, hin⟩ := hex
    obtain rfl := core_eq_of_iv hr.disj hPc' hPcF he
    obtain ⟨c, hc⟩ := hr.gcell Pc' hPcF hne
    have hcZ := (cellIn_iff hr hPc hc).1 hin
    rw [wtab_zero_eq hr hPc hc hcZ]
    exact h.gap Pc' hPc (hc.trans hcZ) hχ
  · exact absurd rfl hχ

theorem prod_flatMap_map {ι β : Type*} (g : ι → List β) (U : β → Op L) :
    ∀ l : List ι, ((l.flatMap g).map U).prod = (l.map fun c => ((g c).map U).prod).prod
  | [] => rfl
  | c :: l => by
    rw [List.flatMap_cons, List.map_append, List.prod_append, prod_flatMap_map g U l]
    rfl

theorem frameInv_zero (h : ZC Z x) : I1H5Frame.FrameInv (zero Z x.Y.st) x.F := by
  set X := x.Y.st with hX
  have hl : ∀ c : Fin X.part.n, ∃ l : List (Fac L),
      (((if X.part.cell c ⊆ Z then X.gate c else 1 : unitaryGroup (Config L) ℂ)) : Op L) =
        (l.map Fac.U).prod ∧ ListOK x.F l ∧ ∀ f ∈ l, clip L f.S ⊆ X.part.cell c := by
    intro c
    split_ifs with hc
    · exact h.fr c hc
    · refine ⟨[], by simp, ⟨fun f hf => absurd hf List.not_mem_nil, List.Pairwise.nil⟩,
        fun f hf => absurd hf List.not_mem_nil⟩
  choose lc hlc using hl
  refine ⟨(List.finRange X.part.n).flatMap lc, ?_, fun f hf => ?_, ?_⟩
  · rw [S_zero, prod_flatMap_map]
    congr 1
    refine List.map_congr_left fun c _ => (hlc c).1
  · obtain ⟨c, -, hfc⟩ := List.mem_flatMap.1 hf
    exact (hlc c).2.1.1 f hfc
  · unfold Ordered
    rw [List.pairwise_flatMap]
    refine ⟨fun c _ => (hlc c).2.1.2, (List.nodup_finRange _).imp fun {a b} hab f hf g hg hm => ?_⟩
    exact absurd (Finset.disjoint_of_subset_left ((hlc a).2.2 f hf)
      (Finset.disjoint_of_subset_right ((hlc b).2.2 g hg) (X.part.cell_disjoint hab))) hm

/-- **F1. The surrogate is exact.** From the zone bundle `ZC Z x` and the register facts `RegF x`, the
zeroed surrogate `zero Z x.Y.st` satisfies, globally, every hypothesis of upstream's DT1
(`PX.DT.frameRes_of`) except the register clauses: (F-a), (F-c), Hermiticity, (F-b) at the free sites,
`TabLoc`, `GapInv` with the gate table `gtZ`, and (H-1). -/
theorem exact_zero (h : ZC Z x) (hr : RegF x) :
    I1VFrame.FA (zero Z x.Y.st) ∧ I1VFrame.FC (zero Z x.Y.st) ∧ I1WHerm.HermSt (zero Z x.Y.st) ∧
      I1VFrame.FBf (zero Z x.Y.st) x.F ∧ PX.DT.TabLoc (zero Z x.Y.st) x.F ∧
      PX.DT.GapInv (zero Z x.Y.st) x.F (gtZ Z x.Y.st x.F x.gt) ∧
      I1H5Frame.FrameInv (zero Z x.Y.st) x.F :=
  ⟨fa_zero h, fc_zero h, herm_zero hr, fbf_zero hr, tabLoc_zero h hr, gapInv_zero h hr,
    frameInv_zero h⟩

/-- **F2. The frame of the surrogate resolves its interface cores** (upstream's DT1,
`PX.DT.frameRes_of`, at the surrogate with the gate table `gtZ`). -/
theorem frameRes_zero (h : ZC Z x) (hr : RegF x) :
    PX.DT.FrameRes ((zero Z x.Y.st).S : Op L) (coreList (zero Z x.Y.st) x.F (gtZ Z x.Y.st x.F x.gt))
      (PX.DT.eT (zero Z x.Y.st) x.F) :=
  PX.DT.frameRes_of (frameInv_zero h) hr.disj hr.ord (fbf_zero hr) (fc_zero h) (herm_zero hr)
    (tabLoc_zero h hr) (gapInv_zero h hr)

end F1

end F

end QUZ
