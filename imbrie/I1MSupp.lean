import imbrie.I1WPrim
import imbrie.I1WPass

/-!
# I1MSupp: supports of the completed weak pass (worker T7, task M-1, part 1)

The completed pass `I1WPass.cpassZ P Y (compPrim P cs Y.st)` of `𝔚` (`I1WRun.wPass`) changes two
primitives of the rule's pass: the split `smear cs` (W3, `𝒯_k` in the working frame) and the shells
`shellS` of Definition S (W5). This file proves, for EVERY list of units `cs` (no admissibility, no
gate value), the support facts of the objects the pass builds from them:

* **`smear_supp`**: the completed split keeps the support of an operator (the weights of the completed
  states are invariant under the coordinatewise relabelling `swapE`, so `smear` reads the labels of
  the support only);
* **`shellS_supp`**: the completed shell `Σ_y ρ_+(y) A_t[y]` of a principal acts on its shell booking
  `Σ_t = Σ_g ∪ ⋃ Σ_C` (each `A_t[y]` is the rule's PV shell at the plus label `y`, `PX.shell_local`);
  `commute_shellS`: a diagonal operator commuting entrywise with `g^off` commutes with it;
* bookings: `tBook_sub_base`, `layer_booking`, `base_booking`, `tBook_booking` (consecutive cells);
* **`nest_supp`**, `nest_comm`: the nested commutators (words W10, W10′, (ZN)) of the completed pass keep
  supports and consecutive bookings under the bracket rule, and commute with a diagonal operator that
  commutes entrywise with every principal;
* **`R_supp`**: the residual `g^off + [Â_g, D]` (W8) acts inside the base `B_g`, given that every atom
  commutes entrywise with `g^off` or acts inside `B_g` (`AtomDich`); `R_comm` (bare buffer).
* **Primitive-generic** (for the corrected split of worker T8): `PrimOK X π` collects what the lemmas use
  of the primitives (split on the booking and diagonal; shells on their bookings, commuting with diagonal
  operators that commute entrywise with `g^off`); `nest_supp`, `nest_comm`, `commRes_supp`, `R_supp`,
  `R_comm`, `Ahat_supp`, `commute_Ahat` are stated for every `π` with `PrimOK X π`; **`compPrim_ok`**: the
  completed primitives satisfy it (uses `smear_supp`, `smear_isDiag`, `shellS_supp'`, `commute_shellS`,
  the only `smear`/`shellS`-specific lemmas).

The hypotheses are the rule's (J2) for the principals and the positive atoms (`PassSupp`), the atoms
diagonal, and `AtomDich`; `I1MPass.SInv` collects them as an invariant of the states of `𝔚`.
Sources: `I1WPass`, `I1WPrim` (worker T1), `PXShellA`, `PXShellB`, `PXInvWeakB` (the rule's versions,
which assume `WellFormed`). Log: `imbrie/I1M_log.md`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace I1MSupp

open MBL ImbrieModel PX I1WPass I1WPrim

variable {L : ℕ}

def swapE (z z' : Config L) : Config L ≃ Config L :=
  Equiv.piCongrRight fun i => Equiv.swap (z i) (z' i)

theorem swapE_apply (z z' ℓ : Config L) (i : Fin L) :
    swapE z z' ℓ i = Equiv.swap (z i) (z' i) (ℓ i) := rfl

theorem agree_swapE (n : Finset (Fin L)) (z z' ℓ : Config L) :
    agree n z' (swapE z z' ℓ) = agree n z ℓ := by
  unfold agree
  simp only [swapE_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]

theorem wt_swapE (cs : Units L) (z z' ℓ : Config L) : wt cs z' (swapE z z' ℓ) = wt cs z ℓ := by
  unfold wt
  simp only [agree_swapE]

theorem smear_supp (cs : Units L) {S : Finset (Fin L)} {F : Op L} (hF : MFI.SupportedOn S F) :
    MFI.SupportedOn S (smear cs F) := by
  unfold smear
  refine PX.diag_supported_of_reads _ fun z z' hzz => ?_
  refine Fintype.sum_equiv (swapE z z') _ _ fun ℓ => ?_
  have hs : ∀ i ∈ S, swapE z z' ℓ i = ℓ i := by
    intro i hi
    rw [swapE_apply, hzz i hi, Equiv.swap_self, Equiv.refl_apply]
  rw [wt_swapE, CrowdedRun.diagonal_reads hF (swapE z z' ℓ) ℓ hs]

theorem smear_isDiag (cs : Units L) (F : Op L) : (smear cs F).IsDiag := Matrix.isDiag_diagonal _

theorem goff_supp' {X : State L} {i : X.ord.idx}
    (hF : MFI.SupportedOn (X.part.phys (X.ord.entry i).book) (X.ord.entry i).op) :
    MFI.SupportedOn (X.part.phys (X.ord.entry i).book) (Weak.goff X i) := by
  have hd := CrowdedRun.diagonal_supported hF
  intro j hj Q
  exact (hF j hj Q).sub_right (hd j hj Q)

theorem A_supp (P : Params) {X : State L} {i : X.ord.idx} (t : ShellIx X.aIdx)
    (hbk : X.part.IsBooking (X.ord.entry i).book)
    (hF : MFI.SupportedOn (X.part.phys (X.ord.entry i).book) (X.ord.entry i).op)
    (hc : ∀ j ∈ t.conns, PV.IsIval (X.atom j).book) :
    MFI.SupportedOn (X.part.phys (Weak.tBook X i t)) (Weak.A P X i t) := by
  have hPb : (Weak.frame X i).P = (X.ord.entry i).book := X.pvFrame_P hbk
  have hW : PV.Local (Weak.frame X i).P (Transfer.lift X.part (Weak.goff X i)) := by
    rw [hPb]
    exact Transfer.lift_local _ (goff_supp' hF)
  exact antisym_supp (Transfer.pull_supported _ (shell_local P i t hPb hW hc))

theorem shellS_supp (P : Params) (cs : Units L) {X : State L} {i : X.ord.idx} (t : ShellIx X.aIdx)
    (hbk : X.part.IsBooking (X.ord.entry i).book)
    (hF : MFI.SupportedOn (X.part.phys (X.ord.entry i).book) (X.ord.entry i).op)
    (hc : ∀ j ∈ t.conns, PV.IsIval (X.atom j).book) :
    MFI.SupportedOn (X.part.phys (Weak.tBook X i t)) (shellS P cs X i t) := by
  unfold shellS
  refine IntervalAverage.SupportedOn.sum' _ fun y _ => WeakB.supp_smul _ ?_
  exact A_supp P (X := { X with plus := y }) (i := i) t hbk hF hc

theorem commute_shellS (P : Params) (cs : Units L) {X : State L} (i : X.ord.idx)
    (t : ShellIx X.aIdx) {d : Op L} (hd : d.IsDiag) (h : ShellA.EC d (Weak.goff X i)) :
    Commute d (shellS P cs X i t) := by
  unfold shellS
  refine Commute.sum_right _ _ _ fun y _ => ?_
  exact (ShellA.commute_of_EC hd (ShellA.EC_A P { X with plus := y } i t h)).smul_right _

theorem EC_of_disj {X : State L} {i : X.ord.idx}
    (hF : MFI.SupportedOn (X.part.phys (X.ord.entry i).book) (X.ord.entry i).op)
    {T : Finset (Fin L)} {d : Op L} (hd : MFI.SupportedOn T d)
    (hT : Disjoint T (X.part.phys (X.ord.entry i).book)) : ShellA.EC d (Weak.goff X i) := by
  refine ShellA.EC_of_agree hd fun u v h x hx => ?_
  by_contra hne
  exact h ((CrowdedRun.entries_of_support (goff_supp' hF)).zero u v
    fun hall => hne (hall x (Finset.disjoint_left.mp hT hx)))

theorem EC_of_comm {X : State L} {i : X.ord.idx} {d : Op L} (hd : d.IsDiag)
    (h : Commute d (X.ord.entry i).op) : ShellA.EC d (Weak.goff X i) :=
  ShellA.EC_goff (ShellA.EC_of_commute hd h)


/-! ## Layers, bases, bookings -/

theorem mem_foldr_union {α ι : Type*} [DecidableEq α] (f : ι → Finset α) (x : α) :
    ∀ l : List ι, x ∈ (l.map f).foldr (· ∪ ·) ∅ ↔ ∃ j ∈ l, x ∈ f j
  | [] => by simp
  | j :: l => by
    rw [List.map_cons, List.foldr_cons, Finset.mem_union, mem_foldr_union f x l]
    simp

theorem foldr_union_eq {α ι : Type*} [DecidableEq α] [DecidableEq ι] (f : ι → Finset α) :
    ∀ l : List ι, (l.map f).foldr (· ∪ ·) ∅ = l.toFinset.biUnion f
  | [] => by simp
  | j :: l => by
    rw [List.map_cons, List.foldr_cons, foldr_union_eq f l, List.toFinset_cons, Finset.biUnion_insert]

theorem conn_meets {X : State L} {i : X.ord.idx} (hbk : X.part.IsBooking (X.ord.entry i).book)
    {j : X.aIdx} (hj : j ∈ Weak.conn X i) :
    (X.atom j).IsPos ∧ ((X.atom j).book ∩ (X.ord.entry i).book).Nonempty := by
  have hPb : (Weak.frame X i).P = (X.ord.entry i).book := X.pvFrame_P hbk
  simp only [Weak.conn, PV.Frame.conn, mem_filter, mem_univ, true_and] at hj
  obtain ⟨hpos, m, hm, hmP⟩ := hj
  refine ⟨hpos, m, mem_inter.mpr ⟨hm, ?_⟩⟩
  rw [← hPb]
  exact hmP

theorem book_sub_layer (X : State L) (K : Finset (Fin X.part.n)) : K ⊆ Weak.layer X K :=
  subset_union_left

theorem pos_sub_layer (X : State L) {K : Finset (Fin X.part.n)} {j : X.aIdx}
    (hp : (X.atom j).IsPos) (hm : ((X.atom j).book ∩ K).Nonempty) :
    (X.atom j).book ⊆ Weak.layer X K := by
  intro c hc
  unfold Weak.layer
  exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hp, hm⟩, hc⟩)

theorem layer_sub_base (X : State L) (i : X.ord.idx) :
    Weak.layer X (X.ord.entry i).book ⊆ Weak.base X i :=
  book_sub_layer X _

theorem book_sub_base' (X : State L) (i : X.ord.idx) : (X.ord.entry i).book ⊆ Weak.base X i :=
  (book_sub_layer X _).trans (layer_sub_base X i)

theorem tBook_sub_layer {X : State L} {i : X.ord.idx} {t : ShellIx X.aIdx}
    (hbk : X.part.IsBooking (X.ord.entry i).book) (ht : t ∈ Weak.shells X i) :
    Weak.tBook X i t ⊆ Weak.layer X (X.ord.entry i).book := by
  intro c hc
  unfold Weak.tBook at hc
  rcases mem_union.mp hc with h | h
  · exact book_sub_layer X _ h
  · obtain ⟨j, hj, hcj⟩ := (mem_foldr_union _ c t.conns).mp h
    obtain ⟨hp, hm⟩ := conn_meets hbk (conns_mem ht hj)
    exact pos_sub_layer X hp hm hcj

theorem tBook_sub_base {X : State L} {i : X.ord.idx} {t : ShellIx X.aIdx}
    (hbk : X.part.IsBooking (X.ord.entry i).book) (ht : t ∈ Weak.shells X i) :
    Weak.tBook X i t ⊆ Weak.base X i :=
  (tBook_sub_layer hbk ht).trans (layer_sub_base X i)

theorem book_sub_tBook (X : State L) (i : X.ord.idx) (t : ShellIx X.aIdx) :
    (X.ord.entry i).book ⊆ Weak.tBook X i t := subset_union_left

theorem ival_union_biUnion {n : ℕ} {ι : Type*} (K : Finset (Fin n)) (hK : PV.IsIval K)
    (f : ι → Finset (Fin n)) :
    ∀ s : Finset ι, (∀ j ∈ s, PV.IsIval (f j) ∧ (f j ∩ K).Nonempty) →
      PV.IsIval (K ∪ s.biUnion f) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simpa using hK
  | insert a s ha ih =>
    intro h
    have e : K ∪ (insert a s).biUnion f = (K ∪ s.biUnion f) ∪ f a := by
      rw [Finset.biUnion_insert, Finset.union_comm (f a), Finset.union_assoc]
    rw [e]
    obtain ⟨h1, x, hx⟩ := h a (mem_insert_self a s)
    exact ival_union (ih fun j hj => h j (mem_insert_of_mem hj)) h1
      ⟨x, mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩

/-- The facts on positive atoms that the shells read: their bookings are intervals of cells. -/
def PosIval (X : State L) : Prop := ∀ j, (X.atom j).IsPos → PV.IsIval (X.atom j).book

theorem layer_booking {X : State L} {K : Finset (Fin X.part.n)} (hK : X.part.IsBooking K)
    (hpos : PosIval X) : X.part.IsBooking (Weak.layer X K) := by
  refine ⟨hK.1.mono (book_sub_layer X K), ?_⟩
  unfold Weak.layer
  refine ival_union_biUnion K hK.2 _ _ fun j hj => ?_
  rw [mem_filter] at hj
  exact ⟨hpos j hj.2.1, hj.2.2⟩

theorem base_booking {X : State L} {i : X.ord.idx} (hbk : X.part.IsBooking (X.ord.entry i).book)
    (hpos : PosIval X) : X.part.IsBooking (Weak.base X i) :=
  layer_booking (layer_booking hbk hpos) hpos

theorem tBook_booking {X : State L} {i : X.ord.idx} {t : ShellIx X.aIdx}
    (hbk : X.part.IsBooking (X.ord.entry i).book) (hpos : PosIval X) (ht : t ∈ Weak.shells X i) :
    X.part.IsBooking (Weak.tBook X i t) := by
  refine ⟨hbk.1.mono (book_sub_tBook X i t), ?_⟩
  unfold Weak.tBook
  rw [foldr_union_eq]
  refine ival_union_biUnion _ hbk.2 _ _ fun j hj => ?_
  obtain ⟨hp, hm⟩ := conn_meets hbk (conns_mem ht (List.mem_toFinset.mp hj))
  exact ⟨hpos j hp, hm⟩

/-! ## The accepted shells of the completed pass -/

/-- The support facts of a state that the shells of a pass read. -/
structure PassSupp (X : State L) : Prop where
  ord : ∀ i, MFI.SupportedOn (X.part.phys (X.ord.entry i).book) (X.ord.entry i).op ∧
    X.part.IsBooking (X.ord.entry i).book
  pos : PosIval X

theorem conns_ival {X : State L} (hX : PassSupp X) {i : X.ord.idx} {t : ShellIx X.aIdx}
    (ht : t ∈ Weak.shells X i) : ∀ j ∈ t.conns, PV.IsIval (X.atom j).book :=
  fun j hj => hX.pos j (conn_meets (hX.ord i).2 (conns_mem ht hj)).1

theorem shellS_supp' (P : Params) (cs : Units L) {X : State L} (hX : PassSupp X) {i : X.ord.idx}
    {t : ShellIx X.aIdx} (ht : t ∈ Weak.shells X i) :
    MFI.SupportedOn (X.part.phys (Weak.tBook X i t)) (shellS P cs X i t) :=
  shellS_supp P cs t (hX.ord i).2 (hX.ord i).1 (conns_ival hX ht)

theorem acc_mem (P : Params) (X : State L) (π : Prim X) (x : AccIx P X π) :
    x.1.1 ∈ short P X π ∧ x.1.2 ∈ Weak.shells X x.1.1 := by
  have h := x.2
  unfold accSet at h
  obtain ⟨i, hi, h⟩ := mem_biUnion.1 h
  obtain ⟨t, ht, h⟩ := mem_image.1 h
  have e1 : x.1.1 = i := by rw [← h]
  have e2 : x.1.2 = t := by rw [← h]
  rw [e1, e2]
  exact ⟨hi, (mem_filter.1 ht).1⟩

/-- **The properties of the two primitives of a pass that the support lemmas use**: the split of a
principal acts on its booking and is diagonal in the working frame; every shell of a principal acts on
its shell booking and commutes with every diagonal operator that commutes entrywise with `g^off`.
`compPrim_ok`: the completed primitives (`smear`, `shellS`) have them; `rulePrim` too (at gates one).
Every lemma below is stated for an arbitrary `π : Prim X` with `PrimOK X π`. -/
structure PrimOK (X : State L) (π : Prim X) : Prop where
  gd_supp : ∀ i, MFI.SupportedOn (X.part.phys (X.ord.entry i).book) (X.ord.entry i).op →
    MFI.SupportedOn (X.part.phys (X.ord.entry i).book) (π.gd i)
  gd_diag : ∀ i, (π.gd i).IsDiag
  A_supp : ∀ i t, t ∈ Weak.shells X i → MFI.SupportedOn (X.part.phys (Weak.tBook X i t)) (π.A i t)
  A_comm : ∀ i t (d : Op L), d.IsDiag → ShellA.EC d (Weak.goff X i) → Commute d (π.A i t)

/-- **The completed primitives satisfy `PrimOK`** (every list of units). -/
theorem compPrim_ok (P : Params) (cs : Units L) {X : State L} (hX : PassSupp X) :
    PrimOK X (compPrim P cs X) :=
  ⟨fun _ h => smear_supp cs h, fun _ => smear_isDiag cs _, fun _ _ ht => shellS_supp' P cs hX ht,
    fun i t _ hd h => commute_shellS P cs i t hd h⟩

theorem Ahat_supp (P : Params) {X : State L} {π : Prim X} (hπ : PrimOK X π) (x : AccIx P X π) :
    MFI.SupportedOn (X.part.phys (Weak.tBook X x.1.1 x.1.2)) (Ahat P X π x.1.1 x.1.2) :=
  WeakB.supp_smul _ (hπ.A_supp _ _ (acc_mem P X π x).2)

theorem Ahat_booking (P : Params) {X : State L} {π : Prim X} (hX : PassSupp X) (x : AccIx P X π) :
    X.part.IsBooking (Weak.tBook X x.1.1 x.1.2) :=
  tBook_booking (hX.ord _).2 hX.pos (acc_mem P X π x).2

theorem commute_Ahat (P : Params) {X : State L} {π : Prim X} (hπ : PrimOK X π) (x : AccIx P X π)
    {d : Op L} (hd : d.IsDiag) (h : ShellA.EC d (Weak.goff X x.1.1)) :
    Commute d (Ahat P X π x.1.1 x.1.2) :=
  (hπ.A_comm _ _ d hd h).smul_right _

/-! ## Nested commutators of the completed pass -/

section Nest
variable (P : Params) {X : State L} (π : Prim X)

theorem retK_tail {K : Finset (Fin X.part.n)} {m : ℕ}
    (w : Fin (m + 1) → AccIx P X (π)) (h : RetK P X (π) K w) :
    RetK P X (π) (K ∪ Weak.tBook X (w 0).1.1 (w 0).1.2) (fun i : Fin m => w i.succ) := by
  intro i
  obtain ⟨y, hy⟩ := h i.succ
  refine ⟨y, ?_⟩
  rw [Finset.mem_inter] at hy ⊢
  refine ⟨hy.1, ?_⟩
  have := hy.2
  rw [Finset.mem_union] at this ⊢
  rcases this with h1 | h1
  · exact Or.inl (Finset.mem_union_left _ h1)
  · obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.1 h1
    rw [Finset.mem_filter] at hj
    cases j using Fin.cases with
    | zero => exact Or.inl (Finset.mem_union_right _ hyj)
    | succ j' =>
      refine Or.inr (Finset.mem_biUnion.2 ⟨j', ?_, hyj⟩)
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.1 hj.2⟩

theorem retK_zero {K : Finset (Fin X.part.n)} {m : ℕ}
    (w : Fin (m + 1) → AccIx P X (π)) (h : RetK P X (π) K w) :
    (Weak.tBook X (w 0).1.1 (w 0).1.2 ∩ K).Nonempty := by
  obtain ⟨y, hy⟩ := h 0
  refine ⟨y, ?_⟩
  rw [Finset.mem_inter] at hy ⊢
  refine ⟨hy.1, ?_⟩
  rcases Finset.mem_union.1 hy.2 with h1 | h1
  · exact h1
  · obtain ⟨j, hj, _⟩ := Finset.mem_biUnion.1 h1
    exact absurd (Finset.mem_filter.1 hj).2 (Fin.not_lt_zero _)

theorem nest_cons {m : ℕ} (F₀ : Op L) (w : Fin (m + 1) → AccIx P X (π)) :
    nest P X (π) F₀ w =
      nest P X (π) (comm (Ahat P X (π) (w 0).1.1 (w 0).1.2) F₀)
        (fun i : Fin m => w i.succ) := by
  unfold nest
  rw [List.ofFn_succ]
  rfl

theorem union_cons {K : Finset (Fin X.part.n)} {m : ℕ}
    (w : Fin (m + 1) → AccIx P X (π)) :
    K ∪ univ.biUnion (fun i => Weak.tBook X (w i).1.1 (w i).1.2) =
      (K ∪ Weak.tBook X (w 0).1.1 (w 0).1.2) ∪
        univ.biUnion (fun i : Fin m => Weak.tBook X (w i.succ).1.1 (w i.succ).1.2) := by
  ext y
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ,
    or_assoc]

/-- **The nested commutators of the completed pass keep supports and bookings.** -/
theorem nest_supp (hX : PassSupp X) (hπ : PrimOK X π) :
    ∀ (m : ℕ) (w : Fin m → AccIx P X (π)) (K : Finset (Fin X.part.n)) (F₀ : Op L),
      X.part.IsBooking K → MFI.SupportedOn (X.part.phys K) F₀ → RetK P X (π) K w →
      X.part.IsBooking (K ∪ univ.biUnion fun i => Weak.tBook X (w i).1.1 (w i).1.2) ∧
      MFI.SupportedOn (X.part.phys (K ∪ univ.biUnion fun i => Weak.tBook X (w i).1.1 (w i).1.2))
        (nest P X (π) F₀ w) := by
  intro m
  induction m with
  | zero =>
    intro w K F₀ hK hF _
    simp only [Finset.univ_eq_empty, Finset.biUnion_empty, Finset.union_empty]
    exact ⟨hK, hF⟩
  | succ m ih =>
    intro w K F₀ hK hF hR
    have h0 := retK_zero P π w hR
    have hb0 := Ahat_booking P hX (w 0)
    set K' := K ∪ Weak.tBook X (w 0).1.1 (w 0).1.2 with hK'
    have hK'b : X.part.IsBooking K' :=
      ⟨hK.1.mono Finset.subset_union_left,
        by rw [hK', Finset.union_comm]; exact ival_union hb0.2 hK.2 h0⟩
    have hF' : MFI.SupportedOn (X.part.phys K')
        (comm (Ahat P X (π) (w 0).1.1 (w 0).1.2) F₀) := by
      have := WeakB.supp_comm (Ahat_supp P hπ (w 0)) hF
      rw [← X.part.phys_union, Finset.union_comm] at this
      exact this
    have := ih (fun i : Fin m => w i.succ) K' _ hK'b hF' (retK_tail P π w hR)
    rw [union_cons, nest_cons]
    exact this

/-- **A diagonal operator commuting entrywise with every principal of a word commutes with it.** -/
theorem nest_comm (hπ : PrimOK X π) {d : Op L} (hd : d.IsDiag) {m : ℕ} (w : Fin m → AccIx P X (π))
    (hEC : ∀ i, ShellA.EC d (Weak.goff X (w i).1.1)) (F₀ : Op L) (hF : Commute d F₀) :
    Commute d (nest P X (π) F₀ w) := by
  unfold nest
  have key : ∀ (l : List (AccIx P X (π))),
      (∀ x ∈ l, ShellA.EC d (Weak.goff X x.1.1)) → ∀ F : Op L, Commute d F →
      Commute d (l.foldl (fun Y t => comm (Ahat P X (π) t.1.1 t.1.2) Y) F) := by
    intro l
    induction l with
    | nil => intro _ F hF; exact hF
    | cons t l ih =>
      intro hl F hF
      exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) _
        (WeakB.commute_comm (commute_Ahat P hπ t hd (hl t List.mem_cons_self)) hF)
  refine key _ ?_ F₀ hF
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  exact hEC i

end Nest

/-! ## The completed residual -/

theorem comm_sum_left {ι : Type*} (s : Finset ι) (f : ι → Op L) (D : Op L) :
    comm (∑ x ∈ s, f x) D = ∑ x ∈ s, comm (f x) D := by
  unfold PX.comm
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]

theorem comm_sum_right {ι : Type*} (s : Finset ι) (A : Op L) (f : ι → Op L) :
    comm A (∑ x ∈ s, f x) = ∑ x ∈ s, comm A (f x) := by
  unfold PX.comm
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]

theorem comm_smul_left (c : ℂ) (A D : Op L) : comm (c • A) D = c • comm A D := by
  unfold PX.comm
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]

theorem comm_eq_zero {A d : Op L} (h : Commute d A) : comm A d = 0 := by
  unfold PX.comm
  rw [← h.eq, sub_self]

/-- Every atom either commutes entrywise with `g^off` of the principal `i`, or acts inside its base. -/
def AtomDich (X : State L) (i : X.ord.idx) : Prop :=
  ∀ j, ShellA.EC (X.atom j).op (Weak.goff X i) ∨
    ∃ T : Finset (Fin L), MFI.SupportedOn T (X.atom j).op ∧ T ⊆ X.part.phys (Weak.base X i)

theorem commRes_supp {X : State L} {π : Prim X} (hπ : PrimOK X π) (hX : PassSupp X)
    (hdiag : ∀ j, (X.atom j).op.IsDiag) {i : X.ord.idx} (hd : AtomDich X i)
    (c : ShellIx X.aIdx → ℝ) (T : Finset (ShellIx X.aIdx)) (hT : T ⊆ Weak.shells X i) :
    MFI.SupportedOn (X.part.phys (Weak.base X i))
      (PX.comm (∑ t ∈ T, ((c t : ℝ) : ℂ) • π.A i t) X.D) := by
  rw [comm_sum_left]
  refine IntervalAverage.SupportedOn.sum' _ fun t ht => ?_
  rw [comm_smul_left]
  refine WeakB.supp_smul _ ?_
  unfold State.D
  rw [comm_sum_right]
  refine IntervalAverage.SupportedOn.sum' _ fun j _ => ?_
  have hS := hπ.A_supp i t (hT ht)
  have hSb : X.part.phys (Weak.tBook X i t) ⊆ X.part.phys (Weak.base X i) :=
    X.part.phys_mono (tBook_sub_base (hX.ord i).2 (hT ht))
  rcases hd j with hEC | ⟨T', hT', hsub⟩
  · rw [comm_eq_zero (hπ.A_comm i t _ (hdiag j) hEC)]
    exact IntervalAverage.supportedOn_zero _
  · exact (WeakB.supp_comm hS hT').mono (union_subset hSb hsub)

/-- **The residual of a pass with primitives `π` acts inside the base** (W8), given `AtomDich`. -/
theorem R_supp (P : Params) {X : State L} {π : Prim X} (hπ : PrimOK X π) (hX : PassSupp X)
    (hdiag : ∀ j, (X.atom j).op.IsDiag) {i : X.ord.idx} (hd : AtomDich X i) :
    MFI.SupportedOn (X.part.phys (Weak.base X i)) (R P X π i) := by
  have hbase : X.part.phys (X.ord.entry i).book ⊆ X.part.phys (Weak.base X i) :=
    X.part.phys_mono (book_sub_base' X i)
  unfold R
  split_ifs with hl
  · exact (hX.ord i).1.mono hbase
  · refine IntervalAverage.SupportedOn.add' ?_ (commRes_supp hπ hX hdiag hd _ _ (filter_subset _ _))
    exact ((hX.ord i).1.sub (hπ.gd_supp i (hX.ord i).1)).mono hbase

theorem commute_D {X : State L} (hdiag : ∀ j, (X.atom j).op.IsDiag) {d : Op L} (hd : d.IsDiag) :
    Commute d X.D :=
  Commute.sum_right _ _ _ fun j _ => WeakB.commute_diag hd (hdiag j)

/-- **A diagonal operator commuting with a principal commutes with its residual.** -/
theorem R_comm (P : Params) {X : State L} {π : Prim X} (hπ : PrimOK X π)
    (hdiag : ∀ j, (X.atom j).op.IsDiag) {i : X.ord.idx} {d : Op L} (hd : d.IsDiag)
    (hF : Commute d (X.ord.entry i).op) : Commute d (R P X π i) := by
  unfold R
  split_ifs with hl
  · exact hF
  · refine Commute.add_right (hF.sub_right (WeakB.commute_diag hd (hπ.gd_diag i))) ?_
    refine WeakB.commute_comm ?_ (commute_D hdiag hd)
    refine Commute.sum_right _ _ _ fun t _ => ?_
    exact (hπ.A_comm i t d hd (EC_of_comm hd hF)).smul_right _

end I1MSupp
