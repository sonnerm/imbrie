import imbrie.GFDefs
import imbrie.I1MSupp
import imbrie.I1JIso

/-!
# GFPassAux · the roster invariant through the completed pass, proved directly (GF round, P1–P4′)

Work order `GF_workorder.md`, items P1, P1′, P2, P3, P4, P4′. Log `GF_P_log.md`.

The recommended helper P0 ("the metadata of `cpassC P Y π lng` is that of `cpassC` at the rule's
primitives") is not an equality of states: the index types of the pass read `π` and `lng`
(`FC.short` reads `lng`, hence the atom index `X.aIdx ⊕ short`, the valid `.diag`/`.off` seeds of the
ordinary words and `FC.accSet`; `FC.seeds` and `FC.ZSeed` read `FC.R`, which reads `π` and `lng`).
So the roster lemmas are proved here directly, for every `π` and `lng`: every metadata function of
the pass (`sBook`, `wBook`, `wGrade`, `tBook`, `tGrade`, `Weak.base`, `qExt`, `zExt`) is read off the
old state only, and the proofs below never look at `π`.

Only the roster invariant of the old state is used (no value clause of `WellFormed`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace PX.GF

open PX PX.PW

namespace PassAux

variable {L : ℕ}

/-! ## Generic: a retained union of intervals is an interval -/

theorem retG_tail {n : ℕ} {A : Type} (tb : A → Finset (Fin n)) {K : Finset (Fin n)} {m : ℕ}
    (w : Fin (m + 1) → A) (h : I1QWord.RetG tb K w) :
    I1QWord.RetG tb (K ∪ tb (w 0)) (fun i : Fin m => w i.succ) := by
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

theorem retG_zero {n : ℕ} {A : Type} (tb : A → Finset (Fin n)) {K : Finset (Fin n)} {m : ℕ}
    (w : Fin (m + 1) → A) (h : I1QWord.RetG tb K w) : (tb (w 0) ∩ K).Nonempty := by
  obtain ⟨y, hy⟩ := h 0
  refine ⟨y, ?_⟩
  rw [Finset.mem_inter] at hy ⊢
  refine ⟨hy.1, ?_⟩
  rcases Finset.mem_union.1 hy.2 with h1 | h1
  · exact h1
  · obtain ⟨j, hj, _⟩ := Finset.mem_biUnion.1 h1
    exact absurd (Finset.mem_filter.1 hj).2 (Fin.not_lt_zero _)

theorem retG_ival {n : ℕ} {A : Type} (tb : A → Finset (Fin n)) (htb : ∀ a, PV.IsIval (tb a)) :
    ∀ (m : ℕ) (w : Fin m → A) (K : Finset (Fin n)), PV.IsIval K →
      I1QWord.RetG tb K w → PV.IsIval (K ∪ univ.biUnion fun i => tb (w i)) := by
  intro m
  induction m with
  | zero =>
    intro w K hK _
    simpa using hK
  | succ m ih =>
    intro w K hK hR
    have h0 := retG_zero tb w hR
    have hK' : PV.IsIval (K ∪ tb (w 0)) := by
      rw [Finset.union_comm]
      exact PX.ival_union (htb _) hK h0
    have := ih (fun i : Fin m => w i.succ) _ hK' (retG_tail tb w hR)
    have e : K ∪ univ.biUnion (fun i => tb (w i)) =
        (K ∪ tb (w 0)) ∪ univ.biUnion (fun i : Fin m => tb (w i.succ)) := by
      ext y
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Fin.exists_fin_succ]
      tauto
    rw [e]
    exact this

theorem retG_booking (Pt : Partition L) {A : Type} (tb : A → Finset (Fin Pt.n))
    (htb : ∀ a, Pt.IsBooking (tb a)) {m : ℕ} (w : Fin m → A) {K : Finset (Fin Pt.n)}
    (hK : Pt.IsBooking K) (hR : I1QWord.RetG tb K w) :
    Pt.IsBooking (K ∪ univ.biUnion fun i => tb (w i)) :=
  ⟨hK.1.mono Finset.subset_union_left, retG_ival tb (fun a => (htb a).2) m w K hK.2 hR⟩

/-! ## The old state -/

section Old
variable (P : Params) {X : State L} (hR : RosterSt P X)
include hR

theorem posIval : I1MSupp.PosIval X := by
  rintro j ⟨p, x, α, I0, hk⟩
  exact (hR.posBk j p x α I0 hk).2

theorem base_bk (i : X.ord.idx) : X.part.IsBooking (Weak.base X i) :=
  I1MSupp.base_booking (hR.ordBk i) (posIval P hR)

theorem conns_card (i : X.ord.idx) :
    ∀ cs : List X.aIdx, (∀ j ∈ cs, j ∈ Weak.conn X i) →
      ((cs.map fun j => (X.atom j).book).foldr (· ∪ ·) ∅).card ≤
        P.s * (cs.map fun j => (X.atom j).grade).sum := by
  intro cs
  induction cs with
  | nil => intro _; simp
  | cons j cs ih =>
    intro hcs
    have h1 := ih (fun k hk => hcs k (List.mem_cons_of_mem _ hk))
    obtain ⟨⟨p, x, α, I0, hk⟩, -⟩ := I1MSupp.conn_meets (hR.ordBk i) (hcs j List.mem_cons_self)
    have hj3 := hR.posJ3 j p x α I0 hk
    have hgr : (X.atom j).grade = p := by simp [Atom.grade, hk]
    simp only [List.map_cons, List.foldr_cons, List.sum_cons, hgr]
    calc _ ≤ (X.atom j).book.card + ((cs.map fun j => (X.atom j).book).foldr (· ∪ ·) ∅).card :=
          Finset.card_union_le _ _
      _ ≤ P.s * p + P.s * (cs.map fun j => (X.atom j).grade).sum := Nat.add_le_add hj3 h1
      _ = _ := by rw [mul_add]

theorem tBook_card (i : X.ord.idx) {t : ShellIx X.aIdx} (ht : t ∈ Weak.shells X i) :
    (Weak.tBook X i t).card ≤ P.s * Weak.tGrade P X i t := by
  have h1 := Weak.card_book_le_reset P X i (hR.ordJ3 i)
  have h2 := conns_card P hR i t.conns fun _ hj => PX.conns_mem ht hj
  unfold Weak.tBook Weak.tGrade
  calc _ ≤ (X.ord.entry i).book.card +
        ((t.conns.map fun j => (X.atom j).book).foldr (· ∪ ·) ∅).card := Finset.card_union_le _ _
    _ ≤ P.s * Weak.reset P X i + P.s * (t.conns.map fun j => (X.atom j).grade).sum :=
        Nat.add_le_add h1 h2
    _ = _ := by rw [mul_add]

section Pass
variable (π : I1WPass.Prim X) (lng : X.ord.idx → Prop)

omit hR in
theorem short_sel {i : X.ord.idx} (h : i ∈ FC.short P X π lng) : i ∈ Weak.sel P X :=
  (Finset.mem_filter.1 h).1

omit hR in
theorem acc_mem (x : FC.AccIx P X π lng) :
    x.1.1 ∈ FC.short P X π lng ∧ x.1.2 ∈ Weak.shells X x.1.1 := by
  have h := x.2
  unfold FC.accSet at h
  obtain ⟨i, hi, h⟩ := mem_biUnion.1 h
  obtain ⟨t, ht, h⟩ := mem_image.1 h
  have e1 : x.1.1 = i := by rw [← h]
  have e2 : x.1.2 = t := by rw [← h]
  rw [e1, e2]
  exact ⟨hi, (mem_filter.1 ht).1⟩

omit hR in
theorem one_le_tGrade (hP : P.Valid) (x : FC.AccIx P X π lng) :
    1 ≤ Weak.tGrade P X x.1.1 x.1.2 :=
  (hP.one_le_ashell X.k).trans ((Weak.ashell_le_reset' P X hP
    (WeakA.mem_selSet_of_mem_sel P (short_sel P π lng (acc_mem P π lng x).1)).1).trans
    (Weak.reset_le_tGrade P X _ _))

/-- The shell bookings of the pass. -/
def tbF (x : FC.AccIx P X π lng) : Finset (Fin X.part.n) := Weak.tBook X x.1.1 x.1.2

theorem tBook_bk (x : FC.AccIx P X π lng) : X.part.IsBooking (tbF P π lng x) :=
  I1MSupp.tBook_booking (hR.ordBk _) (posIval P hR) (acc_mem P π lng x).2

theorem shellBook_card {m : ℕ} (w : Fin m → FC.AccIx P X π lng) :
    (univ.biUnion fun i => Weak.tBook X (w i).1.1 (w i).1.2).card ≤
      P.s * ∑ i, Weak.tGrade P X (w i).1.1 (w i).1.2 := by
  rw [Finset.mul_sum]
  exact Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun i _ => tBook_card P hR _ (acc_mem P π lng (w i)).2)

theorem union_bk {m : ℕ} (w : Fin m → FC.AccIx P X π lng) {K : Finset (Fin X.part.n)}
    (hK : X.part.IsBooking K) (hret : I1QWord.RetG (tbF P π lng) K w) :
    X.part.IsBooking (K ∪ univ.biUnion fun i => Weak.tBook X (w i).1.1 (w i).1.2) :=
  retG_booking X.part (tbF P π lng) (tBook_bk P hR π lng) w hK hret

theorem sBook_bk (s : FC.Seed P X π lng) : X.part.IsBooking (FC.sBook P X π lng s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ <;> simp only [FC.sBook]
  · exact hR.ordBk i
  · exact hR.ordBk i
  · exact hR.ordBk i
  · exact base_bk P hR i
  · exact base_bk P hR i

theorem sBook_anchor (s : FC.Seed P X π lng) :
    (X.ord.entry s.1.1).anchor ∈ X.part.phys (FC.sBook P X π lng s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  have h := hR.ordAnc i
  cases κ <;> simp only [FC.sBook]
  · exact h
  · exact h
  · exact h
  · exact X.part.phys_mono (I1MSupp.book_sub_base' X i) h
  · exact X.part.phys_mono (I1MSupp.book_sub_base' X i) h

omit hR in
theorem rword_sBook (w : FC.RWord P X π lng) :
    FC.sBook P X π lng w.1.2.1.1 = Weak.base X w.1.2.1.1.1.1 := by
  obtain ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hw⟩⟩, hk⟩ := w
  cases κ <;> simp [OrdKind] at hk <;> rfl

omit hR in
theorem oword_sBook (w : FC.OWord P X π lng) :
    FC.sBook P X π lng w.1.2.1.1 = (X.ord.entry w.1.2.1.1.1.1).book := by
  obtain ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hw⟩⟩, hk⟩ := w
  cases κ <;> simp [OrdKind] at hk <;> rfl

theorem wBook_bk (w : FC.Word P X π lng) : X.part.IsBooking (FC.wBook P X π lng w) :=
  union_bk P hR π lng w.2.1.2 (sBook_bk P hR π lng w.2.1.1) w.2.2.2

end Pass

end Old

/-! ## Finiteness of the new pending records -/

section Fin
variable (P : Params) (X : State L) (π : I1WPass.Prim X) (lng : X.ord.idx → Prop)

/-- Seeds of `R`-words. -/
abbrev RSeed := {s : FC.Seed P X π lng // ¬ OrdKind s.1.2 = true}

theorem rseed_sel (s : RSeed P X π lng) : s.1.1.1 ∈ Weak.sel P X := by
  obtain ⟨⟨⟨i, κ⟩, hv⟩, hk⟩ := s
  cases κ <;> simp [OrdKind] at hk <;> simp only [FC.ValidSeed] at hv
  · exact (Finset.mem_filter.1 hv.2).1
  · exact (Finset.mem_filter.1 hv.2).1

instance rseed_finite : Finite (RSeed P X π lng) := by
  refine Finite.of_injective (β := {i // i ∈ Weak.sel P X} × Bool)
    (fun s => (⟨s.1.1.1, rseed_sel P X π lng s⟩, decide (s.1.1.2 = .res))) ?_
  rintro ⟨⟨⟨i, κ⟩, hv⟩, hk⟩ ⟨⟨⟨i', κ'⟩, hv'⟩, hk'⟩ e
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at e
  obtain ⟨rfl, e2⟩ := e
  have : κ = κ' := by
    cases κ <;> cases κ' <;> simp [OrdKind] at hk hk' e2 ⊢
  subst this
  rfl

instance zseed_finite : Finite (FC.ZSeed P X π lng) :=
  Finite.of_injective (β := {i // i ∈ Weak.sel P X}) (fun z => ⟨z.1, z.2.1⟩)
    (by
      intro a b e
      simp only [Subtype.mk.injEq] at e
      exact Subtype.ext e)

theorem rword_finite (hP : P.Valid) (p : ℕ) :
    Set.Finite {w : FC.RWord P X π lng | FC.wGrade P X π lng w.1 = p} := by
  let e := I1QWord.WordT.subSeed (S := FC.Seed P X π lng) (A := FC.AccIx P X π lng)
    (K := FC.sBook P X π lng) (tb := tbF P π lng) (fun s => ¬ OrdKind s.1.2 = true)
  have h := I1QWord.WordT.finite_grade (S := RSeed P X π lng) (A := FC.AccIx P X π lng)
    (K := fun s => FC.sBook P X π lng s.1) (tb := tbF P π lng)
    (fun s => (X.ord.entry s.1.1.1).grade) (fun x => Weak.tGrade P X x.1.1 x.1.2)
    (fun x => one_le_tGrade P π lng hP x) (fun _ => Set.toFinite _) p
  refine (h.preimage (f := fun w : FC.RWord P X π lng => e w) e.injective.injOn).subset ?_
  intro w hw
  exact hw

theorem zword_finite (hP : P.Valid) (p : ℕ) :
    Set.Finite {z : FC.ZWord P X π lng | FC.zGrade P X π lng z = p} :=
  I1QWord.WordT.finite_grade (S := FC.ZSeed P X π lng) (A := FC.AccIx P X π lng)
    (K := fun z => Weak.base X z.1) (tb := tbF P π lng)
    (fun z => (X.ord.entry z.1).grade) (fun x => Weak.tGrade P X x.1.1 x.1.2)
    (fun x => one_le_tGrade P π lng hP x) (fun _ => Set.toFinite _) p

theorem qword_finite (hP : P.Valid) (hgf : I1QPass.PendGF X) (p : ℕ) :
    Set.Finite {w : FC.QWord P X π lng | FC.qGrade P X π lng w = p} :=
  I1QWord.WordT.finite_grade (S := X.pend.idx) (A := FC.AccIx P X π lng)
    (K := fun q => (X.pend.entry q).base) (tb := tbF P π lng)
    (fun q => (X.pend.entry q).grade) (fun x => Weak.tGrade P X x.1.1 x.1.2)
    (fun x => one_le_tGrade P π lng hP x) (I1JIso.finite_le_of_pendGF hgf) p

end Fin

/-! ## The six items -/

section Items
variable (P : Params) (Y : GState L) (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop)

theorem ord_cpassC (_hP : P.Valid) (h : Roster P Y) :
    (∀ i, ((FC.cpassC P Y π lng).st.ord.entry i).anchor ∈
        (FC.cpassC P Y π lng).st.part.phys ((FC.cpassC P Y π lng).st.ord.entry i).book) ∧
      (∀ i, (FC.cpassC P Y π lng).st.part.IsBooking ((FC.cpassC P Y π lng).st.ord.entry i).book) ∧
      (∀ i, ((FC.cpassC P Y π lng).st.ord.entry i).book.card ≤
        P.s * ((FC.cpassC P Y π lng).st.ord.entry i).grade) ∧
      (∀ i, 1 ≤ ((FC.cpassC P Y π lng).st.ord.entry i).grade) := by
  have hR := h.st
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (i | w)
    · exact hR.ordAnc i.1
    · show (Y.st.ord.entry w.1.2.1.1.1.1).anchor ∈ Y.st.part.phys (FC.wBook P Y.st π lng w.1)
      exact Y.st.part.phys_mono Finset.subset_union_left (sBook_anchor P hR π lng _)
  · rintro (i | w)
    · exact hR.ordBk i.1
    · exact wBook_bk P hR π lng w.1
  · rintro (i | w)
    · exact hR.ordJ3 i.1
    · show (FC.wBook P Y.st π lng w.1).card ≤ P.s * FC.wGrade P Y.st π lng w.1
      unfold FC.wBook FC.wGrade
      rw [oword_sBook P π lng w]
      calc _ ≤ (Y.st.ord.entry w.1.2.1.1.1.1).book.card +
            (univ.biUnion fun i => Weak.tBook Y.st (w.1.2.1.2 i).1.1 (w.1.2.1.2 i).1.2).card :=
            Finset.card_union_le _ _
        _ ≤ P.s * (Y.st.ord.entry w.1.2.1.1.1.1).grade +
            P.s * ∑ i, Weak.tGrade P Y.st (w.1.2.1.2 i).1.1 (w.1.2.1.2 i).1.2 :=
            Nat.add_le_add (hR.ordJ3 _) (shellBook_card P hR π lng _)
        _ = _ := by rw [mul_add]
  · rintro (i | w)
    · exact hR.ordPos i.1
    · show 1 ≤ FC.wGrade P Y.st π lng w.1
      exact (hR.ordPos _).trans (Nat.le_add_right _ _)

theorem pos_cpassC (_hP : P.Valid) (h : Roster P Y) :
    (∀ j p x α I0, ((FC.cpassC P Y π lng).st.atom j).kind = .pos p x α I0 →
        (FC.cpassC P Y π lng).st.part.IsBooking ((FC.cpassC P Y π lng).st.atom j).book) ∧
      (∀ j p x α I0, ((FC.cpassC P Y π lng).st.atom j).kind = .pos p x α I0 →
        ((FC.cpassC P Y π lng).st.atom j).book.card ≤ P.s * p) := by
  have hR := h.st
  refine ⟨?_, ?_⟩
  · rintro (j | i) p x α I0 hk
    · exact hR.posBk j p x α I0 hk
    · exact hR.ordBk i.1
  · rintro (j | i) p x α I0 hk
    · exact hR.posJ3 j p x α I0 hk
    · have hk' : AtomKind.pos (Y.st.ord.entry i.1).grade (Y.st.ord.entry i.1).anchor
          (Y.st.ord.entry i.1).weight (Y.st.part.phys (Y.st.ord.entry i.1).book) =
          .pos p x α I0 := hk
      simp only [AtomKind.pos.injEq] at hk'
      obtain ⟨rfl, -, -, -⟩ := hk'
      exact hR.ordJ3 i.1

theorem pendBk_cpassC (_hP : P.Valid) (h : Roster P Y) :
    ∀ q, (FC.cpassC P Y π lng).st.part.IsBooking ((FC.cpassC P Y π lng).st.pend.entry q).base := by
  have hR := h.st
  rintro ((q | i | w | w) | z)
  · exact hR.pendBk q
  · exact base_bk P hR i.1
  · exact wBook_bk P hR π lng w.1
  · exact union_bk P hR π lng w.2.1.2 (hR.pendBk w.2.1.1) w.2.2.2
  · exact union_bk P hR π lng z.2.1.2 (base_bk P hR z.2.1.1.1) z.2.2.2

theorem pendGF_cpassC (hP : P.Valid) (h : Roster P Y) :
    ∀ p, Set.Finite {q | ((FC.cpassC P Y π lng).st.pend.entry q).grade = p} := by
  have hR := h.st
  intro p
  have hQ := qword_finite P Y.st π lng hP hR.pendGF p
  have hRw := rword_finite P Y.st π lng hP p
  have hZ := zword_finite P Y.st π lng hP p
  refine ((((hR.pendGF p).image (fun q => (Sum.inl (Sum.inl q) : (FC.pendWZ P Y.st π lng).idx))).union
    ((Set.toFinite (Set.univ : Set {i // i ∈ Weak.sel P Y.st})).image
      (fun i => (Sum.inl (Sum.inr (Sum.inl i)) : (FC.pendWZ P Y.st π lng).idx)))).union
    (((hRw.image (fun w => (Sum.inl (Sum.inr (Sum.inr (Sum.inl w))) :
        (FC.pendWZ P Y.st π lng).idx))).union
      (hQ.image (fun w => (Sum.inl (Sum.inr (Sum.inr (Sum.inr w))) :
        (FC.pendWZ P Y.st π lng).idx)))).union
      (hZ.image (fun z => (Sum.inr z : (FC.pendWZ P Y.st π lng).idx))))).subset ?_
  rintro ((q | i | w | w) | z) hq
  · exact Or.inl (Or.inl ⟨q, hq, rfl⟩)
  · exact Or.inl (Or.inr ⟨i, Set.mem_univ _, rfl⟩)
  · exact Or.inr (Or.inl (Or.inl ⟨w, hq, rfl⟩))
  · exact Or.inr (Or.inl (Or.inr ⟨w, hq, rfl⟩))
  · exact Or.inr (Or.inr ⟨z, hq, rfl⟩)

theorem p2_cpassC (_hP : P.Valid) (h : Roster P Y) : P2 (FC.cpassC P Y π lng) := by
  have hR := h.st
  have h2 := h.p2
  refine ⟨?_, ?_, ?_⟩
  · rintro ((q | i | w | w) | z)
    · exact h2.ival q
    · have hb := base_bk P hR i.1
      exact ⟨Y.st.part.phys_interval hb, Y.st.part.phys_nonempty hb.1⟩
    · have hb := base_bk P hR w.1.2.1.1.1.1
      show ImbrieModel.PKOutputs.IsInterval (Y.st.part.phys (Weak.base Y.st w.1.2.1.1.1.1)) ∧
        (Y.st.part.phys (Weak.base Y.st w.1.2.1.1.1.1)).Nonempty
      exact ⟨Y.st.part.phys_interval hb, Y.st.part.phys_nonempty hb.1⟩
    · exact h2.ival w.2.1.1
    · have hb := base_bk P hR z.2.1.1.1
      exact ⟨Y.st.part.phys_interval hb, Y.st.part.phys_nonempty hb.1⟩
  · rintro ((q | i | w | w) | z)
    · exact h2.sub q
    · exact subset_rfl
    · show Y.st.part.phys (Weak.base Y.st w.1.2.1.1.1.1) ⊆
        Y.st.part.phys (FC.wBook P Y.st π lng w.1)
      unfold FC.wBook
      rw [rword_sBook P π lng w]
      exact Y.st.part.phys_mono Finset.subset_union_left
    · exact (h2.sub w.2.1.1).trans (Y.st.part.phys_mono Finset.subset_union_left)
    · exact Y.st.part.phys_mono Finset.subset_union_left
  · rintro ((q | i | w | w) | z)
    · exact h2.anchor q
    · exact Y.st.part.phys_mono (I1MSupp.book_sub_base' Y.st i.1) (hR.ordAnc i.1)
    · show (Y.st.ord.entry w.1.2.1.1.1.1).anchor ∈
        Y.st.part.phys (Weak.base Y.st w.1.2.1.1.1.1)
      rw [← rword_sBook P π lng w]
      exact sBook_anchor P hR π lng _
    · exact h2.anchor w.2.1.1
    · exact Y.st.part.phys_mono (I1MSupp.book_sub_base' Y.st z.2.1.1.1) (hR.ordAnc z.2.1.1.1)

theorem p3_cpassC (_hP : P.Valid) (h : Roster P Y) : P3 P (FC.cpassC P Y π lng) := by
  have hR := h.st
  have h3 := h.p3
  refine ⟨?_, ?_, ?_⟩
  · rintro ((q | i | w | w) | z)
    · exact h3.npos q
    · exact hR.ordPos i.1
    · exact hR.ordPos w.1.2.1.1.1.1
    · exact h3.npos w.2.1.1
    · exact hR.ordPos z.2.1.1.1
  · rintro ((q | i | w | w) | z)
    · exact h3.grade q
    · exact le_rfl
    · exact Nat.le_add_right _ _
    · exact (h3.grade w.2.1.1).trans (Nat.le_add_right _ _)
    · exact Nat.le_add_right _ _
  · rintro ((q | i | w | w) | z)
    · exact h3.reach q
    · show (Weak.base Y.st i.1 \ Y.st.part.meeting (Y.st.part.phys (Weak.base Y.st i.1))).card +
        P.s * (Y.st.ord.entry i.1).grade ≤ P.s * (Y.st.ord.entry i.1).grade
      rw [meeting_phys, Finset.sdiff_self, Finset.card_empty, zero_add]
    · show (FC.wBook P Y.st π lng w.1 \
          Y.st.part.meeting (Y.st.part.phys (Weak.base Y.st w.1.2.1.1.1.1))).card +
        P.s * (Y.st.ord.entry w.1.2.1.1.1.1).grade ≤ P.s * FC.wGrade P Y.st π lng w.1
      unfold FC.wBook FC.wGrade
      rw [rword_sBook P π lng w, meeting_phys, mul_add]
      have h1 : ((Weak.base Y.st w.1.2.1.1.1.1 ∪ univ.biUnion fun i =>
          Weak.tBook Y.st (w.1.2.1.2 i).1.1 (w.1.2.1.2 i).1.2) \ Weak.base Y.st w.1.2.1.1.1.1).card ≤
          (univ.biUnion fun i => Weak.tBook Y.st (w.1.2.1.2 i).1.1 (w.1.2.1.2 i).1.2).card := by
        apply Finset.card_le_card
        intro c hc
        rw [Finset.mem_sdiff, Finset.mem_union] at hc
        rcases hc.1 with h | h
        · exact absurd h hc.2
        · exact h
      have h2 := shellBook_card P hR π lng w.1.2.1.2
      omega
    · have hr := h3.reach w.2.1.1
      have h2 := shellBook_card P hR π lng w.2.1.2
      show (((Y.st.pend.entry w.2.1.1).base ∪ FC.qShellBook P Y.st π lng w) \
          Y.st.part.meeting (Y.ori w.2.1.1).I).card + P.s * (Y.ori w.2.1.1).n ≤
        P.s * ((Y.st.pend.entry w.2.1.1).grade +
          ∑ i, Weak.tGrade P Y.st (w.2.1.2 i).1.1 (w.2.1.2 i).1.2)
      have h1 : (((Y.st.pend.entry w.2.1.1).base ∪ FC.qShellBook P Y.st π lng w) \
          Y.st.part.meeting (Y.ori w.2.1.1).I).card ≤
          ((Y.st.pend.entry w.2.1.1).base \ Y.st.part.meeting (Y.ori w.2.1.1).I).card +
            (FC.qShellBook P Y.st π lng w).card := by
        rw [Finset.union_sdiff_distrib]
        exact (Finset.card_union_le _ _).trans
          (Nat.add_le_add_left (Finset.card_le_card Finset.sdiff_subset) _)
      have h2' : (FC.qShellBook P Y.st π lng w).card ≤
          P.s * ∑ i, Weak.tGrade P Y.st (w.2.1.2 i).1.1 (w.2.1.2 i).1.2 := h2
      rw [mul_add]
      omega
    · have h2 := shellBook_card P hR π lng z.2.1.2
      show ((Weak.base Y.st z.2.1.1.1 ∪ univ.biUnion fun i =>
            Weak.tBook Y.st (z.2.1.2 i).1.1 (z.2.1.2 i).1.2) \
          Y.st.part.meeting (Y.st.part.phys (Weak.base Y.st z.2.1.1.1))).card +
        P.s * (Y.st.ord.entry z.2.1.1.1).grade ≤ P.s * ((Y.st.ord.entry z.2.1.1.1).grade +
          ∑ i, Weak.tGrade P Y.st (z.2.1.2 i).1.1 (z.2.1.2 i).1.2)
      rw [meeting_phys, mul_add]
      have h1 : ((Weak.base Y.st z.2.1.1.1 ∪ univ.biUnion fun i =>
            Weak.tBook Y.st (z.2.1.2 i).1.1 (z.2.1.2 i).1.2) \ Weak.base Y.st z.2.1.1.1).card ≤
          (univ.biUnion fun i => Weak.tBook Y.st (z.2.1.2 i).1.1 (z.2.1.2 i).1.2).card := by
        apply Finset.card_le_card
        intro c hc
        rw [Finset.mem_sdiff, Finset.mem_union] at hc
        rcases hc.1 with h | h
        · exact absurd h hc.2
        · exact h
      omega

end Items

end PassAux

end PX.GF
