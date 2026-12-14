import imbrie.FCPass
import imbrie.I1MStep
import imbrie.I1WPass
import imbrie.I1MSupp
import imbrie.I1MPass

/-!
# GFSP2Pass · T7's support invariant and W12 through the pass `FC.cpassC` with any refusal (GF SP2)

Port of `I1MSupp` (nested commutators, residual) and `I1MPass.sinv_wstateZ_gen`, and of
`I1WHerm.herm_cpassZ`, from `I1WPass.cpassZ` (refusal `IsLong`) to `FC.cpassC P Y π lng` (any refusal
predicate `lng`). FCPass is I1WPass's text with `IsLong ↦ lng`; the proofs are the same.

* `sinv_cpassC`: `PrimOK` primitives keep `I1MPass.SInv`;
* `herm_cpassC`: a Hermitian split keeps `I1WHerm.HermSt`;
* `x2_cpassC`, `FA_cpassC`: (X2) and (F-a) are kept (atoms and gates are carried; promotions are
  positive atoms).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace PX.GF.SP2

open MBL ImbrieModel PX.PW I1MSupp I1MPass
open I1WPass (Prim)

variable {L : ℕ}

/-! ## Accepted shells and nested commutators -/

section Nest
variable (P : Params) {X : State L} (π : Prim X) (lng : X.ord.idx → Prop)

theorem acc_memC (x : FC.AccIx P X π lng) :
    x.1.1 ∈ FC.short P X π lng ∧ x.1.2 ∈ Weak.shells X x.1.1 := by
  have h := x.2
  unfold FC.accSet at h
  obtain ⟨i, hi, h⟩ := mem_biUnion.1 h
  obtain ⟨t, ht, h⟩ := mem_image.1 h
  have e1 : x.1.1 = i := by rw [← h]
  have e2 : x.1.2 = t := by rw [← h]
  rw [e1, e2]
  exact ⟨hi, (mem_filter.1 ht).1⟩

theorem Ahat_suppC (hπ : PrimOK X π) (x : FC.AccIx P X π lng) :
    MFI.SupportedOn (X.part.phys (Weak.tBook X x.1.1 x.1.2)) (I1WPass.Ahat P X π x.1.1 x.1.2) :=
  WeakB.supp_smul _ (hπ.A_supp _ _ (acc_memC P π lng x).2)

theorem Ahat_bookingC (hX : PassSupp X) (x : FC.AccIx P X π lng) :
    X.part.IsBooking (Weak.tBook X x.1.1 x.1.2) :=
  tBook_booking (hX.ord _).2 hX.pos (acc_memC P π lng x).2

theorem commute_AhatC (hπ : PrimOK X π) (x : FC.AccIx P X π lng) {d : Op L} (hd : d.IsDiag)
    (h : ShellA.EC d (Weak.goff X x.1.1)) : Commute d (I1WPass.Ahat P X π x.1.1 x.1.2) :=
  (hπ.A_comm _ _ d hd h).smul_right _

theorem retK_tailC {K : Finset (Fin X.part.n)} {m : ℕ}
    (w : Fin (m + 1) → FC.AccIx P X π lng) (h : FC.RetK P X π lng K w) :
    FC.RetK P X π lng (K ∪ Weak.tBook X (w 0).1.1 (w 0).1.2) (fun i : Fin m => w i.succ) := by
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

theorem retK_zeroC {K : Finset (Fin X.part.n)} {m : ℕ}
    (w : Fin (m + 1) → FC.AccIx P X π lng) (h : FC.RetK P X π lng K w) :
    (Weak.tBook X (w 0).1.1 (w 0).1.2 ∩ K).Nonempty := by
  obtain ⟨y, hy⟩ := h 0
  refine ⟨y, ?_⟩
  rw [Finset.mem_inter] at hy ⊢
  refine ⟨hy.1, ?_⟩
  rcases Finset.mem_union.1 hy.2 with h1 | h1
  · exact h1
  · obtain ⟨j, hj, _⟩ := Finset.mem_biUnion.1 h1
    exact absurd (Finset.mem_filter.1 hj).2 (Fin.not_lt_zero _)

theorem nest_consC {m : ℕ} (F₀ : Op L) (w : Fin (m + 1) → FC.AccIx P X π lng) :
    FC.nest P X π lng F₀ w =
      FC.nest P X π lng (comm (I1WPass.Ahat P X π (w 0).1.1 (w 0).1.2) F₀)
        (fun i : Fin m => w i.succ) := by
  unfold FC.nest
  rw [List.ofFn_succ]
  rfl

theorem union_consC {K : Finset (Fin X.part.n)} {m : ℕ} (w : Fin (m + 1) → FC.AccIx P X π lng) :
    K ∪ univ.biUnion (fun i => Weak.tBook X (w i).1.1 (w i).1.2) =
      (K ∪ Weak.tBook X (w 0).1.1 (w 0).1.2) ∪
        univ.biUnion (fun i : Fin m => Weak.tBook X (w i.succ).1.1 (w i.succ).1.2) := by
  ext y
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ]
  tauto

theorem nest_suppC (hX : PassSupp X) (hπ : PrimOK X π) :
    ∀ (m : ℕ) (w : Fin m → FC.AccIx P X π lng) (K : Finset (Fin X.part.n)) (F₀ : Op L),
      X.part.IsBooking K → MFI.SupportedOn (X.part.phys K) F₀ → FC.RetK P X π lng K w →
      X.part.IsBooking (K ∪ univ.biUnion fun i => Weak.tBook X (w i).1.1 (w i).1.2) ∧
      MFI.SupportedOn (X.part.phys (K ∪ univ.biUnion fun i => Weak.tBook X (w i).1.1 (w i).1.2))
        (FC.nest P X π lng F₀ w) := by
  intro m
  induction m with
  | zero =>
    intro w K F₀ hK hF _
    simp only [Finset.univ_eq_empty, Finset.biUnion_empty, Finset.union_empty]
    exact ⟨hK, hF⟩
  | succ m ih =>
    intro w K F₀ hK hF hR
    have h0 := retK_zeroC P π lng w hR
    have hb0 := Ahat_bookingC P π lng hX (w 0)
    set K' := K ∪ Weak.tBook X (w 0).1.1 (w 0).1.2 with hK'
    have hK'b : X.part.IsBooking K' :=
      ⟨hK.1.mono Finset.subset_union_left,
        by rw [hK', Finset.union_comm]; exact ival_union hb0.2 hK.2 h0⟩
    have hF' : MFI.SupportedOn (X.part.phys K')
        (comm (I1WPass.Ahat P X π (w 0).1.1 (w 0).1.2) F₀) := by
      have := WeakB.supp_comm (Ahat_suppC P π lng hπ (w 0)) hF
      rw [← X.part.phys_union, Finset.union_comm] at this
      exact this
    have := ih (fun i : Fin m => w i.succ) K' _ hK'b hF' (retK_tailC P π lng w hR)
    rw [union_consC, nest_consC]
    exact this

theorem nest_commC (hπ : PrimOK X π) {d : Op L} (hd : d.IsDiag) {m : ℕ}
    (w : Fin m → FC.AccIx P X π lng)
    (hEC : ∀ i, ShellA.EC d (Weak.goff X (w i).1.1)) (F₀ : Op L) (hF : Commute d F₀) :
    Commute d (FC.nest P X π lng F₀ w) := by
  unfold FC.nest
  have key : ∀ (l : List (FC.AccIx P X π lng)),
      (∀ x ∈ l, ShellA.EC d (Weak.goff X x.1.1)) → ∀ F : Op L, Commute d F →
      Commute d (l.foldl (fun Y t => comm (I1WPass.Ahat P X π t.1.1 t.1.2) Y) F) := by
    intro l
    induction l with
    | nil => intro _ F hF; exact hF
    | cons t l ih =>
      intro hl F hF
      exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) _
        (WeakB.commute_comm (commute_AhatC P π lng hπ t hd (hl t List.mem_cons_self)) hF)
  refine key _ ?_ F₀ hF
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  exact hEC i

/-- The residual of `cpassC` acts inside the base. -/
theorem R_suppC (hπ : PrimOK X π) (hX : PassSupp X) (hdiag : ∀ j, (X.atom j).op.IsDiag)
    {i : X.ord.idx} (hd : AtomDich X i) :
    MFI.SupportedOn (X.part.phys (Weak.base X i)) (FC.R P X π lng i) := by
  have hbase : X.part.phys (X.ord.entry i).book ⊆ X.part.phys (Weak.base X i) :=
    X.part.phys_mono (book_sub_base' X i)
  unfold FC.R
  split_ifs with hl
  · exact (hX.ord i).1.mono hbase
  · refine IntervalAverage.SupportedOn.add' ?_ (commRes_supp hπ hX hdiag hd _ _ (filter_subset _ _))
    exact ((hX.ord i).1.sub (hπ.gd_supp i (hX.ord i).1)).mono hbase

theorem R_commC (hπ : PrimOK X π) (hdiag : ∀ j, (X.atom j).op.IsDiag) {i : X.ord.idx} {d : Op L}
    (hd : d.IsDiag) (hF : Commute d (X.ord.entry i).op) : Commute d (FC.R P X π lng i) := by
  unfold FC.R
  split_ifs with hl
  · exact hF
  · refine Commute.add_right (hF.sub_right (WeakB.commute_diag hd (hπ.gd_diag i))) ?_
    refine WeakB.commute_comm ?_ (commute_D hdiag hd)
    refine Commute.sum_right _ _ _ fun t _ => ?_
    exact (hπ.A_comm i t d hd (EC_of_comm hd hF)).smul_right _

end Nest

/-! ## Seeds and words -/

section Words
variable (P : Params) {X : State L} (π : Prim X) (lng : X.ord.idx → Prop)

theorem seed_suppC (hπ : PrimOK X π) (h : SInv X) (s : FC.Seed P X π lng) :
    MFI.SupportedOn (X.part.phys (FC.sBook P X π lng s)) (FC.sOp P X π lng s) ∧
      X.part.IsBooking (FC.sBook P X π lng s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  have hb : X.part.IsBooking (Weak.base X i) := base_booking (h.ord i).2 h.passSupp.pos
  have hbase : X.part.phys (X.ord.entry i).book ⊆ X.part.phys (Weak.base X i) :=
    X.part.phys_mono (book_sub_base' X i)
  cases κ
  · exact h.ord i
  · exact ⟨hπ.gd_supp i (h.ord i).1, (h.ord i).2⟩
  · exact ⟨(h.ord i).1.sub (hπ.gd_supp i (h.ord i).1), (h.ord i).2⟩
  · exact ⟨R_suppC P π lng hπ h.passSupp h.diag (h.dich i), hb⟩
  · exact ⟨(h.ord i).1.mono hbase, hb⟩

theorem sBook_subC (s : FC.Seed P X π lng) :
    (X.ord.entry s.1.1).book ⊆ FC.sBook P X π lng s := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact subset_rfl
  · exact subset_rfl
  · exact subset_rfl
  · exact book_sub_base' X i
  · exact book_sub_base' X i

theorem word_suppC (hπ : PrimOK X π) (h : SInv X) (w : FC.Word P X π lng) :
    MFI.SupportedOn (X.part.phys (FC.wBook P X π lng w)) (FC.wOp P X π lng w) ∧
      X.part.IsBooking (FC.wBook P X π lng w) := by
  obtain ⟨hs, hsb⟩ := seed_suppC P π lng hπ h w.2.1.1
  obtain ⟨h1, h2⟩ := nest_suppC P π lng h.passSupp hπ w.1 w.2.1.2 _ _ hsb hs w.2.2.2
  exact ⟨WeakB.supp_smul _ h2, h1⟩

theorem seed_commC (hπ : PrimOK X π) (h : SInv X) (s : FC.Seed P X π lng) {j : X.aIdx}
    {src : Fin L ⊕ Fin (L + 1)} (hj : (X.atom j).kind = .bare src)
    (hout : ¬ bareSites src ⊆ X.part.phys (FC.sBook P X π lng s)) :
    Commute (X.atom j).op (FC.sOp P X π lng s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  have hout' : ¬ bareSites src ⊆ X.part.phys (X.ord.entry i).book := fun hs =>
    hout (hs.trans (X.part.phys_mono (sBook_subC P π lng ⟨(i, κ), hv⟩)))
  have hF := h.j5o j src i hj hout'
  cases κ
  · exact hF
  · exact WeakB.commute_diag (h.diag j) (hπ.gd_diag i)
  · exact hF.sub_right (WeakB.commute_diag (h.diag j) (hπ.gd_diag i))
  · exact R_commC P π lng hπ h.diag (h.diag j) hF
  · exact hF

theorem shells_ECC (h : SInv X) {m : ℕ} (ws : Fin m → FC.AccIx P X π lng)
    {K : Finset (Fin X.part.n)} {j : X.aIdx} {src : Fin L ⊕ Fin (L + 1)}
    (hj : (X.atom j).kind = .bare src)
    (hout : ¬ bareSites src ⊆
      X.part.phys (K ∪ univ.biUnion fun i => Weak.tBook X (ws i).1.1 (ws i).1.2)) :
    ∀ i, ShellA.EC (X.atom j).op (Weak.goff X (ws i).1.1) := by
  intro i
  refine EC_of_comm (h.diag j) (h.j5o j src _ hj fun hs => hout (hs.trans ?_))
  refine X.part.phys_mono ((I1MSupp.book_sub_tBook X _ (ws i).1.2).trans ?_)
  exact subset_union_right.trans' (subset_biUnion_of_mem
    (fun i => Weak.tBook X (ws i).1.1 (ws i).1.2) (mem_univ i))

theorem word_commC (hπ : PrimOK X π) (h : SInv X) (w : FC.Word P X π lng) {j : X.aIdx}
    {src : Fin L ⊕ Fin (L + 1)} (hj : (X.atom j).kind = .bare src)
    (hout : ¬ bareSites src ⊆ X.part.phys (FC.wBook P X π lng w)) :
    Commute (X.atom j).op (FC.wOp P X π lng w) := by
  have hs : ¬ bareSites src ⊆ X.part.phys (FC.sBook P X π lng w.2.1.1) := fun hs =>
    hout (hs.trans (X.part.phys_mono subset_union_left))
  exact (nest_commC P π lng hπ (h.diag j) w.2.1.2 (shells_ECC P π lng h w.2.1.2 hj hout) _
    (seed_commC P π lng hπ h w.2.1.1 hj hs)).smul_right _

end Words

/-! ## The pass keeps the invariants -/

section PassInv
variable (P : Params)

/-- **`cpassC` with `PrimOK` primitives keeps T7's support invariant** (any refusal predicate). -/
theorem sinv_wstateZC {X : State L} (π : Prim X) (lng : X.ord.idx → Prop) (hπ : PrimOK X π)
    (h : SInv X) : SInv (FC.wstateZ P X π lng) := by
  have hB : ∀ i, X.part.IsBooking (Weak.base X i) := fun i => base_booking (h.ord i).2 h.passSupp.pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | w)
    · exact h.ord i.1
    · exact word_suppC P π lng hπ h w.1
  · rintro ((q | i | w | w) | z)
    · exact h.pend q
    · exact ⟨R_suppC P π lng hπ h.passSupp h.diag (h.dich i.1), hB i.1⟩
    · exact word_suppC P π lng hπ h w.1
    · obtain ⟨h1, h2⟩ := nest_suppC P π lng h.passSupp hπ w.1 w.2.1.2 _ _ (h.pend w.2.1.1).2
        (h.pend w.2.1.1).1 w.2.2.2
      exact ⟨WeakB.supp_smul _ h2, h1⟩
    · obtain ⟨h1, h2⟩ := nest_suppC P π lng h.passSupp hπ z.1 z.2.1.2 _ _ (hB z.2.1.1.1)
        (R_suppC P π lng hπ h.passSupp h.diag (h.dich z.2.1.1.1)) z.2.2.2
      exact ⟨WeakB.supp_smul _ h2, h1⟩
  · rintro (j | ⟨i, hi⟩) hp
    · exact h.pos j hp
    · exact ⟨hπ.gd_supp i (h.ord i).1, (h.ord i).2⟩
  · rintro (j | ⟨i, hi⟩) src hk
    · exact h.bare j src hk
    · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hk
      cases hk
  · rintro (j | ⟨i, hi⟩) ht
    · exact h.table j ht
    · obtain ⟨K, ρ, hk⟩ := ht
      change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at hk
      cases hk
  · rintro (j | ⟨i0, hi0⟩) src i hk hout
    · rcases i with i | w
      · exact h.j5o j src i.1 hk hout
      · exact word_commC P π lng hπ h w.1 hk hout
    · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hk
      cases hk
  · rintro (j | ⟨i0, hi0⟩) src q hk hout
    · rcases q with (q | i | w | w) | z
      · exact h.j5p j src q hk hout
      · exact R_commC P π lng hπ h.diag (h.diag j) (h.j5o j src i.1 hk fun hs =>
          hout (hs.trans (X.part.phys_mono (book_sub_base' X i.1))))
      · exact word_commC P π lng hπ h w.1 hk hout
      · exact (nest_commC P π lng hπ (h.diag j) w.2.1.2 (shells_ECC P π lng h w.2.1.2 hk hout) _
          (h.j5p j src w.2.1.1 hk fun hs =>
            hout (hs.trans (X.part.phys_mono subset_union_left)))).smul_right _
      · exact (nest_commC P π lng hπ (h.diag j) z.2.1.2 (shells_ECC P π lng h z.2.1.2 hk hout) _
          (R_commC P π lng hπ h.diag (h.diag j) (h.j5o j src z.2.1.1.1 hk fun hs => hout (hs.trans
            (X.part.phys_mono ((book_sub_base' X z.2.1.1.1).trans subset_union_left)))))).smul_right _
    · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hk
      cases hk
  · rintro (j | ⟨i, hi⟩)
    · exact h.diag j
    · exact hπ.gd_diag i

theorem sinv_cpassC (Y : GState L) (π : Prim Y.st) (lng : Y.st.ord.idx → Prop)
    (hπ : PrimOK Y.st π) (h : SInv Y.st) : SInv (FC.cpassC P Y π lng).st :=
  sinv_wstateZC P π lng hπ h

/-! ### W12 -/

theorem nest_hermC {X : State L} (π : Prim X) (lng : X.ord.idx → Prop) {m : ℕ} (F₀ : Op L)
    (w : Fin m → FC.AccIx P X π lng) (h : star F₀ = F₀) :
    star (FC.nest P X π lng F₀ w) = FC.nest P X π lng F₀ w :=
  I1WHerm.foldl_comm_herm (fun t : FC.AccIx P X π lng => I1WPass.Ahat P X π t.1.1 t.1.2)
    (fun t => I1WHerm.Ahat_skew P X π t.1.1 t.1.2) _ _ h

theorem R_hermC {X : State L} (π : Prim X) (lng : X.ord.idx → Prop) (hX : I1WHerm.HermSt X)
    (hπ : ∀ i, star (π.gd i) = π.gd i) (i : X.ord.idx) :
    star (FC.R P X π lng i) = FC.R P X π lng i := by
  unfold FC.R
  split_ifs
  · exact hX.ord i
  · rw [star_add, I1WHerm.goff_herm X π hX hπ i,
      I1WHerm.herm_comm (I1WHerm.Aghat_skew P X π i) (I1WHerm.D_herm X hX)]

theorem sOp_hermC {X : State L} (π : Prim X) (lng : X.ord.idx → Prop) (hX : I1WHerm.HermSt X)
    (hπ : ∀ i, star (π.gd i) = π.gd i) (s : FC.Seed P X π lng) :
    star (FC.sOp P X π lng s) = FC.sOp P X π lng s := by
  obtain ⟨⟨i, κ⟩, h⟩ := s
  cases κ
  · exact hX.ord i
  · exact hπ i
  · exact I1WHerm.goff_herm X π hX hπ i
  · exact R_hermC P π lng hX hπ i
  · exact hX.ord i

theorem wOp_hermC {X : State L} (π : Prim X) (lng : X.ord.idx → Prop) (hX : I1WHerm.HermSt X)
    (hπ : ∀ i, star (π.gd i) = π.gd i) (w : FC.Word P X π lng) :
    star (FC.wOp P X π lng w) = FC.wOp P X π lng w :=
  I1WHerm.herm_real_smul _ (nest_hermC P π lng _ _ (sOp_hermC P π lng hX hπ _))

/-- **W12 through `cpassC`** (any refusal; a Hermitian split). -/
theorem herm_cpassC (Y : GState L) (π : Prim Y.st) (lng : Y.st.ord.idx → Prop)
    (hY : I1WHerm.HermSt Y.st) (hπ : ∀ i, star (π.gd i) = π.gd i) :
    I1WHerm.HermSt (FC.cpassC P Y π lng).st := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rcases i with i | w
    · exact hY.ord i.1
    · exact wOp_hermC P π lng hY hπ w.1
  · intro q
    rcases q with (q | (i | w | w)) | z
    · exact hY.pend q
    · exact R_hermC P π lng hY hπ i.1
    · exact wOp_hermC P π lng hY hπ w.1
    · exact I1WHerm.herm_real_smul _ (nest_hermC P π lng _ _ (hY.pend _))
    · exact I1WHerm.herm_real_smul _ (nest_hermC P π lng _ _ (R_hermC P π lng hY hπ _))
  · intro j
    rcases j with j | i
    · exact hY.atom j
    · exact hπ i.1

/-! ### (X2), (F-a) -/

theorem x2_cpassC (Y : GState L) (π : Prim Y.st) (lng : Y.st.ord.idx → Prop) (F : PP.Reg)
    (h : I1MStep.X2 Y.st F) : I1MStep.X2 (FC.cpassC P Y π lng).st F := by
  rintro (j | ⟨i, hi⟩) K ρ hk Pc hPc hcl
  · exact h j K ρ hk Pc hPc hcl
  · change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at hk
    cases hk

theorem FA_cpassC (Y : GState L) (π : Prim Y.st) (lng : Y.st.ord.idx → Prop)
    (h : I1VFrame.FA Y.st) : I1VFrame.FA (FC.cpassC P Y π lng).st := h

end PassInv

end PX.GF.SP2
