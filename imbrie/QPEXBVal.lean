import imbrie.I1RLDefs
import imbrie.I1RPVal
import imbrie.QPRLVPrin

/-! # QPEXBVal · package EXB, part 2 (values): `enear_core` and `lab_agree`

Round QA, package **EXB**; log `QP_EXB_log.md`.

* `enear_core` (proved): the near energy of a record inside `K` is the same in two states related by a
  `LocIso K` with `ValAgree` (QL's `LocEq K`), when every atom near the record lies in `K` on both
  sides, the atoms near the record are supported on their sites, and the labels agree on `K`.
* `lab_agree` (proved): a label agrees, on the sites of `K ⊆ resBox e`, with `labL (labSet e u)`.

Unused `ValTransfer` and `val_of_transfer` were archived to
`imbrie_attic/_removed_decls/QPEXBVal.lean`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW

namespace QPEXB
open I1RLDefs I1RPVal

variable {L : ℕ}

/-- Two bookings meet iff their sites meet. -/
theorem book_meet_iff (P : Partition L) (A B : Finset (Fin P.n)) :
    (A ∩ B).Nonempty ↔ (P.phys A ∩ P.phys B).Nonempty := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨x, hx⟩ := P.cell_nonempty c
    have hco := P.cellOf_eq hx
    rw [Finset.mem_inter] at hc
    exact ⟨x, Finset.mem_inter.2 ⟨P.mem_phys.2 (hco ▸ hc.1), P.mem_phys.2 (hco ▸ hc.2)⟩⟩
  · rintro ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    exact ⟨P.cellOf x, Finset.mem_inter.2 ⟨P.mem_phys.1 hx.1, P.mem_phys.1 hx.2⟩⟩

/-- Membership in `PN.near` in sites. -/
theorem mem_near_iff (X : State L) (i : X.ord.idx) (a : X.aIdx) :
    a ∈ PN.near X i ↔ (X.part.phys (X.atom a).book ∩ X.part.phys (X.ord.entry i).book).Nonempty := by
  unfold PN.near
  rw [Finset.mem_filter, book_meet_iff]
  simp

/-- **The near energy is local** (clause (iv) read on `PN.enear`). -/
theorem enear_core {K : Finset (Fin L)} {Y Y' : GState L} (e : LocIso K Y Y') (hv : ValAgree e)
    {X X' : State L} (hX : Y.st = X) (hX' : Y'.st = X') (i : X.ord.idx) (i' : X'.ord.idx)
    (hiK : insert (X.ord.entry i).anchor (X.part.phys (X.ord.entry i).book) ⊆ K)
    (hbk : X'.part.phys (X'.ord.entry i').book = X.part.phys (X.ord.entry i).book)
    (hcl : ∀ a ∈ PN.near X i, X.part.phys (X.atom a).book ∪ kindSupp (X.atom a).kind ⊆ K)
    (hcl' : ∀ a ∈ PN.near X' i', X'.part.phys (X'.atom a).book ∪ kindSupp (X'.atom a).kind ⊆ K)
    (hsup : ∀ a ∈ PN.near X i,
      MFI.SupportedOn (X.part.phys (X.atom a).book ∪ kindSupp (X.atom a).kind) (X.atom a).op)
    (u u' : Config L) (hu : ∀ x ∈ K, u x = u' x) :
    PN.enear X i u = PN.enear X' i' u' := by
  subst hX hX'
  set io : OSub K Y := ⟨i, hiK⟩ with hio
  have hb2 : Y'.st.part.phys (Y'.st.ord.entry (e.eo io).1).book =
      Y'.st.part.phys (Y'.st.ord.entry i').book := (e.eo_book io).trans hbk.symm
  rw [← QPRLVPrin.enear_eq_of_phys _ hb2]
  have hn : PN.near Y'.st (e.eo io).1 = PN.near Y'.st i' := by
    unfold PN.near
    rw [QPRLVPrin.book_eq_of_phys _ hb2]
  unfold PN.enear
  rw [hn]
  have hA : ∀ a ∈ PN.near Y.st i, aSupp Y a ⊆ K := hcl
  have hA' : ∀ a ∈ PN.near Y'.st i', aSupp Y' a ⊆ K := hcl'
  refine Finset.sum_bij' (fun a ha => (e.ea ⟨a, hA a ha⟩).1)
    (fun a ha => (e.ea.symm ⟨a, hA' a ha⟩).1) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    have hb := e.ea_book ⟨a, hA a ha⟩
    refine (mem_near_iff _ _ _).2 ?_
    rw [hb, hbk]
    exact (mem_near_iff _ _ _).1 ha
  · intro a ha
    have hb := e.ea_book (e.ea.symm ⟨a, hA' a ha⟩)
    rw [Equiv.apply_symm_apply] at hb
    refine (mem_near_iff _ _ _).2 ?_
    rw [← hb, ← hbk]
    exact (mem_near_iff _ _ _).1 ha
  · intro a ha
    simp
  · intro a ha
    simp
  · intro a ha
    rw [hv.atom ⟨a, hA a ha⟩]
    congr 1
    exact ImbrieModel.CrowdedRun.diagonal_reads (hsup a ha) u u'
      (fun x hx => hu x (hA a ha hx))

/-! ## The consumers' `val` -/

/-- A label agrees, on the sites of `Q`, with the `0/1` label of its recorded set. -/
theorem lab_agree {e : CD.Key} (u : Config L) {K : Finset (Fin L)}
    (hK : ∀ x ∈ K, ((x : ℕ) : ℤ) ∈ QPT1Def.resBox e) :
    ∀ x ∈ K, u x = QPRLT1.labL (QPT1Price.labSet e u) x := by
  intro x hx
  unfold QPRLT1.labL
  split_ifs with hm
  · obtain ⟨-, y, hy, hy1⟩ := Finset.mem_filter.1 hm
    have : y = x := Fin.ext (by exact_mod_cast hy)
    exact this ▸ hy1
  · have h : u x ≠ 1 := fun h => hm (Finset.mem_filter.2 ⟨hK x hx, x, rfl, h⟩)
    have : (u x).val < 2 := (u x).isLt
    have h0 : (u x).val ≠ 1 := fun h' => h (Fin.ext h')
    exact Fin.ext (by simp; omega)

end QPEXB
