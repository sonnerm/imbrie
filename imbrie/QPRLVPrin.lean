import imbrie.QPRLT1

/-! # QPRLVPrin · package RL2: booking-determined near-energy agreement

Round QA, package **RL2**; log `QP_RL2_log.md`.

The near energy of a record depends on it only through its booking (`enear_eq_of_book`), and
bookings with the same physical sites coincide (`book_eq_of_phys`), hence two records with the same
physical booking have the same near energy (`enear_eq_of_phys`) and the same local near-energy
difference `dL` (`dL_eq_of_phys`).

Unused `PrinLocT1`, `val'_of`, `rlT1Hyp'_of`, `RowLocT2`, `rlT2Hyp_of` were archived to
`imbrie_attic/_removed_decls/QPRLVPrin.lean`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX

namespace QPRLVPrin

/-! ## The near energy depends on a record only through its booking -/

theorem enear_eq_of_book {L : ℕ} (X : State L) {i i' : X.ord.idx}
    (h : (X.ord.entry i).book = (X.ord.entry i').book) (u : Config L) :
    PN.enear X i u = PN.enear X i' u := by
  unfold PN.enear PN.near
  rw [h]

/-- Bookings with the same sites are equal (cells are nonempty and disjoint). -/
theorem book_eq_of_phys {L : ℕ} (P : Partition L) {B B' : Finset (Fin P.n)}
    (h : P.phys B = P.phys B') : B = B' := by
  ext c
  obtain ⟨x, hx⟩ := P.cell_nonempty c
  have hc := P.cellOf_eq hx
  constructor
  · intro hB
    have : x ∈ P.phys B := (P.mem_phys).2 (hc ▸ hB)
    rw [h] at this
    exact hc ▸ (P.mem_phys).1 this
  · intro hB
    have : x ∈ P.phys B' := (P.mem_phys).2 (hc ▸ hB)
    rw [← h] at this
    exact hc ▸ (P.mem_phys).1 this

theorem enear_eq_of_phys {L : ℕ} (X : State L) {i i' : X.ord.idx}
    (h : X.part.phys (X.ord.entry i).book = X.part.phys (X.ord.entry i').book) (u : Config L) :
    PN.enear X i u = PN.enear X i' u :=
  enear_eq_of_book X (book_eq_of_phys X.part h) u

open QPRLT1

/-- **The corrected agreement (proved)**: two records of the local run with the same physical booking
have the same near-energy difference `dL`. -/
theorem dL_eq_of_phys {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}
    {r : QPT1Price.RowKey} {x : QPT1Price.coords e → ℝ}
    {i i' : (runL F par' γ L e r x (QPT1Price.jOf F.par e)).Y.st.ord.idx}
    (h : (runL F par' γ L e r x (QPT1Price.jOf F.par e)).Y.st.part.phys
        ((runL F par' γ L e r x (QPT1Price.jOf F.par e)).Y.st.ord.entry i).book =
      (runL F par' γ L e r x (QPT1Price.jOf F.par e)).Y.st.part.phys
        ((runL F par' γ L e r x (QPT1Price.jOf F.par e)).Y.st.ord.entry i').book) :
    dL F par' γ L e r x i = dL F par' γ L e r x i' := by
  unfold dL
  rw [enear_eq_of_phys _ h, enear_eq_of_phys _ h]

end QPRLVPrin
