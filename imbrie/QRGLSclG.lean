import imbrie.QRGLScl
import imbrie.I1RLDefs
import imbrie.I1ZDefs

/-! # QRGLScl G-OF-REL: `SclRel` gives `SclG` (proof of `SclGOfRelStmt`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open PX I1ZDefs I1RLDefs

namespace QRGLScl.GAux
variable {L : ℕ}

theorem reindex_fields {R R' : I1ZDefs.Roster L} (ea : R.aIdx ≃ R'.aIdx) (eo : R.oIdx ≃ R'.oIdx)
    (ep : R.pIdx ≃ R'.pIdx) (eg : R.gIdx ≃ R'.gIdx) (h : I1QRel.reindex R ea eo ep eg = R') :
    R'.k = R.k ∧ ∃ hp : R'.part = R.part, (∀ c, R'.isPart c = R.isPart (Fin.cast (by rw [hp]) c)) ∧
      R'.plus = R.plus ∧ (∀ j, R'.akind (ea j) = R.akind j) ∧
      (∀ j, R'.part.phys (R'.abook (ea j)) = R.part.phys (R.abook j)) ∧
      (∀ i, (R'.ometa (eo i)).1 = (R.ometa i).1 ∧ (R'.ometa (eo i)).2.1 = (R.ometa i).2.1 ∧
        (R'.ometa (eo i)).2.2.1 = (R.ometa i).2.2.1 ∧
        R'.part.phys (R'.ometa (eo i)).2.2.2 = R.part.phys (R.ometa i).2.2.2) ∧
      (∀ q, (R'.pmeta (ep q)).1 = (R.pmeta q).1 ∧ (R'.pmeta (ep q)).2.1 = (R.pmeta q).2.1 ∧
        (R'.pmeta (ep q)).2.2.1 = (R.pmeta q).2.2.1 ∧
        R'.part.phys (R'.pmeta (ep q)).2.2.2.1 = R.part.phys (R.pmeta q).2.2.2.1 ∧
        R'.part.phys (R'.pmeta (ep q)).2.2.2.2 = R.part.phys (R.pmeta q).2.2.2.2) ∧
      (∀ r, R'.gmeta (eg r) = R.gmeta r) := by
  rcases R with ⟨k, part, isPart, plus, A, akind, abook, O, ometa, Q, pmeta, Npos, Nres, G, gmeta,
    orig⟩
  rcases R' with ⟨k', part', isPart', plus', A', akind', abook', O', ometa', Q', pmeta', Npos', Nres',
    G', gmeta', orig'⟩
  dsimp only at ea eo ep eg
  simp only [I1QRel.reindex, Roster.mk.injEq] at h
  obtain ⟨rfl, rfl, h3, rfl, -, h6, h7, -, h9, -, h11, rfl, rfl, -, h15, h16⟩ := h
  simp only [heq_eq_eq] at h3 h6 h7 h9 h11 h15 h16
  subst h3
  rw [← h6, ← h7, ← h9, ← h11, ← h15]
  refine ⟨rfl, rfl, fun c => rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x <;> simp

theorem cells_of_eq {K : Finset (Fin L)} {P1 P2 : Partition L} {f1 : Fin P1.n → Bool}
    {f2 : Fin P2.n → Bool} (hp : P2 = P1) (hf : ∀ c, f2 c = f1 (Fin.cast (by rw [hp]) c)) :
    CellsAgree K P1 f1 P2 f2 := by
  subst hp
  intro S _ b
  simp [hf]

end QRGLScl.GAux

namespace QRGLScl

theorem sclGOfRel : SclGOfRelStmt := by
  intro L t ht Y Y' ⟨e, hv⟩ hY
  obtain ⟨hk, hp, hpart, hplus, hkind, hbook, hom, hpm, hgm⟩ :=
    GAux.reindex_fields (R := rosterView Y) (R' := rosterView Y') e.ea e.eo e.ep e.eg e.view
  have hne : ∀ q, (Y'.ori (e.ep q)).I.Nonempty ↔ (Y.ori q).I.Nonempty := by
    intro q
    have := (e.orig_meta q).2.1
    show (Y'.geo.origin (Y'.orig (e.ep q))).I.Nonempty ↔ (Y.geo.origin (Y.orig q)).I.Nonempty
    rw [this]
  have hgI : ∀ o, (Y'.geo.origin (e.eg o)).I = (Y.geo.origin o).I := fun o =>
    congrArg (fun x => x.1) (hgm o)
  have hgn : ∀ o, (Y'.geo.origin (e.eg o)).n = (Y.geo.origin o).n := fun o =>
    congrArg (fun x => x.2.1) (hgm o)
  have hgl : ∀ o, Y'.geo.live (e.eg o) = Y.geo.live o := fun o =>
    congrArg (fun x => x.2.2) (hgm o)
  have hnonz : ∀ q, (Y'.st.pend.entry (e.ep q)).op ≠ 0 → (Y.ori q).I.Nonempty := by
    intro q h
    apply hY
    intro h0
    apply h
    rw [hv.pend q, h0, smul_zero]
  refine ⟨⟨⟨hk, GAux.cells_of_eq hp hpart, fun i _ => congrFun hplus i,
    Equiv.subtypeEquiv e.ea (fun j => ⟨fun _ => Finset.subset_univ _, fun _ => Finset.subset_univ _⟩),
    ?_, ?_,
    Equiv.subtypeEquiv e.eo (fun j => ⟨fun _ => Finset.subset_univ _, fun _ => Finset.subset_univ _⟩),
    ?_, ?_, ?_, ?_,
    Equiv.subtypeEquiv e.ep (fun q => ⟨fun h => ⟨Finset.subset_univ _, (hne q).2 h.2⟩,
      fun h => ⟨Finset.subset_univ _, (hne q).1 h.2⟩⟩),
    ?_, ?_, ?_, ?_, ?_,
    Equiv.subtypeEquiv e.eg (fun o => ⟨fun h => ⟨by rw [hgI]; exact h.1, by rw [hgI]; exact h.2⟩,
      fun h => ⟨by rw [← hgI]; exact h.1, by rw [← hgI]; exact h.2⟩⟩),
    ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro j; exact hkind j.1
  · intro j; exact hbook j.1
  · intro i; exact (hom i.1).1
  · intro i; exact (hom i.1).2.1
  · intro i; exact (hom i.1).2.2.1
  · intro i; exact (hom i.1).2.2.2
  · intro q; exact (hpm q.1).1
  · intro q; exact (hpm q.1).2.1
  · intro q; exact (hpm q.1).2.2.1
  · intro q; exact (hpm q.1).2.2.2.1
  · intro q; exact (hpm q.1).2.2.2.2
  · intro o; exact hgI o.1
  · intro o; exact hgn o.1
  · intro o; exact hgl o.1
  · intro q
    exact Subtype.ext (e.orig_meta q.1).1.symm
  · exact ⟨fun j => hv.atom j.1, fun i => hv.ord i.1, fun q => hv.pend q.1⟩
  · exact hY
  · intro q' h
    have h' := hnonz (e.ep.symm q')
    rw [Equiv.apply_symm_apply] at h'
    have := h' h
    have h2 := (hne (e.ep.symm q'))
    rw [Equiv.apply_symm_apply] at h2
    exact h2.2 this

end QRGLScl
