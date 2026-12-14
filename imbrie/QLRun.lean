import imbrie.QLPass
import imbrie.QLShell
import imbrie.I1RLDefs
import imbrie.I1RPVal

/-! # QLRun · Lemma RL clause (iv) local equality and pass value hypotheses (stage 5)

Round QA, wave 2, prover FL. Log `QL_FL_log.md` §5.

**Source.** `formal_run.md` §7.2 Lemma RL (l.865–871), clause (iv).

* `LocEq K Y Y′`: the same names **and values** inside `K` (`∃ e : LocIso K Y Y′, ValAgree e`); reflexive,
  symmetric (`LocEq.refl`, `LocEq.symm`).
* `ValSt P P′ K K′ Y Y′`: the value hypotheses of one pass that do not mention the correspondence (`ValIn`
  without `val`; `rq` for every correspondence), with `ValSt.valIn`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QLRun

open PX PX.PW I1RLDefs I1RPVal QLShell QLPass

variable {L : ℕ}

/-! ## The same names and values inside `K` -/

/-- **`Y` and `Y′` have the same names and the same values inside `K`.** -/
def LocEq (K : Finset (Fin L)) (Y Y' : GState L) : Prop := ∃ e : LocIso K Y Y', ValAgree e

theorem LocEq.refl (K : Finset (Fin L)) (Y : GState L) : LocEq K Y Y :=
  ⟨LocIso.refl K Y, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩

theorem valAgree_symm {K : Finset (Fin L)} {Y Y' : GState L} {e : LocIso K Y Y'} (hv : ValAgree e) :
    ValAgree e.symm where
  atom := fun x => by
    have h := hv.atom (e.ea.symm x); rw [Equiv.apply_symm_apply] at h; exact h.symm
  ord := fun i => by
    have h := hv.ord (e.eo.symm i); rw [Equiv.apply_symm_apply] at h; exact h.symm
  pend := fun q => by
    have h := hv.pend (e.ep.symm q); rw [Equiv.apply_symm_apply] at h; exact h.symm

theorem LocEq.symm {K : Finset (Fin L)} {Y Y' : GState L} (h : LocEq K Y Y') : LocEq K Y' Y :=
  h.elim fun e hv => ⟨e.symm, valAgree_symm hv⟩

/-! ## The value hypotheses of one clock -/

/-- **The value hypotheses of one pass on two states** (`ValIn` without the correspondence). -/
structure ValSt (P P' : Params) (K K' : Finset (Fin L)) (Y Y' : GState L) : Prop where
  sv : SameVal P P'
  osup : ∀ i, MFI.SupportedOn (Y.st.part.phys (Y.st.ord.entry i).book) (Y.st.ord.entry i).op
  asup : ∀ j, MFI.SupportedOn (Y.st.part.phys (Y.st.atom j).book) (Y.st.atom j).op
  asup' : ∀ j, MFI.SupportedOn (Y'.st.part.phys (Y'.st.atom j).book) (Y'.st.atom j).op
  clos : AllClos K K' Y
  clos' : AllClos K K' Y'
  rq : ∀ (e : LocIso K' Y Y') (g : OSub K' Y), Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K →
    P'.rq L Y'.st.part (Y'.st.ord.entry (e.eo g).1).book Y'.st.k =
      P.rq L Y.st.part (Y.st.ord.entry g.1).book Y.st.k

theorem ValSt.valIn {P P' : Params} {K K' : Finset (Fin L)} {Y Y' : GState L} (h : ValSt P P' K K' Y Y')
    (e : LocIso K' Y Y') (hv : ValAgree e) : ValIn P P' K e :=
  ⟨hv, h.sv, h.osup, h.asup, h.asup', h.clos, h.clos', h.rq e⟩

end QLRun
