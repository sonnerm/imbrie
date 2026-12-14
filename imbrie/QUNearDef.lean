import imbrie.I1RPVal
import imbrie.QULocPass
import imbrie.QUP4Step
import imbrie.I1ZDefs
import imbrie.I1RLDefs
import imbrie.I1QNat
import imbrie.I1RPPass
import imbrie.I1OpStep

/-! # QUNearDef · the near-values correspondence of two states with the same syntax

Round of 2026-12-07 23:00, worker `QUNear` (`UP_BRIEF2.md`). Log: `QU_NEAR_log.md`.

**The correspondence.** `I1RLDefs.LocIso K Y Y'` is a correspondence of the names of two states inside
`K` (atoms, ordinary and pending records, origins) under which the metadata agree; `I1RPVal.ValAgree e`
says that corresponding operators are EQUAL (`QLRun.LocEq`). Here:

* `NearVal e sa ηa ηo ηp`: corresponding operators are NEAR, per item: an atom `x` moves by the shift
  `sa x` up to `ηa x` (the shift carries the exactly affine part of a field coordinate, `t · Z_d`), an
  ordinary record `i` by at most `ηo i`, a pending record `q` by at most `ηp q`.
  `nearVal_of_valAgree`, `valAgree_of_nearVal` (`NearVal` with all bounds `0` IS `ValAgree`),
  `NearVal.refl`, `NearVal.symm`, `NearVal.trans` (shifts and bounds add along the correspondence),
  `NearVal.mono`.
* At `K = univ` (the whole volume: `UL L`): **`D_sub_le`**: the reference moves by the sum of the atoms'
  shifts up to the sum of the atoms' bounds (`D_univ`).

**The same syntax through the completed pass** (the roster question). `passIsoU`, `locRel_wPassC`: two
states with the same names in the whole volume have, after the completed pass with ANY primitives (any
registers, any gates, any values), again the same names in the whole volume. The pass re-indexes its new
pending records on the value test `R_g ≠ 0` (`PX.FC.seeds`, `ZSeed`); the `R`-words and the (ZN) words
together are indexed by the selected records and the retained words, whatever the values
(`QULocNF.pendE`), so the correspondence of names survives although the index TYPES of the two outputs
differ. It is the composite of `QULocPass.passIso` (two primitives on one state, twice) and upstream's
`I1RPPass.passIso_near` at `K = K′ = univ`, where `PosClos` is void.

**One strong step of the run copy from the correspondence** (`QUO2aRun.stepDataT`).
* `eaU`, `epU`: the total equivalences of atoms and pending records at `K = univ`.
* `asgAtom_eaU`, `asgPend_epU`: the assignment predicates of the step read only metadata;
  **`asgA_eq`**, **`asgQ_eq`**: the two step data assign corresponding items to the same birth.
* `pendSum_eq`, `pendSum_sub_le`: the assigned pending sums.
* **`step_excess_near`**: `QUP4Step.step_excess_pair` with its syntax hypotheses (`eA`, `eT`, `hasg`,
  `hcn`, `hcore`, `hT`) DISCHARGED from a `LocIso univ` of the two intermediate states: at equal frozen
  rotations, the excess of the output reference is at most the sum of the atoms' excesses plus the
  motion of the assigned pending records, item by item.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QUNear

open MBL Matrix ImbrieModel PX PX.PW PX.RS I1ZDefs I1RLDefs I1QNat I1RPVal I1RPPass I1OpStep

variable {L : ℕ}

/-- The whole volume. -/
abbrev UL (L : ℕ) : Finset (Fin L) := Finset.univ

/-! ## 1. Near values along a correspondence of names -/

/-- **Values near along a correspondence of names**, per item: atoms up to a shift `sa`. -/
structure NearVal {K : Finset (Fin L)} {Y Y' : GState L} (e : LocIso K Y Y')
    (sa : ASub K Y → Op L) (ηa : ASub K Y → ℝ) (ηo : OSub K Y → ℝ) (ηp : PSub K Y → ℝ) : Prop where
  atom : ∀ x : ASub K Y, ‖(Y'.st.atom (e.ea x).1).op - (Y.st.atom x.1).op - sa x‖ ≤ ηa x
  ord : ∀ i : OSub K Y, ‖(Y'.st.ord.entry (e.eo i).1).op - (Y.st.ord.entry i.1).op‖ ≤ ηo i
  pend : ∀ q : PSub K Y, ‖(Y'.st.pend.entry (e.ep q).1).op - (Y.st.pend.entry q.1).op‖ ≤ ηp q

section Alg
variable {K : Finset (Fin L)} {Y Y' Y'' : GState L}

/-- Equal values are near values with all bounds zero. -/
theorem nearVal_of_valAgree {e : LocIso K Y Y'} (h : ValAgree e) :
    NearVal e (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) where
  atom := fun x => by rw [h.atom x, sub_self, sub_zero, norm_zero]
  ord := fun i => by rw [h.ord i, sub_self, norm_zero]
  pend := fun q => by rw [h.pend q, sub_self, norm_zero]

/-- Near values with all bounds zero are equal values: `NearVal` is the quantitative `ValAgree`. -/
theorem valAgree_of_nearVal {e : LocIso K Y Y'}
    (h : NearVal e (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)) : ValAgree e where
  atom := fun x => by
    have h1 := h.atom x
    rw [sub_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  ord := fun i => sub_eq_zero.1 (norm_le_zero_iff.1 (h.ord i))
  pend := fun q => sub_eq_zero.1 (norm_le_zero_iff.1 (h.pend q))

theorem NearVal.refl (K : Finset (Fin L)) (Y : GState L) :
    NearVal (LocIso.refl K Y) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
  nearVal_of_valAgree ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem NearVal.mono {e : LocIso K Y Y'} {sa : ASub K Y → Op L} {ηa ηa' : ASub K Y → ℝ}
    {ηo ηo' : OSub K Y → ℝ} {ηp ηp' : PSub K Y → ℝ} (h : NearVal e sa ηa ηo ηp)
    (ha : ∀ x, ηa x ≤ ηa' x) (ho : ∀ i, ηo i ≤ ηo' i) (hp : ∀ q, ηp q ≤ ηp' q) :
    NearVal e sa ηa' ηo' ηp' :=
  ⟨fun x => (h.atom x).trans (ha x), fun i => (h.ord i).trans (ho i),
    fun q => (h.pend q).trans (hp q)⟩

/-- **Triangle**: shifts and bounds add along the composed correspondence. -/
theorem NearVal.trans {e : LocIso K Y Y'} {e' : LocIso K Y' Y''} {sa : ASub K Y → Op L}
    {ηa : ASub K Y → ℝ} {ηo : OSub K Y → ℝ} {ηp : PSub K Y → ℝ} {sa' : ASub K Y' → Op L}
    {ηa' : ASub K Y' → ℝ} {ηo' : OSub K Y' → ℝ} {ηp' : PSub K Y' → ℝ}
    (h : NearVal e sa ηa ηo ηp) (h' : NearVal e' sa' ηa' ηo' ηp') :
    NearVal (e.trans e') (fun x => sa x + sa' (e.ea x)) (fun x => ηa x + ηa' (e.ea x))
      (fun i => ηo i + ηo' (e.eo i)) (fun q => ηp q + ηp' (e.ep q)) where
  atom := fun x => by
    have e3 : (Y''.st.atom (e'.ea (e.ea x)).1).op - (Y.st.atom x.1).op - (sa x + sa' (e.ea x)) =
        ((Y'.st.atom (e.ea x).1).op - (Y.st.atom x.1).op - sa x) +
          ((Y''.st.atom (e'.ea (e.ea x)).1).op - (Y'.st.atom (e.ea x).1).op - sa' (e.ea x)) := by
      abel
    show ‖(Y''.st.atom (e'.ea (e.ea x)).1).op - (Y.st.atom x.1).op - (sa x + sa' (e.ea x))‖ ≤ _
    rw [e3]
    exact (norm_add_le _ _).trans (add_le_add (h.atom x) (h'.atom (e.ea x)))
  ord := fun i => by
    have e3 : (Y''.st.ord.entry (e'.eo (e.eo i)).1).op - (Y.st.ord.entry i.1).op =
        ((Y'.st.ord.entry (e.eo i).1).op - (Y.st.ord.entry i.1).op) +
          ((Y''.st.ord.entry (e'.eo (e.eo i)).1).op - (Y'.st.ord.entry (e.eo i).1).op) := by
      abel
    show ‖(Y''.st.ord.entry (e'.eo (e.eo i)).1).op - (Y.st.ord.entry i.1).op‖ ≤ _
    rw [e3]
    exact (norm_add_le _ _).trans (add_le_add (h.ord i) (h'.ord (e.eo i)))
  pend := fun q => by
    have e3 : (Y''.st.pend.entry (e'.ep (e.ep q)).1).op - (Y.st.pend.entry q.1).op =
        ((Y'.st.pend.entry (e.ep q).1).op - (Y.st.pend.entry q.1).op) +
          ((Y''.st.pend.entry (e'.ep (e.ep q)).1).op - (Y'.st.pend.entry (e.ep q).1).op) := by
      abel
    show ‖(Y''.st.pend.entry (e'.ep (e.ep q)).1).op - (Y.st.pend.entry q.1).op‖ ≤ _
    rw [e3]
    exact (norm_add_le _ _).trans (add_le_add (h.pend q) (h'.pend (e.ep q)))

/-- **Symmetry**: the reverse correspondence, with the shift reversed. -/
theorem NearVal.symm {e : LocIso K Y Y'} {sa : ASub K Y → Op L} {ηa : ASub K Y → ℝ}
    {ηo : OSub K Y → ℝ} {ηp : PSub K Y → ℝ} (h : NearVal e sa ηa ηo ηp) :
    NearVal e.symm (fun x' => - sa (e.ea.symm x')) (fun x' => ηa (e.ea.symm x'))
      (fun i' => ηo (e.eo.symm i')) (fun q' => ηp (e.ep.symm q')) where
  atom := fun x' => by
    have h1 := h.atom (e.ea.symm x')
    rw [Equiv.apply_symm_apply] at h1
    have e3 : (Y.st.atom (e.ea.symm x').1).op - (Y'.st.atom x'.1).op - - sa (e.ea.symm x') =
        - ((Y'.st.atom x'.1).op - (Y.st.atom (e.ea.symm x').1).op - sa (e.ea.symm x')) := by
      abel
    show ‖(Y.st.atom (e.ea.symm x').1).op - (Y'.st.atom x'.1).op - - sa (e.ea.symm x')‖ ≤ _
    rw [e3, norm_neg]
    exact h1
  ord := fun i' => by
    have h1 := h.ord (e.eo.symm i')
    rw [Equiv.apply_symm_apply] at h1
    show ‖(Y.st.ord.entry (e.eo.symm i').1).op - (Y'.st.ord.entry i'.1).op‖ ≤ _
    rw [norm_sub_rev]
    exact h1
  pend := fun q' => by
    have h1 := h.pend (e.ep.symm q')
    rw [Equiv.apply_symm_apply] at h1
    show ‖(Y.st.pend.entry (e.ep.symm q').1).op - (Y'.st.pend.entry q'.1).op‖ ≤ _
    rw [norm_sub_rev]
    exact h1

end Alg

/-! ## 2. The reference at `K = univ` -/

/-- The reference as a sum over the atoms "inside the whole volume". -/
theorem D_univ (Y : GState L) : Y.st.D = ∑ x : ASub (UL L) Y, (Y.st.atom x.1).op := by
  unfold PX.State.D
  exact (Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun j => Finset.subset_univ (aSupp Y j))
    (fun x : ASub (UL L) Y => (Y.st.atom x.1).op) (fun j => (Y.st.atom j).op) fun _ => rfl).symm

/-- **The reference moves by the atoms' shifts up to the atoms' bounds.** -/
theorem D_sub_le {Y Y' : GState L} (e : LocIso (UL L) Y Y') {sa : ASub (UL L) Y → Op L}
    {ηa : ASub (UL L) Y → ℝ} {ηo : OSub (UL L) Y → ℝ} {ηp : PSub (UL L) Y → ℝ}
    (h : NearVal e sa ηa ηo ηp) :
    ‖Y'.st.D - Y.st.D - ∑ x : ASub (UL L) Y, sa x‖ ≤ ∑ x : ASub (UL L) Y, ηa x := by
  have hY' : Y'.st.D = ∑ x : ASub (UL L) Y, (Y'.st.atom (e.ea x).1).op := by
    rw [D_univ Y']
    exact (Fintype.sum_equiv e.ea (fun x : ASub (UL L) Y => (Y'.st.atom (e.ea x).1).op)
      (fun x' : ASub (UL L) Y' => (Y'.st.atom x'.1).op) fun _ => rfl).symm
  rw [hY', D_univ Y, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => h.atom x)

/-! ## 3. The same syntax through the completed pass -/

/-- At `K = K′ = univ` the reach hypothesis `PosClos` of the pass is void. -/
theorem nearOK_univ {P : Params} {Y : GState L} (hf : I1RPAcc.SelFin P Y) (hb : I1RPShell.Book Y)
    (hbb : ∀ q, (Y.st.pend.entry q).book ⊆ (Y.st.pend.entry q).base) :
    NearOK P (UL L) (UL L) Y :=
  ⟨hf, hb, fun _ _ _ => Finset.subset_univ _, hbb⟩

/-- The rule's-primitives passes of two states with the same names in the whole volume. -/
def passIsoRule {P P' : Params} {Y Y' : GState L} (hm : SameMeta P P')
    (hY : NearOK P (UL L) (UL L) Y) (hY' : NearOK P' (UL L) (UL L) Y') (e : LocIso (UL L) Y Y') :
    LocIso (UL L) (PX.FC.cpassC P Y (I1WPass.rulePrim P Y.st) (I1JPass.IsLongF P Y.st))
      (PX.FC.cpassC P' Y' (I1WPass.rulePrim P' Y'.st) (I1JPass.IsLongF P' Y'.st)) := by
  rw [PX.FC.cpassC_rulePrim, PX.FC.cpassC_rulePrim]
  exact passIso_near hm (Finset.Subset.refl _) hY hY' e

/-- **The completed pass keeps the same syntax, whatever the primitives and the values**: two states
with the same names in the whole volume have, after `PX.FC.cpassC` with any primitives `π`, `π'` and the
(f3) refusal, the same names in the whole volume. -/
def passIsoU {P P' : Params} {Y Y' : GState L} (hm : SameMeta P P')
    (hY : NearOK P (UL L) (UL L) Y) (hY' : NearOK P' (UL L) (UL L) Y') (e : LocIso (UL L) Y Y')
    (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st) :
    LocIso (UL L) (PX.FC.cpassC P Y π (I1JPass.IsLongF P Y.st))
      (PX.FC.cpassC P' Y' π' (I1JPass.IsLongF P' Y'.st)) :=
  ((QULocPass.passIso P Y (I1JPass.IsLongF P Y.st) π (I1WPass.rulePrim P Y.st) (UL L)).trans
    (passIsoRule hm hY hY' e)).trans
      (QULocPass.passIso P' Y' (I1JPass.IsLongF P' Y'.st) (I1WPass.rulePrim P' Y'.st) π' (UL L))

/-- **The completed pass of the run keeps the same syntax** (any registers, gates, split parameters). -/
theorem locRel_wPassC (par par' : I1FRun.Params) {W W' : I1WRun.WPar} {x x' : I1WRun.WSt L}
    (hm : SameMeta W.P W'.P) (hY : NearOK W.P (UL L) (UL L) x.Y)
    (hY' : NearOK W'.P (UL L) (UL L) x'.Y) (h : LocRel (UL L) x.Y x'.Y) :
    LocRel (UL L) (PX.FC.wPassC par W x) (PX.FC.wPassC par' W' x') :=
  h.elim fun e => ⟨passIsoU hm hY hY' e _ _⟩

/-! ## 4. One strong step of the run copy from the correspondence -/

section Step
variable {Z Z' : GState L}

/-- The atoms of two states with the same names in the whole volume. -/
def eaU (e : LocIso (UL L) Z Z') : Z.st.aIdx ≃ Z'.st.aIdx :=
  ((Equiv.subtypeUnivEquiv fun j => Finset.subset_univ (aSupp Z j)).symm.trans e.ea).trans
    (Equiv.subtypeUnivEquiv fun j => Finset.subset_univ (aSupp Z' j))

theorem eaU_apply (e : LocIso (UL L) Z Z') (j : Z.st.aIdx) :
    eaU e j = (e.ea ⟨j, Finset.subset_univ _⟩).1 := rfl

/-- The pending records, when every origin interval is nonempty ((P2), `PX.PW.P2.ival`). -/
def epU (e : LocIso (UL L) Z Z') (hne : ∀ q, (Z.ori q).I.Nonempty)
    (hne' : ∀ q, (Z'.ori q).I.Nonempty) : Z.st.pend.idx ≃ Z'.st.pend.idx :=
  ((Equiv.subtypeUnivEquiv
      fun q => (⟨Finset.subset_univ (pSupp Z q), hne q⟩ :
        pSupp Z q ⊆ UL L ∧ (Z.ori q).I.Nonempty)).symm.trans e.ep).trans
    (Equiv.subtypeUnivEquiv
      fun q => (⟨Finset.subset_univ (pSupp Z' q), hne' q⟩ :
        pSupp Z' q ⊆ UL L ∧ (Z'.ori q).I.Nonempty))

theorem epU_apply (e : LocIso (UL L) Z Z') (hne : ∀ q, (Z.ori q).I.Nonempty)
    (hne' : ∀ q, (Z'.ori q).I.Nonempty) (q : Z.st.pend.idx) :
    epU e hne hne' q = (e.ep ⟨q, Finset.subset_univ _, hne q⟩).1 := rfl

/-- What the assignment of an atom reads: its kind without the budget, and the sites of its booking. -/
def AsgK : AtomKind L → Finset (Fin L) → Finset (Fin L) → Prop
  | .table K _, _, S => (K ∩ S).Nonempty
  | .bare _, I, S => (I ∩ S).Nonempty
  | .pos _ _ _ _, I, S => (I ∩ S).Nonempty

theorem asgAtom_iff (Z : GState L) (B : PP.Iv) (j : Z.st.aIdx) :
    AsgAtom Z B j ↔
      AsgK (eraseρ (Z.st.atom j).kind) (Z.st.part.phys (Z.st.atom j).book) (clip L B) := by
  have hb : (∃ c ∈ (Z.st.atom j).book, (Z.st.part.cell c ∩ clip L B).Nonempty) ↔
      (Z.st.part.phys (Z.st.atom j).book ∩ clip L B).Nonempty := by
    constructor
    · rintro ⟨c, hc, s, hs⟩
      rw [Finset.mem_inter] at hs
      exact ⟨s, Finset.mem_inter.2 ⟨Finset.mem_biUnion.2 ⟨c, hc, hs.1⟩, hs.2⟩⟩
    · rintro ⟨s, hs⟩
      rw [Finset.mem_inter] at hs
      obtain ⟨c, hc, hsc⟩ := Finset.mem_biUnion.1 hs.1
      exact ⟨c, hc, s, Finset.mem_inter.2 ⟨hsc, hs.2⟩⟩
  unfold AsgAtom
  rcases hk : (Z.st.atom j).kind with src | ⟨p, x, α, I0⟩ | ⟨K, ρ⟩
  · exact hb
  · exact hb
  · exact Iff.rfl

/-- **The assignment of an atom to a birth reads only metadata.** -/
theorem asgAtom_eaU (e : LocIso (UL L) Z Z') (B : PP.Iv) (j : Z.st.aIdx) :
    AsgAtom Z' B (eaU e j) ↔ AsgAtom Z B j := by
  have h1 : eraseρ (Z'.st.atom (eaU e j)).kind = eraseρ (Z.st.atom j).kind :=
    e.ea_kind ⟨j, Finset.subset_univ _⟩
  have h2 : Z'.st.part.phys (Z'.st.atom (eaU e j)).book = Z.st.part.phys (Z.st.atom j).book :=
    e.ea_book ⟨j, Finset.subset_univ _⟩
  rw [asgAtom_iff, asgAtom_iff, h1, h2]

/-- **The assignment of a pending record to a birth reads only metadata** (grade, clock, the origin's
interval and liveness). -/
theorem asgPend_epU {P P' : Params} (hm : SameMeta P P') (e : LocIso (UL L) Z Z')
    (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty) (C : PP.Iv)
    (q : Z.st.pend.idx) :
    AsgPend P' Z' C (epU e hne hne' q) ↔ AsgPend P Z C q := by
  have hg : (Z'.st.pend.entry (epU e hne hne' q)).grade = (Z.st.pend.entry q).grade :=
    e.ep_grade ⟨q, Finset.subset_univ _, hne q⟩
  have ho : Z'.orig (epU e hne hne' q) =
      (e.eg (PSub.orig (⟨q, Finset.subset_univ _, hne q⟩ : PSub (UL L) Z))).1 := by
    rw [e.ep_orig]
    rfl
  have hl : Z'.geo.live (Z'.orig (epU e hne hne' q)) = Z.geo.live (Z.orig q) := by
    rw [ho]
    exact e.eg_live (PSub.orig (⟨q, Finset.subset_univ _, hne q⟩ : PSub (UL L) Z))
  have hI : (Z'.ori (epU e hne hne' q)).I = (Z.ori q).I := by
    show (Z'.geo.origin (Z'.orig (epU e hne hne' q))).I = _
    rw [ho]
    exact e.eg_I (PSub.orig (⟨q, Finset.subset_univ _, hne q⟩ : PSub (UL L) Z))
  unfold AsgPend
  rw [hg, hl, hI, e.k_eq, hm.b]

theorem choose_pred {α : Type} (p p' : α → Prop) (h : p' = p) {d' : Decidable (∃ a, p' a)}
    {d : Decidable (∃ a, p a)} :
    @dite (Option α) (∃ a, p' a) d' (fun h1 => some (Classical.choose h1)) (fun _ => none) =
      @dite (Option α) (∃ a, p a) d (fun h2 => some (Classical.choose h2)) (fun _ => none) := by
  subst h
  cases d' with
  | isTrue h1 =>
    cases d with
    | isTrue h2 => rfl
    | isFalse h2 => exact absurd h1 h2
  | isFalse h1 =>
    cases d with
    | isTrue h2 => exact absurd h2 h1
    | isFalse h2 => rfl

/-- `if_pos` for an arbitrary decidability instance (found by unification). -/
theorem ite_pos' {α : Type*} {c : Prop} {d : Decidable c} (h : c) {a b : α} :
    @ite α c d a b = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

/-- `if_neg` for an arbitrary decidability instance (found by unification). -/
theorem ite_neg' {α : Type*} {c : Prop} {d : Decidable c} (h : ¬ c) {a b : α} :
    @ite α c d a b = b := by
  cases d with
  | isTrue hc => exact absurd hc h
  | isFalse _ => rfl

variable {P P' : Params}

/-- **The two step data assign corresponding atoms to the same birth.** -/
theorem asgA_eq (e : LocIso (UL L) Z Z') (R' : PP.Reg) (bs : List QUO2aRun.Trip)
    (t t' : Fin bs.length → unitaryGroup (Config L) ℂ) (j : Z.st.aIdx) :
    (QUO2aRun.stepDataT P' Z' R' bs t').asgA (eaU e j) =
      (QUO2aRun.stepDataT P Z R' bs t).asgA j :=
  @choose_pred (TIx L bs) (fun τ : TIx L bs => AsgAtom Z (tB τ) j)
    (fun τ : TIx L bs => AsgAtom Z' (tB τ) (eaU e j))
    (funext fun τ => propext (asgAtom_eaU e (tB τ) j)) _ _

/-- **The two step data assign corresponding pending records to the same birth.** -/
theorem asgQ_eq (hm : SameMeta P P') (e : LocIso (UL L) Z Z') (hne : ∀ q, (Z.ori q).I.Nonempty)
    (hne' : ∀ q, (Z'.ori q).I.Nonempty) (R' : PP.Reg) (bs : List QUO2aRun.Trip)
    (t t' : Fin bs.length → unitaryGroup (Config L) ℂ) (q : Z.st.pend.idx) :
    (QUO2aRun.stepDataT P' Z' R' bs t').asgQ (epU e hne hne' q) =
      (QUO2aRun.stepDataT P Z R' bs t).asgQ q :=
  @choose_pred (TIx L bs) (fun τ : TIx L bs => AsgPend P Z (tC τ) q)
    (fun τ : TIx L bs => AsgPend P' Z' (tC τ) (epU e hne hne' q))
    (funext fun τ => propext (asgPend_epU hm e hne hne' (tC τ) q)) _ _

/-- The assigned pending sum of the second step, indexed by the records of the first. -/
theorem pendSum_eq (hm : SameMeta P P') (e : LocIso (UL L) Z Z') (hne : ∀ q, (Z.ori q).I.Nonempty)
    (hne' : ∀ q, (Z'.ori q).I.Nonempty) (R' : PP.Reg) (bs : List QUO2aRun.Trip)
    (t t' : Fin bs.length → unitaryGroup (Config L) ℂ) (τ : TIx L bs) :
    QUP4Step.pendSum (QUO2aRun.stepDataT P' Z' R' bs t') τ =
      ∑' q, if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ
        then (Z'.st.pend.entry (epU e hne hne' q)).op else 0 := by
  unfold QUP4Step.pendSum
  refine ((epU e hne hne').tsum_eq _).symm.trans (tsum_congr fun q => ?_)
  have h := asgQ_eq (P := P) (P' := P') hm e hne hne' R' bs t t' q
  by_cases hq : (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ
  · exact (ite_pos' (h.trans hq)).trans (ite_pos' hq).symm
  · exact (ite_neg' fun h' => hq (h.symm.trans h')).trans (ite_neg' hq).symm

/-- **The assigned pending sums move by the motion of the assigned records**, item by item (`S`: a
finite set containing the records assigned to `τ`). -/
theorem pendSum_sub_le (hm : SameMeta P P') (e : LocIso (UL L) Z Z')
    (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty) (R' : PP.Reg)
    (bs : List QUO2aRun.Trip) (t t' : Fin bs.length → unitaryGroup (Config L) ℂ) (τ : TIx L bs)
    (S : Finset Z.st.pend.idx)
    (hS : ∀ q, (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ → q ∈ S) :
    ‖QUP4Step.pendSum (QUO2aRun.stepDataT P' Z' R' bs t') τ -
        QUP4Step.pendSum (QUO2aRun.stepDataT P Z R' bs t) τ‖ ≤
      ∑ q ∈ S, ‖(Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op‖ := by
  have h1 : QUP4Step.pendSum (QUO2aRun.stepDataT P' Z' R' bs t') τ =
      ∑ q ∈ S, if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ
        then (Z'.st.pend.entry (epU e hne hne' q)).op else 0 := by
    rw [pendSum_eq hm e hne hne' R' bs t t' τ]
    exact tsum_eq_sum fun q hq => ite_neg' fun h => hq (hS q h)
  have h2 : QUP4Step.pendSum (QUO2aRun.stepDataT P Z R' bs t) τ =
      ∑ q ∈ S, if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ
        then (Z.st.pend.entry q).op else 0 := by
    have h0 : QUP4Step.pendSum (QUO2aRun.stepDataT P Z R' bs t) τ =
        ∑' q : Z.st.pend.idx, if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ
          then (Z.st.pend.entry q).op else 0 := by
      unfold QUP4Step.pendSum
      refine tsum_congr fun q => ?_
      by_cases hq : (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ
      · exact (ite_pos' hq).trans (ite_pos' hq).symm
      · exact (ite_neg' hq).trans (ite_neg' hq).symm
    rw [h0]
    exact tsum_eq_sum fun q hq => ite_neg' fun h => hq (hS q h)
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  by_cases hq : (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ
  · rw [ite_pos' hq, ite_pos' hq]
  · rw [ite_neg' hq, ite_neg' hq, sub_self, norm_zero]
    exact norm_nonneg _

/-- **One strong step at frozen frames, from the correspondence of the intermediate states.** The two
step data (`QUO2aRun.stepDataT`, the same births, register and rotations `t`) are taken at two states
with the same names in the whole volume; the syntax hypotheses of `QUP4Step.step_excess_pair` are
discharged. The excess of the output reference is at most the sum of the atoms' excesses plus the
motion of the assigned pending records. -/
theorem step_excess_near (hm : SameMeta P P') (e : LocIso (UL L) Z Z')
    (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty) (R' : PP.Reg)
    (bs : List QUO2aRun.Trip) (t : Fin bs.length → unitaryGroup (Config L) ℂ)
    (cn : TIx L bs → Bool) {d : Fin L}
    (hTZ : Commute (((QUO2aRun.stepDataT P Z R' bs t).Tall : unitaryGroup (Config L) ℂ) : Op L)
      (QUP4Mat.Zop d))
    (hQ : ∀ τ : TIx L bs, cn τ = true → d ∉ (QUO2aRun.stepDataT P Z R' bs t).tCore τ)
    (hH : ∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs t).tCore τ)
      ((QUO2aRun.stepDataT P Z R' bs t).Atab τ) c).IsHermitian)
    (hH' : ∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs t).tCore τ)
      ((QUO2aRun.stepDataT P' Z' R' bs t).Atab τ) c).IsHermitian)
    (S : TIx L bs → Finset Z.st.pend.idx)
    (hS : ∀ τ q, (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ → q ∈ S τ)
    (c : Z.st.aIdx → ℝ) :
    ‖(QUO2aRun.outStR (QUO2aRun.stepDataT P' Z' R' bs t) cn).D -
        (QUO2aRun.outStR (QUO2aRun.stepDataT P Z R' bs t) cn).D -
          ((∑ j, c j : ℝ) : ℂ) • QUP4Mat.Zop d‖ ≤
      ∑ j, ‖(Z'.st.atom (eaU e j)).op - (Z.st.atom j).op - (c j : ℂ) • QUP4Mat.Zop d‖ +
        ∑ τ : TIx L bs, ∑ q ∈ S τ,
          ‖(Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op‖ := by
  refine (QUP4Step.step_excess_pair (QUO2aRun.stepDataT P Z R' bs t)
    (QUO2aRun.stepDataT P' Z' R' bs t) cn cn (eaU e) (Equiv.refl _) (fun j => ?_) (fun _ => rfl)
    (fun _ => rfl) rfl hTZ hQ hH hH' c).trans ?_
  · refine (asgA_eq (P := P) (P' := P') e R' bs t t j).trans ?_
    cases (QUO2aRun.stepDataT P Z R' bs t).asgA j <;> rfl
  · refine add_le_add le_rfl (Finset.sum_le_sum fun τ _ => ?_)
    exact pendSum_sub_le hm e hne hne' R' bs t t τ (S τ) (hS τ)

end Step

end QUNear
