import imbrie.I1YDefs
import imbrie.I1ZPhys

/-! # I1YPhys · `startY` stands for the same operators as `SB.start` (stage Y-1)

Round `i1c`, worker Z2. Log `I1Y_log.md` §1. The transfer of `I1ZPhys` to the paper's roster.

* `injOrdY`, `injPosY`, `injPendY`: the kept records of `SB.start` (nonzero sectors) inject into the
  **live** names of `startY`: a nonzero sector is never on a dropped side (`I1YDefs.*_zero`, the
  contrapositive). Same operator, grade, anchor, booking (`injOrdY_entry`, `injPendY_entry`).
* Every live name outside the image has operator zero (`ordY_zero_or_inj`, …).
* **`samePhysicsY`**: reference `D`, the two ledger sums, frame `U`, gate product `S` of `startStY`
  are those of `SB.startSt`; so (J9) and absolute summability transfer (`replay_iffY`,
  `summable_ordY_iff`, `summable_pendY_iff`). -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace I1YPhys

open MBL ImbrieModel PX PX.SB I1ZPhys I1YDefs
open Birth.Stage (Numerics)

section Inj
variable (P : Params) (n : Numerics) (ω : Disorder) (o : ℤ) (L : ℕ)

/-! ## Ordinary records -/

theorem ordTermY_iso (i : (ordFam P n ω o L).idx)
    (h : I1ZDefs.KeepZ ((I1ZDefs.ordFamR (sOutY P n ω o L)).term ((ordIsoY P n ω o L).e i))) :
    ordTermY P n ω o L ⟨(ordIsoY P n ω o L).e i, h⟩ = (ordFam P n ω o L).term i := by
  simp [ordTermY]

/-- **The kept ordinary records of `SB.start` among the live names of `startY`.** -/
def injOrdY (i : OrdIdx P n ω o L) : OrdIdxY (sOutY P n ω o L) :=
  ⟨⟨(ordIsoY P n ω o L).e i.1, keepZ_of ((I1ZSkel.sk_eq_iff.mp ((ordIsoY P n ω o L).sk i.1)).2.1) i.2.2⟩,
    fun h => i.2.1 (by
      have := ordTermY_zero P n ω o L _ h
      rwa [ordTermY_iso] at this)⟩

theorem injOrdY_injective : Function.Injective (injOrdY P n ω o L) := by
  intro i j h
  apply Subtype.ext
  exact (ordIsoY P n ω o L).e.injective (congrArg (fun x => x.1.1) h)

theorem injOrdY_term (i : OrdIdx P n ω o L) :
    ordTermY P n ω o L (injOrdY P n ω o L i).1 = (ordFam P n ω o L).term i.1 :=
  ordTermY_iso P n ω o L i.1 _

/-- **Same operator, grade, anchor, booking.** -/
theorem injOrdY_entry (plus : Config L) (i : OrdIdx P n ω o L) :
    ((startStY P n ω o L plus).ord.entry (injOrdY P n ω o L i)).op =
        ((startSt P n ω o L plus).ord.entry i).op ∧
      ((startStY P n ω o L plus).ord.entry (injOrdY P n ω o L i)).grade =
        ((startSt P n ω o L plus).ord.entry i).grade ∧
      ((startStY P n ω o L plus).ord.entry (injOrdY P n ω o L i)).anchor =
        ((startSt P n ω o L plus).ord.entry i).anchor ∧
      ((startStY P n ω o L plus).ord.entry (injOrdY P n ω o L i)).book =
        ((startSt P n ω o L plus).ord.entry i).book := by
  have hs := I1ZSkel.sk_eq_iff.mp ((ordIsoY P n ω o L).sk i.1)
  refine ⟨?_, hs.1.symm, ?_, ?_⟩
  · show (ordTermY P n ω o L (injOrdY P n ω o L i).1).value = _
    rw [injOrdY_term]; rfl
  · exact (lo_eq_rlo i.2.2 (injOrdY P n ω o L i).1.2 hs.2.1).symm
  · show buf _ = buf _
    rw [hs.2.1]; rfl

/-- **Outside the image every live ordinary name is zero.** -/
theorem ordY_zero_or_inj (plus : Config L) (j : OrdIdxY (sOutY P n ω o L)) :
    ((startStY P n ω o L plus).ord.entry j).op = 0 ∨ ∃ i, injOrdY P n ω o L i = j := by
  by_cases h : (ordTermY P n ω o L j.1).value = 0
  · exact Or.inl h
  · refine Or.inr ⟨⟨(ordIsoY P n ω o L).e.symm j.1.1, h,
      anchor_of (I1ZSkel.sk_eq_iff.mp ((ordIsoY P n ω o L).sk_symm j.1.1)).2.1 j.1.2⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    show (ordIsoY P n ω o L).e ((ordIsoY P n ω o L).e.symm j.1.1) = j.1.1
    exact Equiv.apply_symm_apply _ _

/-! ## Positive atoms -/

/-- **The kept positive atoms of `SB.start` among the live atoms of `startY`.** -/
def injPosY (i : PosIdx P n ω o L) : PosIdxY (sOutY P n ω o L) :=
  ⟨⟨Fin.cast (outRelY P n ω o L).diag.length i.1,
    keepZ_of (I1ZSkel.sk_eq_iff.mp ((outRelY P n ω o L).diag.get i.1)).2.1 i.2.2⟩,
    fun h => i.2.1 (posTermY_zero P n ω o L ⟨Fin.cast (outRelY P n ω o L).diag.length i.1,
      keepZ_of (I1ZSkel.sk_eq_iff.mp ((outRelY P n ω o L).diag.get i.1)).2.1 i.2.2⟩ h)⟩

theorem injPosY_injective : Function.Injective (injPosY P n ω o L) := by
  intro i j h
  apply Subtype.ext
  have h1 := congrArg (fun x => x.1.1.val) h
  exact Fin.ext h1

theorem posY_zero_or_inj (plus : Config L) (j : PosIdxY (sOutY P n ω o L)) :
    ((startStY P n ω o L plus).atom (.inr j)).op = 0 ∨ ∃ i, injPosY P n ω o L i = j := by
  by_cases h : (posTermY P n ω o L j.1).value = 0
  · exact Or.inl h
  · refine Or.inr ⟨⟨Fin.cast (outRelY P n ω o L).diag.length.symm j.1.1, h,
      anchor_of (I1ZSkel.sk_eq_iff.mp (posTermY_sk P n ω o L j.1)).2.1 j.1.2⟩, ?_⟩
    rfl

/-! ## Pending records -/

theorem injPendY_term_aux (q : PendIdx P n ω o L) :
    ((origs P n ω o L).get q.1).fam.term
        (((origOLY P n ω o L).get q.1).e.symm (((origOLY P n ω o L).get q.1).e q.2.1)) =
      pendTerm P n ω o L q := by
  rw [Equiv.symm_apply_apply]
  rfl

/-- **The kept pending records of `SB.start` among the live names of `startY`.** -/
def injPendY (q : PendIdx P n ω o L) : PendIdxY (sOrigsY P n ω o L) :=
  ⟨⟨Fin.cast (origOLY P n ω o L).length q.1,
    ⟨((origOLY P n ω o L).get q.1).e q.2.1,
      keepZ_of (I1ZSkel.sk_eq_iff.mp ((origOLY P n ω o L).seed q.1)).2.1 q.2.2.2⟩⟩,
    fun h => q.2.2.1 (by
      have := pendTermY_zero P n ω o L _ h
      have e : pendTermY P n ω o L ⟨Fin.cast (origOLY P n ω o L).length q.1,
          ⟨((origOLY P n ω o L).get q.1).e q.2.1,
            keepZ_of (I1ZSkel.sk_eq_iff.mp ((origOLY P n ω o L).seed q.1)).2.1 q.2.2.2⟩⟩ =
          pendTerm P n ω o L q := injPendY_term_aux P n ω o L q
      rw [e] at this
      exact this)⟩

theorem injPendY_term (q : PendIdx P n ω o L) :
    pendTermY P n ω o L (injPendY P n ω o L q).1 = pendTerm P n ω o L q :=
  injPendY_term_aux P n ω o L q

theorem injPendY_injective : Function.Injective (injPendY P n ω o L) := by
  rintro ⟨r, i, hi⟩ ⟨r', i', hi'⟩ h
  have h0 := congrArg Subtype.val h
  have h1 : r = r' := Fin.ext (congrArg (fun x => x.1.val) h0)
  subst h1
  have h2 := (Sigma.ext_iff.mp h0).2
  have h3 : ((origOLY P n ω o L).get r).e i = ((origOLY P n ω o L).get r).e i' :=
    congrArg Subtype.val (eq_of_heq h2)
  have h4 := ((origOLY P n ω o L).get r).e.injective h3
  subst h4
  rfl

/-- **Same operator, grade, anchor, booking, extent.** -/
theorem injPendY_entry (plus : Config L) (q : PendIdx P n ω o L) :
    ((startStY P n ω o L plus).pend.entry (injPendY P n ω o L q)).op =
        ((startSt P n ω o L plus).pend.entry q).op ∧
      ((startStY P n ω o L plus).pend.entry (injPendY P n ω o L q)).grade =
        ((startSt P n ω o L plus).pend.entry q).grade ∧
      ((startStY P n ω o L plus).pend.entry (injPendY P n ω o L q)).anchor =
        ((startSt P n ω o L plus).pend.entry q).anchor ∧
      ((startStY P n ω o L plus).pend.entry (injPendY P n ω o L q)).book =
        ((startSt P n ω o L plus).pend.entry q).book ∧
      ((startStY P n ω o L plus).pend.entry (injPendY P n ω o L q)).base =
        ((startSt P n ω o L plus).pend.entry q).base := by
  have hs := I1ZSkel.sk_eq_iff.mp (pendTermY_sk P n ω o L (injPendY P n ω o L q).1)
  rw [injPendY_term] at hs
  have hseed := I1ZSkel.sk_eq_iff.mp ((origOLY P n ω o L).seed q.1)
  refine ⟨?_, hs.1.symm, ?_, ?_, ?_⟩
  · show (pendTermY P n ω o L (injPendY P n ω o L q).1).value = _
    rw [injPendY_term]; rfl
  · exact (lo_eq_rlo q.2.2.2 (injPendY P n ω o L q).1.2.2 hseed.2.1).symm
  · exact congrArg buf hs.2.1.symm
  · exact congrArg buf hs.2.1.symm

theorem pendY_zero_or_inj (plus : Config L) (j : PendIdxY (sOrigsY P n ω o L)) :
    ((startStY P n ω o L plus).pend.entry j).op = 0 ∨ ∃ q, injPendY P n ω o L q = j := by
  by_cases h : (pendTermY P n ω o L j.1).value = 0
  · exact Or.inl h
  · refine Or.inr ⟨⟨origIdxY P n ω o L j.1.1,
      ⟨((origOLY P n ω o L).get (origIdxY P n ω o L j.1.1)).e.symm j.1.2.1,
        h, anchor_of (I1ZSkel.sk_eq_iff.mp (seedY_sk P n ω o L j.1.1)).2.1 j.1.2.2⟩⟩, ?_⟩
    obtain ⟨⟨r, i, hi⟩, hl⟩ := j
    apply Subtype.ext
    exact Sigma.ext (by rfl) (heq_of_eq (Subtype.ext (Equiv.apply_symm_apply _ _)))

/-! ## The operators the state stands for -/

theorem ordY_tsum (plus : Config L) :
    ∑' j : OrdIdxY (sOutY P n ω o L), ((startStY P n ω o L plus).ord.entry j).op =
      ∑' i : OrdIdx P n ω o L, ((startSt P n ω o L plus).ord.entry i).op := by
  rw [← (injOrdY_injective P n ω o L).tsum_eq
    (f := fun j : OrdIdxY (sOutY P n ω o L) => ((startStY P n ω o L plus).ord.entry j).op)]
  · congr 1
    funext i
    exact (injOrdY_entry P n ω o L plus i).1
  · intro j hj
    rcases ordY_zero_or_inj P n ω o L plus j with h | h
    · exact absurd h hj
    · exact h

theorem pendY_tsum (plus : Config L) :
    ∑' j : PendIdxY (sOrigsY P n ω o L), ((startStY P n ω o L plus).pend.entry j).op =
      ∑' q : PendIdx P n ω o L, ((startSt P n ω o L plus).pend.entry q).op := by
  rw [← (injPendY_injective P n ω o L).tsum_eq
    (f := fun j : PendIdxY (sOrigsY P n ω o L) => ((startStY P n ω o L plus).pend.entry j).op)]
  · congr 1
    funext q
    exact (injPendY_entry P n ω o L plus q).1
  · intro j hj
    rcases pendY_zero_or_inj P n ω o L plus j with h | h
    · exact absurd h hj
    · exact h

theorem posY_sum (plus : Config L) :
    ∑ i : PosIdx P n ω o L, ((startSt P n ω o L plus).atom (.inr i)).op =
      ∑ j : PosIdxY (sOutY P n ω o L), ((startStY P n ω o L plus).atom (.inr j)).op := by
  apply Fintype.sum_of_injective (injPosY P n ω o L) (injPosY_injective P n ω o L)
  · intro j hj
    rcases posY_zero_or_inj P n ω o L plus j with h | h
    · exact h
    · exact absurd h hj
  · intro i
    rfl

theorem DY_eq (plus : Config L) : (startStY P n ω o L plus).D = (startSt P n ω o L plus).D := by
  show ∑ j : (Fin L ⊕ Fin (L + 1)) ⊕ PosIdxY (sOutY P n ω o L), (atomY P n ω o L j).op =
    ∑ j : (Fin L ⊕ Fin (L + 1)) ⊕ PosIdx P n ω o L, (atom P n ω o L j).op
  rw [Fintype.sum_sum_type
      (fun j : (Fin L ⊕ Fin (L + 1)) ⊕ PosIdxY (sOutY P n ω o L) => (atomY P n ω o L j).op),
    Fintype.sum_sum_type (fun j : (Fin L ⊕ Fin (L + 1)) ⊕ PosIdx P n ω o L => (atom P n ω o L j).op)]
  congr 1
  exact (posY_sum P n ω o L plus).symm

/-- **The same physics.** The reference, the two ledger sums, the frame `U` and the gate product `S`
of the start with the paper's roster are those of `SB.start`. -/
theorem samePhysicsY (plus : Config L) :
    (startStY P n ω o L plus).D = (startSt P n ω o L plus).D ∧
      ∑' j, ((startStY P n ω o L plus).ord.entry j).op =
        ∑' i, ((startSt P n ω o L plus).ord.entry i).op ∧
      ∑' j, ((startStY P n ω o L plus).pend.entry j).op =
        ∑' q, ((startSt P n ω o L plus).pend.entry q).op ∧
      (startStY P n ω o L plus).U = (startSt P n ω o L plus).U ∧
      (startStY P n ω o L plus).S = (startSt P n ω o L plus).S :=
  ⟨DY_eq P n ω o L plus, ordY_tsum P n ω o L plus, pendY_tsum P n ω o L plus, rfl, rfl⟩

/-- The replay identity (J9) of the two starts is the same statement. -/
theorem replay_iffY (plus : Config L) (H : Op L) :
    (startStY P n ω o L plus).work H = (startStY P n ω o L plus).D +
        ∑' i, ((startStY P n ω o L plus).ord.entry i).op +
        ∑' q, ((startStY P n ω o L plus).pend.entry q).op ↔
      (startSt P n ω o L plus).work H = (startSt P n ω o L plus).D +
        ∑' i, ((startSt P n ω o L plus).ord.entry i).op +
        ∑' q, ((startSt P n ω o L plus).pend.entry q).op := by
  obtain ⟨h1, h2, h3, -, -⟩ := samePhysicsY P n ω o L plus
  rw [h1, h2, h3]
  rfl

theorem summable_ordY_iff (plus : Config L) :
    Summable (fun j : OrdIdxY (sOutY P n ω o L) => ‖((startStY P n ω o L plus).ord.entry j).op‖) ↔
      Summable (fun i : OrdIdx P n ω o L => ‖((startSt P n ω o L plus).ord.entry i).op‖) := by
  have hz : ∀ j ∉ Set.range (injOrdY P n ω o L),
      ‖((startStY P n ω o L plus).ord.entry j).op‖ = 0 := by
    intro j hj
    rcases ordY_zero_or_inj P n ω o L plus j with h | h
    · rw [h, norm_zero]
    · exact absurd h hj
  have he : (fun i : OrdIdx P n ω o L =>
      ‖((startStY P n ω o L plus).ord.entry (injOrdY P n ω o L i)).op‖) =
      fun i => ‖((startSt P n ω o L plus).ord.entry i).op‖ := by
    funext i
    rw [(injOrdY_entry P n ω o L plus i).1]
  rw [← (injOrdY_injective P n ω o L).summable_iff hz]
  exact Iff.of_eq (congrArg Summable he)

theorem summable_pendY_iff (plus : Config L) :
    Summable (fun j : PendIdxY (sOrigsY P n ω o L) =>
        ‖((startStY P n ω o L plus).pend.entry j).op‖) ↔
      Summable (fun q : PendIdx P n ω o L => ‖((startSt P n ω o L plus).pend.entry q).op‖) := by
  have hz : ∀ j ∉ Set.range (injPendY P n ω o L),
      ‖((startStY P n ω o L plus).pend.entry j).op‖ = 0 := by
    intro j hj
    rcases pendY_zero_or_inj P n ω o L plus j with h | h
    · rw [h, norm_zero]
    · exact absurd h hj
  have he : (fun q : PendIdx P n ω o L =>
      ‖((startStY P n ω o L plus).pend.entry (injPendY P n ω o L q)).op‖) =
      fun q => ‖((startSt P n ω o L plus).pend.entry q).op‖ := by
    funext q
    rw [(injPendY_entry P n ω o L plus q).1]
  rw [← (injPendY_injective P n ω o L).summable_iff hz]
  exact Iff.of_eq (congrArg Summable he)

end Inj

end I1YPhys
