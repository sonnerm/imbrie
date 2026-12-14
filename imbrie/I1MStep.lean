import imbrie.I1MPass
import imbrie.I1TStep
import imbrie.I1OpStep
import imbrie.I1VFrame

/-!
# I1MStep: the support invariant through a birth step of `𝔚` (worker T7, task M-1, part 3)

`I1OpStep.opStep` commits the births of a clock unconditionally (FR 3.2 (f2)): new partition, rotations
`T_B`, tables `T K_B T^*`, carried records `T F T^*` rebooked, released pending records. This file
proves that it keeps `I1MPass.SInv` and (X2), from T3's step conditions (BL) `I1VFrame.BirthLoc`, (BS)
`I1VFrame.BirthSep` (which T5 derives from (A2) and (G4): `I1TAdmOp.birthLoc_of`, `birthSep_of`),
the coarsening (S1), and W12 at the state after the pass.

* `conj_gates_supp`, **`conj_Tall_supp`**: conjugation by `T = ∏ T_{c′}` keeps the support of an operator
  on a union of new cells (each `T_{c′}` on its cell: T3's `T_supp`);
* `bare_commute_Tall` ((S4) for the bare atoms that no birth assigns), `commute_conj`;
* **`sinv_step`**: `SInv` after the step;
* `X2` ((X2), the clause `OpH.suppT`), **`x2_opStep`** (step, with T5's
  `ClockH`, `TabCoh` and the new cell of a birth being its guard).

Log: `imbrie/I1M_log.md`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1MStep

open MBL Matrix ImbrieModel PX PX.PW PX.RS I1OpStep I1MPass I1VFrame

variable {L : ℕ}

/-- Conjugation by a product of gates, each on a set inside `S` or off `S`, keeps the support `S`. -/
theorem conj_gates_supp (S : Finset (Fin L)) {F : Op L} (hF : MFI.SupportedOn S F) :
    ∀ xs : List (BHComponents.Component L), (∀ x ∈ xs, MFI.SupportedOn x.1 (x.2 : Op L)) →
      (∀ x ∈ xs, x.1 ⊆ S ∨ Disjoint x.1 S) →
      MFI.SupportedOn S ((BHComponents.gates xs : Op L) * F * star (BHComponents.gates xs : Op L))
  | [], _, _ => by
    simpa [BHComponents.gates] using hF
  | x :: xs, hs, hc => by
    have ih := conj_gates_supp S hF xs (fun y hy => hs y (List.mem_cons_of_mem _ hy))
      (fun y hy => hc y (List.mem_cons_of_mem _ hy))
    have eq : (BHComponents.gates (x :: xs) : Op L) =
        (x.2 : Op L) * (BHComponents.gates xs : Op L) := by
      simp [BHComponents.gates]
    have e2 : (BHComponents.gates (x :: xs) : Op L) * F * star (BHComponents.gates (x :: xs) : Op L) =
        (x.2 : Op L) * ((BHComponents.gates xs : Op L) * F * star (BHComponents.gates xs : Op L)) *
          star (x.2 : Op L) := by
      rw [eq, star_mul]
      simp only [Matrix.mul_assoc]
    rw [e2]
    have hx := hs x List.mem_cons_self
    rcases hc x List.mem_cons_self with hsub | hdis
    · exact IntervalAverage.SupportedOn.mul' (IntervalAverage.SupportedOn.mul' (hx.mono hsub) ih)
        (IntervalAverage.SupportedOn.star' (hx.mono hsub))
    · have hcomm := BoundedMBL.commute_supported_disjoint hx ih hdis
      rw [hcomm.eq, Matrix.mul_assoc, x.2.property.2, Matrix.mul_one]
      exact ih

theorem commute_star_unitary {d : Op L} (T : unitaryGroup (Config L) ℂ) (h : Commute d (T : Op L)) :
    Commute d (star (T : Op L)) := by
  have h1 : star (T : Op L) * (T : Op L) = 1 := T.2.1
  have h2 : (T : Op L) * star (T : Op L) = 1 := T.2.2
  show d * star (T : Op L) = star (T : Op L) * d
  calc d * star (T : Op L) = (star (T : Op L) * (T : Op L)) * d * star (T : Op L) := by
        rw [h1, Matrix.one_mul]
    _ = star (T : Op L) * (d * (T : Op L)) * star (T : Op L) := by
        rw [h.eq]
        simp only [Matrix.mul_assoc]
    _ = star (T : Op L) * d * ((T : Op L) * star (T : Op L)) := by simp only [Matrix.mul_assoc]
    _ = star (T : Op L) * d := by rw [h2, Matrix.mul_one]

theorem commute_conj {d F : Op L} (T : unitaryGroup (Config L) ℂ) (hT : Commute d (T : Op L))
    (hF : Commute d F) : Commute d ((T : Op L) * F * star (T : Op L)) :=
  (hT.mul_right hF).mul_right (commute_star_unitary T hT)

section Step
variable (P : PX.Params) (D : Diag L) (Z : GState L) (R' : PP.Reg)
  (bs : List (PP.Iv × PP.Iv × PP.Iv))

theorem conj_Tall_supp (hl : BirthLoc P Z R' bs) (K : Finset (Fin (sPart L R').n)) {F : Op L}
    (hF : MFI.SupportedOn ((sPart L R').phys K) F) :
    MFI.SupportedOn ((sPart L R').phys K)
      (((stepData P D Z R' bs).Tall : Op L) * F * star ((stepData P D Z R' bs).Tall : Op L)) := by
  unfold StrongData.Tall
  refine conj_gates_supp _ hF _ (fun x hx => ?_) (fun x hx => ?_)
  · obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hx
    exact T_supp P D Z R' bs hl c'
  · obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hx
    by_cases hc : c' ∈ K
    · exact Or.inl ((sPart L R').cell_subset_phys hc)
    · exact Or.inr (disj_cell_phys _ hc)

theorem not_asg_of_none {j : Z.st.aIdx} (h : (stepData P D Z R' bs).asgA j = none) :
    ¬ ∃ τ : TIx L bs, AsgAtom Z (tB τ) j := by
  intro hex
  change (if h : ∃ τ : TIx L bs, AsgAtom Z (tB τ) j then some (Classical.choose h) else none) = none at h
  simp [hex] at h

/-- An unassigned bare atom commutes with the rotation `T` of the step ((S4)). -/
theorem bare_commute_Tall (h : SInv Z.st) {j : Z.st.aIdx} (hj : (stepData P D Z R' bs).asgA j = none)
    {src : Fin L ⊕ Fin (L + 1)} (hk : (Z.st.atom j).kind = .bare src) :
    Commute (Z.st.atom j).op ((stepData P D Z R' bs).Tall : Op L) := by
  have hna := not_asg_of_none P D Z R' bs hj
  have hnt : ¬ (Z.st.atom j).IsTable := by
    rintro ⟨K, ρ, hK⟩
    rw [hk] at hK
    cases hK
  have hdis : ∀ τ : TIx L bs, Disjoint (bareSites src) (clip L (tB τ)) := fun τ =>
    Finset.disjoint_of_subset_left (h.bare j src hk).2
      (I1UBirth.disjoint_phys fun hc => hna ⟨τ, (I1UBirth.asgAtom_iff hnt).2 hc⟩)
  exact (I1VCompose.commute_Tall P D Z R' bs (h.diag j) (h.bare j src hk).1 hdis).symm

/-- **The birth step keeps the support invariant**, given T3's (BL), (BS), the coarsening, and W12. -/
theorem sinv_step (h : SInv Z.st) (hH : I1WHerm.HermSt Z.st) (hl : BirthLoc P Z R' bs)
    (hs : BirthSep P Z R' bs) (hco : I1VCompose.Coarsen Z R') :
    SInv (stepData P D Z R' bs).out.st := by
  have hsub : ∀ K : Finset (Fin Z.st.part.n),
      Z.st.part.phys K ⊆ (sPart L R').phys (Z.st.part.rebook (sPart L R') K) :=
    fun K => Z.st.part.phys_subset_rebook _ K
  have hT : ∀ (j : {j // (stepData P D Z R' bs).asgA j = none}) (src : Fin L ⊕ Fin (L + 1)),
      (Z.st.atom j.1).kind = .bare src →
      Commute (Z.st.atom j.1).op ((stepData P D Z R' bs).Tall : Op L) :=
    fun j src hk => bare_commute_Tall P D Z R' bs h j.2 hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | q)
    · exact ⟨conj_Tall_supp P D Z R' bs hl _ ((h.ord i).1.mono (hsub _)),
        Z.st.part.rebook_isBooking (h.ord i).2⟩
    · exact ⟨conj_Tall_supp P D Z R' bs hl _ ((h.pend q.1).1.mono (hsub _)),
        Z.st.part.rebook_isBooking (h.pend q.1).2⟩
  · intro q
    exact ⟨conj_Tall_supp P D Z R' bs hl _ ((h.pend q.1).1.mono (hsub _)),
      Z.st.part.rebook_isBooking (h.pend q.1).2⟩
  · rintro (j | τ) hp
    · exact ⟨(h.pos j.1 hp).1.mono (hsub _), Z.st.part.rebook_isBooking (h.pos j.1 hp).2⟩
    · obtain ⟨p, x, α, I0, hk⟩ := hp
      change AtomKind.table _ _ = AtomKind.pos p x α I0 at hk
      cases hk
  · rintro (j | τ) src hk
    · exact ⟨(h.bare j.1 src hk).1, (h.bare j.1 src hk).2.trans (hsub _)⟩
    · change AtomKind.table _ _ = AtomKind.bare src at hk
      cases hk
  · rintro (j | τ) ht
    · obtain ⟨c, hc⟩ := h.table j.1 ht
      obtain ⟨c', hc'⟩ := hco c
      exact ⟨c', hc.mono hc'⟩
    · have hA : MFI.SupportedOn ((sPart L R').phys {sCell R' bs τ}) ((stepData P D Z R' bs).Atab τ) := by
        rw [Partition.phys_singleton, Atab_eq P D Z R' bs hs τ]
        exact (hl τ).2
      have h1 := conj_Tall_supp P D Z R' bs hl {sCell R' bs τ} hA
      rw [Partition.phys_singleton] at h1
      exact ⟨sCell R' bs τ, h1⟩
  · rintro (j | τ) src i hk hout
    · rcases i with i | q
      · exact commute_conj _ (hT j src hk)
          (h.j5o j.1 src i hk fun hs => hout (hs.trans (hsub _)))
      · exact commute_conj _ (hT j src hk)
          (h.j5p j.1 src q.1 hk fun hs => hout (hs.trans (hsub _)))
    · change AtomKind.table _ _ = AtomKind.bare src at hk
      cases hk
  · rintro (j | τ) src q hk hout
    · exact commute_conj _ (hT j src hk)
        (h.j5p j.1 src q.1 hk fun hs => hout (hs.trans (hsub _)))
    · change AtomKind.table _ _ = AtomKind.bare src at hk
      cases hk
  · rintro (j | τ)
    · exact h.diag j.1
    · exact Ftab_isDiag P D Z R' bs hH hl hs τ

end Step


/-! ## (X2): a table acts on the frozen guard of its core -/

/-- **(X2) for `𝔚`** (the clause `OpH.suppT`): a table acts on the clip of the frozen guard of every
current core with its quantum interval. -/
def X2 (X : State L) (F : PP.Reg) : Prop :=
  ∀ j K ρ, (X.atom j).kind = .table K ρ → ∀ Pc ∈ F.cores, clip L Pc.iv = K →
    MFI.SupportedOn (clip L Pc.guard) (X.atom j).op

/-- **(X2) through the birth step**, given T5's register clauses `ClockH`, (X2) as `TabCoh`, (BL), (BS)
and the new cell of each birth being its guard. -/
theorem x2_opStep (P : PX.Params) (D : Diag L) (c : PP.StepCfg) (Z : GState L) (F : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (h : X2 Z.st F) (hT : I1TCover.TabCoh Z.st F)
    (hR : I1TStep.ClockH F bs) (hl : BirthLoc P Z (cc (commitBs c F bs)) bs)
    (hs : BirthSep P Z (cc (commitBs c F bs)) bs)
    (hcell : ∀ τ : TIx L bs, (sPart L (cc (commitBs c F bs))).cell (sCell (cc (commitBs c F bs)) bs τ) =
      clip L (I1VCompose.tS τ)) :
    X2 (opStep P D c Z F bs).1.st (opStep P D c Z F bs).2 := by
  show X2 (stepData P D Z (cc (commitBs c F bs)) bs).out.st (cc (commitBs c F bs))
  have hcores := I1TStepAux.commitBs_cores c bs F (I1TStep.bs_notSub hR)
  rintro (⟨j, hj⟩ | τ) K ρ hk Pc' hPc' hcl
  · have hK : (Z.st.atom j).kind = .table K ρ := hk
    have hPc'' : Pc' ∈ (commitBs c F bs).cores := hPc'
    rw [hcores] at hPc''
    rcases List.mem_append.mp hPc'' with h1 | h1
    · exact h j K ρ hK Pc' (List.mem_filter.mp h1).1 hcl
    · exfalso
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
      obtain ⟨hne, -⟩ := hT.reg j K ρ hK
      have hcl' : clip L (bs.get i).2.1 = K := hcl
      have hne' : (clip L (bs.get i).2.1).Nonempty := hcl' ▸ hne
      refine not_asg_of_none P D Z _ bs hj ⟨⟨i, hne'⟩, ?_⟩
      rw [I1TStep.asgAtom_table hK]
      show (K ∩ clip L (bs.get i).2.1).Nonempty
      rw [hcl', Finset.inter_self]
      exact hne
  · have hK : AtomKind.table (clip L (tB τ)) ((stepData P D Z (cc (commitBs c F bs)) bs).rho τ) =
        AtomKind.table K ρ := hk
    obtain ⟨e1, -⟩ := AtomKind.table.inj hK
    subst e1
    have hPc'' : Pc' ∈ (commitBs c F bs).cores := hPc'
    rw [hcores] at hPc''
    rcases List.mem_append.mp hPc'' with h1 | h1
    · exfalso
      obtain ⟨hPcF, hsurv⟩ := List.mem_filter.mp h1
      have hm : Pc'.iv.Meets (tB τ) := I1UBirth.meets_of_clip (by
        rw [Finset.not_disjoint_iff_nonempty_inter, hcl, Finset.inter_self]
        exact τ.2)
      have hsub : Pc'.iv.Sub (tB τ) := hR.absorb _ (List.get_mem _ _) Pc' hPcF
        (PP.A2.meets_symm (I1UBirth.meets_mono (PP.A2.meets_symm hm) (hR.K3 Pc' hPcF)))
      have := (List.all_eq_true.mp hsurv) _ (List.get_mem bs τ.1)
      rw [Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact this hsub
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
      have hcl' : clip L (bs.get i).2.1 = clip L (tB τ) := hcl
      have hne' : (clip L (bs.get i).2.1).Nonempty := hcl' ▸ τ.2
      have hτ : (⟨i, hne'⟩ : TIx L bs) = τ := I1TStep.tB_eq_of_clip hR hcl'
      subst hτ
      have hA : MFI.SupportedOn ((sPart L (cc (commitBs c F bs))).phys
          {sCell (cc (commitBs c F bs)) bs ⟨i, hne'⟩})
          ((stepData P D Z (cc (commitBs c F bs)) bs).Atab ⟨i, hne'⟩) := by
        rw [Partition.phys_singleton, Atab_eq P D Z _ bs hs ⟨i, hne'⟩]
        exact (hl ⟨i, hne'⟩).2
      have h2 := conj_Tall_supp P D Z _ bs hl _ hA
      rw [Partition.phys_singleton, hcell ⟨i, hne'⟩] at h2
      exact h2

end I1MStep
