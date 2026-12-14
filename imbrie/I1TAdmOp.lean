import imbrie.I1TStep
import imbrie.I1OpStep
import imbrie.I1FTens

/-!
# I1TAdmOp: (BL), (BS) and the physical (G4) from (A2) and (G4) on the state (worker T5, A-2, part 2)

Sources: T3's (BL) `I1VFrame.BirthLoc`, (BS) `BirthSep` and its finding (`I1VCE`: without RS's (A2) and
(G4) they fail at an admissible history); `RSDefs` (`AsgAtom`, `AsgPend`, `birthOp`, `asgSites`);
T4's `I1UBirth.phys_loc`; T3's `I1VCompose.ctxSplit_free`. Log: `imbrie/I1T_log.md` §6.

**`OpH`**: the operator-side clauses of a clock, read on the state `Z` after the completed pass: (A0)
`C ⊆ B`; the supports (J0), (J2) of the bare and positive atoms (their bookings), (X2) of the tables
(their guards), (J2) of the pending records (their bases); (P2) the origins of the pending records are
nonempty; **(A2) in RS's form** (the guard contains the bookings of the assigned atoms); **(G4)** (the
base of an assigned pending record lies in `B`); finitely many nonzero assigned pending records.

* **`birthLoc_of`** ((BL) of T3) and **`birthSep_of`** ((BS) of T3) from `OpH`, the register clauses
  (`ClockH`), (X2) `TabCoh`, (F-c) and the new cell of each birth being its guard;
* **`pendLoc_of`**: (G4) with Lemma SUP (i) in PHYSICAL values (T4's `b7_pend` hypotheses) from (G4),
  (J2) and (F-a): the frame splits over the cells of the base (`frame_split`);
* `physLoc_of`: (J2) with (F-a) gives the physical locality of a record on its booking (`PassH.loc`).
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical

namespace I1TAdmOp

open MBL ImbrieModel PX PX.PW PX.RS I1OpStep I1TStep I1FTens

variable {L : ℕ}

/-- **The operator-side clauses of a clock** at the state `Z` after the completed pass. -/
structure OpH (W : I1WRun.WPar) (Z : GState L) (F : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv)) : Prop where
  /-- (A0) `C ⊆ B` -/
  CB : ∀ q ∈ bs, q.1.Sub q.2.1
  /-- (J0), (J2): a bare or positive atom acts on the cells of its booking -/
  suppA : ∀ j, ¬ (Z.st.atom j).IsTable →
    MFI.SupportedOn (Z.st.part.phys (Z.st.atom j).book) (Z.st.atom j).op
  /-- (X2): a table acts on the clip of its frozen guard -/
  suppT : ∀ j K ρ, (Z.st.atom j).kind = .table K ρ → ∀ Pc ∈ F.cores, clip L Pc.iv = K →
    MFI.SupportedOn (clip L Pc.guard) (Z.st.atom j).op
  /-- (J2): a pending record acts on the cells of its base -/
  suppP : ∀ q, MFI.SupportedOn (Z.st.part.phys (Z.st.pend.entry q).base) (Z.st.pend.entry q).op
  /-- (P2): the origin of a pending record is nonempty -/
  orig : ∀ q, (Z.ori q).I.Nonempty
  /-- (A2) in RS's form: the guard contains the bookings of the assigned atoms -/
  A2 : ∀ τ : TIx L bs, asgSites Z (tB τ) ⊆ clip L (I1VCompose.tS τ)
  /-- (G4): the base of an assigned pending record lies in `B` -/
  G4 : ∀ (τ : TIx L bs) (q : Z.st.pend.idx), AsgPend W.P Z (tC τ) q →
    Z.st.part.phys (Z.st.pend.entry q).base ⊆ clip L (tB τ)
  /-- finitely many nonzero assigned pending records -/
  pendFin : ∀ τ : TIx L bs, {q | AsgPend W.P Z (tC τ) q ∧ (Z.st.pend.entry q).op ≠ 0}.Finite

/-! ## The frame splits over a union of cells -/

/-- **The frame splits over the cells of a booking** (given (F-a)). -/
theorem frame_split (X : State L) (hA : I1VFrame.FA X) (bk : Finset (Fin X.part.n)) :
    ∃ W₁ W₂ : Op L, (X.S : Op L) = W₁ * W₂ ∧ I1UGate.IsU W₂ ∧ Loc (X.part.phys bk) W₁ ∧
      Loc (X.part.phys bk)ᶜ W₂ := by
  -- a register whose one core covers every site (so that `FBf` is vacuous)
  let Fall : PP.Reg := ⟨[], [⟨⟨0, L, by omega⟩, 0, ⟨0, L, by omega⟩⟩], [], []⟩
  have hB : I1VFrame.FBf X Fall := by
    intro c i hi
    exfalso
    refine hi ⟨⟨0, L, by omega⟩, 0, ⟨0, L, by omega⟩⟩ (List.mem_singleton_self _) ?_
    rw [mem_clip]
    have := i.isLt
    show (0 : ℤ) ≤ (i.val : ℤ) ∧ (i.val : ℤ) ≤ (L : ℤ)
    omega
  have hunion : ∀ c, X.part.cell c ⊆ X.part.phys bk ∨ Disjoint (X.part.cell c) (X.part.phys bk) := by
    intro c
    by_cases hc : c ∈ bk
    · left
      intro x hx
      exact Finset.mem_biUnion.mpr ⟨c, hc, hx⟩
    · right
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨c', hc', hx3⟩ := Finset.mem_biUnion.mp hx2
      have hne : c ≠ c' := fun e => hc (e ▸ hc')
      exact Finset.disjoint_left.mp (X.part.cell_disjoint hne) hx1 hx3
  obtain ⟨W₁, W₂, W₃, hV, -, hL₁, -, -, hL₂, hU₃, hL₃⟩ :=
    I1VCompose.ctxSplit_free X Fall hA hB (Bs := X.part.phys bk) (Ss := X.part.phys bk) hunion
      (fun i hi => absurd hi (by simp))
  refine ⟨W₁ * W₂, W₃, by rw [hV], hU₃, hL₁.mul (hL₂.mono Finset.sdiff_subset), hL₃⟩

/-- **(J2) with (F-a): a working-frame record on the cells of a booking is local there in physical
values.** -/
theorem physLoc_of (X : State L) (hA : I1VFrame.FA X) (bk : Finset (Fin X.part.n)) {R : Op L}
    (hR : Loc (X.part.phys bk) R) : Loc (X.part.phys bk) (I1OpPhys.phys X R) := by
  obtain ⟨W₁, W₂, hV, hU, h1, h2⟩ := frame_split X hA bk
  exact I1UBirth.phys_loc hR hV hU h1 h2

/-! ## Flips -/

theorem flips_add (A B : Op L) : BHFibers.flips (A + B) ⊆ BHFibers.flips A ∪ BHFibers.flips B := by
  intro i hi
  simp only [BHFibers.flips, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
  obtain ⟨x, y, hxy, hne⟩ := hi
  rw [Matrix.add_apply] at hxy
  by_cases hA : A x y = 0
  · rw [hA, zero_add] at hxy
    exact Or.inr ⟨x, y, hxy, hne⟩
  · exact Or.inl ⟨x, y, hA, hne⟩

theorem flips_sum {ι : Type*} (s : Finset ι) (f : ι → Op L) {X : Finset (Fin L)}
    (h : ∀ i ∈ s, BHFibers.flips (f i) ⊆ X) : BHFibers.flips (∑ i ∈ s, f i) ⊆ X := by
  induction s using Finset.induction_on with
  | empty =>
    intro i hi
    simp [BHFibers.flips] at hi
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (flips_add _ _).trans (Finset.union_subset (h a (Finset.mem_insert_self a s)) ?_)
    exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

theorem flips_diag {A : Op L} (h : A.IsDiag) : BHFibers.flips A = ∅ := by
  ext i
  simp only [BHFibers.flips, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false, not_exists, not_and]
  intro x y hxy hne
  exact hxy (h (fun e => hne (e ▸ rfl)))

theorem flips_loc {A : Op L} {X : Finset (Fin L)} (h : Loc X A) : BHFibers.flips A ⊆ X := by
  intro i hi
  simp only [BHFibers.flips, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  obtain ⟨x, y, hxy, hne⟩ := hi
  by_contra hiX
  exact hxy (h.entry_zero hiX hne)

/-! ## (BL), (BS), physical (G4) -/

section Clock
variable {W : I1WRun.WPar} {Z : GState L} {F : PP.Reg} {c : PP.StepCfg} {bs : List (PP.Iv × PP.Iv × PP.Iv)}

/-- The assigned pending records as a finite sum. -/
theorem tsum_asg (τ : TIx L bs)
    (hfin : {q | AsgPend W.P Z (tC τ) q ∧ (Z.st.pend.entry q).op ≠ 0}.Finite) :
    (∑' q, if AsgPend W.P Z (tC τ) q then (Z.st.pend.entry q).op else 0) =
      ∑ q ∈ hfin.toFinset, (Z.st.pend.entry q).op := by
  rw [tsum_eq_sum (s := hfin.toFinset)]
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [Set.Finite.mem_toFinset] at hq
    simp only [hq.1, ↓reduceIte]
  · intro q hq
    rw [Set.Finite.mem_toFinset] at hq
    by_cases ha : AsgPend W.P Z (tC τ) q
    · simp only [ha, ↓reduceIte]
      by_contra h0
      exact hq ⟨ha, h0⟩
    · simp only [ha, ↓reduceIte]

/-- A guard of a core whose table is assigned to a birth lies in the birth's guard. -/
theorem guard_sub_S (hR : ClockH F bs) (τ : TIx L bs) {j : Z.st.aIdx}
    {K : Finset (Fin L)} {ρ : ℝ} (hK : (Z.st.atom j).kind = .table K ρ) (ha : AsgAtom Z (tB τ) j)
    {Pc : PP.Core} (hPc : Pc ∈ F.cores) (hcl : clip L Pc.iv = K) :
    clip L Pc.guard ⊆ clip L (I1VCompose.tS τ) := by
  have hq : bs.get τ.1 ∈ bs := List.get_mem _ _
  rw [asgAtom_table hK, ← hcl] at ha
  have hm : Pc.iv.Meets (tB τ) := I1UBirth.meets_of_clip (Finset.not_disjoint_iff_nonempty_inter.mpr ha)
  have hg : Pc.guard.Meets (tB τ) :=
    PP.A2.meets_symm (I1UBirth.meets_mono (PP.A2.meets_symm hm) (hR.K3 Pc hPc))
  exact clip_mono (hR.gsub _ hq Pc hPc (I1UBirth.meets_mono hg (hR.BS _ hq)))

/-- **The birth matrix acts on the guard** (from (A2), (X2), (G4) and the supports). -/
theorem supp_birthOp (hR : ClockH F bs) (hT : I1TCover.TabCoh Z.st F) (hO : OpH W Z F bs) (τ : TIx L bs) :
    Loc (clip L (I1VCompose.tS τ)) (birthOp W.P Z (tC τ) (tB τ)) := by
  have hq : bs.get τ.1 ∈ bs := List.get_mem _ _
  unfold birthOp
  rw [tsum_asg τ (hO.pendFin τ)]
  refine (loc_sum _ _ fun j hj => ?_).add (loc_sum _ _ fun q hq' => ?_)
  · have ha : AsgAtom Z (tB τ) j := (Finset.mem_filter.mp hj).2
    by_cases ht : (Z.st.atom j).IsTable
    · obtain ⟨K, ρ, hK⟩ := ht
      obtain ⟨-, Pc, hPc, hcl⟩ := hT.reg j K ρ hK
      exact (hO.suppT j K ρ hK Pc hPc hcl).mono (guard_sub_S hR τ hK ha hPc hcl)
    · refine (hO.suppA j ht).mono (Finset.Subset.trans ?_ (hO.A2 τ))
      intro i hi
      unfold asgSites
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, ht⟩, hi⟩
  · rw [Set.Finite.mem_toFinset] at hq'
    exact (hO.suppP q).mono ((hO.G4 τ q hq'.1).trans (clip_mono (hR.BS _ hq)))

/-- **(BL) from (A2) and (G4)** (T3's `BirthLoc`). -/
theorem birthLoc_of (hR : ClockH F bs) (hT : I1TCover.TabCoh Z.st F) (hO : OpH W Z F bs)
    (hcell : ∀ τ : TIx L bs, (sPart L (cc (commitBs c F bs))).cell (sCell (cc (commitBs c F bs)) bs τ) =
      clip L (I1VCompose.tS τ)) :
    I1VFrame.BirthLoc W.P Z (cc (commitBs c F bs)) bs := by
  intro τ
  rw [hcell τ]
  exact ⟨clip_mono (hR.BS _ (List.get_mem _ _)), supp_birthOp hR hT hO τ⟩

/-- **(BS) from (A2), (G4), (P2), (X2) and (F-c)** (T3's `BirthSep`). -/
theorem birthSep_of (hR : ClockH F bs) (hT : I1TCover.TabCoh Z.st F) (hO : OpH W Z F bs)
    (hFC : I1VFrame.FC Z.st)
    (hcell : ∀ τ : TIx L bs, (sPart L (cc (commitBs c F bs))).cell (sCell (cc (commitBs c F bs)) bs τ) =
      clip L (I1VCompose.tS τ)) :
    I1VFrame.BirthSep W.P Z (cc (commitBs c F bs)) bs := by
  -- two births whose guards share a site are equal
  have hsame : ∀ τ τ' : TIx L bs, ∀ x, x ∈ clip L (I1VCompose.tS τ) →
      x ∈ clip L (I1VCompose.tS τ') → τ = τ' := by
    intro τ τ' x hx hx'
    by_contra hne
    exact Finset.disjoint_left.mp (disj_S hR hne) hx hx'
  refine ⟨fun τ τ' he => ?_, fun τ τ' j ha ha' => ?_, fun τ τ' q ha ha' => ?_, fun τ => ?_⟩
  · obtain ⟨x, hx⟩ := τ.2
    have h1 := hcell τ
    have h2 := hcell τ'
    rw [he] at h1
    have hxS : x ∈ clip L (I1VCompose.tS τ) := clip_mono (hR.BS _ (List.get_mem _ _)) hx
    rw [← h1, h2] at hxS
    exact hsame τ τ' x (clip_mono (hR.BS _ (List.get_mem _ _)) hx) hxS
  · by_cases ht : (Z.st.atom j).IsTable
    · obtain ⟨K, ρ, hK⟩ := ht
      obtain ⟨hne, Pc, hPc, hcl⟩ := hT.reg j K ρ hK
      obtain ⟨x, hx⟩ := hne
      have hxg : x ∈ clip L Pc.guard := clip_mono (hR.K3 Pc hPc) (hcl ▸ hx)
      exact hsame τ τ' x (guard_sub_S hR τ hK ha hPc hcl hxg)
        (guard_sub_S hR τ' hK ha' hPc hcl hxg)
    · obtain ⟨c0, hc0, x, hx⟩ := (I1UBirth.asgAtom_iff ht).mp ha
      have hxb : x ∈ Z.st.part.phys (Z.st.atom j).book :=
        Finset.mem_biUnion.mpr ⟨c0, hc0, (Finset.mem_inter.mp hx).1⟩
      have hA : ∀ τ'' : TIx L bs, AsgAtom Z (tB τ'') j → x ∈ clip L (I1VCompose.tS τ'') := by
        intro τ'' ha''
        refine hO.A2 τ'' ?_
        unfold asgSites
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'', ht⟩, hxb⟩
      exact hsame τ τ' x (hA τ ha) (hA τ' ha')
  · obtain ⟨x, hx⟩ := hO.orig q
    have hC : ∀ τ'' : TIx L bs, AsgPend W.P Z (tC τ'') q → x ∈ clip L (I1VCompose.tS τ'') := by
      intro τ'' ha''
      have hq := List.get_mem bs τ''.1
      exact clip_mono (I1VFrame.iv_sub_trans (hO.CB _ hq) (hR.BS _ hq)) (ha''.2.2 hx)
    exact hsame τ τ' x (hC τ ha) (hC τ' ha')
  · unfold birthOp
    rw [tsum_asg τ (hO.pendFin τ)]
    refine (flips_add _ _).trans (Finset.union_subset ?_ ?_)
    · refine flips_sum _ _ fun j _ => ?_
      rw [flips_diag (hFC j)]
      exact Finset.empty_subset _
    · refine flips_sum _ _ fun q hq => ?_
      rw [Set.Finite.mem_toFinset] at hq
      exact flips_loc ((hO.suppP q).mono (hO.G4 τ q hq.1))

/-- **(G4) with Lemma SUP (i) in physical values** (T4's `b7_pend` route): an assigned pending record
acts inside `B` in physical values. -/
theorem pendLoc_of (hO : OpH W Z F bs) (hFA : I1VFrame.FA Z.st) (τ : TIx L bs) (q : Z.st.pend.idx)
    (ha : AsgPend W.P Z (tC τ) q) :
    Loc (clip L (tB τ)) (I1OpPhys.phys Z.st (Z.st.pend.entry q).op) :=
  (physLoc_of Z.st hFA _ (hO.suppP q)).mono (hO.G4 τ q ha)

end Clock

end I1TAdmOp
