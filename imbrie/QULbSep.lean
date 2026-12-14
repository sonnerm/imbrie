import imbrie.QPRLV2
import imbrie.QPRLCov
import imbrie.I1RLDefs
import imbrie.I1RLStepAux
import imbrie.I1RLStep
import imbrie.I1RPVal
import imbrie.QLPass
import imbrie.QLStep

/-! # QULbSep · the repaired guard separation `GuardSepR` and the near step from it (worker QULb)

Round of 2026-12-07 19:00, item 3 (root locality), row `QULb`; log `QU_LB_log.md`.

**Why a repair.** `QPRLV2.GuardSep.asg` asks, at EVERY birth `(C, B, S)` of the clock meeting `Λ`, that
the items assigned to it lie in `clip S`. On the local run of a row this fails at the births whose guard
reaches the collar site `lo e` (F0 of `QU_GSEP_log.md`: the local mask is hard at `lo e`, the local start
keeps a positive atom there booked on `{lo e − 1, lo e, lo e + 1}`; it is assigned to a birth with
`B.lo = lo e + 1`, whose guard, computed on the witness's state, starts at `lo e`). What the consumers of
`GuardSep` really read (log §1):

* the equal rotations and tables of `nearStep_of` are needed only at the births whose guard meets the
  filter box `W`; those guards lie in the value box `Kv` (`BoxOK.inV`);
* the split `T = N · M` (`QPRLCov.nearSplit_of_lists`) needs a far factor to commute with the near
  factors after it and the near factors to commute among themselves, NOT two far factors to commute;
* `perm_facs` needs only that the rotation of a birth whose guard misses `W` is supported off `W`;
* `atab_eq` needs the uniqueness of the assignment only at the near births;
* GLOC's `BirthLoc` (`QPLR.TwoRuns.birthLoc`) needs `AsgIn (clip S)` at births whose guard lies in `Km k`.

**`GuardSepR P Z bs x V`** (`V` = the value box of the step, `Km k` in the runs): `asg` only at births whose
guard lies inside `V`; `out`: at every birth, the assigned items lie in `clip S ∪ Vᶜ` (they may leave the
guard, but only outside the value box); `aop`, `pop`, `disj`, `cellInj` as in `GuardSep`.

Contents: §1 `GuardSepR`; §2 supports (`rot_supp_of`, `rot_supp_near`, `rot_supp_out`, `nearP_far`),
uniqueness of the assignment at a near birth (`atom_uniqueR`, `pend_uniqueR`, `atab_eqR`); §3 the factor
lists: `rot_commR`, **`facs_commR`** (a near factor commutes with every factor), `perm_facs_of`,
**`perm_facsR`**; §4 `NearFactorsR`, `prod_filter_splitR`, `nearSplit_of_listsR`, `NearStepR`,
`stepConj_of_nearStepR`; §5 **`nearStep_ofR`**, **`stepConj_ofR`**; §6 `StepSt2R`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULb

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.FH I1RLDefs I1RLStepAux I1RLStep I1RPVal QLPass QLStep
  QPRLCov QPRLV2

variable {L : ℕ}

theorem ivSub_trans {I J K : PP.Iv} (h1 : I.Sub J) (h2 : J.Sub K) : I.Sub K :=
  ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩

/-! ## 1. The repaired hypothesis -/

/-- **The geometry of the births of one clock, on one side, relative to the value box `V`.**
* `asg`: at a birth `(C, B, S)` (with `B` meeting `Λ`) whose guard lies INSIDE `V`, the assigned items lie
  in `clip S` (GLOC's `AsgIn`). Not vacuous: an atom assigned to such a birth and booked across its guard
  violates it.
* `out`: at EVERY birth, the assigned items lie in `clip S ∪ Vᶜ`. Not vacuous for `V ≠ ∅`: an assigned
  atom booked on a site of `V` outside the guard violates it. (At `V = ∅` it only asks the origin
  intervals of the assigned nonzero pending records to be nonempty; in the runs `V = Km k`, which
  `QPLR.GateRest`/`TestRest`/`PrinRest` force to hold the guards and the principal.)
* `aop`, `pop`, `disj`, `cellInj`: as `QPRLV2.GuardSep`.
F0 of `QU_GSEP_log.md` violates `GuardSep.asg` and NOT `GuardSepR` (`QULbF0`): the guard of the birth
there starts at the collar site `lo e ∉ Q ⊇ V`, so `asg` is not asked, and the local atom's booking
`{lo e − 1, lo e, lo e + 1}` lies in `clip S ∪ Vᶜ`. -/
structure GuardSepR (P : Params) (Z : GState L) (bs : List (PP.Iv × PP.Iv × PP.Iv)) (x : CC)
    (V : Finset (Fin L)) : Prop where
  asg : ∀ c ∈ bs, (clip L c.2.1).Nonempty → clip L c.2.2 ⊆ V →
    QPGLoc.AsgIn P (clip L c.2.2) Z c.1 c.2.1
  out : ∀ c ∈ bs, (clip L c.2.1).Nonempty → QPGLoc.AsgIn P (clip L c.2.2 ∪ Vᶜ) Z c.1 c.2.1
  aop : ∀ j, MFI.SupportedOn (aSupp Z j) (Z.st.atom j).op
  pop : ∀ q, MFI.SupportedOn (pSupp Z q) (Z.st.pend.entry q).op
  disj : ∀ τ τ' : OTIdx (L := L) bs, τ ≠ τ' →
    Disjoint (clip L (bs.get τ.1).2.2) (clip L (bs.get τ'.1).2.2)
  cellInj : Function.Injective (oCell (L := L) bs x)

/-! ## 2. Supports and the uniqueness of the assignment at a near birth -/

section Side
variable {P : Params} {D : RS.Diag L} {Z : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)} {x : CC}
  {V : Finset (Fin L)}

/-- The birth matrix is supported on any set holding the assigned items (`QPRLV2.birthOp_supp`, which
reads only `aop`, `pop`). -/
theorem birthOp_supp_of (aop : ∀ j, MFI.SupportedOn (aSupp Z j) (Z.st.atom j).op)
    (pop : ∀ q, MFI.SupportedOn (pSupp Z q) (Z.st.pend.entry q).op) {C B : PP.Iv}
    {G : Finset (Fin L)} (h : QPGLoc.AsgIn P G Z C B) : MFI.SupportedOn G (birthOp P Z C B) := by
  unfold birthOp
  refine supp_add' (supp_sum' _ fun j hj => supp_mono (aop j) (h.atom j (Finset.mem_filter.1 hj).2))
    (supp_tsum' fun q => ?_)
  split_ifs with hq
  · by_cases h0 : (Z.st.pend.entry q).op = 0
    · rw [h0]; exact supp_zero' _
    · exact supp_mono (pop q) (h.pend q hq h0).1
  · exact supp_zero' _

/-- The rotation of a birth is supported on any set `G ⊇ clip B` holding its assigned items. -/
theorem rot_supp_of (aop : ∀ j, MFI.SupportedOn (aSupp Z j) (Z.st.atom j).op)
    (pop : ∀ q, MFI.SupportedOn (pSupp Z q) (Z.st.pend.entry q).op) {c : PP.Iv × PP.Iv × PP.Iv}
    {G : Finset (Fin L)} (hBG : clip L c.2.1 ⊆ G) (h : QPGLoc.AsgIn P G Z c.1 c.2.1) :
    MFI.SupportedOn G (rotZ P D Z c : Op L) := by
  have hs := birthOp_supp_of aop pop h
  unfold rotZ oRot
  apply controlled_supported hBG
  intro e e' hee
  rw [slice_congr hs e e' hee]

/-- **A birth whose guard lies in `V`**: its rotation is supported on its guard. -/
theorem rot_supp_near (gs : GuardSepR P Z bs x V) {c : PP.Iv × PP.Iv × PP.Iv} (hc : c ∈ bs)
    (hB : (clip L c.2.1).Nonempty) (hBS : c.2.1.Sub c.2.2) (hSV : clip L c.2.2 ⊆ V) :
    MFI.SupportedOn (clip L c.2.2) (rotZ P D Z c : Op L) :=
  rot_supp_of gs.aop gs.pop (clip_mono hBS) (gs.asg c hc hB hSV)

/-- **Any birth**: its rotation is supported on `clip S ∪ Vᶜ`. -/
theorem rot_supp_out (gs : GuardSepR P Z bs x V) {c : PP.Iv × PP.Iv × PP.Iv} (hc : c ∈ bs)
    (hB : (clip L c.2.1).Nonempty) (hBS : c.2.1.Sub c.2.2) :
    MFI.SupportedOn (clip L c.2.2 ∪ Vᶜ) (rotZ P D Z c : Op L) :=
  rot_supp_of gs.aop gs.pop ((clip_mono hBS).trans Finset.subset_union_left) (gs.out c hc hB)

/-- **A birth whose guard misses `W ⊆ V` gives a factor supported off `W`.** -/
theorem nearP_far (gs : GuardSepR P Z bs x V) (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
    {W : Finset (Fin L)} (hWV : W ⊆ V) {c : PP.Iv × PP.Iv × PP.Iv} (hc : c ∈ bs)
    (hB : (clip L c.2.1).Nonempty) (hn : ¬ NearK W c) : nearP W (rotZ P D Z c) = false := by
  refine nearP_of_supp (rot_supp_out gs hc hB (ha0 c hc).2) ?_
  rw [Finset.disjoint_left]
  intro s hs hsW
  rcases Finset.mem_union.1 hs with h | h
  · exact hn ⟨s, Finset.mem_inter.2 ⟨h, hsW⟩⟩
  · exact (Finset.mem_compl.1 h) (hWV hsW)

/-- **An atom assigned to a near birth `τ` (assignment inside its guard) is assigned to no other
birth.** -/
theorem atom_uniqueR (gs : GuardSepR P Z bs x V) (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
    {j : Z.st.aIdx} {τ τ' : OTIdx (L := L) bs}
    (hτ : QPGLoc.AsgIn P (clip L (oS τ)) Z (oC τ) (oB τ))
    (h : AsgAtom Z (oB τ) j) (h' : AsgAtom Z (oB τ') j) : τ = τ' := by
  by_contra hne
  obtain ⟨s, hs⟩ := (asgAtom_iff Z _ j).1 h'
  have hs1 : s ∈ aSupp Z j := aset_sub Z j (Finset.mem_inter.1 hs).1
  have hsB : s ∈ clip L (oB τ') := (Finset.mem_inter.1 hs).2
  exact Finset.disjoint_left.1 (gs.disj τ τ' hne) (hτ.atom j h hs1)
    (clip_mono (ha0 _ (List.get_mem bs τ'.1)).2 hsB)

/-- **A nonzero pending record assigned to a near birth is assigned to no other birth.** -/
theorem pend_uniqueR (gs : GuardSepR P Z bs x V) (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
    {q : Z.st.pend.idx} {τ τ' : OTIdx (L := L) bs}
    (hτ : QPGLoc.AsgIn P (clip L (oS τ)) Z (oC τ) (oB τ)) (h0 : (Z.st.pend.entry q).op ≠ 0)
    (h : AsgPend P Z (oC τ) q) (h' : AsgPend P Z (oC τ') q) : τ = τ' := by
  by_contra hne
  obtain ⟨hin, s, hs⟩ := hτ.pend q h h0
  have m' := List.get_mem bs τ'.1
  exact Finset.disjoint_left.1 (gs.disj τ τ' hne) (hin (ori_sub_pSupp Z q hs))
    (clip_mono (ivSub_trans (ha0 _ m').1 (ha0 _ m').2) (h'.2.2 hs))

/-- **With the assignment of a near birth inside its guard, its table is its birth matrix**
(`QPRLV2.atab_eq` asks `GuardSep.asg` at every birth; one birth suffices). -/
theorem atab_eqR (gs : GuardSepR P Z bs x V) (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
    (R : PP.Reg) (τ : OTIdx (L := L) bs) (hτ : QPGLoc.AsgIn P (clip L (oS τ)) Z (oC τ) (oB τ)) :
    (opData P D Z bs x R).Atab τ = birthOp P Z (oC τ) (oB τ) := by
  have hA : ∀ j, (opData P D Z bs x R).asgA j = some τ ↔ AsgAtom Z (oB τ) j := by
    intro j
    show (if h : ∃ τ : OTIdx (L := L) bs, AsgAtom Z (oB τ) j then some (Classical.choose h) else none) =
      some τ ↔ _
    constructor
    · intro h1
      split_ifs at h1 with h
      rw [← Option.some_injective _ h1]
      exact Classical.choose_spec h
    · intro h1
      have hex : ∃ τ' : OTIdx (L := L) bs, AsgAtom Z (oB τ') j := ⟨τ, h1⟩
      simp only [hex, ↓reduceDIte]
      exact congrArg some (atom_uniqueR gs ha0 hτ h1
        (Classical.choose_spec (p := fun τ' : OTIdx (L := L) bs => AsgAtom Z (oB τ') j) ⟨τ, h1⟩)).symm
  have hQ : ∀ q, (Z.st.pend.entry q).op ≠ 0 →
      ((opData P D Z bs x R).asgQ q = some τ ↔ AsgPend P Z (oC τ) q) := by
    intro q h0
    show (if h : ∃ τ : OTIdx (L := L) bs, AsgPend P Z (oC τ) q then some (Classical.choose h) else none) =
      some τ ↔ _
    constructor
    · intro h1
      split_ifs at h1 with h
      rw [← Option.some_injective _ h1]
      exact Classical.choose_spec h
    · intro h1
      have hex : ∃ τ' : OTIdx (L := L) bs, AsgPend P Z (oC τ') q := ⟨τ, h1⟩
      simp only [hex, ↓reduceDIte]
      exact congrArg some (pend_uniqueR gs ha0 hτ h0 h1
        (Classical.choose_spec (p := fun τ' : OTIdx (L := L) bs => AsgPend P Z (oC τ') q) ⟨τ, h1⟩)).symm
  unfold StrongData.Atab birthOp
  congr 1
  · rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((hA j).1 h1) h2
    · exact absurd ((hA j).2 h2) h1
    · rfl
  · refine tsum_congr fun q => ?_
    by_cases h0 : (Z.st.pend.entry q).op = 0
    · split_ifs <;> first | rfl | exact h0 | exact h0.symm
    · split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((hQ q h0).1 h1) h2
      · exact absurd ((hQ q h0).2 h2) h1
      · rfl

/-! ## 3. The factor lists -/

theorem T_oCell_of (hinj : Function.Injective (oCell (L := L) bs x)) (R : PP.Reg)
    (τ : OTIdx (L := L) bs) : (opData P D Z bs x R).T (oCell bs x τ) = rotZ P D Z (bs.get τ.1) := by
  have hex : ∃ τ' : OTIdx (L := L) bs, oCell bs x τ' = oCell bs x τ := ⟨τ, rfl⟩
  show (if h : ∃ τ' : OTIdx (L := L) bs, oCell bs x τ' = oCell bs x τ then
    oRot P D Z (oC (Classical.choose h)) (oB (Classical.choose h)) else 1) = _
  simp only [hex, ↓reduceDIte]
  rw [hinj (Classical.choose_spec hex)]
  rfl

/-- **Near and far: two factors of distinct births commute when the first is near** (not supported off
`W`): its birth's guard meets `W`, hence lies in `V`, so its rotation lives on its guard, while the other
rotation lives on `clip S' ∪ Vᶜ`. -/
theorem rot_commR (gs : GuardSepR P Z bs x V) (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
    {W : Finset (Fin L)} (hWV : W ⊆ V) (hin : ∀ c ∈ bs, NearK W c → clip L c.2.2 ⊆ V)
    {τ τ' : OTIdx (L := L) bs} (hne : τ ≠ τ') (hn : nearP W (rotZ P D Z (bs.get τ.1)) = true) :
    Commute (rotZ P D Z (bs.get τ.1)) (rotZ P D Z (bs.get τ'.1)) := by
  have m := List.get_mem bs τ.1
  have m' := List.get_mem bs τ'.1
  have hN : NearK W (bs.get τ.1) := by
    by_contra h
    rw [nearP_far gs ha0 hWV m τ.2 h] at hn
    exact absurd hn (by simp)
  have hSV := hin _ m hN
  refine commute_of_coe (BoundedMBL.commute_supported_disjoint
    (rot_supp_near (D := D) gs m τ.2 (ha0 _ m).2 hSV) (rot_supp_out (D := D) gs m' τ'.2 (ha0 _ m').2) ?_)
  rw [Finset.disjoint_left]
  intro s hs hs'
  rcases Finset.mem_union.1 hs' with h | h
  · exact Finset.disjoint_left.1 (gs.disj τ τ' hne) hs h
  · exact (Finset.mem_compl.1 h) (hSV hs)

/-- **(a) repaired: a near factor of `T` commutes with every factor of `T`.** -/
theorem facs_commR (gs : GuardSepR P Z bs x V) (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
    {W : Finset (Fin L)} (hWV : W ⊆ V) (hin : ∀ c ∈ bs, NearK W c → clip L c.2.2 ⊆ V) (R : PP.Reg) :
    (facs (opData P D Z bs x R).toStrongData).Pairwise
      (fun u v => nearP W u = true ∨ nearP W v = true → Commute u v) := by
  rw [facs_eq, List.pairwise_ofFn]
  intro i j hij hnear
  rcases T_cases (P := P) (D := D) (Z := Z) R i with hi | ⟨τi, hτi, hi⟩
  · rw [hi]; exact Commute.one_left _
  rcases T_cases (P := P) (D := D) (Z := Z) R j with hj | ⟨τj, hτj, hj⟩
  · rw [hj]; exact Commute.one_right _
  rw [hi, hj] at hnear ⊢
  have hne : τi ≠ τj := by
    rintro rfl
    exact (ne_of_lt hij) (hτi.symm.trans hτj)
  rcases hnear with h | h
  · exact rot_commR gs ha0 hWV hin hne h
  · exact (rot_commR gs ha0 hWV hin (Ne.symm hne) h).symm

/-- **The near factors of `T`, as a multiset, are the near rotations of the births** (uses only
`cellInj`; `QPRLV2.mfilter_facs`). -/
theorem mfilter_facs_of (hinj : Function.Injective (oCell (L := L) bs x)) (R : PP.Reg)
    (W : Finset (Fin L)) :
    Multiset.filter (fun u => nearP W u = true) (↑(facs (opData P D Z bs x R).toStrongData)) =
      Multiset.filter (fun u => nearP W u = true)
        ((Finset.univ : Finset (OTIdx (L := L) bs)).val.map fun τ => rotZ P D Z (bs.get τ.1)) := by
  have hfin : (Finset.univ.filter fun c' => nearP W ((opData P D Z bs x R).T c') = true) =
      (Finset.univ.filter fun τ : OTIdx (L := L) bs => nearP W (rotZ P D Z (bs.get τ.1)) = true).map
        ⟨oCell bs x, hinj⟩ := by
    ext c'
    constructor
    · intro h
      have h' := (Finset.mem_filter.1 h).2
      rcases T_cases (D := D) R c' with h1 | ⟨τ, h2, h3⟩
      · rw [h1, nearP_one] at h'; exact absurd h' (by simp)
      · exact Finset.mem_map.2 ⟨τ, Finset.mem_filter.2 ⟨Finset.mem_univ _, h3 ▸ h'⟩, h2⟩
    · intro h
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_map.1 h
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      show nearP W ((opData P D Z bs x R).T (oCell bs x τ)) = true
      rw [T_oCell_of hinj]; exact (Finset.mem_filter.1 hτ).2
  rw [facs_eq, ← Fin.univ_val_map, Multiset.filter_map, Multiset.filter_map]
  have e1 : Multiset.filter ((fun u => nearP W u = true) ∘ (opData P D Z bs x R).T) Finset.univ.val =
      (Finset.univ.filter fun c' => nearP W ((opData P D Z bs x R).T c') = true).val := by
    rw [Finset.filter_val]; rfl
  have e2 : Multiset.filter ((fun u => nearP W u = true) ∘ fun τ : OTIdx (L := L) bs => rotZ P D Z (bs.get τ.1))
      Finset.univ.val =
      (Finset.univ.filter fun τ : OTIdx (L := L) bs => nearP W (rotZ P D Z (bs.get τ.1)) = true).val := by
    rw [Finset.filter_val]; rfl
  rw [e1, e2, hfin, Finset.map_val]
  exact (Multiset.map_map (opData P D Z bs x R).T (oCell bs x) _).trans
    (Multiset.map_congr rfl fun τ _ => T_oCell_of hinj R τ)

/-- **The near factors of `T` are the near rotations of the near births** (list order of `bs`), from
`cellInj` and any proof that the rotation of a birth whose guard misses `W` is not near. -/
theorem perm_facs_of (hinj : Function.Injective (oCell (L := L) bs x)) (R : PP.Reg) (W : Finset (Fin L))
    (hfar : ∀ c ∈ bs, (clip L c.2.1).Nonempty → ¬ NearK W c → nearP W (rotZ P D Z c) = false) :
    ((facs (opData P D Z bs x R).toStrongData).filter (nearP W)).Perm
      (((bs.filter fun c => decide ((clip L c.2.1).Nonempty ∧ NearK W c)).map (rotZ P D Z)).filter
        (nearP W)) := by
  rw [← Multiset.coe_eq_coe]
  have h1 := mfilter_facs_of (P := P) (D := D) (Z := Z) hinj R W
  rw [Multiset.filter_coe] at h1
  simp only [Bool.decide_eq_true] at h1
  have h2 := map_sub_univ bs (fun c => (clip L c.2.1).Nonempty) (rotZ P D Z)
  have h2' : ((Finset.univ : Finset (OTIdx (L := L) bs)).val.map fun τ => rotZ P D Z (bs.get τ.1)) =
      ↑((bs.filter fun c => decide ((clip L c.2.1).Nonempty)).map (rotZ P D Z)) := by
    convert h2
  rw [h1, h2']
  rw [Multiset.filter_coe]
  simp only [Bool.decide_eq_true]
  rw [Multiset.coe_eq_coe, List.filter_map, List.filter_map, List.filter_filter, List.filter_filter]
  apply List.Perm.of_eq
  congr 1
  apply List.filter_congr
  intro c hc
  by_cases hn : NearK W c
  · simp [hn]
  · by_cases hB : (clip L c.2.1).Nonempty
    · have := hfar c hc hB hn
      simp [Function.comp, this]
    · simp [hB]

/-- **`perm_facs` from `GuardSepR`** (`W ⊆ V`). -/
theorem perm_facsR (gs : GuardSepR P Z bs x V) (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
    (R : PP.Reg) {W : Finset (Fin L)} (hWV : W ⊆ V) :
    ((facs (opData P D Z bs x R).toStrongData).filter (nearP W)).Perm
      (((bs.filter fun c => decide ((clip L c.2.1).Nonempty ∧ NearK W c)).map (rotZ P D Z)).filter
        (nearP W)) :=
  perm_facs_of gs.cellInj R W fun _ hc hB hn => nearP_far gs ha0 hWV hc hB hn

end Side

/-! ## 4. Splitting the product when only near factors commute with everything -/

/-- `prod_filter_split` (QPRLCov) with commutation asked only where a `p`-factor is involved. -/
theorem prod_filter_splitR {G : Type*} [Monoid G] (p : G → Bool) :
    ∀ l : List G, l.Pairwise (fun u v => p u = true ∨ p v = true → Commute u v) →
      l.prod = (l.filter p).prod * (l.filter (fun g => !p g)).prod
  | [], _ => by simp
  | a :: t, hl => by
    rw [List.pairwise_cons] at hl
    have ih := prod_filter_splitR p t hl.2
    by_cases hp : p a = true
    · simp only [List.prod_cons, List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        ih, mul_assoc]
    · have hc : Commute a (t.filter p).prod :=
        Commute.list_prod_right _ _ fun y hy =>
          hl.1 y (List.mem_of_mem_filter hy) (Or.inr (List.of_mem_filter hy))
      have hp' : p a = false := by simpa using hp
      simp only [List.prod_cons, List.filter_cons, hp', Bool.not_false, ↓reduceIte, Bool.false_eq_true, ih,
        ← mul_assoc, hc.eq]

/-- `QPRLCov.nearSplit_of_lists` with commutation asked only where a near factor is involved. -/
theorem nearSplit_of_listsR (Kp : Finset (Fin L)) (l l' : List (unitaryGroup (Config L) ℂ))
    (hl : l.Pairwise (fun u v => nearP Kp u = true ∨ nearP Kp v = true → Commute u v))
    (hl' : l'.Pairwise (fun u v => nearP Kp u = true ∨ nearP Kp v = true → Commute u v))
    (hperm : (l.filter (nearP Kp)).Perm (l'.filter (nearP Kp))) :
    NearSplit Kp l.prod l'.prod := by
  have far : ∀ m : List (unitaryGroup (Config L) ℂ),
      MFI.SupportedOn Kpᶜ ((m.filter (fun g => !nearP Kp g)).prod : Op L) := by
    intro m
    have h := ARFarTail.product_supported Kpᶜ (m.filter (fun g => !nearP Kp g)) (by
      intro V hV
      have := (List.mem_filter.1 hV).2
      simpa [nearP] using this)
    simpa [ARFarTail.product, List.prod_eq_foldr] using h
  have hc : (l.filter (nearP Kp)).Pairwise Commute :=
    (hl.filter _).imp_of_mem fun ha _ h => h (Or.inl (List.of_mem_filter ha))
  refine ⟨(l.filter (nearP Kp)).prod, (l.filter (fun g => !nearP Kp g)).prod,
    (l'.filter (fun g => !nearP Kp g)).prod, prod_filter_splitR _ l hl, ?_, far l, far l'⟩
  rw [prod_filter_splitR (nearP Kp) l' hl', hperm.prod_eq' hc]

/-- **`QPRLCov.NearFactors` with commutation asked only where a near factor is involved.** -/
structure NearFactorsR (Kp : Finset (Fin L)) {I I' : Inter L} (s : StrongData I) (s' : StrongData I') :
    Prop where
  comm : (facs s).Pairwise (fun u v => nearP Kp u = true ∨ nearP Kp v = true → Commute u v)
  comm' : (facs s').Pairwise (fun u v => nearP Kp u = true ∨ nearP Kp v = true → Commute u v)
  perm : ((facs s).filter (nearP Kp)).Perm ((facs s').filter (nearP Kp))

theorem nearSplit_of_factorsR {Kp : Finset (Fin L)} {I I' : Inter L} {s : StrongData I}
    {s' : StrongData I'} (h : NearFactorsR Kp s s') : NearSplit Kp s.Tall s'.Tall := by
  rw [Tall_eq_prod, Tall_eq_prod]
  exact nearSplit_of_listsR Kp _ _ h.comm h.comm' h.perm

section Step
variable {P P' : Params} {D D' : RS.Diag L} {Z Z' : GState L}
  {bs bs' : List (PP.Iv × PP.Iv × PP.Iv)} {x x' : CC} {K : Finset (Fin L)}

/-- **`QPRLCov.NearStep` with `NearFactorsR`.** -/
structure NearStepR (hy : Hyp P P' Z Z' bs bs' x x' K) (R R' : PP.Reg) (Kp : Finset (Fin L)) : Prop where
  sub : K ⊆ Kp
  fac : NearFactorsR Kp (opData P D Z bs x R).toStrongData (opData P' D' Z' bs' x' R').toStrongData
  atab : ∀ (τ : OTIdx (L := L) bs) (hj : (oPart (L := L) x).phys {oCell bs x τ} ∪ clip L (oB τ) ⊆ K),
    (opData P' D' Z' bs' x' R').Atab (tabE hy ⟨τ, hj⟩).1 = (opData P D Z bs x R).Atab τ
  atab_supp : ∀ (τ : OTIdx (L := L) bs) (_hj : (oPart (L := L) x).phys {oCell bs x τ} ∪ clip L (oB τ) ⊆ K),
    MFI.SupportedOn Kp ((opData P D Z bs x R).Atab τ)

/-- **`StepConj` from `NearStepR`** (`QPRLCov.stepConj_of_nearStep`). -/
theorem stepConj_of_nearStepR {R R' : PP.Reg} {hy : Hyp P P' Z Z' bs bs' x x' K} {Kp : Finset (Fin L)}
    (h : NearStepR (D := D) (D' := D') hy R R' Kp) : StepConj (D := D) (D' := D') hy R R' := by
  have hs := nearSplit_of_factorsR h.fac
  refine ⟨fun F hF => conj_of_nearSplit hs (supp_mono hF h.sub), fun τ hj => ?_⟩
  show ((opData P' D' Z' bs' x' R').Tall : Op L) * (opData P' D' Z' bs' x' R').Atab (tabE hy ⟨τ, hj⟩).1 *
      star ((opData P' D' Z' bs' x' R').Tall : Op L) =
    ((opData P D Z bs x R).Tall : Op L) * (opData P D Z bs x R).Atab τ *
      star ((opData P D Z bs x R).Tall : Op L)
  rw [h.atab τ hj]
  exact conj_of_nearSplit hs (h.atab_supp τ hj)

end Step

/-! ## 5. The near case of the step from `GuardSepR` -/

section Main
variable {P P' : Params} {D : RS.Diag L} {Z Z' : GState L}
  {bs bs' : List (PP.Iv × PP.Iv × PP.Iv)} {x x' : CC} {K W Kv : Finset (Fin L)}

/-- On the second side, the guards meeting `W` lie in `Kv` too (same births near `Kv`). -/
theorem inV_of_near
    (hnv : bs.filter (fun c => decide (NearK Kv c)) = bs'.filter (fun c => decide (NearK Kv c)))
    (hb : BoxOK bs K W Kv) : ∀ c ∈ bs', NearK W c → clip L c.2.2 ⊆ Kv := by
  intro c hc hn
  have hnK : NearK Kv c := nearK_mono hb.wv hn
  have h1 : c ∈ bs'.filter (fun c => decide (NearK Kv c)) := List.mem_filter.2 ⟨hc, by simpa using hnK⟩
  rw [← hnv] at h1
  exact hb.inV c (List.mem_filter.1 h1).1 hn

/-- **`NearStepR` for the actual step with one oracle**, on the filter box `W`, from `GuardSepR` at the
value box `Kv` on both sides (`QPRLV2.nearStep_of` with `GuardSep` replaced by `GuardSepR`). -/
theorem nearStep_ofR (R R' : PP.Reg) (hy : Hyp P P' Z Z' bs bs' x x' K)
    (hnv : bs.filter (fun c => decide (NearK Kv c)) = bs'.filter (fun c => decide (NearK Kv c)))
    (ev : LocIso Kv Z Z') (hv : ValAgree ev) (gs : GuardSepR P Z bs x Kv)
    (gs' : GuardSepR P' Z' bs' x' Kv) (hb : BoxOK bs K W Kv) :
    NearStepR (D := D) (D' := D) hy R R' W := by
  have hbq : P'.b Z'.st.k = P.b Z.st.k := QPGLoc.b_eq_of hy.ha ev.k_eq
  have hin' : ∀ c ∈ bs', NearK W c → clip L c.2.2 ⊆ Kv := inV_of_near hnv hb
  have hq : (bs.filter fun c => decide ((clip L c.2.1).Nonempty ∧ NearK W c)) =
      bs'.filter fun c => decide ((clip L c.2.1).Nonempty ∧ NearK W c) :=
    by
      convert (filter_of_near hnv (fun c => (clip L c.2.1).Nonempty ∧ NearK W c)
        (fun c _ h => nearK_mono hb.wv h.2) (fun c _ h => nearK_mono hb.wv h.2))
  have hrot : (bs.filter fun c => decide ((clip L c.2.1).Nonempty ∧ NearK W c)).map (rotZ P D Z) =
      (bs'.filter fun c => decide ((clip L c.2.1).Nonempty ∧ NearK W c)).map (rotZ P' D Z') := by
    rw [← hq]
    refine List.map_congr_left fun c hc => ?_
    have hc' : c ∈ bs'.filter fun c => decide ((clip L c.2.1).Nonempty ∧ NearK W c) := hq ▸ hc
    obtain ⟨hcm, hcq⟩ := List.mem_filter.1 hc
    have hcq' : (clip L c.2.1).Nonempty ∧ NearK W c := by simpa using hcq
    have hcm' := (List.mem_filter.1 hc').1
    have hG := hb.inV c hcm hcq'.2
    exact (oRot_congr D (QPGLoc.birthOp_eq ev hv hbq (AsgIn.mono (gs.asg c hcm hcq'.1 hG) hG)
      (AsgIn.mono (gs'.asg c hcm' hcq'.1 hG) hG)).symm)
  have hnearτ : ∀ τ : OTIdx (L := L) bs, (oPart (L := L) x).phys {oCell bs x τ} ∪ clip L (oB τ) ⊆ K →
      clip L (oS τ) ⊆ W := by
    intro τ hj
    have hm := List.get_mem bs τ.1
    obtain ⟨s, hs⟩ := τ.2
    exact hb.inW _ hm ⟨s, Finset.mem_inter.2 ⟨clip_mono (hy.a0 _ hm).2 hs,
      hj (Finset.mem_union_right _ hs)⟩⟩
  refine ⟨hb.kw, ⟨facs_commR gs hy.a0 hb.wv hb.inV R, facs_commR gs' hy.a0' hb.wv hin' R', ?_⟩, ?_, ?_⟩
  · refine (perm_facsR gs hy.a0 R hb.wv).trans ?_
    rw [hrot]
    exact (perm_facsR gs' hy.a0' R' hb.wv).symm
  · intro τ hj
    have hm := List.get_mem bs τ.1
    have hG : clip L (oS τ) ⊆ Kv := (hnearτ τ hj).trans hb.wv
    have hg := tabE_get hy ⟨τ, hj⟩
    have hG' : clip L (bs'.get (tabE hy ⟨τ, hj⟩).1.1).2.2 ⊆ Kv := by rw [hg]; exact hG
    have hm' : bs.get τ.1 ∈ bs' := hg ▸ List.get_mem bs' (tabE hy ⟨τ, hj⟩).1.1
    have a1 : QPGLoc.AsgIn P (clip L (oS τ)) Z (oC τ) (oB τ) := gs.asg _ hm τ.2 hG
    have a2 := gs'.asg _ (List.get_mem bs' (tabE hy ⟨τ, hj⟩).1.1) (tabE hy ⟨τ, hj⟩).1.2 hG'
    rw [atab_eqR gs' hy.a0' R' (tabE hy ⟨τ, hj⟩).1 a2, atab_eqR gs hy.a0 R τ a1]
    show birthOp P' Z' (bs'.get (tabE hy ⟨τ, hj⟩).1.1).1 (bs'.get (tabE hy ⟨τ, hj⟩).1.1).2.1 =
      birthOp P Z (bs.get τ.1).1 (bs.get τ.1).2.1
    rw [hg]
    exact QPGLoc.birthOp_eq ev hv hbq (AsgIn.mono a1 hG) (AsgIn.mono (gs'.asg _ hm' τ.2 hG) hG)
  · intro τ hj
    have hm := List.get_mem bs τ.1
    have hSW := hnearτ τ hj
    have a1 : QPGLoc.AsgIn P (clip L (oS τ)) Z (oC τ) (oB τ) := gs.asg _ hm τ.2 (hSW.trans hb.wv)
    rw [atab_eqR gs hy.a0 R τ a1]
    exact birthOp_supp_of gs.aop gs.pop (AsgIn.mono a1 hSW)

/-- **`StepConj` with `D' = D`** for the actual step, from `GuardSepR` (`QPRLV2.stepConj_of`). -/
theorem stepConj_ofR (R R' : PP.Reg) (hy : Hyp P P' Z Z' bs bs' x x' K)
    (hnv : bs.filter (fun c => decide (NearK Kv c)) = bs'.filter (fun c => decide (NearK Kv c)))
    (ev : LocIso Kv Z Z') (hv : ValAgree ev) (gs : GuardSepR P Z bs x Kv)
    (gs' : GuardSepR P' Z' bs' x' Kv) (hb : BoxOK bs K W Kv) : StepConj (D := D) (D' := D) hy R R' :=
  stepConj_of_nearStepR (nearStep_ofR R R' hy hnv ev hv gs gs' hb)

end Main

/-! ## 6. `StepSt2R` -/

/-- **`QPRLV2.StepSt2` with `GuardSepR` at the value box `Kv`.** -/
structure StepSt2R (P P' : Params) (Z Z' : GState L) (bs bs' : List (PP.Iv × PP.Iv × PP.Iv)) (x x' : CC)
    (K Kv : Finset (Fin L)) : Prop where
  osup : ∀ i, MFI.SupportedOn (Z.st.part.phys (Z.st.ord.entry i).book) (Z.st.ord.entry i).op
  psup : ∀ q, MFI.SupportedOn (Z.st.part.phys (Z.st.pend.entry q).base) (Z.st.pend.entry q).op
  gs : GuardSepR P Z bs x Kv
  gs' : GuardSepR P' Z' bs' x' Kv
  box : ∃ W, BoxOK bs K W Kv

end QULb
