import imbrie.QUSvCons
import imbrie.I1RLDefs
import imbrie.I1RLStepAux
import imbrie.I1RLStep
import imbrie.I1RPVal
import imbrie.QLStep
import imbrie.QPRLCov
import imbrie.QPRLV2
import imbrie.QULbSep

/-! # QUZcStep · QULb's step lemmas in zone form (consumer (b) of `QU_PLAN_COLLAR.md` §5)

Block `QUZc`, round D2. Log: `imbrie/QU_ZC_log.md`.

`QULb.GuardSepR` carries the GLOBAL supports `aop`, `pop` (exact support of every atom / pending record on
its nominal support), read by `rot_supp_of` -> `rot_supp_near`, `rot_supp_out`, `nearP_far`, `rot_commR`,
`facs_commR`, `perm_facsR`, `atab_eqR` (not: it reads only `asg`, `disj`), `nearStep_ofR` and
`birthOp_supp_of`. At a collar defect `aop`, `pop` fail. Here the replacement is the booking-only
`QUSv.GuardSepZ` (`asg`, `out`, `sep`, `BS`) plus `QUSv.ZInv Zn Z.st` at a zone `Zn ⊇ Kv`:

* `rot_supp_near`/`rot_supp_out`: `QUSv.rotZ_supp_nearZ`/`rotZ_supp_outZ` (`QUSvCons`);
* the record supports `osup`, `psup` of `StepSt2R` (read by `QLStep.stepVal_of`): `QUSv.stepVal_of_zinv`.

Contents: `StepSt2Z` (`StepSt2R` with `GuardSepZ`, `ZInv` and the injectivity `oCell` of the register),
`StepSt2Z.of_R`; copies `nearP_farZ`, `atom_uniqueZ`, `pend_uniqueZ`, `atab_eqZ`, `rot_commZ`, `facs_commZ`,
`perm_facsZ`, `nearStep_ofZ`, `stepConj_ofZ`; `stepLocZ`; `runVal2Z`, `midVal2Z`, `formal_of_rlvZ`;
`birthLoc_ofZ`. Reused unchanged (no `GuardSepR`): `QULb.T_oCell_of`, `mfilter_facs_of`, `perm_facs_of`,
`NearFactorsR`, `NearStepR`, `stepConj_of_nearStepR`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUZ.C

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.FH I1RLDefs I1RLStepAux I1RLStep
  I1RPVal QLStep QPRLCov QPRLV2 QULb

variable {L : ℕ}

/-! ## 1. Supports and uniqueness at a near birth -/

section Side
variable {P : Params} {D : RS.Diag L} {Z : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)} {x : CC}
  {V Zn : Finset (Fin L)}

/-- **`QULb.nearP_far`** from `GuardSepZ` and the zone invariant (`QUSv.rotZ_supp_outZ`). -/
theorem nearP_farZ (z : QUSv.ZInv Zn Z.st) (hVZ : V ⊆ Zn) (gs : QUSv.GuardSepZ P Z bs V)
    (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
    {W : Finset (Fin L)} (hWV : W ⊆ V) {c : PP.Iv × PP.Iv × PP.Iv} (hc : c ∈ bs)
    (hB : (clip L c.2.1).Nonempty) (hn : ¬ NearK W c) : nearP W (rotZ P D Z c) = false := by
  refine nearP_of_supp (QUSv.rotZ_supp_outZ P D Z z hVZ (ha0 c hc).2 (gs.out c hc hB)) ?_
  rw [Finset.disjoint_left]
  intro s hs hsW
  rcases Finset.mem_union.1 hs with h | h
  · exact hn ⟨s, Finset.mem_inter.2 ⟨h, hsW⟩⟩
  · exact (Finset.mem_compl.1 h) (hWV hsW)

/-- **`QULb.atom_uniqueR`** (reads `disj` only). -/
theorem atom_uniqueZ (gs : QUSv.GuardSepZ P Z bs V) (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
    {j : Z.st.aIdx} {τ τ' : OTIdx (L := L) bs}
    (hτ : QPGLoc.AsgIn P (clip L (oS τ)) Z (oC τ) (oB τ))
    (h : AsgAtom Z (oB τ) j) (h' : AsgAtom Z (oB τ') j) : τ = τ' := by
  by_contra hne
  obtain ⟨s, hs⟩ := (asgAtom_iff Z _ j).1 h'
  have hs1 : s ∈ aSupp Z j := aset_sub Z j (Finset.mem_inter.1 hs).1
  have hsB : s ∈ clip L (oB τ') := (Finset.mem_inter.1 hs).2
  exact Finset.disjoint_left.1 (gs.sep τ τ' hne) (hτ.atom j h hs1)
    (clip_mono (ha0 _ (List.get_mem bs τ'.1)).2 hsB)

/-- **`QULb.pend_uniqueR`** (reads `disj` only). -/
theorem pend_uniqueZ (gs : QUSv.GuardSepZ P Z bs V) (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
    {q : Z.st.pend.idx} {τ τ' : OTIdx (L := L) bs}
    (hτ : QPGLoc.AsgIn P (clip L (oS τ)) Z (oC τ) (oB τ)) (h0 : (Z.st.pend.entry q).op ≠ 0)
    (h : AsgPend P Z (oC τ) q) (h' : AsgPend P Z (oC τ') q) : τ = τ' := by
  by_contra hne
  obtain ⟨hin, s, hs⟩ := hτ.pend q h h0
  have m' := List.get_mem bs τ'.1
  exact Finset.disjoint_left.1 (gs.sep τ τ' hne) (hin (ori_sub_pSupp Z q hs))
    (clip_mono (ivSub_trans (ha0 _ m').1 (ha0 _ m').2) (h'.2.2 hs))

/-- **`QULb.atab_eqR`**: with the assignment of a near birth inside its guard, its table is its birth
matrix (same proof; `atom_uniqueZ`, `pend_uniqueZ`). -/
theorem atab_eqZ (gs : QUSv.GuardSepZ P Z bs V) (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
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
      exact congrArg some (atom_uniqueZ gs ha0 hτ h1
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
      exact congrArg some (pend_uniqueZ gs ha0 hτ h0 h1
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

/-! ## 2. The factor lists -/

/-- **`QULb.rot_commR`** from `GuardSepZ` and the zone invariant. -/
theorem rot_commZ (z : QUSv.ZInv Zn Z.st) (hVZ : V ⊆ Zn) (gs : QUSv.GuardSepZ P Z bs V)
    (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
    {W : Finset (Fin L)} (hWV : W ⊆ V) (hin : ∀ c ∈ bs, NearK W c → clip L c.2.2 ⊆ V)
    {τ τ' : OTIdx (L := L) bs} (hne : τ ≠ τ') (hn : nearP W (rotZ P D Z (bs.get τ.1)) = true) :
    Commute (rotZ P D Z (bs.get τ.1)) (rotZ P D Z (bs.get τ'.1)) := by
  have m := List.get_mem bs τ.1
  have m' := List.get_mem bs τ'.1
  have hN : NearK W (bs.get τ.1) := by
    by_contra h
    rw [nearP_farZ (D := D) z hVZ gs ha0 hWV m τ.2 h] at hn
    exact absurd hn (by simp)
  have hSV := hin _ m hN
  refine commute_of_coe (BoundedMBL.commute_supported_disjoint
    (QUSv.rotZ_supp_nearZ P D Z z hVZ (ha0 _ m).2 hSV (gs.asg _ m τ.2 hSV))
    (QUSv.rotZ_supp_outZ P D Z z hVZ (ha0 _ m').2 (gs.out _ m' τ'.2)) ?_)
  rw [Finset.disjoint_left]
  intro s hs hs'
  rcases Finset.mem_union.1 hs' with h | h
  · exact Finset.disjoint_left.1 (gs.sep τ τ' hne) hs h
  · exact (Finset.mem_compl.1 h) (hSV hs)

/-- **`QULb.facs_commR`**: a near factor of `T` commutes with every factor of `T`. -/
theorem facs_commZ (z : QUSv.ZInv Zn Z.st) (hVZ : V ⊆ Zn) (gs : QUSv.GuardSepZ P Z bs V)
    (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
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
  · exact rot_commZ z hVZ gs ha0 hWV hin hne h
  · exact (rot_commZ z hVZ gs ha0 hWV hin (Ne.symm hne) h).symm

/-- **`QULb.perm_facsR`** from `GuardSepZ`, the zone invariant and `cellInj` (`W ⊆ V`). -/
theorem perm_facsZ (z : QUSv.ZInv Zn Z.st) (hVZ : V ⊆ Zn) (gs : QUSv.GuardSepZ P Z bs V)
    (hinj : Function.Injective (oCell (L := L) bs x))
    (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
    (R : PP.Reg) {W : Finset (Fin L)} (hWV : W ⊆ V) :
    ((facs (opData P D Z bs x R).toStrongData).filter (nearP W)).Perm
      (((bs.filter fun c => decide ((clip L c.2.1).Nonempty ∧ NearK W c)).map (rotZ P D Z)).filter
        (nearP W)) :=
  perm_facs_of hinj R W fun _ hc hB hn => nearP_farZ (D := D) z hVZ gs ha0 hWV hc hB hn

end Side

/-! ## 3. The near case of the step -/

section Main
variable {P P' : Params} {D : RS.Diag L} {Z Z' : GState L}
  {bs bs' : List (PP.Iv × PP.Iv × PP.Iv)} {x x' : CC} {K W Kv Zn Zn' : Finset (Fin L)}

/-- **`QULb.nearStep_ofR`** from `GuardSepZ` and the zone invariants of the two intermediate states, at
zones holding the value box `Kv`. -/
theorem nearStep_ofZ (R R' : PP.Reg) (hy : Hyp P P' Z Z' bs bs' x x' K)
    (hnv : bs.filter (fun c => decide (NearK Kv c)) = bs'.filter (fun c => decide (NearK Kv c)))
    (ev : LocIso Kv Z Z') (hv : ValAgree ev)
    (z : QUSv.ZInv Zn Z.st) (z' : QUSv.ZInv Zn' Z'.st) (hKZ : Kv ⊆ Zn) (hKZ' : Kv ⊆ Zn')
    (gs : QUSv.GuardSepZ P Z bs Kv) (gs' : QUSv.GuardSepZ P' Z' bs' Kv)
    (inj : Function.Injective (oCell (L := L) bs x)) (inj' : Function.Injective (oCell (L := L) bs' x'))
    (hb : BoxOK bs K W Kv) :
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
  refine ⟨hb.kw, ⟨facs_commZ z hKZ gs hy.a0 hb.wv hb.inV R,
    facs_commZ z' hKZ' gs' hy.a0' hb.wv hin' R', ?_⟩, ?_, ?_⟩
  · refine (perm_facsZ z hKZ gs inj hy.a0 R hb.wv).trans ?_
    rw [hrot]
    exact (perm_facsZ z' hKZ' gs' inj' hy.a0' R' hb.wv).symm
  · intro τ hj
    have hm := List.get_mem bs τ.1
    have hG : clip L (oS τ) ⊆ Kv := (hnearτ τ hj).trans hb.wv
    have hg := tabE_get hy ⟨τ, hj⟩
    have hG' : clip L (bs'.get (tabE hy ⟨τ, hj⟩).1.1).2.2 ⊆ Kv := by rw [hg]; exact hG
    have hm' : bs.get τ.1 ∈ bs' := hg ▸ List.get_mem bs' (tabE hy ⟨τ, hj⟩).1.1
    have a1 : QPGLoc.AsgIn P (clip L (oS τ)) Z (oC τ) (oB τ) := gs.asg _ hm τ.2 hG
    have a2 := gs'.asg _ (List.get_mem bs' (tabE hy ⟨τ, hj⟩).1.1) (tabE hy ⟨τ, hj⟩).1.2 hG'
    rw [atab_eqZ gs' hy.a0' R' (tabE hy ⟨τ, hj⟩).1 a2, atab_eqZ gs hy.a0 R τ a1]
    show birthOp P' Z' (bs'.get (tabE hy ⟨τ, hj⟩).1.1).1 (bs'.get (tabE hy ⟨τ, hj⟩).1.1).2.1 =
      birthOp P Z (bs.get τ.1).1 (bs.get τ.1).2.1
    rw [hg]
    exact QPGLoc.birthOp_eq ev hv hbq (AsgIn.mono a1 hG) (AsgIn.mono (gs'.asg _ hm' τ.2 hG) hG)
  · intro τ hj
    have hm := List.get_mem bs τ.1
    have hSW := hnearτ τ hj
    have a1 : QPGLoc.AsgIn P (clip L (oS τ)) Z (oC τ) (oB τ) := gs.asg _ hm τ.2 (hSW.trans hb.wv)
    rw [atab_eqZ gs hy.a0 R τ a1]
    have hi := QUSv.asg_items P Z z hKZ (AsgIn.mono a1 hSW) (Or.inl hb.wv)
    exact QUSv.birthOp_suppG P Z hi.1 hi.2

/-- **`QULb.stepConj_ofR`** (`D' = D`). -/
theorem stepConj_ofZ (R R' : PP.Reg) (hy : Hyp P P' Z Z' bs bs' x x' K)
    (hnv : bs.filter (fun c => decide (NearK Kv c)) = bs'.filter (fun c => decide (NearK Kv c)))
    (ev : LocIso Kv Z Z') (hv : ValAgree ev)
    (z : QUSv.ZInv Zn Z.st) (z' : QUSv.ZInv Zn' Z'.st) (hKZ : Kv ⊆ Zn) (hKZ' : Kv ⊆ Zn')
    (gs : QUSv.GuardSepZ P Z bs Kv) (gs' : QUSv.GuardSepZ P' Z' bs' Kv)
    (inj : Function.Injective (oCell (L := L) bs x)) (inj' : Function.Injective (oCell (L := L) bs' x'))
    (hb : BoxOK bs K W Kv) : StepConj (D := D) (D' := D) hy R R' :=
  stepConj_of_nearStepR (nearStep_ofZ R R' hy hnv ev hv z z' hKZ hKZ' gs gs' inj inj' hb)

end Main

end QUZ.C
