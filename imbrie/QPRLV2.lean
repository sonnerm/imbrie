import imbrie.QPRLCov
import imbrie.QPGLocOp
import imbrie.I1RLDefs
import imbrie.I1RLStepAux
import imbrie.I1RLStep
import imbrie.I1RPVal

/-! # QPRLV2 · Lemma RL values (clause (iv)) across a strong step with births near the box (package RLV)

Log `QP_RLV2_log.md`.

**What is proved.** `QPRLCov.NearStep` (hence `QLStep.StepConj`, clause (iv) for the step) for the
actual step `FH.opData` with **one oracle** `D` on both sides, from:
* per side, `GuardSep P Z bs x` (§1): the items assigned to each birth `(C, B, S)` lie in `clip S`
  (`QPGLoc.AsgIn`), atoms and pending records are supported on their supports, the guards of distinct
  births of the clock are disjoint, and `oCell` is injective (at most one birth per new cell);
* the relation `LocIso Kv` with `ValAgree` on a value box `Kv`, and the metadata fact that the births
  whose guard meets `Kv` are the same on both sides (`Hyp.near` at `Kv`);
* a filter box `W` with `K ⊆ W ⊆ Kv`, every guard meeting `K` inside `W`, every guard meeting `W` inside
  `Kv` (`BoxOK`: these are the box sizes, two guard lengths between `K` and `Kv`).

Side conditions (a), (b), (c) of `QP_RLCOV_log.md` §2 are respectively: (a) `GuardSep.disj` (then the
rotations of distinct births have disjoint supports: `facs_comm`); (b) `GuardSep.cellInj`
(`T_oCell`); (c) `BoxOK` (values on `Kv ⊋ W ⊋ K`).

* `nearStep_of` (**main**), `stepConj_of` (`StepConj` with `D' = D`), `valAgree_mono`, `StepSt2`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QPRLV2

open MBL Matrix PX PX.PW PX.RS PX.FH I1RLDefs I1RLStepAux I1RLStep I1RPVal QPRLCov

variable {L : ℕ}

/-! ## 0. Generic lemmas -/

theorem supp_one' (S : Finset (Fin L)) : MFI.SupportedOn S (1 : Op L) :=
  fun _ _ _ => Commute.one_right _

theorem supp_zero' (S : Finset (Fin L)) : MFI.SupportedOn S (0 : Op L) :=
  fun _ _ _ => Commute.zero_right _

theorem supp_add' {S : Finset (Fin L)} {A B : Op L} (hA : MFI.SupportedOn S A)
    (hB : MFI.SupportedOn S B) : MFI.SupportedOn S (A + B) :=
  fun j hj P => (hA j hj P).add_right (hB j hj P)

theorem supp_sum' {ι : Type*} (s : Finset ι) {S : Finset (Fin L)} {f : ι → Op L}
    (h : ∀ x ∈ s, MFI.SupportedOn S (f x)) : MFI.SupportedOn S (∑ x ∈ s, f x) :=
  fun j hj P => Commute.sum_right _ _ _ fun x hx => h x hx j hj P

theorem supp_tsum' {ι : Type*} {S : Finset (Fin L)} {f : ι → Op L}
    (h : ∀ i, MFI.SupportedOn S (f i)) : MFI.SupportedOn S (∑' i, f i) := by
  by_cases hs : Summable f
  · intro j hj P
    show _ * _ = _ * _
    rw [← hs.tsum_mul_left, ← hs.tsum_mul_right]
    exact tsum_congr fun i => (h i j hj P).eq
  · rw [tsum_eq_zero_of_not_summable hs]; exact supp_zero' S

/-- The multiset of `g` over the indices of `l` satisfying `p`. -/
theorem map_sub_univ {α M : Type*} (l : List α) (p : α → Prop) (g : α → M) :
    (Finset.univ : Finset {i : Fin l.length // p (l.get i)}).val.map (fun τ => g (l.get τ.1)) =
      ↑((l.filter (fun a => decide (p a))).map g) := by
  have h1 : (Finset.univ : Finset {i : Fin l.length // p (l.get i)}).val.map (fun τ => g (l.get τ.1)) =
      ((Finset.univ.filter fun i : Fin l.length => p (l.get i)).val).map (fun i => g (l.get i)) := by
    rw [← Finset.subtype_map, Finset.map_val, Multiset.map_map, Finset.subtype_univ]
    rfl
  have h2 : (fun i => g (l.get i)) = g ∘ l.get := rfl
  have h3 : Multiset.filter (fun i => p (l.get i)) (Finset.univ : Finset (Fin l.length)).val =
      Multiset.filter (p ∘ l.get) (Finset.univ : Finset (Fin l.length)).val := rfl
  rw [h1, Finset.filter_val, h2, ← Multiset.map_map g l.get, h3, ← Multiset.filter_map, Fin.univ_val_map,
    List.ofFn_get, Multiset.filter_coe, Multiset.map_coe]

/-- Commuting operators give commuting unitaries. -/
theorem commute_of_coe {u v : unitaryGroup (Config L) ℂ} (h : Commute (u : Op L) (v : Op L)) :
    Commute u v :=
  Subtype.ext (by rw [Submonoid.coe_mul, Submonoid.coe_mul]; exact h.eq)

/-! ## 1. The per-side geometry of a strong step -/

/-- **The geometry of the births of one clock, on one side.**
* `asg`: the items assigned to a birth `(C, B, S)` (with `B` meeting the volume) lie in `clip S`
  (GLOC's `AsgIn`; nonzero pending records only). Not vacuous: an atom whose booking meets `B` and
  leaves `S` violates it; on paper it is (G5): `S_B` contains the bookings of the assigned atoms.
* `aop`, `pop`: atoms and pending records are supported on their supports (`J2` on the run).
  Not trivial: a general operator is not.
* `disj`: the guards of two distinct births of the clock are disjoint (on paper from (A4),
  `gap(B, B′) > ⌊A a_k^p⌋ ≥ 2⌊G a_k⌋ ≥` the guard overhang). Fails for a list with a repeated birth.
* `cellInj`: two distinct births lie in distinct cells of the new partition (`opStrong.T` picks one
  birth per cell with `Classical.choose`, so a second birth in the same cell would be dropped). -/
structure GuardSep (P : Params) (Z : GState L) (bs : List (PP.Iv × PP.Iv × PP.Iv)) (x : CC) : Prop where
  asg : ∀ c ∈ bs, (clip L c.2.1).Nonempty → QPGLoc.AsgIn P (clip L c.2.2) Z c.1 c.2.1
  aop : ∀ j, MFI.SupportedOn (aSupp Z j) (Z.st.atom j).op
  pop : ∀ q, MFI.SupportedOn (pSupp Z q) (Z.st.pend.entry q).op
  disj : ∀ τ τ' : OTIdx (L := L) bs, τ ≠ τ' →
    Disjoint (clip L (bs.get τ.1).2.2) (clip L (bs.get τ'.1).2.2)
  cellInj : Function.Injective (oCell (L := L) bs x)

/-- The guard of a new table. -/
def oS {bs : List (PP.Iv × PP.Iv × PP.Iv)} (τ : OTIdx (L := L) bs) : PP.Iv := (bs.get τ.1).2.2

/-- The rotation of a triple. -/
def rotZ (P : Params) (D : RS.Diag L) (Z : GState L) (c : PP.Iv × PP.Iv × PP.Iv) :
    unitaryGroup (Config L) ℂ :=
  oRot P D Z c.1 c.2.1

section Side
variable {P : Params} {D : RS.Diag L} {Z : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)} {x : CC}

theorem asgIn_τ (gs : GuardSep P Z bs x) (τ : OTIdx (L := L) bs) :
    QPGLoc.AsgIn P (clip L (oS τ)) Z (oC τ) (oB τ) :=
  gs.asg _ (List.get_mem _ _) τ.2

theorem AsgIn.mono {P : Params} {Z : GState L} {C B : PP.Iv} {G G' : Finset (Fin L)}
    (h : QPGLoc.AsgIn P G Z C B) (hG : G ⊆ G') : QPGLoc.AsgIn P G' Z C B :=
  ⟨fun j hj => (h.atom j hj).trans hG, fun q hq h0 => ⟨(h.pend q hq h0).1.trans hG, (h.pend q hq h0).2⟩⟩

/-- The birth matrix is supported on any set holding the assigned items. -/
theorem birthOp_supp (gs : GuardSep P Z bs x) {C B : PP.Iv} {G : Finset (Fin L)}
    (h : QPGLoc.AsgIn P G Z C B) : MFI.SupportedOn G (birthOp P Z C B) := by
  unfold birthOp
  refine supp_add' (supp_sum' _ fun j hj => QLPass.supp_mono (gs.aop j) (h.atom j (Finset.mem_filter.1 hj).2))
    (supp_tsum' fun q => ?_)
  split_ifs with hq
  · by_cases h0 : (Z.st.pend.entry q).op = 0
    · rw [h0]; exact supp_zero' _
    · exact QLPass.supp_mono (gs.pop q) (h.pend q hq h0).1
  · exact supp_zero' _

/-- The rotation of a birth is supported on its guard (given `B ⊆ S`). -/
theorem rot_supp (gs : GuardSep P Z bs x) {c : PP.Iv × PP.Iv × PP.Iv} (hc : c ∈ bs)
    (hB : (clip L c.2.1).Nonempty) (hBS : c.2.1.Sub c.2.2) :
    MFI.SupportedOn (clip L c.2.2) (rotZ P D Z c : Op L) := by
  have hs := birthOp_supp gs (gs.asg c hc hB)
  unfold rotZ oRot
  apply controlled_supported (clip_mono hBS)
  intro e e' hee
  rw [slice_congr hs e e' hee]

theorem atom_unique (gs : GuardSep P Z bs x) {j : Z.st.aIdx} {τ τ' : OTIdx (L := L) bs}
    (h : AsgAtom Z (oB τ) j) (h' : AsgAtom Z (oB τ') j) : τ = τ' := by
  by_contra hne
  obtain ⟨s, hs⟩ := (asgAtom_iff Z _ j).1 h
  have hs1 : s ∈ aSupp Z j := aset_sub Z j (Finset.mem_inter.1 hs).1
  exact Finset.disjoint_left.1 (gs.disj τ τ' hne) ((asgIn_τ gs τ).atom j h hs1)
    ((asgIn_τ gs τ').atom j h' hs1)

theorem pend_unique (gs : GuardSep P Z bs x) {q : Z.st.pend.idx} {τ τ' : OTIdx (L := L) bs}
    (h0 : (Z.st.pend.entry q).op ≠ 0) (h : AsgPend P Z (oC τ) q) (h' : AsgPend P Z (oC τ') q) :
    τ = τ' := by
  by_contra hne
  obtain ⟨hin, s, hs⟩ := (asgIn_τ gs τ).pend q h h0
  have hs1 : s ∈ pSupp Z q := ori_sub_pSupp Z q hs
  exact Finset.disjoint_left.1 (gs.disj τ τ' hne) (hin hs1) (((asgIn_τ gs τ').pend q h' h0).1 hs1)

/-- **With unique assignment, the table of a birth is its birth matrix.** -/
theorem atab_eq (gs : GuardSep P Z bs x) (R : PP.Reg) (τ : OTIdx (L := L) bs) :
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
      exact congrArg some (atom_unique gs
        (Classical.choose_spec (p := fun τ' : OTIdx (L := L) bs => AsgAtom Z (oB τ') j) ⟨τ, h1⟩) h1)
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
      exact congrArg some (pend_unique gs h0
        (Classical.choose_spec (p := fun τ' : OTIdx (L := L) bs => AsgPend P Z (oC τ') q) ⟨τ, h1⟩) h1)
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

/-! ### The factors of `T` -/

theorem facs_eq (R : PP.Reg) :
    facs (opData P D Z bs x R).toStrongData = List.ofFn (opData P D Z bs x R).T := by
  show List.map Prod.snd (List.ofFn _) = _
  rw [List.map_ofFn]
  rfl

theorem T_cases (R : PP.Reg) (c' : Fin (oPart (L := L) x).n) :
    (opData P D Z bs x R).T c' = 1 ∨
      ∃ τ : OTIdx (L := L) bs, oCell bs x τ = c' ∧ (opData P D Z bs x R).T c' = rotZ P D Z (bs.get τ.1) := by
  by_cases hex : ∃ τ : OTIdx (L := L) bs, oCell bs x τ = c'
  · refine Or.inr ⟨Classical.choose hex, Classical.choose_spec hex, ?_⟩
    show (if h : ∃ τ : OTIdx (L := L) bs, oCell bs x τ = c' then
      oRot P D Z (oC (Classical.choose h)) (oB (Classical.choose h)) else 1) = _
    simp only [hex, ↓reduceDIte]
    rfl
  · left
    show (if h : ∃ τ : OTIdx (L := L) bs, oCell bs x τ = c' then
      oRot P D Z (oC (Classical.choose h)) (oB (Classical.choose h)) else 1) = _
    simp only [hex, ↓reduceDIte]

theorem T_oCell (gs : GuardSep P Z bs x) (R : PP.Reg) (τ : OTIdx (L := L) bs) :
    (opData P D Z bs x R).T (oCell bs x τ) = rotZ P D Z (bs.get τ.1) := by
  have hex : ∃ τ' : OTIdx (L := L) bs, oCell bs x τ' = oCell bs x τ := ⟨τ, rfl⟩
  show (if h : ∃ τ' : OTIdx (L := L) bs, oCell bs x τ' = oCell bs x τ then
    oRot P D Z (oC (Classical.choose h)) (oB (Classical.choose h)) else 1) = _
  simp only [hex, ↓reduceDIte]
  rw [gs.cellInj (Classical.choose_spec hex)]
  rfl

end Side

theorem nearP_one (W : Finset (Fin L)) : nearP W (1 : unitaryGroup (Config L) ℂ) = false := by
  have h : MFI.SupportedOn Wᶜ ((1 : unitaryGroup (Config L) ℂ) : Op L) := by
    show MFI.SupportedOn Wᶜ (1 : Op L)
    exact supp_one' _
  unfold nearP
  rw [decide_eq_true h]
  rfl

theorem nearP_of_supp {W G : Finset (Fin L)} {u : unitaryGroup (Config L) ℂ}
    (hu : MFI.SupportedOn G (u : Op L)) (hd : Disjoint G W) : nearP W u = false := by
  have h : MFI.SupportedOn Wᶜ (u : Op L) := QLPass.supp_mono hu (Finset.subset_compl_comm.1 (by
    intro s hs; exact Finset.mem_compl.2 fun h => Finset.disjoint_left.1 hd h hs))
  simp [nearP, h]

section Side2
variable {P : Params} {D : RS.Diag L} {Z : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)} {x : CC}

/-- **(a): the rotations of distinct births commute** (disjoint guards). -/
theorem facs_comm (gs : GuardSep P Z bs x) (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
    (R : PP.Reg) : (facs (opData P D Z bs x R).toStrongData).Pairwise Commute := by
  rw [facs_eq, List.pairwise_ofFn]
  intro i j hij
  rcases T_cases (P := P) (D := D) (Z := Z) R i with hi | ⟨τi, hτi, hi⟩
  · rw [hi]; exact Commute.one_left _
  rcases T_cases (P := P) (D := D) (Z := Z) R j with hj | ⟨τj, hτj, hj⟩
  · rw [hj]; exact Commute.one_right _
  rw [hi, hj]
  have hne : τi ≠ τj := by
    rintro rfl
    exact (ne_of_lt hij) (hτi.symm.trans hτj)
  have mi := List.get_mem bs τi.1
  have mj := List.get_mem bs τj.1
  exact commute_of_coe (BoundedMBL.commute_supported_disjoint
    (rot_supp (D := D) gs mi τi.2 (ha0 _ mi).2) (rot_supp (D := D) gs mj τj.2 (ha0 _ mj).2)
    (gs.disj τi τj hne))

/-- **The near factors of `T`, as a multiset, are the near rotations of the births** (uses (b)). -/
theorem mfilter_facs (gs : GuardSep P Z bs x) (R : PP.Reg) (W : Finset (Fin L)) :
    Multiset.filter (fun u => nearP W u = true) (↑(facs (opData P D Z bs x R).toStrongData)) =
      Multiset.filter (fun u => nearP W u = true)
        ((Finset.univ : Finset (OTIdx (L := L) bs)).val.map fun τ => rotZ P D Z (bs.get τ.1)) := by
  have hfin : (Finset.univ.filter fun c' => nearP W ((opData P D Z bs x R).T c') = true) =
      (Finset.univ.filter fun τ : OTIdx (L := L) bs => nearP W (rotZ P D Z (bs.get τ.1)) = true).map
        ⟨oCell bs x, gs.cellInj⟩ := by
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
      rw [T_oCell gs]; exact (Finset.mem_filter.1 hτ).2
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
    (Multiset.map_congr rfl fun τ _ => T_oCell gs R τ)

/-- **The near factors of `T` are the near rotations of the near births**, in list order of `bs`. -/
theorem perm_facs (gs : GuardSep P Z bs x) (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
    (R : PP.Reg) (W : Finset (Fin L)) :
    ((facs (opData P D Z bs x R).toStrongData).filter (nearP W)).Perm
      (((bs.filter fun c => decide ((clip L c.2.1).Nonempty ∧ NearK W c)).map (rotZ P D Z)).filter
        (nearP W)) := by
  rw [← Multiset.coe_eq_coe]
  have h1 := mfilter_facs (D := D) gs R W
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
  · have hm := hc
    by_cases hB : (clip L c.2.1).Nonempty
    · have hd : Disjoint (clip L c.2.2) W := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        exact Finset.not_nonempty_iff_eq_empty.1 hn
      have := nearP_of_supp (rot_supp (D := D) gs hm hB (ha0 c hm).2) hd
      simp [Function.comp, this]
    · simp [hB]

end Side2

/-! ## 2. The near case of the step -/

/-- **The box sizes of the near case.** `K` the box after the step, `W` the filter box, `Kv` the
value box before the step. Not vacuous (`W = K = Kv = ∅` is excluded by nothing, but then the
statement concerns no name); not trivially true: a guard meeting `K` must fit in `W`, which fails for
a guard longer than the margin. On paper: `W ⊇ K⁺ᴳ`, `Kv ⊇ W⁺ᴳ` (`G` the guard length). -/
structure BoxOK (bs : List (PP.Iv × PP.Iv × PP.Iv)) (K W Kv : Finset (Fin L)) : Prop where
  kw : K ⊆ W
  wv : W ⊆ Kv
  inW : ∀ c ∈ bs, NearK K c → clip L c.2.2 ⊆ W
  inV : ∀ c ∈ bs, NearK W c → clip L c.2.2 ⊆ Kv

section Main
variable {P P' : Params} {D : RS.Diag L} {Z Z' : GState L}
  {bs bs' : List (PP.Iv × PP.Iv × PP.Iv)} {x x' : CC} {K W Kv : Finset (Fin L)}

theorem nearK_mono {A A' : Finset (Fin L)} (h : A ⊆ A') {c : PP.Iv × PP.Iv × PP.Iv} (hc : NearK A c) :
    NearK A' c :=
  hc.mono (Finset.inter_subset_inter_left h)

/-- **`NearStep` for the actual step with one oracle**, on the filter box `W`. -/
theorem nearStep_of (R R' : PP.Reg) (hy : Hyp P P' Z Z' bs bs' x x' K)
    (hnv : bs.filter (fun c => decide (NearK Kv c)) = bs'.filter (fun c => decide (NearK Kv c)))
    (ev : LocIso Kv Z Z') (hv : ValAgree ev) (gs : GuardSep P Z bs x) (gs' : GuardSep P' Z' bs' x')
    (hb : BoxOK bs K W Kv) : NearStep (D := D) (D' := D) hy R R' W := by
  have hbq : P'.b Z'.st.k = P.b Z.st.k := QPGLoc.b_eq_of hy.ha ev.k_eq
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
    exact (oRot_congr D (QPGLoc.birthOp_eq ev hv hbq (AsgIn.mono (gs.asg c hcm hcq'.1) hG)
      (AsgIn.mono (gs'.asg c hcm' hcq'.1) hG)).symm)
  have hnearτ : ∀ τ : OTIdx (L := L) bs, (oPart (L := L) x).phys {oCell bs x τ} ∪ clip L (oB τ) ⊆ K →
      clip L (oS τ) ⊆ W := by
    intro τ hj
    have hm := List.get_mem bs τ.1
    obtain ⟨s, hs⟩ := τ.2
    exact hb.inW _ hm ⟨s, Finset.mem_inter.2 ⟨clip_mono (hy.a0 _ hm).2 hs,
      hj (Finset.mem_union_right _ hs)⟩⟩
  refine ⟨hb.kw, ⟨facs_comm gs hy.a0 R, facs_comm gs' hy.a0' R', ?_⟩, ?_, ?_⟩
  · refine (perm_facs gs hy.a0 R W).trans ?_
    rw [hrot]
    exact (perm_facs gs' hy.a0' R' W).symm
  · intro τ hj
    rw [atab_eq gs', atab_eq gs]
    have hg := tabE_get hy ⟨τ, hj⟩
    have hm' : bs.get τ.1 ∈ bs' := hg ▸ List.get_mem bs' (tabE hy ⟨τ, hj⟩).1.1
    have hG := (hnearτ τ hj).trans hb.wv
    show birthOp P' Z' (bs'.get (tabE hy ⟨τ, hj⟩).1.1).1 (bs'.get (tabE hy ⟨τ, hj⟩).1.1).2.1 =
      birthOp P Z (bs.get τ.1).1 (bs.get τ.1).2.1
    rw [hg]
    exact QPGLoc.birthOp_eq ev hv hbq (AsgIn.mono (asgIn_τ gs τ) hG)
      (AsgIn.mono (gs'.asg _ hm' τ.2) hG)
  · intro τ hj
    rw [atab_eq gs]
    exact birthOp_supp gs (AsgIn.mono (asgIn_τ gs τ) (hnearτ τ hj))

/-- **`StepConj` with `D' = D`** for the actual step. -/
theorem stepConj_of (R R' : PP.Reg) (hy : Hyp P P' Z Z' bs bs' x x' K)
    (hnv : bs.filter (fun c => decide (NearK Kv c)) = bs'.filter (fun c => decide (NearK Kv c)))
    (ev : LocIso Kv Z Z') (hv : ValAgree ev) (gs : GuardSep P Z bs x) (gs' : GuardSep P' Z' bs' x')
    (hb : BoxOK bs K W Kv) : QLStep.StepConj (D := D) (D' := D) hy R R' :=
  stepConj_of_nearStep (nearStep_of R R' hy hnv ev hv gs gs' hb)

end Main

/-! ## 3. The run: two boxes per clock, one oracle -/

theorem valAgree_mono {K K' : Finset (Fin L)} {Y Y' : GState L} {e : LocIso K Y Y'} (hv : ValAgree e)
    (hK : K' ⊆ K) : ValAgree (e.mono hK) where
  atom := fun x => hv.atom ⟨x.1, x.2.trans hK⟩
  ord := fun i => hv.ord ⟨i.1, i.2.trans hK⟩
  pend := fun q => hv.pend ⟨q.1, q.2.1.trans hK, q.2.2⟩

/-- **The value hypotheses of the strong step of one clock** with two boxes (`K` after the step,
`Kv` before it): supports of the records (as `QLRun.StepSt`), `GuardSep` on both sides, and a filter
box `W` with `BoxOK`. No `StepConj` (it is proved: `stepConj_of`). -/
structure StepSt2 (P P' : Params) (Z Z' : GState L) (bs bs' : List (PP.Iv × PP.Iv × PP.Iv)) (x x' : CC)
    (K Kv : Finset (Fin L)) : Prop where
  osup : ∀ i, MFI.SupportedOn (Z.st.part.phys (Z.st.ord.entry i).book) (Z.st.ord.entry i).op
  psup : ∀ q, MFI.SupportedOn (Z.st.part.phys (Z.st.pend.entry q).base) (Z.st.pend.entry q).op
  gs : GuardSep P Z bs x
  gs' : GuardSep P' Z' bs' x'
  box : ∃ W, BoxOK bs K W Kv

end QPRLV2
