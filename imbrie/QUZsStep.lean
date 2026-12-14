import imbrie.QUZfDefs
import imbrie.I1FTens
import imbrie.I1H5Core
import imbrie.I1WRun
import imbrie.I1OpStep

/-! # QUZsStep · F6 and D3 of `QU_PLAN_COLLAR.md` §4: the frame clauses of `ZC` through the strong step

Block `QUZs` of item D2. Plan: `imbrie/QU_PLAN_COLLAR.md` §4 F6, D3; log `imbrie/QU_ZS_log.md`.

The strong step of a clock maps the zone bundle `QUZ.ZC V` of the state after the pass (register `F`,
gate table `gt`) to `QUZ.ZC (QUSv.zoneStep V bs)` of the state after the step: `QUSv.zinv_step_box` (D1,
existing) gives the support field `s`; this file proves the six other fields directly, with no surrogate
step:

* `fa` (`S.fa_step`): `gate c' = T c' * oldGates c'`; `T c'` is the rotation of an in-zone birth on its
  cell, of an out-of-zone birth off the new zone (`QUSv.gateDich_of`), or `1`; the old gates inside `c'`
  are in zone form at `V ⊇ zoneStep V bs`.
* `dg` (`S.dg_step`): an unassigned atom keeps its operator and its booking grows; a new table booked in
  the new zone belongs to an in-zone birth, `F_τ = T_B K_B T_B^*` there (`S.ftab_eq_in`: the other cell
  rotations miss the new cell), diagonal by `D.spec` (`controlled_diag`) since `K_B` flips only inside `B`
  (`S.flips_in`).
* `j5` (`S.j5_step`): `T` commutes with every unassigned bare atom ((S4), from `BareF`), the old (J5).
* `tab`, `gap` (`S.tab_step`, `S.gap_step`): a survivor keeps its working table and gate
  (`PX.DT.wtab_keep`, `setGates_apply`); a new in-zone core has `F_τ = T_B K_B T_B^*`, on its guard, with
  the gap read off the gate (`PX.DT.gap_of_gate`).
* `fr` (`S.fr_step`): for a new cell inside the zone, `[T_B] ++` the concatenated lists of the old cells
  inside it (`S.cellFrame_concat`), then `I1H5Core.listOK_step`.

The hypotheses of the step are collected in `StepZ` (register clauses `ClockH`, the booking clauses
`QUSv.GuardSepZ` at `V`, "the new cell is the guard", Hermiticity, `BareF`, and (G4) at the in-zone
births). Headline: `QUZ.zc_step`, `QUZ.zc_wStepC`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZ

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1FTens I1H5Core I1WRun I1OpStep

variable {L : ℕ}

/-! ## The hypotheses -/

/-- **The bare atoms** (global, no zone): diagonal, acting on their sites, which lie in their booking
(the clauses `bare` and `diag` of `I1MPass.SInv` for the bare atoms; bare atoms keep their start operators
and are only rebooked). -/
def BareF (X : PX.State L) : Prop :=
  ∀ j src, (X.atom j).kind = .bare src → (X.atom j).op.IsDiag ∧
    MFI.SupportedOn (PX.bareSites src) (X.atom j).op ∧ PX.bareSites src ⊆ X.part.phys (X.atom j).book

/-- **The hypotheses of the step in zone form** (state `Zs` after the pass, register `F` before the
commits, births `bs`, value box `V`): T5's register clauses `ClockH`, QUSv's booking clauses
`GuardSepZ` at `V`, the new cell of a birth is (the clip of) its guard, Hermiticity, `BareF`, and (G4)
(an assigned pending record has its base in `B`) at the births whose guard lies in `V`. None is an
operator clause in zone form. -/
structure StepZ (P : PX.Params) (c : PP.StepCfg) (V : Finset (Fin L)) (Zs : GState L) (F : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) : Prop where
  clock : I1TStep.ClockH F bs
  gs : QUSv.GuardSepZ P Zs bs V
  cellS : ∀ τ : TIx L bs,
    (sPart L (cc (commitBs c F bs))).cell (sCell (cc (commitBs c F bs)) bs τ) = clip L (I1VCompose.tS τ)
  herm : I1WHerm.HermSt Zs.st
  bare : BareF Zs.st
  g4 : ∀ τ : TIx L bs, clip L (I1VCompose.tS τ) ⊆ V → ∀ q, AsgPend P Zs (tC τ) q →
    Zs.st.part.phys (Zs.st.pend.entry q).base ⊆ clip L (tB τ)

namespace S

/-! ## Conjugation by the gates of a partition, one of them on the target -/

/-- Conjugation by a product of gates with pairwise disjoint cells, one of which is `(T, U)` and each
other one disjoint from `T` and acting on SOME set disjoint from `T`, of an operator on `T`
(`PX.RS.rsG_conj_gates` without asking each gate to act on its own cell). -/
theorem conj_gates_one (T : Finset (Fin L)) (hT : T.Nonempty) (U : unitaryGroup (Config L) ℂ)
    (X : Op L) (hX : MFI.SupportedOn T X) (hU : MFI.SupportedOn T U.val) :
    ∀ xs : List (BHComponents.Component L), xs.Pairwise (fun x y => Disjoint x.1 y.1) →
      (∀ x ∈ xs, (x.1 = T ∧ x.2 = U) ∨
        (Disjoint x.1 T ∧ ∃ Y : Finset (Fin L), MFI.SupportedOn Y x.2.val ∧ Disjoint Y T)) →
      ((BHComponents.gates xs : Op L) * X * star (BHComponents.gates xs : Op L) =
        if ∃ x ∈ xs, x.1 = T then U.val * X * star U.val else X)
  | [], _, _ => by simp [BHComponents.gates]
  | x :: xs, hpw, hc => by
    have ih := conj_gates_one T hT U X hX hU xs (List.pairwise_cons.1 hpw).2
      (fun y hy => hc y (by simp [hy]))
    have eq : (BHComponents.gates (x :: xs) : Op L) =
        x.2.val * (BHComponents.gates xs : Op L) := by
      simp [BHComponents.gates]
    have e2 : (BHComponents.gates (x :: xs) : Op L) * X *
        star (BHComponents.gates (x :: xs) : Op L) =
        x.2.val * ((BHComponents.gates xs : Op L) * X * star (BHComponents.gates xs : Op L)) *
          star x.2.val := by
      rw [eq, star_mul]
      simp only [Matrix.mul_assoc]
    rw [e2, ih]
    obtain ⟨i0, hi0⟩ := hT
    rcases hc x (by simp) with ⟨h1, h2⟩ | ⟨hd, Y, hY, hYT⟩
    · have hno : ¬ ∃ y ∈ xs, y.1 = T := by
        rintro ⟨y, hy, hyT⟩
        have := (List.pairwise_cons.1 hpw).1 y hy
        rw [h1, hyT] at this
        exact Finset.disjoint_left.1 this hi0 hi0
      rw [ite_eq_right hno, ite_eq_left ⟨x, by simp, h1⟩, h2]
    · have hxT : x.1 ≠ T := fun h => Finset.disjoint_left.1 hd (h ▸ hi0) hi0
      have hiff : (∃ y ∈ x :: xs, y.1 = T) ↔ ∃ y ∈ xs, y.1 = T := by
        constructor
        · rintro ⟨y, hy, hyT⟩
          rcases List.mem_cons.1 hy with rfl | hy
          · exact absurd hyT hxT
          · exact ⟨y, hy, hyT⟩
        · rintro ⟨y, hy, hyT⟩
          exact ⟨y, List.mem_cons_of_mem _ hy, hyT⟩
      have hZ : MFI.SupportedOn T (if ∃ y ∈ xs, y.1 = T then U.val * X * star U.val else X) := by
        split_ifs
        · exact IntervalAverage.SupportedOn.mul' (IntervalAverage.SupportedOn.mul' hU hX)
            (IntervalAverage.SupportedOn.star' hU)
        · exact hX
      have hcomm := BoundedMBL.commute_supported_disjoint hY hZ hYT
      rw [hcomm.eq, Matrix.mul_assoc, x.2.property.2, Matrix.mul_one]
      by_cases hex : ∃ y ∈ xs, y.1 = T
      · rw [ite_eq_left hex, ite_eq_left (hiff.2 hex)]
      · rw [ite_eq_right hex, ite_eq_right (fun h => hex (hiff.1 h))]

/-! ## The in-zone births -/

/-- An assignable atom has a site of its support in `B`. -/
theorem asg_meet {Z : GState L} {B : PP.Iv} {j : Z.st.aIdx} (h : AsgAtom Z B j) :
    ∃ y ∈ I1RLDefs.aSupp Z j, y ∈ clip L B := by
  unfold AsgAtom at h
  unfold I1RLDefs.aSupp
  cases hk : (Z.st.atom j).kind with
  | table K ρ =>
    rw [hk] at h
    obtain ⟨y, hy⟩ := h
    rw [Finset.mem_inter] at hy
    refine ⟨y, Finset.mem_union_right _ ?_, hy.2⟩
    exact hy.1
  | bare src =>
    rw [hk] at h
    obtain ⟨c, hc, y, hy⟩ := h
    rw [Finset.mem_inter] at hy
    exact ⟨y, Finset.mem_union_left _ (Z.st.part.cell_subset_phys hc hy.1), hy.2⟩
  | pos p x α I0 =>
    rw [hk] at h
    obtain ⟨c, hc, y, hy⟩ := h
    rw [Finset.mem_inter] at hy
    exact ⟨y, Finset.mem_union_left _ (Z.st.part.cell_subset_phys hc hy.1), hy.2⟩

section Births

/-- **An atom assignable to an in-zone birth is assignable to it only** (its support lies in that
guard, disjoint from the other guards of the clock). -/
theorem uniq_atom {P : PX.Params} {Zs : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    {V : Finset (Fin L)} (gs : QUSv.GuardSepZ P Zs bs V) {τ τ' : TIx L bs}
    (hV : clip L (I1VCompose.tS τ) ⊆ V) {j : Zs.st.aIdx} (h : AsgAtom Zs (tB τ) j)
    (h' : AsgAtom Zs (tB τ') j) : τ = τ' := by
  by_contra hne
  have hA := (gs.asg _ (List.get_mem _ _) τ.2 hV).atom j h
  obtain ⟨y, hy, hyB⟩ := asg_meet h'
  exact Finset.disjoint_left.1 (gs.sep τ τ' hne) (hA hy) (clip_mono (gs.BS _ (List.get_mem _ _)) hyB)

/-- **A nonzero pending record assignable to an in-zone birth is assignable to it only** (its anchor
lies in that guard, inside `V`; at the other birth it lies in the guard or off `V`). -/
theorem uniq_pend {P : PX.Params} {Zs : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    {V : Finset (Fin L)} (gs : QUSv.GuardSepZ P Zs bs V) {τ τ' : TIx L bs}
    (hV : clip L (I1VCompose.tS τ) ⊆ V) {q : Zs.st.pend.idx} (h : AsgPend P Zs (tC τ) q)
    (h' : AsgPend P Zs (tC τ') q) (h0 : (Zs.st.pend.entry q).op ≠ 0) : τ = τ' := by
  by_contra hne
  have hA := ((gs.asg _ (List.get_mem _ _) τ.2 hV).pend q h h0).1
  have hB := ((gs.out _ (List.get_mem _ _) τ'.2).pend q h' h0).1
  have ha : (Zs.st.pend.entry q).anchor ∈ I1RLDefs.pSupp Zs q := by
    unfold I1RLDefs.pSupp
    exact Finset.mem_insert_self _ _
  have h1 := hA ha
  rcases Finset.mem_union.1 (hB ha) with h2 | h2
  · exact Finset.disjoint_left.1 (gs.sep τ τ' hne) h1 h2
  · exact Finset.mem_compl.1 h2 (hV h1)

variable (P : PX.Params) (D : Diag L) (Zs : GState L) (R' : PP.Reg)
  (bs : List (PP.Iv × PP.Iv × PP.Iv))

/-- **At an in-zone birth the table sum is the birth matrix** (zone form of `I1VFrame.Atab_eq`, with no
global separation (BS)). -/
theorem atab_eq_in {V : Finset (Fin L)} (gs : QUSv.GuardSepZ P Zs bs V) (τ : TIx L bs)
    (hV : clip L (I1VCompose.tS τ) ⊆ V) :
    (stepData P D Zs R' bs).Atab τ = birthOp P Zs (tC τ) (tB τ) := by
  unfold StrongData.Atab birthOp
  congr 1
  · have hiff : ∀ j : Zs.st.aIdx, (stepData P D Zs R' bs).asgA j = some τ ↔ AsgAtom Zs (tB τ) j := by
      intro j
      constructor
      · exact QUSv.asgA_some P D Zs R' bs
      · intro hj
        show (if h : ∃ τ' : TIx L bs, AsgAtom Zs (tB τ') j then some (Classical.choose h) else none) =
          some τ
        rw [dite_eq_left ⟨τ, hj⟩]
        exact congrArg some (uniq_atom gs hV hj (Classical.choose_spec (⟨τ, hj⟩ :
          ∃ τ' : TIx L bs, AsgAtom Zs (tB τ') j))).symm
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((hiff j).1 h1) h2
    · exact absurd ((hiff j).2 h2) h1
    · rfl
  · refine tsum_congr fun q => ?_
    by_cases h0 : (Zs.st.pend.entry q).op = 0
    · split_ifs <;> first | rfl | exact h0 | exact h0.symm
    · by_cases hq : AsgPend P Zs (tC τ) q
      · rw [ite_eq_left hq, ite_eq_left]
        · rfl
        show (if h : ∃ τ' : TIx L bs, AsgPend P Zs (tC τ') q then some (Classical.choose h) else none) =
          some τ
        rw [dite_eq_left ⟨τ, hq⟩]
        exact congrArg some (uniq_pend gs hV hq (Classical.choose_spec (⟨τ, hq⟩ :
          ∃ τ' : TIx L bs, AsgPend P Zs (tC τ') q)) h0).symm
      · rw [ite_eq_right hq, ite_eq_right]
        exact fun h => hq (QUSv.asgQ_some P D Zs R' bs h)

/-- The new cells of the births are distinct (guards of one clock are disjoint, the new cell is the
guard). -/
theorem cell_inj {V : Finset (Fin L)} (gs : QUSv.GuardSepZ P Zs bs V)
    (hcell : ∀ τ : TIx L bs, (sPart L R').cell (sCell R' bs τ) = clip L (I1VCompose.tS τ))
    {τ τ' : TIx L bs} (h : sCell R' bs τ = sCell R' bs τ') : τ = τ' := by
  by_contra hne
  have e : clip L (I1VCompose.tS τ) = clip L (I1VCompose.tS τ') := by rw [← hcell, ← hcell, h]
  obtain ⟨y, hy⟩ := τ.2
  have hyS : y ∈ clip L (I1VCompose.tS τ) := clip_mono (gs.BS _ (List.get_mem _ _)) hy
  exact Finset.disjoint_left.1 (gs.sep τ τ' hne) hyS (e ▸ hyS)

/-- The rotation of the cell of a birth is that birth's rotation. -/
theorem T_cell {V : Finset (Fin L)} (gs : QUSv.GuardSepZ P Zs bs V)
    (hcell : ∀ τ : TIx L bs, (sPart L R').cell (sCell R' bs τ) = clip L (I1VCompose.tS τ))
    (τ : TIx L bs) : (stepData P D Zs R' bs).T (sCell R' bs τ) = sRot P D Zs (tC τ) (tB τ) := by
  rw [I1VFrame.T_eq]
  split_ifs with hex
  · rw [cell_inj P Zs R' bs gs hcell (Classical.choose_spec hex)]
  · exact absurd ⟨τ, rfl⟩ hex

/-- **The birth matrix of an in-zone birth acts on its guard** (QUSv's `asg_items`). -/
theorem birthOp_in {V : Finset (Fin L)} (h : QUSv.ZInv V Zs.st) (gs : QUSv.GuardSepZ P Zs bs V)
    (τ : TIx L bs) (hV : clip L (I1VCompose.tS τ) ⊆ V) :
    MFI.SupportedOn (clip L (I1VCompose.tS τ)) (birthOp P Zs (tC τ) (tB τ)) := by
  have hi := QUSv.asg_items P Zs h subset_rfl (gs.asg _ (List.get_mem _ _) τ.2 hV) (Or.inl hV)
  exact QUSv.birthOp_suppG P Zs hi.1 hi.2

/-- **The rotation of an in-zone birth acts on its guard.** -/
theorem sRot_in {V : Finset (Fin L)} (h : QUSv.ZInv V Zs.st) (gs : QUSv.GuardSepZ P Zs bs V)
    (τ : TIx L bs) (hV : clip L (I1VCompose.tS τ) ⊆ V) :
    MFI.SupportedOn (clip L (I1VCompose.tS τ)) (sRot P D Zs (tC τ) (tB τ)).val :=
  I1VFrame.sRot_supp P D Zs (clip_mono (gs.BS _ (List.get_mem _ _))) (birthOp_in P Zs bs h gs τ hV)

/-- **`F_τ = T_B K_B T_B^*` at an in-zone birth** (zone form of `PX.DT.Ftab_eq`): every other cell
rotation acts on its own cell or off the zone after the step (`QUSv.gateDich_of`), so it misses the new
cell of `τ`, which lies in that zone. -/
theorem ftab_eq_in {V : Finset (Fin L)} (h : QUSv.ZInv V Zs.st) (gs : QUSv.GuardSepZ P Zs bs V)
    (hcell : ∀ τ : TIx L bs, (sPart L R').cell (sCell R' bs τ) = clip L (I1VCompose.tS τ))
    (τ : TIx L bs) (hV : clip L (I1VCompose.tS τ) ⊆ V) :
    (stepData P D Zs R' bs).Ftab τ =
      (sRot P D Zs (tC τ) (tB τ)).val * birthOp P Zs (tC τ) (tB τ) *
        star (sRot P D Zs (tC τ) (tB τ)).val := by
  have hK := atab_eq_in P D Zs R' bs gs τ hV
  have hcS := hcell τ
  have hB := birthOp_in P Zs bs h gs τ hV
  have hX : MFI.SupportedOn ((sPart L R').cell (sCell R' bs τ)) ((stepData P D Zs R' bs).Atab τ) := by
    rw [hK, hcS]
    exact hB
  have hU : MFI.SupportedOn ((sPart L R').cell (sCell R' bs τ))
      ((stepData P D Zs R' bs).T (sCell R' bs τ)).val := by
    rw [T_cell P D Zs R' bs gs hcell, hcS]
    exact sRot_in P D Zs bs h gs τ hV
  have hG := QUSv.gateDich_of P D Zs R' bs h subset_rfl gs hcell
  have hZ' : (sPart L R').cell (sCell R' bs τ) ⊆ QUSv.zoneStep V bs := by
    rw [hcS]
    exact QUSv.guard_sub_zoneStep gs.sep τ hV
  have key := conj_gates_one ((sPart L R').cell (sCell R' bs τ)) ((sPart L R').cell_nonempty _)
    ((stepData P D Zs R' bs).T (sCell R' bs τ)) ((stepData P D Zs R' bs).Atab τ) hX hU
    ((sPart L R').parts (stepData P D Zs R' bs).T) (Partition.parts_pairwise _ _) (by
      intro x hx
      obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hx
      by_cases hc : c' = sCell R' bs τ
      · subst hc
        exact Or.inl ⟨rfl, rfl⟩
      · refine Or.inr ⟨(sPart L R').cell_disjoint hc, ?_⟩
        rcases hG c' with ⟨hT, -⟩ | hT
        · exact ⟨_, hT, (sPart L R').cell_disjoint hc⟩
        · exact ⟨_, hT, Finset.disjoint_left.2 fun y hy hy' => (Finset.mem_compl.1 hy) (hZ' hy')⟩)
  have e1 : (stepData P D Zs R' bs).Ftab τ =
      (BHComponents.gates ((sPart L R').parts (stepData P D Zs R' bs).T) : Op L) *
        (stepData P D Zs R' bs).Atab τ *
        star (BHComponents.gates ((sPart L R').parts (stepData P D Zs R' bs).T) : Op L) := rfl
  rw [e1, key, ite_eq_left ⟨_, List.mem_ofFn.2 ⟨sCell R' bs τ, rfl⟩, rfl⟩,
    T_cell P D Zs R' bs gs hcell, hK]

/-- **The birth matrix of an in-zone birth flips only inside `B`**: its atoms are booked inside the
zone, hence diagonal (`DiagZ`); its nonzero pending records act on their bases, inside `B` by (G4). -/
theorem flips_in {V : Finset (Fin L)} (h : QUSv.ZInv V Zs.st) (hd : DiagZ V Zs.st)
    (gs : QUSv.GuardSepZ P Zs bs V) (τ : TIx L bs) (hV : clip L (I1VCompose.tS τ) ⊆ V)
    (hg4 : ∀ q, AsgPend P Zs (tC τ) q → Zs.st.part.phys (Zs.st.pend.entry q).base ⊆ clip L (tB τ)) :
    BHFibers.flips (birthOp P Zs (tC τ) (tB τ)) ⊆ clip L (tB τ) := by
  intro j hj
  by_contra hjB
  obtain ⟨x, y, hxy, hj'⟩ := (Finset.mem_filter.1 hj).2
  apply hxy
  have hne : x ≠ y := fun h => hj' (h ▸ rfl)
  have hA := (gs.asg _ (List.get_mem _ _) τ.2 hV).atom
  have hBV : clip L (tB τ) ⊆ V := (clip_mono (gs.BS _ (List.get_mem _ _))).trans hV
  unfold birthOp
  rw [Matrix.add_apply, Matrix.sum_apply]
  have h1 : ∑ k ∈ univ.filter (fun k => AsgAtom Zs (tB τ) k), (Zs.st.atom k).op x y = 0 :=
    Finset.sum_eq_zero fun k hk =>
      hd k ((subset_union_left.trans (hA k (Finset.mem_filter.1 hk).2)).trans hV) hne
  rw [h1, zero_add]
  apply rsG_tsum_entry_zero
  intro q
  split_ifs with hq
  · have hb := hg4 q hq
    have hfl := flips_subset_of_supported ((h.pendIn q (hb.trans hBV)).mono hb)
    by_contra hz
    exact hjB (hfl (Finset.mem_filter.2 ⟨Finset.mem_univ _, x, y, hz, hj'⟩))
  · rfl

end Births

/-! ## The cell frames of the old cells inside a new cell -/

/-- **Concatenating the cell frames of distinct cells**: the product of their gates is an ordered product
of placed rotations (factors of distinct cells have disjoint guards). -/
theorem cellFrame_concat (X : PX.State L) (R : PP.Reg) :
    ∀ l : List (Fin X.part.n), l.Nodup → (∀ c ∈ l, CellFrame X R c) →
      ∃ lo : List (Fac L), (((l.map X.gate).prod : unitaryGroup (Config L) ℂ) : Op L) =
        (lo.map Fac.U).prod ∧ ListOK R lo ∧ ∀ f ∈ lo, ∃ c ∈ l, clip L f.S ⊆ X.part.cell c
  | [], _, _ => ⟨[], by simp, ⟨fun _ hf => absurd hf List.not_mem_nil, List.Pairwise.nil⟩,
      fun _ hf => absurd hf List.not_mem_nil⟩
  | c :: l, hnd, hfr => by
    rw [List.nodup_cons] at hnd
    obtain ⟨lc, hlc, hok, hin⟩ := hfr c List.mem_cons_self
    obtain ⟨lo, hlo, hok', hin'⟩ :=
      cellFrame_concat X R l hnd.2 fun c' hc' => hfr c' (List.mem_cons_of_mem _ hc')
    refine ⟨lc ++ lo, ?_, ⟨fun f hf => ?_, ?_⟩, fun f hf => ?_⟩
    · rw [List.map_cons, List.prod_cons, Submonoid.coe_mul, hlc, hlo, List.map_append,
        List.prod_append]
    · rcases List.mem_append.1 hf with hf | hf
      · exact hok.1 f hf
      · exact hok'.1 f hf
    · unfold Ordered
      rw [List.pairwise_append]
      refine ⟨hok.2, hok'.2, fun f hf g hg hm => absurd ?_ hm⟩
      obtain ⟨c', hc', hg'⟩ := hin' g hg
      have hcc : c ≠ c' := fun e => hnd.1 (e ▸ hc')
      exact Finset.disjoint_of_subset_left (hin f hf)
        (Finset.disjoint_of_subset_right hg' (X.part.cell_disjoint hcc))
    · rcases List.mem_append.1 hf with hf | hf
      · exact ⟨c, List.mem_cons_self, hin f hf⟩
      · obtain ⟨c', hc', h'⟩ := hin' f hf
        exact ⟨c', List.mem_cons_of_mem _ hc', h'⟩

/-! ## The six frame clauses through the step -/

section Main
variable (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (c : PP.StepCfg) {V : Finset (Fin L)}
  {Zs : GState L} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ} {bs : List (PP.Iv × PP.Iv × PP.Iv)}

/-- A new cell inside the zone after the step that carries a birth carries an in-zone birth. -/
theorem guard_in_of_cell (hs : StepZ W.P c V Zs F bs) (τ : TIx L bs)
    {Z' : Finset (Fin L)} (hZ' : Z' = QUSv.zoneStep V bs)
    (hc : (sPart L (cc (commitBs c F bs))).cell (sCell (cc (commitBs c F bs)) bs τ) ⊆ Z') :
    clip L (I1VCompose.tS τ) ⊆ V := by
  rw [hs.cellS τ, hZ'] at hc
  exact hc.trans (QUSv.zoneStep_sub V bs)

/-- **`fa` through the step** (F6). -/
theorem fa_step (h : ZC V ⟨Zs, F, gt⟩) (hs : StepZ W.P c V Zs F bs) :
    FAZ (QUSv.zoneStep V bs) (opStep W.P D c Zs F bs).1.st := by
  have hZV := QUSv.zoneStep_sub V bs
  have hG := QUSv.gateDich_of W.P D Zs (cc (commitBs c F bs)) bs h.s subset_rfl hs.gs hs.cellS
  intro (c' : Fin (sPart L (cc (commitBs c F bs))).n)
  show SuppZ _ _ ((((stepData W.P D Zs (cc (commitBs c F bs)) bs).T c' : unitaryGroup (Config L) ℂ) :
    Op L) * (((stepData W.P D Zs (cc (commitBs c F bs)) bs).oldGates c' : unitaryGroup (Config L) ℂ) :
    Op L))
  have hO : ∀ c0 ∈ (List.finRange Zs.st.part.n).filter
      (fun c0 => decide (Zs.st.part.cell c0 ⊆ (sPart L (cc (commitBs c F bs))).cell c')),
      Zs.st.part.cell c0 ⊆ (sPart L (cc (commitBs c F bs))).cell c' :=
    fun c0 h0 => of_decide_eq_true (List.mem_filter.1 h0).2
  refine ⟨IntervalAverage.SupportedOn.mul' ?_ ?_, fun hc => IntervalAverage.SupportedOn.mul' ?_ ?_⟩
  · rcases hG c' with ⟨hT, -⟩ | hT
    · exact hT.mono subset_union_left
    · exact hT.mono subset_union_right
  · unfold StrongData.oldGates
    apply PX.list_prod_supported
    intro U hU
    obtain ⟨c0, hc1, rfl⟩ := List.mem_map.1 hU
    exact ((h.fa c0).1).mono
      (Finset.union_subset_union (hO c0 hc1) (Finset.compl_subset_compl.2 hZV))
  · rw [I1VFrame.T_eq]
    split_ifs with hex
    · have hc' : sCell (cc (commitBs c F bs)) bs (Classical.choose hex) = c' :=
        Classical.choose_spec hex
      have hV := guard_in_of_cell W c hs (Classical.choose hex) rfl (by rw [hc']; exact hc)
      have e := hs.cellS (Classical.choose hex)
      rw [hc'] at e
      show MFI.SupportedOn ((sPart L (cc (commitBs c F bs))).cell c') _
      rw [e]
      exact sRot_in W.P D Zs bs h.s hs.gs _ hV
    · exact IntervalAverage.supportedOn_one _
  · unfold StrongData.oldGates
    apply PX.list_prod_supported
    intro U hU
    obtain ⟨c0, hc1, rfl⟩ := List.mem_map.1 hU
    exact ((h.fa c0).2 ((hO c0 hc1).trans (hc.trans hZV))).mono (hO c0 hc1)

/-- **`dg` through the step** (D3). -/
theorem dg_step (h : ZC V ⟨Zs, F, gt⟩) (hs : StepZ W.P c V Zs F bs) :
    DiagZ (QUSv.zoneStep V bs) (opStep W.P D c Zs F bs).1.st := by
  have hZV := QUSv.zoneStep_sub V bs
  rintro (j | τ) hj
  · have hsub := Zs.st.part.phys_subset_rebook (sPart L (cc (commitBs c F bs))) (Zs.st.atom j.1).book
    exact h.dg j.1 ((hsub.trans hj).trans hZV)
  · have hj' : (sPart L (cc (commitBs c F bs))).phys {sCell (cc (commitBs c F bs)) bs τ} ⊆
        QUSv.zoneStep V bs := hj
    rw [Partition.phys_singleton] at hj'
    have hV := guard_in_of_cell W c hs τ rfl hj'
    show ((stepData W.P D Zs (cc (commitBs c F bs)) bs).Ftab τ).IsDiag
    rw [ftab_eq_in W.P D Zs _ bs h.s hs.gs hs.cellS τ hV]
    exact controlled_diag D (clip L (tB τ)) _ (I1VFrame.birthOp_herm W.P Zs hs.herm _ _)
      (flips_in W.P Zs bs h.s h.dg hs.gs τ hV (hs.g4 τ hV))

/-- (S4) for the bare atoms: an unassigned bare atom commutes with the rotation of the step. -/
theorem bare_comm (hs : StepZ W.P c V Zs F bs)
    (j : {j // (stepData W.P D Zs (cc (commitBs c F bs)) bs).asgA j = none})
    (src : Fin L ⊕ Fin (L + 1)) (hk : (Zs.st.atom j.1).kind = .bare src) :
    Commute (Zs.st.atom j.1).op ((stepData W.P D Zs (cc (commitBs c F bs)) bs).Tall : Op L) := by
  obtain ⟨hd, hsupp, hbk⟩ := hs.bare j.1 src hk
  have hna := I1MStep.not_asg_of_none W.P D Zs (cc (commitBs c F bs)) bs j.2
  have hnt : ¬ (Zs.st.atom j.1).IsTable := by
    rintro ⟨K, ρ, hK⟩
    rw [hk] at hK
    cases hK
  have hdis : ∀ τ : TIx L bs, Disjoint (PX.bareSites src) (clip L (tB τ)) := fun τ =>
    Finset.disjoint_of_subset_left hbk
      (I1UBirth.disjoint_phys fun hc => hna ⟨τ, (I1UBirth.asgAtom_iff hnt).2 hc⟩)
  exact (I1VCompose.commute_Tall W.P D Zs (cc (commitBs c F bs)) bs hd hsupp hdis).symm

/-- **`j5` through the step** (D3). -/
theorem j5_step (h : ZC V ⟨Zs, F, gt⟩) (hs : StepZ W.P c V Zs F bs) :
    J5Z (QUSv.zoneStep V bs) (opStep W.P D c Zs F bs).1.st := by
  have hZV := QUSv.zoneStep_sub V bs
  have hsub : ∀ K : Finset (Fin Zs.st.part.n),
      Zs.st.part.phys K ⊆ (sPart L (cc (commitBs c F bs))).phys
        (Zs.st.part.rebook (sPart L (cc (commitBs c F bs))) K) :=
    fun K => Zs.st.part.phys_subset_rebook _ K
  refine ⟨?_, ?_⟩
  · rintro (j | τ) src i hk hin hout
    · rcases i with i | q
      · exact I1MStep.commute_conj _ (bare_comm W D c hs j src hk)
          (h.j5.ord j.1 src i hk ((hsub _).trans (hin.trans hZV)) fun hs' => hout (hs'.trans (hsub _)))
      · exact I1MStep.commute_conj _ (bare_comm W D c hs j src hk)
          (h.j5.pend j.1 src q.1 hk ((hsub _).trans (hin.trans hZV))
            fun hs' => hout (hs'.trans (hsub _)))
    · change AtomKind.table _ _ = AtomKind.bare src at hk
      cases hk
  · rintro (j | τ) src q hk hin hout
    · exact I1MStep.commute_conj _ (bare_comm W D c hs j src hk)
        (h.j5.pend j.1 src q.1 hk ((hsub _).trans (hin.trans hZV)) fun hs' => hout (hs'.trans (hsub _)))
    · change AtomKind.table _ _ = AtomKind.bare src at hk
      cases hk

/-- **`tab` through the step** (F6). -/
theorem tab_step (h : ZC V ⟨Zs, F, gt⟩) (hs : StepZ W.P c V Zs F bs) :
    TabLocZ (QUSv.zoneStep V bs) (opStep W.P D c Zs F bs).1.st (opStep W.P D c Zs F bs).2 := by
  have hZV := QUSv.zoneStep_sub V bs
  intro Pc hPc hg
  rcases PX.DT.regIn_after hs.clock hPc with ⟨hPc', hk⟩ | ⟨τ, rfl⟩
  · show Loc _ (PX.DT.wtab (I1TStep.gS W D c Zs F bs).out.st _)
    rw [PX.DT.wtab_keep D hs.clock hPc' hk]
    exact h.tab Pc hPc' (hg.trans hZV)
  · have hV : clip L (I1VCompose.tS τ) ⊆ V := hg.trans hZV
    show Loc (clip L (I1VCompose.tS τ)) (PX.DT.wtab (I1TStep.gS W D c Zs F bs).out.st (clip L (tB τ)))
    rw [PX.DT.wtab_new D hs.clock τ]
    show Loc _ ((stepData W.P D Zs (cc (commitBs c F bs)) bs).Ftab τ)
    rw [ftab_eq_in W.P D Zs _ bs h.s hs.gs hs.cellS τ hV]
    have hB := birthOp_in W.P Zs bs h.s hs.gs τ hV
    have hU := sRot_in W.P D Zs bs h.s hs.gs τ hV
    exact IntervalAverage.SupportedOn.mul' (IntervalAverage.SupportedOn.mul' hU hB)
      (IntervalAverage.SupportedOn.star' hU)

/-- **`gap` through the step** (F6). -/
theorem gap_step (par : I1FRun.Params) (hϑ : par.ϑ = W.ϑ) (h : ZC V ⟨Zs, F, gt⟩)
    (hs : StepZ W.P c V Zs F bs) :
    GapZ (QUSv.zoneStep V bs) (opStep W.P D c Zs F bs).1.st (opStep W.P D c Zs F bs).2
      (setGates W ω o Zs gt bs) := by
  have hZV := QUSv.zoneStep_sub V bs
  intro Pc hPc hg
  rcases PX.DT.regIn_after hs.clock hPc with ⟨hPc', hk⟩ | ⟨τ, rfl⟩
  · have hsurv := (I1TStep.keep_iff hs.clock hPc').mp hk
    have hgt : setGates W ω o Zs gt bs Pc.iv = gt Pc.iv := by
      refine I1TStepAux.setGates_apply W ω o Zs bs gt Pc.iv fun q hq e => hsurv q hq ?_
      rw [e]
      exact ⟨le_rfl, le_rfl⟩
    show (setGates W ω o Zs gt bs Pc.iv).1 ≠ 0 → (setGates W ω o Zs gt bs Pc.iv).2 ≠ 0 ∧
      ∀ z z' : Config L, (∀ i, i ∉ clip L Pc.iv → z i = z' i) → z ≠ z' →
        |(setGates W ω o Zs gt bs Pc.iv).2| <
          |(PX.DT.wtab (I1TStep.gS W D c Zs F bs).out.st (clip L Pc.iv) z z).re -
            (PX.DT.wtab (I1TStep.gS W D c Zs F bs).out.st (clip L Pc.iv) z' z').re|
    rw [hgt, PX.DT.wtab_keep D hs.clock hPc' hk]
    exact h.gap Pc hPc' (hg.trans hZV)
  · have hV : clip L (I1VCompose.tS τ) ⊆ V := hg.trans hZV
    have hgt : setGates W ω o Zs gt bs (bs.get τ.1).2.1 = birthGate W ω o Zs (bs.get τ.1) :=
      I1TStepAux.setGates_at W ω o Zs bs gt _ (List.get_mem _ _) (I1TStep.B_unique hs.clock τ)
    show (setGates W ω o Zs gt bs (bs.get τ.1).2.1).1 ≠ 0 →
      (setGates W ω o Zs gt bs (bs.get τ.1).2.1).2 ≠ 0 ∧
      ∀ z z' : Config L, (∀ i, i ∉ clip L (tB τ) → z i = z' i) → z ≠ z' →
        |(setGates W ω o Zs gt bs (bs.get τ.1).2.1).2| <
          |(PX.DT.wtab (I1TStep.gS W D c Zs F bs).out.st (clip L (tB τ)) z z).re -
            (PX.DT.wtab (I1TStep.gS W D c Zs F bs).out.st (clip L (tB τ)) z' z').re|
    rw [hgt, PX.DT.wtab_new D hs.clock τ]
    show _ → _ ∧ ∀ z z' : Config L, _ → _ → _ <
      |(((stepData W.P D Zs (cc (commitBs c F bs)) bs).Ftab τ) z z).re -
        (((stepData W.P D Zs (cc (commitBs c F bs)) bs).Ftab τ) z' z').re|
    rw [ftab_eq_in W.P D Zs _ bs h.s hs.gs hs.cellS τ hV]
    intro hχ
    have hA := birthOp_in W.P Zs bs h.s hs.gs τ hV
    have hχ' : par.ϑ (gSum (birthOp W.P Zs (tC τ) (tB τ)) (clip L (tB τ))
        (clip L (I1VCompose.tS τ)) (gB W ω o L Zs.st.k (I1VCompose.tS τ))) ≠ 0 := by
      rw [hϑ]
      exact hχ
    exact PX.DT.gap_of_gate par D τ.2 hA (flips_in W.P Zs bs h.s h.dg hs.gs τ hV (hs.g4 τ hV)) hχ'

/-- **`fr` through the step** (F6): for a new cell inside the zone, the rotation of its birth (if any)
in front of the concatenated frames of the old cells inside it. -/
theorem fr_step (h : ZC V ⟨Zs, F, gt⟩) (hs : StepZ W.P c V Zs F bs) :
    FrameZ (QUSv.zoneStep V bs) (opStep W.P D c Zs F bs).1.st (opStep W.P D c Zs F bs).2 := by
  have hZV := QUSv.zoneStep_sub V bs
  intro (c' : Fin (sPart L (cc (commitBs c F bs))).n) hc'
  have hc'' : (sPart L (cc (commitBs c F bs))).cell c' ⊆ QUSv.zoneStep V bs := hc'
  -- the old cells inside `c'`
  have hO : ∀ c0 ∈ (List.finRange Zs.st.part.n).filter
      (fun c0 => decide (Zs.st.part.cell c0 ⊆ (sPart L (cc (commitBs c F bs))).cell c')),
      Zs.st.part.cell c0 ⊆ (sPart L (cc (commitBs c F bs))).cell c' :=
    fun c0 h0 => of_decide_eq_true (List.mem_filter.1 h0).2
  obtain ⟨lo, hlo, hok, hin⟩ := cellFrame_concat Zs.st F
    ((List.finRange Zs.st.part.n).filter
      (fun c0 => decide (Zs.st.part.cell c0 ⊆ (sPart L (cc (commitBs c F bs))).cell c')))
    ((List.nodup_finRange _).filter _)
    (fun c0 h0 => h.fr c0 ((hO c0 h0).trans (hc''.trans hZV)))
  -- the new factor
  have hnew : ∃ nl : List (Fac L),
      ((stepData W.P D Zs (cc (commitBs c F bs)) bs).T c' : Op L) = (nl.map Fac.U).prod ∧
      (∀ f ∈ nl, FacOK f ∧ ∃ q ∈ bs, f.B = q.2.1 ∧ f.S = q.2.2) ∧
      nl.Pairwise (fun f g => Disjoint (clip L f.S) (clip L g.S)) ∧
      ∀ f ∈ nl, clip L f.S ⊆ (sPart L (cc (commitBs c F bs))).cell c' := by
    rw [I1VFrame.T_eq]
    split_ifs with hex
    · have hc1 : sCell (cc (commitBs c F bs)) bs (Classical.choose hex) = c' :=
        Classical.choose_spec hex
      have hV := guard_in_of_cell W c hs (Classical.choose hex) rfl (by rw [hc1]; exact hc'')
      refine ⟨[⟨(sRot W.P D Zs (tC (Classical.choose hex)) (tB (Classical.choose hex)) : Op L),
        tB (Classical.choose hex), I1VCompose.tS (Classical.choose hex)⟩], by simp, ?_,
        List.pairwise_singleton _ _, ?_⟩
      · intro f hf
        rw [List.mem_singleton] at hf
        subst hf
        refine ⟨⟨I1VCompose.isU_coe _, sRot_in W.P D Zs bs h.s hs.gs _ hV, ?_,
          (Classical.choose hex).2, hs.clock.BS _ (List.get_mem _ _)⟩,
          bs.get (Classical.choose hex).1, List.get_mem _ _, rfl, rfl⟩
        intro i hi
        unfold sRot
        exact controlled_commute_diag (S := {i})
          (Finset.disjoint_singleton_left.2 (Finset.mem_sdiff.1 hi).2) _ _ (I1VFrame.Zs_isDiag i)
          (I1FTens.loc_Zs i)
      · intro f hf
        rw [List.mem_singleton] at hf
        subst hf
        have e := hs.cellS (Classical.choose hex)
        rw [hc1] at e
        rw [e]
    · exact ⟨[], by simp, by simp, List.Pairwise.nil, by simp⟩
  obtain ⟨nl, hnl, hn, hnd, hnc⟩ := hnew
  have hL := listOK_step c F bs hs.clock.gsub hs.clock.K3 (I1H5Frame.apart_pairwise hs.clock)
    hs.clock.BS hok nl hn hnd
  refine ⟨nl ++ lo, ?_, hL, fun f hf => ?_⟩
  · show ((stepData W.P D Zs (cc (commitBs c F bs)) bs).T c' : Op L) *
        ((stepData W.P D Zs (cc (commitBs c F bs)) bs).oldGates c' : Op L) = _
    rw [hnl, List.map_append, List.prod_append]
    congr 1
  · rcases List.mem_append.1 hf with hf | hf
    · exact hnc f hf
    · obtain ⟨c0, h0, hf'⟩ := hin f hf
      exact hf'.trans (hO c0 h0)

end Main

end S

/-! ## Headlines -/

/-- **F6 + D3 (with D1): the zone bundle through the strong step.** If the state `Zs` after the pass
(register `F`, gates `gt`) carries `ZC V`, and the step hypotheses `StepZ` hold at `V`, then the state
after the step carries `ZC (QUSv.zoneStep V bs)`. -/
theorem zc_step (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (c : PP.StepCfg)
    (par : I1FRun.Params) (hϑ : par.ϑ = W.ϑ) {V : Finset (Fin L)} {Zs : GState L} {F : PP.Reg}
    {gt : PP.Iv → ℝ × ℝ} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    (h : ZC V ⟨Zs, F, gt⟩) (hs : StepZ W.P c V Zs F bs) :
    ZC (QUSv.zoneStep V bs)
      ⟨(opStep W.P D c Zs F bs).1, (opStep W.P D c Zs F bs).2, setGates W ω o Zs gt bs⟩ :=
  ⟨QUSv.zinv_step_box W.P D Zs _ bs h.s subset_rfl hs.gs hs.cellS, S.fa_step W D c h hs,
    S.dg_step W D c h hs, S.j5_step W D c h hs, S.tab_step W D c h hs,
    S.gap_step W D ω o c par hϑ h hs, S.fr_step W D c h hs⟩

/-- **F6 + D3 along the completed run**: one clock `wStepC` from `ZC V` of the state after the
completed pass. -/
theorem zc_wStepC (par : I1FRun.Params) (W : WPar) (hϑ : par.ϑ = W.ϑ) (D : Diag L) (ω : Disorder)
    (o : ℤ) {bs : List (PP.Iv × PP.Iv × PP.Iv)} {x : WSt L} {V : Finset (Fin L)}
    (h : ZC V ⟨PX.FC.wPassC par W x, x.F, x.gt⟩)
    (hs : StepZ W.P (cfg W.par x.Y.st.k) V (PX.FC.wPassC par W x) x.F bs) :
    ZC (QUSv.zoneStep V bs) (PX.FC.wStepC par W D ω o bs x) :=
  zc_step W D ω o _ par hϑ h hs

/-- `BareF` is kept by the step (`S.bareF_step`). -/
theorem bareF_step (P : PX.Params) (D : Diag L) (c : PP.StepCfg) {Zs : GState L} {F : PP.Reg}
    {bs : List (PP.Iv × PP.Iv × PP.Iv)} (hb : BareF Zs.st) : BareF (opStep P D c Zs F bs).1.st := by
  rintro (j | τ) src hk
  · obtain ⟨h1, h2, h3⟩ := hb j.1 src hk
    exact ⟨h1, h2, h3.trans (Zs.st.part.phys_subset_rebook _ _)⟩
  · change AtomKind.table _ _ = AtomKind.bare src at hk
    cases hk

end QUZ
