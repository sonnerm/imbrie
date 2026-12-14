import imbrie.QULfSplit
import imbrie.I1FTens
import imbrie.I1TCover

/-! # QUZfZero · the zeroed frame surrogate of a state and its frame resolution (worker QUZ, block Z1)

Round of 2026-12-08 00:25. Plan: `imbrie/QU_PLAN_COLLAR.md` §3, F1–F3. Log: `imbrie/QU_Z_log.md`.

On the local run of a row the global frame invariants of DT (`PX.DT.FrameRes` of the whole core list) can
fail at the collar. What the pass reads of the frame concerns the cells inside a ZONE `Z` only. This file
builds the device that turns zone-form hypotheses into upstream's GLOBAL statement about another state:

* `conj_two`: conjugating an operator local on `T` by two products of unitaries gives the same result (and
  a result local on `T`) when, factor by factor, the two unitaries are equal and local on `T`, or both are
  supported off `T`;
* `InZ Z X K` (the sites `K` lie in one cell that lies in `Z`), `zeroF Z X` (**the frame surrogate**: the
  gate of every cell not inside `Z` replaced by `1`; the operator of every atom replaced by `0`, except the
  tables whose core is `InZ`; same partition, same index types, same kinds and bookings), `gtZ` (gate `0`
  at the cores that are not `InZ`), `wtab_zeroF`;
* `FAZ Z X` ((F-a) in zone form: every gate is supported on its cell plus `Zᶜ`, and on its cell when the
  cell lies in `Z`), `rel_in`, `rel_out`, `faz_zeroF`, **`phys_zeroF`** (an operator local on cells inside
  the zone has the same physical value in the state and in its surrogate), `phys_loc_out`;
* `FrZ Z X F gt` (the zone-form frame hypotheses) and **`frameRes_zeroF`**: upstream's `DT.frameRes_of`
  applies to the surrogate, GLOBALLY. No DT lemma is re-proved. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open Finset

namespace QUZf

open MBL ImbrieModel PX PX.RS I1FTens I1TCover PX.DT

variable {L : ℕ}

/-! ## 1. Conjugation by two products of unitaries -/

/-- **The relation of two unitaries relative to a set `T`**: equal and local on `T`, or both supported
off `T`. -/
def Rel (T : Finset (Fin L)) (g g' : Op L) : Prop :=
  (g = g' ∧ Loc T g) ∨ ((∃ X, Loc X g ∧ Disjoint X T) ∧ (∃ X', Loc X' g' ∧ Disjoint X' T))

/-- **Conjugation by two related products.** If `A` is local on `T` and the two families are related
relative to `T` at every index, the two conjugates `V^* A V`, `V'^* A V'` by the products over any list
are equal, and local on `T`. -/
theorem conj_two {ι : Type*} (T : Finset (Fin L)) (g g' : ι → Op L)
    (hu : ∀ j, I1UGate.IsU (g j)) (hu' : ∀ j, I1UGate.IsU (g' j)) (hR : ∀ j, Rel T (g j) (g' j)) :
    ∀ (cs : List ι) (A : Op L), Loc T A →
      star (cs.map g).prod * A * (cs.map g).prod = star (cs.map g').prod * A * (cs.map g').prod ∧
        Loc T (star (cs.map g).prod * A * (cs.map g).prod) := by
  intro cs
  induction cs with
  | nil =>
    intro A hA
    refine ⟨rfl, ?_⟩
    simpa only [List.map_nil, List.prod_nil, star_one, one_mul, mul_one] using hA
  | cons j cs ih =>
    intro A hA
    have key : star (g j) * A * g j = star (g' j) * A * g' j ∧ Loc T (star (g j) * A * g j) := by
      rcases hR j with ⟨he, hl⟩ | ⟨⟨X, hX, hd⟩, ⟨X', hX', hd'⟩⟩
      · rw [← he]
        exact ⟨rfl, ((I1UGate.loc_star hl).mul hA).mul hl⟩
      · have c1 : Commute (g j) A := hX.commute hA hd
        have c2 : Commute (g' j) A := hX'.commute hA hd'
        have e1 : star (g j) * A * g j = A := by
          rw [mul_assoc, ← c1.eq, ← mul_assoc, (hu j).1, one_mul]
        have e2 : star (g' j) * A * g' j = A := by
          rw [mul_assoc, ← c2.eq, ← mul_assoc, (hu' j).1, one_mul]
        rw [e1, e2]
        exact ⟨rfl, hA⟩
    obtain ⟨ih1, ih2⟩ := ih (star (g j) * A * g j) key.2
    have e : ∀ h : ι → Op L, star ((j :: cs).map h).prod * A * ((j :: cs).map h).prod =
        star (cs.map h).prod * (star (h j) * A * h j) * (cs.map h).prod := by
      intro h
      simp only [List.map_cons, List.prod_cons, star_mul, mul_assoc]
    rw [e g, e g']
    refine ⟨?_, ih2⟩
    rw [ih1, key.1]

/-! ## 2. The zone and the frame surrogate -/

/-- **`K` lies in one cell that lies in the zone.** -/
def InZ (Z : Finset (Fin L)) (X : State L) (K : Finset (Fin L)) : Prop :=
  ∃ c, K ⊆ X.part.cell c ∧ X.part.cell c ⊆ Z

/-- The atoms kept by the frame surrogate: the tables whose core is `InZ`. -/
def Keep (Z : Finset (Fin L)) (X : State L) (j : X.aIdx) : Prop :=
  ∃ K ρ, (X.atom j).kind = .table K ρ ∧ InZ Z X K

/-- **The frame surrogate of a state relative to a zone**: the gate of every cell not inside the zone is
`1`; the operator of every atom is `0`, except the tables whose core lies in a cell inside the zone.
Partition, index types, kinds, bookings, records and pending records are those of `X`. -/
@[reducible] def zeroF (Z : Finset (Fin L)) (X : State L) : State L :=
  { X with
    gate := fun c => if X.part.cell c ⊆ Z then X.gate c else 1
    atom := fun j => if Keep Z X j then X.atom j else { X.atom j with op := 0 } }

theorem zeroF_gate (Z : Finset (Fin L)) (X : State L) (c : Fin X.part.n) :
    (zeroF Z X).gate c = if X.part.cell c ⊆ Z then X.gate c else 1 := rfl

theorem zeroF_kind (Z : Finset (Fin L)) (X : State L) (j : X.aIdx) :
    ((zeroF Z X).atom j).kind = (X.atom j).kind := by
  show (if Keep Z X j then X.atom j else { X.atom j with op := 0 }).kind = _
  split_ifs <;> rfl

theorem zeroF_op (Z : Finset (Fin L)) (X : State L) (j : X.aIdx) :
    ((zeroF Z X).atom j).op = if Keep Z X j then (X.atom j).op else 0 := by
  show (if Keep Z X j then X.atom j else { X.atom j with op := 0 }).op = _
  split_ifs <;> rfl

/-- **The working tables of the surrogate**: the table of a core that is `InZ` is kept, every other one
is `0`. -/
theorem wtab_zeroF (Z : Finset (Fin L)) (X : State L) (K : Finset (Fin L)) :
    wtab (zeroF Z X) K = if InZ Z X K then wtab X K else 0 := by
  have hf : ∀ j : X.aIdx, IsTabOf (zeroF Z X) j K ↔ IsTabOf X j K := by
    intro j
    unfold IsTabOf
    rw [zeroF_kind]
  show (∑ j ∈ (univ : Finset X.aIdx).filter (fun j => IsTabOf (zeroF Z X) j K),
      ((zeroF Z X).atom j).op) = _
  rw [Finset.filter_congr (fun j _ => hf j)]
  by_cases hin : InZ Z X K
  · rw [ite_eq_left hin]
    unfold wtab
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨ρ, hρ⟩ := (Finset.mem_filter.1 hj).2
    rw [zeroF_op, ite_eq_left ⟨K, ρ, hρ, hin⟩]
  · rw [ite_eq_right hin]
    refine Finset.sum_eq_zero fun j hj => ?_
    obtain ⟨ρ, hρ⟩ := (Finset.mem_filter.1 hj).2
    have hk : ¬ Keep Z X j := by
      rintro ⟨K', ρ', hk, hin'⟩
      rw [hρ] at hk
      injection hk with e1 _
      exact hin (e1 ▸ hin')
    rw [zeroF_op, ite_eq_right hk]

/-- **The gate table of the surrogate**: gate `0` at the cores that are not `InZ` (their tables are `0`
there, so the gap clause asks nothing of them). -/
def gtZ (Z : Finset (Fin L)) (X : State L) (gt : PP.Iv → ℝ × ℝ) : PP.Iv → ℝ × ℝ := fun I =>
  if InZ Z X (clip L I) then gt I else (0, (gt I).2)

/-! ## 3. (F-a) in zone form and the physical values -/

/-- **(F-a) in zone form**: the gate of every cell is supported on the cell plus the outside of the zone,
and on the cell itself when the cell lies in the zone (`I1VFrame.FA` is the case `Z = univ`). -/
def FAZ (Z : Finset (Fin L)) (X : State L) : Prop :=
  ∀ c, Loc (X.part.cell c ∪ Zᶜ) (X.gate c : Op L) ∧
    (X.part.cell c ⊆ Z → Loc (X.part.cell c) (X.gate c : Op L))

/-- (F-a) gives its zone form at every zone. -/
theorem FAZ.of_FA {X : State L} (h : I1VFrame.FA X) (Z : Finset (Fin L)) : FAZ Z X :=
  fun c => ⟨Loc.mono (h c) subset_union_left, fun _ => h c⟩

/-- The zone form is weaker for a smaller zone. -/
theorem FAZ.anti {Z Z' : Finset (Fin L)} {X : State L} (h : FAZ Z X) (hZ : Z' ⊆ Z) : FAZ Z' X :=
  fun c => ⟨Loc.mono (h c).1 (Finset.union_subset_union subset_rfl (Finset.compl_subset_compl.2 hZ)),
    fun hc => (h c).2 (hc.trans hZ)⟩

theorem isU_gate (X : State L) (c : Fin X.part.n) : I1UGate.IsU (X.gate c : Op L) :=
  ⟨PX.star_mul_unitary _, PX.mul_star_unitary _⟩

theorem compl_disj {Z U : Finset (Fin L)} (hU : U ⊆ Z) : Disjoint Zᶜ U :=
  Finset.disjoint_left.2 fun _ hy hy' => (Finset.mem_compl.1 hy) (hU hy')

/-- **The gates of a state and of its surrogate, relative to cells inside the zone.** -/
theorem rel_in {Z : Finset (Fin L)} {X : State L} (hfa : FAZ Z X) (bk : Finset (Fin X.part.n))
    (hbk : X.part.phys bk ⊆ Z) (c : Fin X.part.n) :
    Rel (X.part.phys bk) (X.gate c : Op L) ((zeroF Z X).gate c : Op L) := by
  by_cases hc : c ∈ bk
  · have hcZ : X.part.cell c ⊆ Z := (X.part.cell_subset_phys hc).trans hbk
    left
    refine ⟨?_, Loc.mono ((hfa c).2 hcZ) (X.part.cell_subset_phys hc)⟩
    rw [zeroF_gate, ite_eq_left hcZ]
  · right
    have hd : Disjoint (X.part.cell c) (X.part.phys bk) := QULfSplit.cell_disj_phys hc
    by_cases hcZ : X.part.cell c ⊆ Z
    · refine ⟨⟨_, (hfa c).2 hcZ, hd⟩, ⟨_, ?_, hd⟩⟩
      rw [zeroF_gate, ite_eq_left hcZ]
      exact (hfa c).2 hcZ
    · refine ⟨⟨_, (hfa c).1, Finset.disjoint_union_left.2 ⟨hd, compl_disj hbk⟩⟩,
        ⟨∅, ?_, Finset.disjoint_empty_left _⟩⟩
      rw [zeroF_gate, ite_eq_right hcZ, OneMemClass.coe_one]
      exact loc_one ∅

/-- **The gates of a state relative to the complement of cells inside the zone.** -/
theorem rel_out {Z : Finset (Fin L)} {X : State L} (hfa : FAZ Z X) (bk : Finset (Fin X.part.n))
    (hbk : X.part.phys bk ⊆ Z) (c : Fin X.part.n) :
    Rel (X.part.phys bk)ᶜ (X.gate c : Op L) (X.gate c : Op L) := by
  by_cases hc : c ∈ bk
  · right
    have hcZ : X.part.cell c ⊆ Z := (X.part.cell_subset_phys hc).trans hbk
    have hl : Loc (X.part.phys bk) (X.gate c : Op L) :=
      Loc.mono ((hfa c).2 hcZ) (X.part.cell_subset_phys hc)
    exact ⟨⟨_, hl, disjoint_compl_right⟩, ⟨_, hl, disjoint_compl_right⟩⟩
  · left
    refine ⟨rfl, Loc.mono (hfa c).1 ?_⟩
    intro y hy
    rw [Finset.mem_compl]
    intro hyU
    rcases Finset.mem_union.1 hy with h | h
    · exact Finset.disjoint_left.1 (QULfSplit.cell_disj_phys hc) h hyU
    · exact (Finset.mem_compl.1 h) (hbk hyU)

/-- The surrogate satisfies the zone form of (F-a) (its gates are exact or `1`). -/
theorem faz_zeroF {Z : Finset (Fin L)} {X : State L} (hfa : FAZ Z X) : FAZ Z (zeroF Z X) := by
  intro (c : Fin X.part.n)
  show Loc (X.part.cell c ∪ Zᶜ) ((zeroF Z X).gate c : Op L) ∧
    (X.part.cell c ⊆ Z → Loc (X.part.cell c) ((zeroF Z X).gate c : Op L))
  rw [zeroF_gate]
  by_cases hcZ : X.part.cell c ⊆ Z
  · rw [ite_eq_left hcZ]
    exact hfa c
  · rw [ite_eq_right hcZ, OneMemClass.coe_one]
    exact ⟨loc_one _, fun _ => loc_one _⟩

/-- The surrogate satisfies (F-a) globally. -/
theorem fa_zeroF {Z : Finset (Fin L)} {X : State L} (hfa : FAZ Z X) : I1VFrame.FA (zeroF Z X) := by
  intro (c : Fin X.part.n)
  show Loc (X.part.cell c) ((zeroF Z X).gate c : Op L)
  rw [zeroF_gate]
  by_cases hcZ : X.part.cell c ⊆ Z
  · rw [ite_eq_left hcZ]
    exact (hfa c).2 hcZ
  · rw [ite_eq_right hcZ, OneMemClass.coe_one]
    exact loc_one _

/-- **Physical value against a second product of unitaries related gate by gate**: equal conjugates,
local on `T`. -/
theorem phys_two {X : State L} {T : Finset (Fin L)} (g' : Fin X.part.n → Op L)
    (hu' : ∀ c, I1UGate.IsU (g' c)) (hR : ∀ c, Rel T (X.gate c : Op L) (g' c)) {A : Op L}
    (hA : Loc T A) :
    I1OpPhys.phys X A = star ((List.finRange X.part.n).map g').prod * A *
        ((List.finRange X.part.n).map g').prod ∧ Loc T (I1OpPhys.phys X A) := by
  have h := conj_two T (fun c => (X.gate c : Op L)) g' (isU_gate X) hu' hR
    (List.finRange X.part.n) A hA
  unfold I1OpPhys.phys
  rw [I1VCompose.S_eq_prod X]
  exact h

/-- **An operator local on cells inside the zone has the same physical value in a state and in its frame
surrogate**, and that value is local on the same cells. -/
theorem phys_zeroF {Z : Finset (Fin L)} {X : State L} (hfa : FAZ Z X) (bk : Finset (Fin X.part.n))
    (hbk : X.part.phys bk ⊆ Z) {A : Op L} (hA : Loc (X.part.phys bk) A) :
    I1OpPhys.phys X A = I1OpPhys.phys (zeroF Z X) A ∧ Loc (X.part.phys bk) (I1OpPhys.phys X A) := by
  have h := phys_two (X := X) (fun c => ((zeroF Z X).gate c : Op L)) (isU_gate (zeroF Z X))
    (rel_in hfa bk hbk) hA
  refine ⟨?_, h.2⟩
  rw [h.1]
  show _ = star ((zeroF Z X).S : Op L) * A * ((zeroF Z X).S : Op L)
  rw [I1VCompose.S_eq_prod (zeroF Z X)]

/-- **An operator supported off cells inside the zone stays so in physical values.** -/
theorem phys_loc_out {Z : Finset (Fin L)} {X : State L} (hfa : FAZ Z X) (bk : Finset (Fin X.part.n))
    (hbk : X.part.phys bk ⊆ Z) {A : Op L} (hA : Loc (X.part.phys bk)ᶜ A) :
    Loc (X.part.phys bk)ᶜ (I1OpPhys.phys X A) :=
  (phys_two (X := X) (fun c => (X.gate c : Op L)) (isU_gate X) (rel_out hfa bk hbk) hA).2

/-! ## 4. The zone-form frame hypotheses and the frame resolution of the surrogate -/

/-- **The frame hypotheses in zone form** of a state `X` with register `F` and gate table `gt`, relative
to a zone `Z`. Global and free along every completed run: `herm`, `fbf`, the register clauses `disj`,
`ord`, `gcell`, `k3`. Zone clauses: `fa` ((F-a)), `tdiag` (the tables of the cores inside the zone are
diagonal), `tabIn` (they act on their guards), `tabOut` (every table acts on the cell of its guard plus
the outside of the zone), `gap` (the gap clause at the cores inside the zone), `fr` (the frame invariant
(H-1) of the surrogate: the gates of the cells inside the zone are an ordered product of placed
rotations). -/
structure FrZ (Z : Finset (Fin L)) (X : State L) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ) : Prop where
  fa : FAZ Z X
  herm : I1WHerm.HermSt X
  fbf : I1VFrame.FBf X F
  tdiag : ∀ j K ρ, (X.atom j).kind = .table K ρ → InZ Z X K → (X.atom j).op.IsDiag
  tabIn : ∀ Pc ∈ regIn (L := L) F, InZ Z X (clip L Pc.iv) →
    Loc (clip L Pc.guard) (wtab X (clip L Pc.iv))
  tabOut : ∀ Pc ∈ regIn (L := L) F, ∀ c, clip L Pc.guard ⊆ X.part.cell c →
    Loc (X.part.cell c ∪ Zᶜ) (wtab X (clip L Pc.iv))
  gap : ∀ Pc ∈ regIn (L := L) F, InZ Z X (clip L Pc.iv) → (gt Pc.iv).1 ≠ 0 → (gt Pc.iv).2 ≠ 0 ∧
    ∀ z z' : Config L, (∀ i, i ∉ clip L Pc.iv → z i = z' i) → z ≠ z' →
      |(gt Pc.iv).2| < |(wtab X (clip L Pc.iv) z z).re - (wtab X (clip L Pc.iv) z' z').re|
  fr : I1H5Frame.FrameInv (zeroF Z X) F
  disj : RegDisj F
  ord : RegOrd F
  gcell : ∀ Pc ∈ F.cores, (clip L Pc.iv).Nonempty → ∃ c, clip L Pc.guard ⊆ X.part.cell c
  k3 : ∀ Pc ∈ F.cores, Pc.iv.Sub Pc.guard

section Res
variable {Z : Finset (Fin L)} {X : State L} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ}

theorem fbf_zeroF (h : FrZ Z X F gt) : I1VFrame.FBf (zeroF Z X) F := by
  intro (c : Fin X.part.n) i hi
  show Commute ((zeroF Z X).gate c : Op L) (Zs i)
  rw [zeroF_gate]
  by_cases hcZ : X.part.cell c ⊆ Z
  · rw [ite_eq_left hcZ]
    exact h.fbf c i hi
  · rw [ite_eq_right hcZ, OneMemClass.coe_one]
    exact Commute.one_left _

theorem fc_zeroF (h : FrZ Z X F gt) : I1VFrame.FC (zeroF Z X) := by
  intro (j : X.aIdx)
  show (((zeroF Z X).atom j).op).IsDiag
  rw [zeroF_op]
  by_cases hk : Keep Z X j
  · rw [ite_eq_left hk]
    obtain ⟨K, ρ, hk1, hk2⟩ := hk
    exact h.tdiag j K ρ hk1 hk2
  · rw [ite_eq_right hk]
    exact Matrix.isDiag_zero

theorem herm_zeroF (h : FrZ Z X F gt) : I1WHerm.HermSt (zeroF Z X) := by
  refine ⟨h.herm.ord, h.herm.pend, fun (j : X.aIdx) => ?_⟩
  show star ((zeroF Z X).atom j).op = ((zeroF Z X).atom j).op
  rw [zeroF_op]
  by_cases hk : Keep Z X j
  · rw [ite_eq_left hk]
    exact h.herm.atom j
  · rw [ite_eq_right hk]
    exact star_zero _

theorem tabLoc_zeroF (h : FrZ Z X F gt) : TabLoc (zeroF Z X) F := by
  intro Pc hPc
  rw [wtab_zeroF]
  by_cases hin : InZ Z X (clip L Pc.iv)
  · rw [ite_eq_left hin]
    exact h.tabIn Pc hPc hin
  · rw [ite_eq_right hin]
    exact loc_zero _

theorem gapInv_zeroF (h : FrZ Z X F gt) : GapInv (zeroF Z X) F (gtZ Z X gt) := by
  intro Pc hPc hχ
  by_cases hin : InZ Z X (clip L Pc.iv)
  · have hg : gtZ Z X gt Pc.iv = gt Pc.iv := ite_eq_left hin
    rw [hg] at hχ ⊢
    rw [wtab_zeroF, ite_eq_left hin]
    exact h.gap Pc hPc hin hχ
  · have hg : gtZ Z X gt Pc.iv = (0, (gt Pc.iv).2) := ite_eq_right hin
    rw [hg] at hχ
    exact absurd rfl hχ

/-- **F1/F2: the frame of the surrogate is resolved, globally** (upstream's `DT.frameRes_of`, item F1
of DT, applied to the surrogate; nothing of DT is re-proved). -/
theorem frameRes_zeroF (h : FrZ Z X F gt) :
    FrameRes ((zeroF Z X).S : Op L) (coreList (zeroF Z X) F (gtZ Z X gt)) (eT (zeroF Z X) F) :=
  frameRes_of h.fr h.disj h.ord (fbf_zeroF h) (fc_zeroF h) (herm_zeroF h) (tabLoc_zeroF h)
    (gapInv_zeroF h)

end Res

end QUZf
