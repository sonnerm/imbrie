import imbrie.QULbHist
import imbrie.QULaMech
import imbrie.I1RLDefs

/-! # QULbF0 · `GuardSepR` against F0, and its state fields reduced to an explicit run fact (worker QULb)

Round of 2026-12-07 19:00, item 3, row `QULb`; log `QU_LB_log.md`.

**§1. F0 breaks `GuardSep` and not `GuardSepR` (`f0_sep`, `f0_sepF`, `f0_row`).** At clock 0 of a
completed (resp. formal) run from the canonical start at a mask hard at a site `x` (prefix depth `≥ 2`;
on the local run of a Type I row, `x` = the collar site `lo e`, `QULa.maskL_lo`), at a birth `(C, B, S)`
with `x + 1 ∈ B ⊆ S` and `S.lo = x` (the witness's guard when the witness is soft at `x`:
`QULa.witness_guard_lo` gives `x ≤ S.lo`, the bond atom `(x, x + 1)` gives `S.lo ≤ x`), and for every
value box `V` that contains neither `x` nor `x − 1` (every `V ⊆ Q`, `f0_row`):
1. `AsgIn (clip S)` fails (QULa's `not_asgIn_wPass0`), so `GuardSep` fails;
2. the guard does not lie inside `V`, so `GuardSepR.asg` is not asked at this birth;
3. the positive atom at `x` is assigned to `B` and its support (`buf {x} = {x − 1, x, x + 1}`) lies in
   `clip S ∪ Vᶜ`: it satisfies `GuardSepR.out`.

**§2. The explicit run fact (`Unmatched`, `asgR_transfer`, `asgStR_transfer`, `stepRestR_transfer`).**
`GuardSepR`'s assignment fields on a state `Z'` (the local completed or formal state after the pass) follow
from `GuardSep`'s `asg` on a state `Z` (the witness's completed state after the pass: proved at `F3`,
`QUGSep.stepRestC_runT`) through a correspondence `LocIso V' Z Z'` with equal values (the conclusion of
clause (iv) after the pass: `TwoRunsR.midLoc`, composed with `midCR`), plus `Unmatched`: the items of `Z'`
assigned to a birth whose support is NOT inside `V'` (the items the correspondence does not see, e.g. the
local atoms at the hard collar) lie in `clip S ∪ Vᶜ`, and in `clip S` when the guard lies in `V`. The F0
atom satisfies `Unmatched` (`f0_unmatched`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULb

open MBL ImbrieModel PX PX.PW PX.RS PX.SB PX.FC I1RLDefs
open Birth.Geometry (Ival)

variable {L : ℕ}

/-! ## 1. F0 -/

theorem mem_buf_point_iff {x y : Fin L} :
    y ∈ (buf (Ival.point (x.val : ℤ)) : Finset (Fin L)) ↔
      (x.val : ℤ) ≤ (y.val : ℤ) + 1 ∧ (y.val : ℤ) ≤ (x.val : ℤ) + 1 := by
  rw [buf, Finset.mem_filter]
  unfold Prefix.InBuffer
  rw [QULa.point_lo, QULa.point_hi]
  simp

/-- **`buf {x}` lies in `clip S ∪ Vᶜ`** when `S` covers `[x, x + 1]` and `x − 1 ∉ V`. -/
theorem buf_sub_clip_union {x : Fin L} {S : PP.Iv} {V : Finset (Fin L)} (hS1 : S.lo ≤ (x.val : ℤ))
    (hS2 : (x.val : ℤ) + 1 ≤ S.hi) (hV : ∀ y : Fin L, (y.val : ℤ) + 1 = x.val → y ∉ V) :
    (buf (Ival.point (x.val : ℤ)) : Finset (Fin L)) ⊆ clip L S ∪ Vᶜ := by
  intro y hy
  rw [mem_buf_point_iff] at hy
  by_cases h : (y.val : ℤ) + 1 = x.val
  · exact Finset.mem_union_right _ (Finset.mem_compl.2 (hV y h))
  · exact Finset.mem_union_left _ (mem_clip.2 ⟨by omega, by omega⟩)

/-- **The positive atom at a hard site `x` of the canonical start**: assigned to every `B` with
`x + 1 ∈ B`, booked on `buf {x}`, support inside `buf {x}` (QULa's roster lemmas, `QUGSep.posIn_fstartY`). -/
theorem f0_atom_start {P0 : Params} {n : Birth.Stage.Numerics} {μ : ℤ → Bool} {ω0 : Disorder} {o : ℤ}
    {plus : Config L} (hK : 2 ≤ PX.SB.K P0) {x : Fin L} (hx : μ (o + (x.val : ℤ)) = true)
    (hxL : x.val + 1 < L) {B : PP.Iv} (hB1 : B.lo ≤ (x.val : ℤ) + 1) (hB2 : (x.val : ℤ) + 1 ≤ B.hi) :
    ∃ j, AsgAtom (FC.fstartY P0 n μ ω0 o L plus) B j ∧
      aSupp (FC.fstartY P0 n μ ω0 o L plus) j ⊆ buf (Ival.point (x.val : ℤ)) ∧
      x ∈ aSupp (FC.fstartY P0 n μ ω0 o L plus) j := by
  obtain ⟨i, hi⟩ := QULa.exists_posIx (L := L) hK x hx
  obtain ⟨a, hk⟩ := QULa.start_posAtom_kind (n := n) (ω := ω0) (plus := plus) i hi
  have hb := QULa.start_posAtom_book (n := n) (ω := ω0) (plus := plus) i hi
  have hph : (FC.fstartY P0 n μ ω0 o L plus).st.part.phys
      ((FC.fstartY P0 n μ ω0 o L plus).st.atom (Sum.inr i)).book = buf (Ival.point (x.val : ℤ)) :=
    (phys_single (L := L) _).trans hb
  have hpos := QUGSep.posIn_fstartY P0 n μ ω0 o L plus (Sum.inr i) 2 a 1 _ hk
  rw [hph] at hpos
  have ha : I1RLStep.aset (FC.fstartY P0 n μ ω0 o L plus) (Sum.inr i) = buf (Ival.point (x.val : ℤ)) :=
    (QULa.aset_of_pos hk).trans hph
  have hsupp : aSupp (FC.fstartY P0 n μ ω0 o L plus) (Sum.inr i) ⊆ buf (Ival.point (x.val : ℤ)) := by
    unfold aSupp
    rw [hph, hk]
    exact Finset.union_subset subset_rfl hpos
  have hxA : x ∈ aSupp (FC.fstartY P0 n μ ω0 o L plus) (Sum.inr i) := by
    unfold aSupp
    rw [hph]
    exact Finset.mem_union_left _ (mem_buf_point_iff.2 ⟨by omega, by omega⟩)
  exact ⟨Sum.inr i, (I1RLStep.asgAtom_iff _ B _).2 (by rw [ha]; exact QULa.buf_inter_clip hxL hB1 hB2),
    hsupp, hxA⟩

/-- **F0 at the completed state after the pass of clock 0**: `GuardSep.asg` fails at the birth, the
guard is not inside `V`, and the atom at `x` satisfies `GuardSepR.out`'s condition. -/
theorem f0_sep (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (ω : Disorder) (F0 : PP.Reg)
    (H : I1Hist.Hist) (P : Params) {P0 : Params} {n : Birth.Stage.Numerics} {μ : ℤ → Bool}
    {ω0 : Disorder} {o : ℤ} {plus : Config L} (hK : 2 ≤ PX.SB.K P0) {x : Fin L}
    (hx : μ (o + (x.val : ℤ)) = true) (hx1 : 1 ≤ x.val) (hxL : x.val + 1 < L) {C B S : PP.Iv}
    (hB1 : B.lo ≤ (x.val : ℤ) + 1) (hB2 : (x.val : ℤ) + 1 ≤ B.hi) (hBS : B.Sub S)
    (hS : S.lo = (x.val : ℤ)) {V : Finset (Fin L)} (hxV : x ∉ V)
    (hpV : ∀ y : Fin L, (y.val : ℤ) + 1 = x.val → y ∉ V) :
    ¬ QPGLoc.AsgIn P (clip L S)
        (wPassC par W (wRunC par W D ω o (FC.fstartY P0 n μ ω0 o L plus) F0 H 0)) C B ∧
      ¬ clip L S ⊆ V ∧
      ∃ j, AsgAtom (wPassC par W (wRunC par W D ω o (FC.fstartY P0 n μ ω0 o L plus) F0 H 0)) B j ∧
        aSupp (wPassC par W (wRunC par W D ω o (FC.fstartY P0 n μ ω0 o L plus) F0 H 0)) j ⊆
          clip L S ∪ Vᶜ := by
  refine ⟨QULa.not_asgIn_wPass0 par W D ω F0 H P hK hx hx1 hxL hB1 hB2 hS.ge, fun h => ?_, ?_⟩
  · exact hxV (h (mem_clip.2 ⟨by omega, by have := hBS.2; omega⟩))
  · obtain ⟨j, hj, hs, -⟩ := f0_atom_start (n := n) (ω0 := ω0) (plus := plus) hK hx hxL hB1 hB2
    exact ⟨Sum.inl j, hj, hs.trans (buf_sub_clip_union hS.le (by have := hBS.2; omega) hpV)⟩

/-- **F0 at the formal intermediate state of clock 0** (`gpassF` of the canonical start). -/
theorem f0_sepF (P P' : Params) {P0 : Params} {n : Birth.Stage.Numerics} {μ : ℤ → Bool}
    {ω0 : Disorder} {o : ℤ} {plus : Config L} (hK : 2 ≤ PX.SB.K P0) {x : Fin L}
    (hx : μ (o + (x.val : ℤ)) = true) (hx1 : 1 ≤ x.val) (hxL : x.val + 1 < L) {C B S : PP.Iv}
    (hB1 : B.lo ≤ (x.val : ℤ) + 1) (hB2 : (x.val : ℤ) + 1 ≤ B.hi) (hBS : B.Sub S)
    (hS : S.lo = (x.val : ℤ)) {V : Finset (Fin L)} (hxV : x ∉ V)
    (hpV : ∀ y : Fin L, (y.val : ℤ) + 1 = x.val → y ∉ V) :
    ¬ QPGLoc.AsgIn P' (clip L S) (I1JPass.gpassF P (FC.fstartY P0 n μ ω0 o L plus)) C B ∧
      ¬ clip L S ⊆ V ∧
      ∃ j, AsgAtom (I1JPass.gpassF P (FC.fstartY P0 n μ ω0 o L plus)) B j ∧
        aSupp (I1JPass.gpassF P (FC.fstartY P0 n μ ω0 o L plus)) j ⊆ clip L S ∪ Vᶜ := by
  refine ⟨QULa.not_asgIn_gpass0 P hK hx hx1 hxL hB1 hB2 hS.ge P', fun h => ?_, ?_⟩
  · exact hxV (h (mem_clip.2 ⟨by omega, by have := hBS.2; omega⟩))
  · obtain ⟨j, hj, hs, -⟩ := f0_atom_start (n := n) (ω0 := ω0) (plus := plus) hK hx hxL hB1 hB2
    exact ⟨Sum.inl j, hj, hs.trans (buf_sub_clip_union hS.le (by have := hBS.2; omega) hpV)⟩

/-- **On the local run of a row, every value box inside `Q` avoids the collar site `lo e` and `lo e − 1`**
(the hypotheses `hxV`, `hpV` of `f0_sep` at `x = lo e`, offset `0`). -/
theorem f0_row {e : CD.Key} (hlh : CD.lo e + 1 ≤ CD.hi e) {x : Fin L} (hxe : (x.val : ℤ) = CD.lo e)
    {V : Finset (Fin L)} (hV : V ⊆ clip L (QPT1Price.Qiv e)) :
    x ∉ V ∧ ∀ y : Fin L, (y.val : ℤ) + 1 = x.val → y ∉ V := by
  refine ⟨fun h => ?_, fun y hy h => ?_⟩
  · have := (mem_clip.1 (hV h)).1
    simp only [QPT1Price.Qiv] at this
    omega
  · have := (mem_clip.1 (hV h)).1
    simp only [QPT1Price.Qiv] at this
    omega

/-! ## 2. The explicit run fact -/

/-- **The items of `Z` that a correspondence on `V'` does not see** (support not inside `V'`), when assigned
to a birth `(C, B, S)`, lie in `clip S ∪ Vᶜ`, and in `clip S` when the guard lies in `V`. Not vacuous: an
atom outside `V'` assigned to a birth whose guard lies in `V`, booked across the guard, violates it. It
holds when every assigned item lies in its guard (`Unmatched.of_asg`). -/
structure Unmatched (P : Params) (Z : GState L) (bs : List (PP.Iv × PP.Iv × PP.Iv))
    (V V' : Finset (Fin L)) : Prop where
  atom : ∀ c ∈ bs, (clip L c.2.1).Nonempty → ∀ j, AsgAtom Z c.2.1 j → ¬ aSupp Z j ⊆ V' →
    aSupp Z j ⊆ clip L c.2.2 ∪ Vᶜ ∧ (clip L c.2.2 ⊆ V → aSupp Z j ⊆ clip L c.2.2)
  pend : ∀ c ∈ bs, (clip L c.2.1).Nonempty → ∀ q, AsgPend P Z c.1 q → (Z.st.pend.entry q).op ≠ 0 →
    ¬ pSupp Z q ⊆ V' → pSupp Z q ⊆ clip L c.2.2 ∪ Vᶜ ∧ (clip L c.2.2 ⊆ V → pSupp Z q ⊆ clip L c.2.2)

theorem Unmatched.of_asg {P : Params} {Z : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    (V V' : Finset (Fin L))
    (h : ∀ c ∈ bs, (clip L c.2.1).Nonempty → QPGLoc.AsgIn P (clip L c.2.2) Z c.1 c.2.1) :
    Unmatched P Z bs V V' :=
  ⟨fun c hc hB j hj _ => ⟨((h c hc hB).atom j hj).trans Finset.subset_union_left,
      fun _ => (h c hc hB).atom j hj⟩,
    fun c hc hB q hq h0 _ => ⟨((h c hc hB).pend q hq h0).1.trans Finset.subset_union_left,
      fun _ => ((h c hc hB).pend q hq h0).1⟩⟩

/-- **The F0 atom is an unmatched item that satisfies `Unmatched`** at the F0 birth: at the start of a run
(the same atom sits in the states after the passes of clock 0), for every agreement box `V'` avoiding
`x`, the atom at `x` is assigned to `B`, is not inside `V'`, and lies in `clip S ∪ Vᶜ`; the guard is not
inside `V`. -/
theorem f0_unmatched {P0 : Params} {n : Birth.Stage.Numerics} {μ : ℤ → Bool} {ω0 : Disorder} {o : ℤ}
    {plus : Config L} (hK : 2 ≤ PX.SB.K P0) {x : Fin L} (hx : μ (o + (x.val : ℤ)) = true)
    (hxL : x.val + 1 < L) {B S : PP.Iv} (hB1 : B.lo ≤ (x.val : ℤ) + 1) (hB2 : (x.val : ℤ) + 1 ≤ B.hi)
    (hBS : B.Sub S) (hS : S.lo = (x.val : ℤ)) {V V' : Finset (Fin L)} (hxV : x ∉ V)
    (hpV : ∀ y : Fin L, (y.val : ℤ) + 1 = x.val → y ∉ V) (hxV' : x ∉ V') :
    ∃ j, AsgAtom (FC.fstartY P0 n μ ω0 o L plus) B j ∧
      ¬ aSupp (FC.fstartY P0 n μ ω0 o L plus) j ⊆ V' ∧
      aSupp (FC.fstartY P0 n μ ω0 o L plus) j ⊆ clip L S ∪ Vᶜ ∧ ¬ clip L S ⊆ V := by
  obtain ⟨j, hj, hs, hxA⟩ := f0_atom_start (n := n) (ω0 := ω0) (plus := plus) hK hx hxL hB1 hB2
  have hxS : x ∈ clip L S := mem_clip.2 ⟨by omega, by have := hBS.2; omega⟩
  exact ⟨j, hj, fun h => hxV' (h hxA),
    hs.trans (buf_sub_clip_union hS.le (by have := hBS.2; omega) hpV), fun h => hxV (h hxS)⟩

/-- **`GuardSepR`'s assignment clauses at one birth, transferred** from `GuardSep`'s on a state `Z` through
a correspondence on `V'` with equal values, plus `Unmatched` on `Z'` and (P2) on `Z'`. No relation between
`V` and `V'` is needed: a matched item is an item of `Z` assigned to the same birth, hence in `clip S`. -/
theorem asgR_transfer {P P' : Params} {Z Z' : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    {V V' : Finset (Fin L)} (e : LocIso V' Z Z') (hv : I1RPVal.ValAgree e)
    (hb : P'.b Z'.st.k = P.b Z.st.k) (hp2 : PW.P2 Z')
    (hw : ∀ c ∈ bs, (clip L c.2.1).Nonempty → QPGLoc.AsgIn P (clip L c.2.2) Z c.1 c.2.1)
    (hu : Unmatched P' Z' bs V V') {c : PP.Iv × PP.Iv × PP.Iv} (hc : c ∈ bs)
    (hB : (clip L c.2.1).Nonempty) :
    QPGLoc.AsgIn P' (clip L c.2.2 ∪ Vᶜ) Z' c.1 c.2.1 ∧
      (clip L c.2.2 ⊆ V → QPGLoc.AsgIn P' (clip L c.2.2) Z' c.1 c.2.1) := by
  have hA : ∀ j, AsgAtom Z' c.2.1 j → aSupp Z' j ⊆ clip L c.2.2 ∪ Vᶜ ∧
      (clip L c.2.2 ⊆ V → aSupp Z' j ⊆ clip L c.2.2) := by
    intro j hj
    by_cases h : aSupp Z' j ⊆ V'
    · let j0 := e.ea.symm ⟨j, h⟩
      have e1 : (e.ea j0).1 = j := by simp [j0]
      have hj0 : AsgAtom Z c.2.1 j0.1 := (QPGLoc.asgAtom_ea e c.2.1 j0).1 (by rw [e1]; exact hj)
      have hs : aSupp Z' j ⊆ clip L c.2.2 := by
        rw [← e1, e.aSupp_ea j0]
        exact (hw c hc hB).atom j0.1 hj0
      exact ⟨hs.trans Finset.subset_union_left, fun _ => hs⟩
    · exact hu.atom c hc hB j hj h
  have hP : ∀ q, AsgPend P' Z' c.1 q → (Z'.st.pend.entry q).op ≠ 0 →
      pSupp Z' q ⊆ clip L c.2.2 ∪ Vᶜ ∧ (clip L c.2.2 ⊆ V → pSupp Z' q ⊆ clip L c.2.2) := by
    intro q hq h0
    by_cases h : pSupp Z' q ⊆ V'
    · let q0 := e.ep.symm ⟨q, h, (hp2.ival q).2⟩
      have e1 : (e.ep q0).1 = q := by simp [q0]
      have hq0 : AsgPend P Z c.1 q0.1 := (QPGLoc.asgPend_ep e hb c.1 q0).1 (by rw [e1]; exact hq)
      have h00 : (Z.st.pend.entry q0.1).op ≠ 0 := by
        rw [← hv.pend q0, e1]
        exact h0
      have hs : pSupp Z' q ⊆ clip L c.2.2 := by
        rw [← e1, e.pSupp_ep q0]
        exact ((hw c hc hB).pend q0.1 hq0 h00).1
      exact ⟨hs.trans Finset.subset_union_left, fun _ => hs⟩
    · exact hu.pend c hc hB q hq h0 h
  exact ⟨⟨fun j hj => (hA j hj).1, fun q hq h0 => ⟨(hP q hq h0).1, (hp2.ival q).2⟩⟩,
    fun hS => ⟨fun j hj => (hA j hj).2 hS, fun q hq h0 => ⟨(hP q hq h0).2 hS, (hp2.ival q).2⟩⟩⟩

/-- **`AsgStR` on `Z'` from `GuardSep`'s `asg` on `Z`** (`asgR_transfer` at every birth). -/
theorem asgStR_transfer {P P' : Params} {Z Z' : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    {V V' : Finset (Fin L)} (e : LocIso V' Z Z') (hv : I1RPVal.ValAgree e)
    (hb : P'.b Z'.st.k = P.b Z.st.k) (hp2 : PW.P2 Z')
    (hw : ∀ c ∈ bs, (clip L c.2.1).Nonempty → QPGLoc.AsgIn P (clip L c.2.2) Z c.1 c.2.1)
    (hu : Unmatched P' Z' bs V V')
    (aop : ∀ j, MFI.SupportedOn (aSupp Z' j) (Z'.st.atom j).op)
    (pop : ∀ q, MFI.SupportedOn (pSupp Z' q) (Z'.st.pend.entry q).op) : AsgStR P' Z' bs V :=
  ⟨fun _ hc hB hS => (asgR_transfer e hv hb hp2 hw hu hc hB).2 hS,
    fun _ hc hB => (asgR_transfer e hv hb hp2 hw hu hc hB).1, aop, pop⟩

/-- **`Unmatched` from a zone**: if every item assigned to a birth that a correspondence on `V'` does not
see has its support inside a set `T`, and the value box `V` avoids `T`, then `Unmatched` holds (at a birth
whose guard lies in `V` no such item can be assigned: it would meet `B ⊆ S ⊆ V`). In the runs `T` is the
collar zone `zone e M` (the local-only items: the local roster's words through the hard collar reach
at most `M` sites into `Q`), and `V = Km k` keeps the margin `M` from `Λ ∖ Q` (`disjoint_zone`). -/
theorem unmatched_of_zone {P : Params} {Z : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    {V V' T : Finset (Fin L)} (hVT : Disjoint V T) (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
    (hp2 : PW.P2 Z)
    (hA : ∀ c ∈ bs, (clip L c.2.1).Nonempty → ∀ j, AsgAtom Z c.2.1 j → ¬ aSupp Z j ⊆ V' →
      aSupp Z j ⊆ T)
    (hP : ∀ c ∈ bs, (clip L c.2.1).Nonempty → ∀ q, AsgPend P Z c.1 q → (Z.st.pend.entry q).op ≠ 0 →
      ¬ pSupp Z q ⊆ V' → pSupp Z q ⊆ T) :
    Unmatched P Z bs V V' := by
  have hTV : T ⊆ Vᶜ := fun y hy => Finset.mem_compl.2 fun h => Finset.disjoint_left.1 hVT h hy
  refine ⟨fun c hc hB j hj hn => ⟨(hA c hc hB j hj hn).trans (hTV.trans Finset.subset_union_right),
    fun hS => ?_⟩, fun c hc hB q hq h0 hn => ⟨(hP c hc hB q hq h0 hn).trans
      (hTV.trans Finset.subset_union_right), fun hS => ?_⟩⟩
  · exfalso
    obtain ⟨s, hs⟩ := (I1RLStep.asgAtom_iff Z _ j).1 hj
    have h1 : s ∈ T := hA c hc hB j hj hn (I1RLStep.aset_sub Z j (Finset.mem_inter.1 hs).1)
    have h2 : s ∈ V := hS (clip_mono (ha0 c hc).2 (Finset.mem_inter.1 hs).2)
    exact Finset.disjoint_left.1 hVT h2 h1
  · exfalso
    obtain ⟨s, hs⟩ := (hp2.ival q).2
    have h1 : s ∈ T := hP c hc hB q hq h0 hn (ori_sub_pSupp Z q hs)
    have h2 : s ∈ V := hS (clip_mono (ivSub_trans (ha0 c hc).1 (ha0 c hc).2) (hq.2.2 hs))
    exact Finset.disjoint_left.1 hVT h2 h1

/-- **The collar zone of a key**: the sites of `Λ` within `M` of `Λ ∖ Q`, `Q = [lo e + 1, hi e]`. -/
def zone (e : CD.Key) (M : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun y : Fin L => (y.val : ℤ) ≤ CD.lo e + M ∨ CD.hi e + 1 ≤ (y.val : ℤ) + M

/-- A value box with margin `M` from `Λ ∖ Q` avoids the collar zone. -/
theorem disjoint_zone {e : CD.Key} {M : ℕ} {V : Finset (Fin L)}
    (hV : ∀ y ∈ V, CD.lo e + M + 1 ≤ (y.val : ℤ) ∧ (y.val : ℤ) + M ≤ CD.hi e) :
    Disjoint V (zone e M) := by
  rw [Finset.disjoint_left]
  intro y hy hz
  have h := hV y hy
  rcases (Finset.mem_filter.1 hz).2 with h1 | h1 <;> omega

/-- **`StepRestR` of one clock of the local run from the witness's completed state**: `GuardSep`'s `asg`
on the witness's completed state `Zw` after the pass (proved at `F3`: `QUGSep.stepRestC_runT`), clause (iv)
after the pass from `Zw` to the local completed state `Zc` and to the local formal state `Zf` (on a box
`V'`), (P2) on both local states, `Unmatched` on both, the supports. -/
theorem stepRestR_transfer {P Pw : Params} {Zw Zc Zf : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    {V V' : Finset (Fin L)} (hc : QLRun.LocEq V' Zw Zc) (hf : QLRun.LocEq V' Zw Zf)
    (hbc : P.b Zc.st.k = Pw.b Zw.st.k) (hbf : P.b Zf.st.k = Pw.b Zw.st.k)
    (hw : ∀ c ∈ bs, (clip L c.2.1).Nonempty → QPGLoc.AsgIn Pw (clip L c.2.2) Zw c.1 c.2.1)
    (i1 : I1RLRun.InterOK Zc) (i2 : I1RLRun.InterOK Zf)
    (uc : Unmatched P Zc bs V V') (uf : Unmatched P Zf bs V V')
    (osup : ∀ i, MFI.SupportedOn (Zc.st.part.phys (Zc.st.ord.entry i).book) (Zc.st.ord.entry i).op)
    (psup : ∀ q, MFI.SupportedOn (Zc.st.part.phys (Zc.st.pend.entry q).base) (Zc.st.pend.entry q).op)
    (aopc : ∀ j, MFI.SupportedOn (aSupp Zc j) (Zc.st.atom j).op)
    (popc : ∀ q, MFI.SupportedOn (pSupp Zc q) (Zc.st.pend.entry q).op)
    (aopf : ∀ j, MFI.SupportedOn (aSupp Zf j) (Zf.st.atom j).op)
    (popf : ∀ q, MFI.SupportedOn (pSupp Zf q) (Zf.st.pend.entry q).op) :
    StepRestR P Zc Zf bs V := by
  obtain ⟨ec, hvc⟩ := hc
  obtain ⟨ef, hvf⟩ := hf
  exact ⟨osup, psup, asgStR_transfer ec hvc hbc i1.1 hw uc aopc popc,
    asgStR_transfer ef hvf hbf i2.1 hw uf aopf popf⟩

end QULb
