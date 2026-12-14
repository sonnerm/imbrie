import imbrie.QULaRefute
import imbrie.I1ZRoster
import imbrie.I1ZDefs
import imbrie.I1YDefs
import imbrie.I1RLDefs
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QULaRepair · what a repair of `GuardSep` must respect at the failing births (worker QULa)

Round of 2026-12-07 19:00, item 3. Log `QU_LA_log.md` §1 (input for worker QULb).

* **Step 3, exact**: `witness_guard_lo_eq`: at an `AdmC` history from the canonical start at a mask
  soft at `x`, a clock-0 birth with `B.lo = x + 1` has guard starting EXACTLY at `x`: `≥ x` by
  `QULaMech.witness_guard_lo`, `≤ x` because the bond atom on `{x, x + 1}` is assigned to `B`
  (`bond_mem_asgSites`, `guardIv_lo_le`).
* **The failing births are far** (`not_near_of_boxOK`, `failing_far`): under `QPRLV2.BoxOK bs K W Kv`
  with `Kv` inside `Q`, a birth whose guard contains a site outside `Q` (the failing birth's guard
  contains `lo e`) does not meet the filter box `W`. So a `GuardSep` asking `asg` only at the births
  near `W` (repair (i)) does not ask it at the failing births of `QULaRefute`.
* **The offending item lies off `W` and off every near guard** (`collar_aSupp`, `collar_off_W`):
  the support of the local collar atom is `buf {lo e} = {lo e − 1, lo e, lo e + 1}`; under the same
  `BoxOK`, it misses `W`. So for repair (i) the far factor of the failing birth CAN still be
  supported off `W` (as `perm_facs` needs) — but only with a support set larger than `clip S` (here
  `clip S ∪ {lo e − 1}`), i.e. a per-birth set as in repair (ii). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULa

open MBL ImbrieModel PX PX.PW PX.RS PX.SB PX.FH I1ZRoster I1ZDefs I1YDefs I1RLDefs
  I1WRun PX.FC QPRun
open QPT1Def QPT1Price QPRLT1
open Birth.Geometry (Ival)

variable {L : ℕ}

/-! ## 1. Step 3 exactly: the witness's guard starts at `x` -/

section Exact
variable {P0 : Params} {n : Birth.Stage.Numerics} {μ : ℤ → Bool} {ω0 : Disorder} {o : ℤ}
  {plus : Config L}

/-- **The bond atom on `{x, x + 1}` is assigned to every `B` containing `x + 1`**, at clock 0 of a
completed run from the canonical start (any mask): `x` is an assigned site. -/
theorem bond_mem_asgSites (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (F0 : PP.Reg)
    (H : I1Hist.Hist) {x : Fin L} (hxL : x.val + 1 < L) {B : PP.Iv} (hB1 : B.lo ≤ (x.val : ℤ) + 1)
    (hB2 : (x.val : ℤ) + 1 ≤ B.hi) :
    x ∈ asgSites (wPassC par W (wRunC par W D ω o (FC.fstartY P0 n μ ω0 o L plus) F0 H 0)) B := by
  set Z := wPassC par W (wRunC par W D ω o (FC.fstartY P0 n μ ω0 o L plus) F0 H 0) with hZ
  let k : Fin (L + 1) := ⟨x.val + 1, by omega⟩
  have hph : Z.st.part.phys (Z.st.atom (Sum.inl (Sum.inl (Sum.inr k)))).book = bareSites (Sum.inr k) := by
    show (Partition.single L).phys ((Partition.single L).meeting (bareSites (Sum.inr k))) = _
    exact phys_meeting_single _
  have hk : (Z.st.atom (Sum.inl (Sum.inl (Sum.inr k)))).kind = AtomKind.bare (Sum.inr k) := rfl
  have hnt : ¬ (Z.st.atom (Sum.inl (Sum.inl (Sum.inr k)))).IsTable := by
    rintro ⟨K, ρ, h⟩
    rw [hk] at h
    cases h
  have hx1 : (⟨x.val + 1, hxL⟩ : Fin L) ∈ bareSites (Sum.inr k) := by
    rw [mem_bareSites_inr]; right; rfl
  have hx0 : x ∈ bareSites (Sum.inr k) := by
    rw [mem_bareSites_inr]; left; rfl
  have hasg : AsgAtom Z B (Sum.inl (Sum.inl (Sum.inr k))) := by
    refine (I1RLStep.asgAtom_iff Z B _).2 ?_
    rw [aset_of_not_table hnt, hph]
    refine ⟨⟨x.val + 1, hxL⟩, Finset.mem_inter.2 ⟨hx1, ?_⟩⟩
    rw [mem_clip]
    show B.lo ≤ ((x.val + 1 : ℕ) : ℤ) ∧ ((x.val + 1 : ℕ) : ℤ) ≤ B.hi
    omega
  unfold asgSites
  refine Finset.mem_biUnion.2 ⟨Sum.inl (Sum.inl (Sum.inr k)),
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hasg, hnt⟩, ?_⟩
  rw [hph]
  exact hx0

theorem ivOf_lo_le {T : Finset (Fin L)} {y : Fin L} (hy : y ∈ T) : (ivOf T).lo ≤ (y.val : ℤ) := by
  unfold ivOf
  split_ifs with hne
  · exact (by
      have := T.min'_le y hy
      have h2 : (T.min' hne).val ≤ y.val := this
      omega : (((T.min' hne).val : ℕ) : ℤ) ≤ (y.val : ℤ))
  · exact absurd ⟨y, hy⟩ hne

/-- The guard (G5) with no stored cell starts at or below every assigned site. -/
theorem guardIv_lo_le {Z : GState L} {R : PP.Reg} (hR : R.cells = []) {B : PP.Iv} {y : Fin L}
    (hy : y ∈ asgSites Z B) : (guardIv Z R B).lo ≤ (y.val : ℤ) := by
  unfold guardIv
  rw [hR]
  show (hullS (PP.snap [] B) (asgSites Z B)).lo ≤ _
  unfold hullS
  split_ifs with hne
  · exact (min_le_right _ _).trans (ivOf_lo_le hy)
  · exact absurd ⟨y, hy⟩ hne

/-- **Step 3, exact: the witness's guard starts at `x`** (soft at `x`, clock-0 birth with
`B.lo = x + 1`, `x + 1 < L`). -/
theorem witness_guard_lo_eq {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder}
    {H : I1Hist.Hist} (hA : GF.AdmC par W D ω o (FC.fstartY P0 n μ ω0 o L plus) I1Geom.reg0 H)
    {x : Fin L} (hxL : x.val + 1 < L) (hx : μ (o + (x.val : ℤ)) = false) {β : BirthRec} (hβ : β ∈ H)
    (hk : β.k = 0) (hB : β.B.lo = (x.val : ℤ) + 1) : β.S.lo = (x.val : ℤ) := by
  have hle := β.B.le
  have hBΛ : (clip L β.B).Nonempty := by
    refine ⟨⟨x.val + 1, hxL⟩, ?_⟩
    rw [mem_clip]
    show β.B.lo ≤ ((x.val + 1 : ℕ) : ℤ) ∧ ((x.val + 1 : ℕ) : ℤ) ≤ β.B.hi
    omega
  have h1 := witness_guard_lo hA hx hβ hk hB hBΛ
  have hmem : (β.C, β.B, β.S) ∈ I1OpRun.birthsAt H 0 := I1TAdm.mem_birthsAt.2 ⟨β, hβ, hk, rfl⟩
  obtain ⟨m, hm⟩ := List.get_of_mem hmem
  let τ : I1OpStep.TIx L (I1OpRun.birthsAt H 0) := ⟨m, by rw [hm]; exact hBΛ⟩
  have hg := GF.guard_of_admC hA 0 τ
  have eS : I1VCompose.tS τ = β.S := by
    show ((I1OpRun.birthsAt H 0).get m).2.2 = β.S
    rw [hm]
  have eB : I1OpStep.tB τ = β.B := by
    show ((I1OpRun.birthsAt H 0).get m).2.1 = β.B
    rw [hm]
  rw [eS, eB] at hg
  have h2 : β.S.lo ≤ (x.val : ℤ) := by
    rw [hg]
    exact guardIv_lo_le rfl (bond_mem_asgSites par W D ω I1Geom.reg0 H hxL (by omega) (by omega))
  omega

end Exact

/-! ## 2. The failing births are far from the filter box -/

/-- **A birth whose guard has a site outside the value box is not near the filter box** (`BoxOK.inV`). -/
theorem not_near_of_boxOK {bs : List (PP.Iv × PP.Iv × PP.Iv)} {K W Kv : Finset (Fin L)}
    (hb : QPRLV2.BoxOK bs K W Kv) {c : PP.Iv × PP.Iv × PP.Iv} (hc : c ∈ bs) {y : Fin L}
    (hy : y ∈ clip L c.2.2) (hyK : y ∉ Kv) : ¬ I1RLStepAux.NearK W c :=
  fun hn => hyK (hb.inV c hc hn hy)

section Fail
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **The failing birth is far** from the filter box of every `BoxOK` of the local step at clock 0
whose value box lies in `Q`: its guard contains the collar site `lo e ∉ Q`. -/
theorem failing_far (hW : RowWit F par' γ L e r ω H μ j) (h1 : 1 ≤ CD.lo e)
    (hL : CD.lo e + 1 < L) (hsoft : μ (CD.lo e) = false) {β : BirthRec} (hβ : β ∈ H) (hk : β.k = 0)
    (hB : β.B.lo = CD.lo e + 1) {K W Kv : Finset (Fin L)}
    (hb : QPRLV2.BoxOK ((decH r.1).trips 0) K W Kv) (hKv : ∀ y ∈ Kv, ((y.val : ℕ) : ℤ) ∈ resBox e)
    (hm : (β.C, β.B, β.S) ∈ (decH r.1).trips 0) : ¬ I1RLStepAux.NearK W (β.C, β.B, β.S) := by
  have hv := colSite_val e h1 hL
  have hle := β.B.le
  have hBS := (hW.2.1.recs β hβ).BS
  have hS := witness_guard_lo_eq hW.2.1 (x := colSite e h1 hL) (by omega)
    (by rw [hv, zero_add]; exact hsoft) hβ hk (by rw [hv]; exact hB)
  refine not_near_of_boxOK hb hm (y := colSite e h1 hL) ?_ ?_
  · rw [mem_clip]
    show β.S.lo ≤ _ ∧ _ ≤ β.S.hi
    obtain ⟨-, h2⟩ := hBS
    omega
  · intro hy
    have := hKv _ hy
    rw [hv] at this
    simp [resBox] at this

/-! ## 3. The offending item: support `buf {lo e}`, off `W` -/

/-- **The support of the local collar atom is `buf {x}`** (booking and kind). -/
theorem collar_aSupp {P0 : Params} {n : Birth.Stage.Numerics} {μ0 : ℤ → Bool} {ω0 : Disorder}
    {o : ℤ} {plus : Config L} (i : PosIdxY (yOut P0 μ0 o L)) {x : Fin L}
    (hi : posRT (yOut P0 μ0 o L) i.1 = selfTerm x) :
    aSupp (FC.fstartY P0 n μ0 ω0 o L plus) (Sum.inr i) = buf (Ival.point (x.val : ℤ)) := by
  have hb := start_posAtom_book (n := n) (ω := ω0) (plus := plus) i hi
  have ha : ((rlo _ i.1.2).val : ℤ) = x.val := by
    rw [rlo_val]
    show (posRT (yOut P0 μ0 o L) i.1).visit.lo = _
    rw [hi]
    rfl
  have hk : ((FC.fstartY P0 n μ0 ω0 o L plus).st.atom (Sum.inr i)).kind =
      AtomKind.pos 2 (rlo _ i.1.2) 1 (buf (Ival.point (x.val : ℤ))) := by
    show AtomKind.pos (posRT (yOut P0 μ0 o L) i.1).deg (rlo _ i.1.2)
      ((posRT (yOut P0 μ0 o L) i.1).wt : ℝ) (buf (posRT (yOut P0 μ0 o L) i.1).visit) = _
    simp only [hi, selfTerm]
    norm_num
  unfold aSupp
  rw [hk]
  show (Partition.single L).phys _ ∪ insert (rlo _ i.1.2) (buf (Ival.point (x.val : ℤ))) = _
  have e1 : (Partition.single L).phys ((FC.fstartY P0 n μ0 ω0 o L plus).st.atom (Sum.inr i)).book =
      buf (Ival.point (x.val : ℤ)) := (phys_single (L := L) _).trans hb
  refine (congrArg (fun T : Finset (Fin L) => T ∪ insert (rlo _ i.1.2) (buf (Ival.point (x.val : ℤ))))
    e1).trans ?_
  show buf (Ival.point (x.val : ℤ)) ∪ insert (rlo _ i.1.2) (buf (Ival.point (x.val : ℤ))) = _
  rw [Finset.insert_eq_of_mem (mem_buf_point (by omega) (by omega)), Finset.union_self]

/-- **The local collar atom misses the filter box** of every `BoxOK` of the local step at clock 0
whose value box lies in `Q`: `lo e − 1`, `lo e` are outside `Q`, and `lo e + 1 ∈ clip S` while the
failing birth is far. -/
theorem collar_off_W (hW : RowWit F par' γ L e r ω H μ j) (h1 : 1 ≤ CD.lo e)
    (hL : CD.lo e + 1 < L) (hsoft : μ (CD.lo e) = false) {β : BirthRec} (hβ : β ∈ H) (hk : β.k = 0)
    (hB : β.B.lo = CD.lo e + 1) {K W Kv : Finset (Fin L)}
    (hb : QPRLV2.BoxOK ((decH r.1).trips 0) K W Kv) (hKv : ∀ y ∈ Kv, ((y.val : ℕ) : ℤ) ∈ resBox e)
    (hm : (β.C, β.B, β.S) ∈ (decH r.1).trips 0) :
    Disjoint (buf (Ival.point ((colSite e h1 hL).val : ℤ)) : Finset (Fin L)) W := by
  have hfar := failing_far hW h1 hL hsoft hβ hk hB hb hKv hm
  have hv := colSite_val e h1 hL
  have hle := β.B.le
  have hBS := (hW.2.1.recs β hβ).BS
  rw [Finset.disjoint_left]
  intro y hy hyW
  rw [buf, Finset.mem_filter] at hy
  obtain ⟨-, hy1, hy2⟩ := hy
  rw [point_lo] at hy1
  rw [point_hi] at hy2
  by_cases hyQ : CD.lo e + 1 ≤ (y.val : ℤ)
  · -- `y = lo e + 1 ∈ clip S ∩ W`: the birth would be near
    refine hfar ⟨y, Finset.mem_inter.2 ⟨?_, hyW⟩⟩
    rw [mem_clip]
    obtain ⟨h3, h4⟩ := hBS
    show β.S.lo ≤ _ ∧ _ ≤ β.S.hi
    omega
  · have := hKv y (hb.wv hyW)
    simp [resBox] at this
    omega

end Fail

end QULa
