import imbrie.QCHull
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.PPDefs

/-! # QCReg · `RegBound` along the completed run (the missing input of `QCHull.hext_wRunC`)

`RegBound P Y`: the cells meeting an origin interval number at most `10 s n_o`. On the tree it is proved for
the plain passes and the gated step only. Here it is carried along the completed run `FC.wRunC` at an
admissible history, with ONE more roster-type clause:

* `PosLt X f` ((J4) for positive atoms): every positive atom of `X` has grade `< f`. At a run state of PX clock
  `k` the bound is `a_k`; after the completed pass it is `b_k = a_{k+1}` (`posLt_cpassC`: a promoted atom has
  the grade of a selected record, `< b_k`); the step keeps the positive atoms (`posLt_stepData`,
  `GF.s1_pos`).
* `layer_bk`, `base_card_r`: `PXSkelShell.layer_booking'` and `PW.base_card'` from `GF.RosterSt` and `PosLt`
  (no value, no `WellFormed`): the base of a selected record has at most `10 s p` cells.
* `regBound_stepData`: the coarsening half (the origins of the output are the old ones, the cells coarsen).
* **`runB_wRunC`**: from `StartM`, `P.Valid`, `I1Geom.Adm` and the two start clauses (`PosLt Y0.st a_1`,
  `RegBound P Y0`): `PosLt` and `RegBound` before and after the completed pass at every clock.
* **`hext_wRunC'`**, `ringZoneSepZ_wRunC'`, `lowPendIn_wRunC'`: `QCHull`'s three statements without `hreg`.
* `start_fstartY`, **`runB_canon`**: the two start clauses hold at the canonical formal start `FC.fstartY` at the
  rule's mask under `HypY` ((J4) of `WellFormed` and `PendWF.reg` of the start invariant), so along the
  completed run from that start nothing is assumed beyond `HypY`, `P.Valid` and `I1Geom.Adm`.

What `GF.RosterSt` would have to carry: `PosLt` is not expressible inside `RosterSt P X` as it stands, because
its bound changes between a run state (`a_k`) and a pass state (`b_k`); `RegBound` reads the origins, so it
belongs to `GF.Roster` (next to (P2), (P3)), with `PosLt X (P.a X.k)` as a clause of the run invariant
`GF.RunM` (`pos`) and `PosLt _ (P.b X.k)` for its pass state.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP

namespace QCReg
open I1OpStep I1OpRun I1WRun PX.FC PX.GF PP

variable {L : ℕ}

/-! ## 1. (J4) for positive atoms -/

/-- **(J4) for positive atoms with the bound `f`.** -/
def PosLt (X : State L) (f : ℕ) : Prop :=
  ∀ (j : X.aIdx) (p : ℕ) (x : Fin L) (α : ℝ) (I0 : Finset (Fin L)),
    (X.atom j).kind = .pos p x α I0 → p < f

/-- After the completed pass the bound is `b_k`: the old atoms have grade `< a_k < b_k`, a promoted atom
has the grade of a selected record. -/
theorem posLt_cpassC (P : Params) (hP : P.Valid) (Y : GState L) (π : I1WPass.Prim Y.st)
    (lng : Y.st.ord.idx → Prop) (h : PosLt Y.st (P.a Y.st.k)) :
    PosLt (cpassC P Y π lng).st (P.b Y.st.k) := by
  rintro (j | i) p x α I0 hk
  · exact (h j p x α I0 hk).trans (hP.a_mono (Nat.lt_succ_self _))
  · have hk' : AtomKind.pos (Y.st.ord.entry i.1).grade (Y.st.ord.entry i.1).anchor
        (Y.st.ord.entry i.1).weight (Y.st.part.phys (Y.st.ord.entry i.1).book) =
        .pos p x α I0 := hk
    simp only [AtomKind.pos.injEq] at hk'
    obtain ⟨rfl, -, -, -⟩ := hk'
    exact (WeakA.mem_selSet_of_mem_sel P (Finset.mem_filter.1 i.2).1).2

/-- The strong step keeps the positive atoms. -/
theorem posLt_stepData (P : Params) (D : Diag L) (Z : GState L) (R' : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) {f : ℕ} (h : PosLt Z.st f) :
    PosLt (stepData P D Z R' bs).outSt f := by
  intro j p x α I0 hk
  obtain ⟨j0, hk0, -⟩ := s1_pos P D Z R' bs j hk
  exact h j0 p x α I0 hk0

/-! ## 2. The base of a selected record -/

/-- `PXSkelShell.layer_booking'` from the roster and (J4) for positive atoms. -/
theorem layer_bk {P : Params} {X : State L} (hP : P.Valid) (hR : RosterSt P X)
    (hlt : PosLt X (P.a X.k)) {i : X.ord.idx} (hsel : P.a X.k ≤ (X.ord.entry i).grade)
    {K : Finset (Fin X.part.n)} (hK : X.part.IsBooking K) :
    X.part.IsBooking (Weak.layer X K) ∧
      (Weak.layer X K).card ≤ K.card + 2 * (P.s * (X.ord.entry i).grade - 1) := by
  have hg : 1 ≤ (X.ord.entry i).grade := hR.ordPos i
  have hm : 1 ≤ P.s * (X.ord.entry i).grade := by
    have := hP.three_le_s
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have := WeakA.ival_union K hK.2 hK.1
    (Finset.univ.filter fun j : X.aIdx => (X.atom j).IsPos ∧ ((X.atom j).book ∩ K).Nonempty)
    (fun j => (X.atom j).book) (P.s * (X.ord.entry i).grade) hm (by
      intro j hj
      obtain ⟨⟨p, x, α, I0, hk⟩, hne⟩ := (Finset.mem_filter.1 hj).2
      have hb := hR.posBk j p x α I0 hk
      refine ⟨hb.2, hne, ?_⟩
      have h1 := hR.posJ3 j p x α I0 hk
      have h2 := hlt j p x α I0 hk
      have h3 : p ≤ (X.ord.entry i).grade := (h2.trans_le hsel).le
      exact h1.trans (Nat.mul_le_mul_left _ h3))
  refine ⟨⟨?_, this.1⟩, this.2⟩
  obtain ⟨k, hk⟩ := hK.1
  exact ⟨k, Finset.mem_union_left _ hk⟩

/-- **The base of a selected record has at most `10 s p` cells** (`PW.base_card'` from the roster and
(J4) for positive atoms). -/
theorem base_card_r {P : Params} {X : State L} (hP : P.Valid) (hR : RosterSt P X)
    (hlt : PosLt X (P.a X.k)) (i : X.ord.idx) (hi : i ∈ Weak.sel P X) :
    (Weak.base X i).card ≤ 10 * P.s * (X.ord.entry i).grade := by
  have hsel := (WeakA.mem_selSet_of_mem_sel P hi).1
  have h1 := layer_bk hP hR hlt hsel (hR.ordBk i)
  have h2 := layer_bk hP hR hlt hsel h1.1
  have h3 := hR.ordJ3 i
  unfold Weak.base
  have h4 : 10 * P.s * (X.ord.entry i).grade = 10 * (P.s * (X.ord.entry i).grade) := by ring
  rw [h4]
  generalize P.s * (X.ord.entry i).grade = N at *
  omega

/-! ## 3. `RegBound` through the step -/

/-- **`RegBound` passes through the strong step**: the origins of the output are the old ones and the
cells only coarsen. -/
theorem regBound_stepData (P : Params) (D : Diag L) (Z : GState L) (R' : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (hr : RegBound P Z) (hco : I1VCompose.Coarsen Z R') :
    RegBound P (stepData P D Z R' bs).out := by
  intro o'
  have hco' : Z.st.part.Refines (sPart L R') := hco
  show ((sPart L R').meeting (Z.geo.origin o').I).card ≤ 10 * P.s * (Z.geo.origin o').n
  rw [← PX.rebook_meeting hco']
  exact (Z.st.part.card_rebook_le hco' _).trans (hr o')

/-! ## 4. Along the completed run -/

section Run
variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist}

/-- **(J4) for positive atoms and `RegBound` along the completed run** at an admissible history, before
and after the completed pass of every clock. -/
theorem runB_wRunC (hP : W.P.Valid) (hH : I1Geom.Adm W.par H) (hs : StartM W.P Y0 F0)
    (hpos0 : PosLt Y0.st (W.P.a 1)) (hreg0 : RegBound W.P Y0) :
    ∀ j, PosLt (wRunC par W D ω o Y0 F0 H j).Y.st (W.P.a (j + 1)) ∧
      RegBound W.P (wRunC par W D ω o Y0 F0 H j).Y ∧
      PosLt (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st (W.P.a (j + 2)) ∧
      RegBound W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j)) := by
  have hM := fun j => runM_wRunC (par := par) (D := D) (ω := ω) (o := o) hP hH hs j
  -- the pass
  have hpass : ∀ j, PosLt (wRunC par W D ω o Y0 F0 H j).Y.st (W.P.a (j + 1)) →
      RegBound W.P (wRunC par W D ω o Y0 F0 H j).Y →
      PosLt (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st (W.P.a (j + 2)) ∧
        RegBound W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j)) := by
    intro j hpos hreg
    have hk := (hM j).k
    have hpos' : PosLt (wRunC par W D ω o Y0 F0 H j).Y.st
        (W.P.a (wRunC par W D ω o Y0 F0 H j).Y.st.k) := by
      rw [hk]; exact hpos
    refine ⟨?_, ?_⟩
    · have h : PosLt (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st
          (W.P.b (wRunC par W D ω o Y0 F0 H j).Y.st.k) :=
        posLt_cpassC W.P hP (wRunC par W D ω o Y0 F0 H j).Y _ _ hpos'
      have e : W.P.b (wRunC par W D ω o Y0 F0 H j).Y.st.k = W.P.a (j + 2) := by
        rw [hk]; rfl
      rw [← e]
      exact h
    · exact QCHull.regBound_cpassC W.P (wRunC par W D ω o Y0 F0 H j).Y _ _ hreg
        (fun i hi => base_card_r hP (hM j).roster.st hpos' i hi)
  -- the run states
  have hrun : ∀ j, PosLt (wRunC par W D ω o Y0 F0 H j).Y.st (W.P.a (j + 1)) ∧
      RegBound W.P (wRunC par W D ω o Y0 F0 H j).Y := by
    intro j
    induction j with
    | zero => exact ⟨fun j p x α I0 hk => hpos0 j p x α I0 hk, fun o' => hreg0 o'⟩
    | succ j ih =>
      obtain ⟨hposZ, hregZ⟩ := hpass j ih.1 ih.2
      have hd' : (commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k)
          (wRunC par W D ω o Y0 F0 H j).F (birthsAt H j)).cells.Pairwise
          (fun c c' => ¬ c.Meets c') := by
        have e : (wRunC par W D ω o Y0 F0 H (j + 1)).F.cells =
            (commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k)
              (wRunC par W D ω o Y0 F0 H j).F (birthsAt H j)).cells := rfl
        rw [← e, (hM (j + 1)).F]
        exact (I1Geom.fwf hH (j + 1)).cells_disjoint
      have hPO : I1TAdm.PartOK (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st
          (wRunC par W D ω o Y0 F0 H j).F := fun c => by
        rcases hb : (wRunC par W D ω o Y0 F0 H j).Y.st.isPart c with _ | _
        · obtain ⟨i, hi, -⟩ := (hM j).pcoh.free c hb
          exact Or.inr ⟨i, hi⟩
        · obtain ⟨d, hd, he⟩ := (hM j).pcoh.stored c hb
          exact Or.inl ⟨d, hd, he⟩
      have hco := I1TAdm.coarsen_of (Z := wPassC par W (wRunC par W D ω o Y0 F0 H j))
        (c := cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k) (bs := birthsAt H j) hPO hd'
      refine ⟨?_, ?_⟩
      · exact posLt_stepData W.P D (wPassC par W (wRunC par W D ω o Y0 F0 H j)) _ (birthsAt H j) hposZ
      · exact regBound_stepData W.P D (wPassC par W (wRunC par W D ω o Y0 F0 H j)) _ (birthsAt H j)
          hregZ hco
  intro j
  obtain ⟨h1, h2⟩ := hrun j
  obtain ⟨h3, h4⟩ := hpass j h1 h2
  exact ⟨h1, h2, h3, h4⟩

/-- **The hull of the low pending records of the pass state of the completed run**, without `RegBound` as
a hypothesis (`QCHull.hext_wRunC` with `runB_wRunC`). -/
theorem hext_wRunC' (hP : W.P.Valid) (hH : I1Geom.Adm W.par H) (hs : StartM W.P Y0 F0)
    (hpos0 : PosLt Y0.st (W.P.a 1)) (hreg0 : RegBound W.P Y0) (hs3 : W.P.s = 3) (j : ℕ) {b ℓ : ℕ}
    (hℓ : 40 * (b : ℝ) + 4 / 3 * (W.par.G * W.par.a (j + 1) / W.par.qm) ≤ ℓ) :
    ∀ q : (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.pend.idx,
      ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.pend.entry q).grade < b →
      ∃ I : Iv, (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.part.phys
          ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.pend.entry q).base ⊆ clip L I ∧
        I.len ≤ ℓ :=
  QCHull.hext_wRunC hP hH hs hs3 j (runB_wRunC hP hH hs hpos0 hreg0 j).2.2.2 hℓ

/-- The zone-relative `RingZoneSep` at the pass state of the completed run, without `RegBound` as a
hypothesis. -/
theorem ringZoneSepZ_wRunC' (hP : W.P.Valid) (hH : I1Geom.Adm W.par H) (hs : StartM W.P Y0 F0)
    (hpos0 : PosLt Y0.st (W.P.a 1)) (hreg0 : RegBound W.P Y0) (hs3 : W.P.s = 3) (j : ℕ) {b ℓ : ℕ}
    (hℓ : 40 * (b : ℝ) + 4 / 3 * (W.par.G * W.par.a (j + 1) / W.par.qm) ≤ ℓ)
    (ringG : List Iv) (e : CD.Key) (r r' g : ℕ)
    (hring : ∀ S ∈ ringG, (∃ r₀, r₀ ≤ r ∧ ¬ QCZone.BoxIn e L S r₀) ∧ S.len ≤ g)
    (hmargin : ℓ + g + r ≤ r') :
    QCZone.RingZoneSepZ (wPassC par W (wRunC par W D ω o Y0 F0 H j)) b ringG
      (QCZone.Zone e L r') :=
  QCHull.ringZoneSepZ_wRunC hP hH hs hs3 j (runB_wRunC hP hH hs hpos0 hreg0 j).2.2.2 hℓ ringG e r r' g
    hring hmargin

/-- `LowPendIn` at the pass state of the completed run, without `RegBound` as a hypothesis. -/
theorem lowPendIn_wRunC' (hP : W.P.Valid) (hH : I1Geom.Adm W.par H) (hs : StartM W.P Y0 F0)
    (hpos0 : PosLt Y0.st (W.P.a 1)) (hreg0 : RegBound W.P Y0) (hs3 : W.P.s = 3) (j : ℕ) {b ℓ : ℕ}
    (hℓ : 40 * (b : ℝ) + 4 / 3 * (W.par.G * W.par.a (j + 1) / W.par.qm) ≤ ℓ)
    (T : Iv) (K : Finset (Fin L))
    (hK : ∀ y : Fin L, T.lo - (ℓ : ℤ) < ((y : ℕ) : ℤ) → ((y : ℕ) : ℤ) < T.hi + (ℓ : ℤ) → y ∈ K) :
    QCHull.LowPendIn (wPassC par W (wRunC par W D ω o Y0 F0 H j)) b T K :=
  QCHull.lowPendIn_wRunC hP hH hs hs3 j (runB_wRunC hP hH hs hpos0 hreg0 j).2.2.2 hℓ T K hK

end Run

/-! ## 5. The canonical formal start -/

section Start
open Birth.Stage (Numerics)

/-- **The two start clauses at the canonical formal start** (the rule's mask), under `HypY`. -/
theorem start_fstartY {P : Params} {par : PP.RegParams} {n : Numerics} {C : ℝ} {ω : Disorder}
    (h : HypY P par n C ω) (o : ℤ) (L : ℕ) (plus : Config L) :
    PosLt (fstartY P n (SB.mask n ω) ω o L plus).st (P.a 1) ∧
      RegBound P (fstartY P n (SB.mask n ω) ω o L plus) := by
  have hs := startY_inv_of h o L plus
  have he := strip_startY P n ω o L par plus
  have hG := hs.inv
  have hW := hG.wf
  have hP := hG.pend
  rw [← he]
  refine ⟨?_, ?_⟩
  · intro j p x α I0 hk
    exact lt_of_lt_of_eq (hW.j4.pos j p x α I0 hk) (congrArg P.a hs.clock)
  · intro o'
    exact hP.reg o'

/-- **(J4) for positive atoms and `RegBound` along the completed run from the canonical formal start**, at
an admissible history: no hypothesis beyond `HypY`, `P.Valid` and `I1Geom.Adm`. -/
theorem runB_canon {par : I1FRun.Params} {W : WPar} {L : ℕ} {D : Diag L} {ω : Disorder}
    {H : I1Hist.Hist} {par0 : PP.RegParams} {n : Numerics} {C : ℝ} (hP : W.P.Valid)
    (hH : I1Geom.Adm W.par H) (h : HypY W.P par0 n C ω) (o : ℤ) (plus : Config L) (j : ℕ) :
    PosLt (wRunC par W D ω o (fstartY W.P n (SB.mask n ω) ω o L plus) I1Geom.reg0 H j).Y.st
        (W.P.a (j + 1)) ∧
      RegBound W.P (wRunC par W D ω o (fstartY W.P n (SB.mask n ω) ω o L plus) I1Geom.reg0 H j).Y ∧
      PosLt (wPassC par W
        (wRunC par W D ω o (fstartY W.P n (SB.mask n ω) ω o L plus) I1Geom.reg0 H j)).st
        (W.P.a (j + 2)) ∧
      RegBound W.P (wPassC par W
        (wRunC par W D ω o (fstartY W.P n (SB.mask n ω) ω o L plus) I1Geom.reg0 H j)) :=
  runB_wRunC hP hH (startM_fstartY h o L plus) (start_fstartY h o L plus).1
    (start_fstartY h o L plus).2 j

end Start

end QCReg
