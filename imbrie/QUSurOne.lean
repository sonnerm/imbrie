import imbrie.QUGCdReg2
import imbrie.QULhMeta
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QUSurOne · the clause `one` of `QUGCdRun.ClockLoc` on the local run, by (A4) separation

Round of 2026-12-07 21:00, worker `QUSur`. Log: `imbrie/QU_SUR_log.md`.

`one`: a bare or positive atom of the local state after the pass of clock `t` is assigned to at most one
birth of the clock. On the witness's run it comes from (A2) (the guard contains the bookings of the
assigned atoms) and the disjoint guards of a clock; on the local run (A2) is false at the collar
(`QUGCdCollar.local_a2_fails`). It holds anyway, by GEOMETRY alone: two births of one clock have
quantum intervals at gap `> ⌊A a^p⌋` ((A4)) and guards of length `≤ G a` ((A5)), so their guards are
more than `A a^p + 1 − 2 G a` sites apart; a booking cell meeting `B` lies inside the guard `S`
((A2′): `S` is a union of the witness's cells, the local cells are some of them); and every booking
cell of a bare atom meets its (at most two adjacent) sites, every booking cell of a positive atom meets
its source interval `I⁰`, an interval of at most `C_ph p` sites with `p < a_{t+2} ≤ q₊ a`. So an atom
assigned to two births would span more than `A a^p + 1 − 2 G a ≥ C_ph q₊ a + 1` sites. The parameter
condition is `C_ph q₊ + 2 G ≤ A` (at `F3`: `183 · 19/10 + 432 ≤ 10^16`).

Ingredients proved here without admissibility:
* `BareCell` (every booking cell of a bare atom meets its sites): at the canonical start at ANY mask
  (`bareCell_start`), through the completed pass (`bareCell_cpassC`) and the step with coarsening
  (`bareCell_step`), along any completed run (`bareCell_wRunC`), on the local run (`bareCell_loc`);
* `PosGeo` (positive atoms: booking cells meet `I⁰`, `I⁰` an interval, `|I⁰| ≤ C_ph p`, `p < g`): LR's
  `MInv` on the local FORMAL run (QULh's `minv_run_of`, any sample, mask, rule), through the formal pass
  (`LR.minv_gpassF'`), carried to the completed pass state by QULe's roster identity (`posGeo_rIso`),
  `posGeo_loc`;
* `cell_sub_guard_loc` (a cell of the local partition meeting `B` lies in `S`), `far_of_gap` ((A4),
  (A5)), `one_of_geo` (the abstract argument);
* **`one_loc`**: the field `one` of `ClockLoc` on the local run, every clock `t ≤ j`, every sample and
  rule, from `LegalRunHyp`, the row witness and `C_ph q₊ + 2 G ≤ A`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUSur

open MBL ImbrieModel PX PX.PW PX.RS I1OpStep I1OpRun I1WRun PX.FC
open QPRun QPT1Def QPT1Price QPRLT1

variable {L : ℕ}

/-! ## 1. Bare atoms: every booking cell meets the bare sites -/

/-- **Every booking cell of a bare atom meets its sites.** -/
def BareCell (X : State L) : Prop :=
  ∀ j src, (X.atom j).kind = .bare src → ∀ c ∈ (X.atom j).book, (X.part.cell c ∩ bareSites src).Nonempty

/-- At the canonical start at any mask (bare atoms are booked on the cells meeting their sites). -/
theorem bareCell_start (P : Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ)
    (plus : Config L) : BareCell (FC.fstartY P n μ ω o L plus).st := by
  rintro (b | i) src hk c hc
  · have hk' : AtomKind.bare b = AtomKind.bare src := hk
    injection hk' with hb
    subst hb
    have hc' : c ∈ (Partition.single L).meeting (bareSites b) := hc
    exact (Finset.mem_filter.1 hc').2
  · exact absurd hk (by intro h; cases h)

/-- Through the completed pass (any primitives, any refusal): old atoms keep kind, booking and cells;
promoted atoms are positive. -/
theorem bareCell_cpassC (P : Params) (Y : GState L) (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop)
    (h : BareCell Y.st) : BareCell (FC.cpassC P Y π lng).st := by
  rintro (j | i) src hk c hc
  · exact h j src hk c hc
  · exact absurd hk (by intro h; cases h)

/-- Through the strong step, given that the new partition coarsens the old one: unassigned atoms are
rebooked (a new cell of the booking contains an old one), new atoms are tables. -/
theorem bareCell_step (P : Params) (D : Diag L) (Z : GState L) (R' : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (hco : I1VCompose.Coarsen Z R') (h : BareCell Z.st) :
    BareCell (stepData P D Z R' bs).outSt := by
  rintro (j | τ) src hk c hc
  · have hk' : (Z.st.atom j.1).kind = .bare src := hk
    have hc' : c ∈ Z.st.part.rebook (sPart L R') (Z.st.atom j.1).book := hc
    obtain ⟨c0, hc0, hsub⟩ := (Z.st.part.mem_rebook_iff hco).1 hc'
    obtain ⟨y, hy⟩ := h j.1 src hk' c0 hc0
    rw [Finset.mem_inter] at hy
    exact ⟨y, Finset.mem_inter.2 ⟨hsub hy.1, hy.2⟩⟩
  · exact absurd hk (by intro h; cases h)

section Run
variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist}

/-- **`BareCell` along a completed run**, before and after the pass, at every clock `≤ N`, given the
coarsening at the commits of the clocks `< N`. -/
theorem bareCell_wRunC (h0 : BareCell Y0.st) (N : ℕ)
    (hco : ∀ j < N, I1VCompose.Coarsen (wPassC par W (wRunC par W D ω o Y0 F0 H j))
      (cc (commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k) (wRunC par W D ω o Y0 F0 H j).F
        (birthsAt H j)))) :
    ∀ j ≤ N, BareCell (wRunC par W D ω o Y0 F0 H j).Y.st ∧
      BareCell (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st := by
  have hpre : ∀ j ≤ N, BareCell (wRunC par W D ω o Y0 F0 H j).Y.st := by
    intro j
    induction j with
    | zero => exact fun _ => h0
    | succ j ih =>
      intro hj
      exact bareCell_step W.P D (wPassC par W (wRunC par W D ω o Y0 F0 H j)) _ (birthsAt H j)
        (hco j (by omega)) (bareCell_cpassC W.P _ _ _ (ih (by omega)))
  exact fun j hj => ⟨hpre j hj, bareCell_cpassC W.P _ _ _ (hpre j hj)⟩

end Run

/-! ## 2. Positive atoms: booking cells meet `I⁰`, `I⁰` a short interval -/

/-- **The geometry of the positive atoms** of a state: every booking cell meets the source interval
`I⁰`, `I⁰` is an interval of at most `C_ph p` sites, the grade is below `g`. -/
structure PosGeo (Cph : ℝ) (g : ℕ) (X : State L) : Prop where
  cell : ∀ j p x α I0, (X.atom j).kind = .pos p x α I0 →
    ∀ c ∈ (X.atom j).book, (X.part.cell c ∩ I0).Nonempty
  iv : ∀ j p x α I0, (X.atom j).kind = .pos p x α I0 → PKOutputs.IsInterval I0
  len : ∀ j p x α I0, (X.atom j).kind = .pos p x α I0 → (I0.card : ℝ) ≤ Cph * p
  grade : ∀ j p x α I0, (X.atom j).kind = .pos p x α I0 → p < g

theorem posGeo_of_minv {P : Params} {g : ℕ} {Y : GState L} (h : LR.MInv P g Y) : PosGeo P.Cph g Y.st :=
  ⟨fun j p x α I0 hk => (h.posCell j p x α I0 hk).2, h.posIv, h.posLen, h.posGrade⟩

theorem eq_pos_of_eraseρ {k : AtomKind L} {p : ℕ} {x : Fin L} {α : ℝ} {I0 : Finset (Fin L)}
    (h : I1ZDefs.eraseρ k = .pos p x α I0) : k = .pos p x α I0 := by
  cases k with
  | bare b => simp [I1ZDefs.eraseρ] at h
  | pos p' x' α' I0' => exact h
  | table K ρ => simp [I1ZDefs.eraseρ] at h

/-- Two cells of equal partitions containing one site are equal. -/
theorem cell_eq_of_mem {Pt Pt' : Partition L} (h : Pt' = Pt) {c' : Fin Pt'.n} {c : Fin Pt.n}
    {y : Fin L} (h1 : y ∈ Pt'.cell c') (h2 : y ∈ Pt.cell c) : Pt'.cell c' = Pt.cell c := by
  subst h
  have e1 := Pt'.cellOf_eq h1
  have e2 := Pt'.cellOf_eq h2
  rw [← e1, e2]

/-- **`PosGeo` is roster data**: a renaming of rosters carries it back. -/
theorem posGeo_rIso {Cph : ℝ} {g : ℕ} {Y Y' : GState L} (e : I1QRel.RIso Y Y') (h : PosGeo Cph g Y'.st) :
    PosGeo Cph g Y.st := by
  have hk : ∀ j p x α I0, (Y.st.atom j).kind = .pos p x α I0 →
      (Y'.st.atom (e.ea j)).kind = .pos p x α I0 := by
    intro j p x α I0 hj
    have h1 := (I1RLDefs.rAtomMeta e j).1
    rw [hj] at h1
    exact eq_pos_of_eraseρ h1
  refine ⟨fun j p x α I0 hj c hc => ?_, fun j p x α I0 hj => h.iv _ _ _ _ _ (hk j p x α I0 hj),
    fun j p x α I0 hj => h.len _ _ _ _ _ (hk j p x α I0 hj),
    fun j p x α I0 hj => h.grade _ _ _ _ _ (hk j p x α I0 hj)⟩
  obtain ⟨y, hy⟩ := Y.st.part.cell_nonempty c
  have hyp : y ∈ Y.st.part.phys (Y.st.atom j).book := Y.st.part.cell_subset_phys hc hy
  rw [← (I1RLDefs.rAtomMeta e j).2, Partition.mem_phys] at hyp
  have hc' := h.cell _ _ _ _ _ (hk j p x α I0 hj) _ hyp
  rwa [cell_eq_of_mem e.part_eq (Partition.mem_cellOf _ y) hy] at hc'

/-! ## 3. Geometry of one clock -/

/-- The sites of a bare term are at most one apart. -/
theorem bareSites_close {src : Fin L ⊕ Fin (L + 1)} {y y' : Fin L} (hy : y ∈ bareSites src)
    (hy' : y' ∈ bareSites src) : |(y.val : ℤ) - y'.val| ≤ 1 := by
  rcases src with i | k
  · simp only [bareSites, Finset.mem_singleton] at hy hy'
    subst hy
    subst hy'
    simp
  · simp only [bareSites, Finset.mem_filter, Finset.mem_univ, true_and] at hy hy'
    rw [abs_le]
    constructor <;> omega

/-- Two sites of an interval are at most `card − 1` apart. -/
theorem interval_span {S : Finset (Fin L)} (hS : PKOutputs.IsInterval S) {y y' : Fin L} (hy : y ∈ S)
    (hy' : y' ∈ S) : |(y.val : ℤ) - y'.val| + 1 ≤ S.card := by
  wlog h : y ≤ y' generalizing y y'
  · have := this hy' hy (not_le.1 h).le
    rwa [abs_sub_comm]
  have hle : y.val ≤ y'.val := h
  have hsub : Finset.Icc y y' ⊆ S := fun z hz => by
    rw [Finset.mem_Icc] at hz
    exact hS y y' z hy hy' hz.1 hz.2
  have hc := Finset.card_le_card hsub
  rw [Fin.card_Icc] at hc
  have h1 : |(y.val : ℤ) - y'.val| = (y'.val : ℤ) - y.val := by
    rw [abs_of_nonpos (by omega)]
    ring
  rw [h1]
  omega

/-- **(A4) and (A5): two guards of one clock are far apart**: points of the guards of two quantum
intervals at gap `> ⌊A a^p⌋` with guards of length `≤ G a` are more than `A a^p + 1 − 2 G a` apart. -/
theorem far_of_gap {par : PP.RegParams} {k : ℕ} {B B' S S' : PP.Iv} (hBS : B.Sub S) (hBS' : B'.Sub S')
    (hlen : (S.len : ℝ) ≤ par.G * (par.cfg k).a) (hlen' : (S'.len : ℝ) ≤ par.G * (par.cfg k).a)
    (hgap : (par.cfg k).sep (par.cfg k).a < B.gap B') {y y' : ℤ}
    (hy : S.lo ≤ y ∧ y ≤ S.hi) (hy' : S'.lo ≤ y' ∧ y' ≤ S'.hi) :
    par.A * ((par.cfg k).a : ℝ) ^ par.p + 1 - 2 * (par.G * (par.cfg k).a) < ((|y - y'| : ℤ) : ℝ) := by
  have hb := I1Geom.box_of_len hBS hlen
  have hb' := I1Geom.box_of_len hBS' hlen'
  have h1a : 1 ≤ (par.cfg k).a := par.a_pos (k + 1)
  have hsep := (PP.A4d.sep_big par k ((par.cfg k).a) h1a).2
  have hy1 : (S.lo : ℝ) ≤ y := by exact_mod_cast hy.1
  have hy2 : (y : ℝ) ≤ S.hi := by exact_mod_cast hy.2
  have hy1' : (S'.lo : ℝ) ≤ y' := by exact_mod_cast hy'.1
  have hy2' : (y' : ℝ) ≤ S'.hi := by exact_mod_cast hy'.2
  have habs1 : (y' : ℝ) - y ≤ ((|y - y'| : ℤ) : ℝ) := by
    have h1 : y' - y ≤ |y - y'| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    have h2 : ((y' - y : ℤ) : ℝ) ≤ ((|y - y'| : ℤ) : ℝ) := Int.cast_le.2 h1
    rwa [Int.cast_sub] at h2
  have habs2 : (y : ℝ) - y' ≤ ((|y - y'| : ℤ) : ℝ) := by
    have h2 : ((y - y' : ℤ) : ℝ) ≤ ((|y - y'| : ℤ) : ℝ) := Int.cast_le.2 (le_abs_self _)
    rwa [Int.cast_sub] at h2
  rcases PP.A4d.gap_cases B B' _ (not_le.2 hgap) with ⟨-, h⟩ | ⟨-, h⟩
  · have h' : (((par.cfg k).sep (par.cfg k).a : ℕ) : ℝ) + 2 ≤ (B'.lo : ℝ) - B.hi := by exact_mod_cast h
    linarith [hb.2, hb'.1]
  · have h' : (((par.cfg k).sep (par.cfg k).a : ℕ) : ℝ) + 2 ≤ (B.lo : ℝ) - B'.hi := by exact_mod_cast h
    linarith [hb.1, hb'.2]

/-! ## 4. On the local run -/

section Loc
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **The commits of every clock `t ≤ j` of the local run coarsen the partition** (any sample, any
rule). -/
theorem coarsen_loc (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ) {t : ℕ}
    (ht : t ≤ j) :
    I1VCompose.Coarsen (QUGCdStmt.passD F par' γ L e r D x t) (QUGCdStmt.regD F par' γ L e r D x t) := by
  have hpc := QUGCdReg2.pcoh_runLD hW D x t (by omega)
  have hPO : I1TAdm.PartOK (QUGCdStmt.passD F par' γ L e r D x t).st
      (QUGCbStmt.runLD F par' γ L e r D x t).F := fun c => by
    rcases hb : (QUGCbStmt.runLD F par' γ L e r D x t).Y.st.isPart c with _ | _
    · obtain ⟨i, hi, -⟩ := hpc.free c hb
      exact Or.inr ⟨i, hi⟩
    · obtain ⟨d, hd, he⟩ := hpc.stored c hb
      exact Or.inl ⟨d, hd, he⟩
  exact I1TAdm.coarsen_of (Z := QUGCdStmt.passD F par' γ L e r D x t)
    (c := cfg (WT F par' γ (ofBox e x)).par (QUGCbStmt.runLD F par' γ L e r D x t).Y.st.k)
    (bs := birthsAt (decH r.1) t) hPO (QUGCdReg.cells_runLD hW D x ht)

/-- **`BareCell` on the local run** after the pass of every clock `t ≤ j` (any sample, any rule). -/
theorem bareCell_loc (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ) {t : ℕ}
    (ht : t ≤ j) : BareCell (QUGCdStmt.passD F par' γ L e r D x t).st :=
  (bareCell_wRunC (par := par') (W := WT F par' γ (ofBox e x)) (D := D) (ω := ofBox e x) (o := 0)
    (Y0 := FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L))
    (F0 := I1Geom.reg0) (H := decH r.1) (bareCell_start _ _ _ _ _ _) j
    (fun k hk => coarsen_loc hW D x (by omega)) t ht).2

/-- **`PosGeo` on the local run** after the pass of every clock `t ≤ j` (any sample, any rule), with
grade bound `b_{1+t} = a_{t+2}`: LR's `MInv` on the local formal run (QULh, no admissibility), through
the formal pass, carried by QULe's roster identity. -/
theorem posGeo_loc {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (hW : RowWit F par' γ L e r ω H μ j)
    (D : Diag L) (x : coords e → ℝ) {t : ℕ} (ht : t ≤ j) :
    PosGeo (F.Pr γ (ofBox e x)).Cph ((F.Pr γ (ofBox e x)).b (1 + t))
      (QUGCdStmt.passD F par' γ L e r D x t).st := by
  have hP : (F.Pr γ (ofBox e x)).Valid := PX.SJ.withRq_valid F.bp (F.P γ) (ofBox e x) 0 hL.valid
  have h0 := QULh.minv_start hL (ofBox e x) (maskL e r) (ofBox e x) 0 (F.plus L)
  obtain ⟨hM, -, hk⟩ := QULh.minv_run_of D F.par (F.n γ) (maskL e r) (ofBox e x) 0 (F.plus L)
    (decH r.1) hP h0 (T := j + 1) (fun _ hs => QULh.refines_loc hW hs) t (by omega)
  have hM' : LR.MInv (F.Pr γ (ofBox e x))
      ((F.Pr γ (ofBox e x)).a (LR.fRun (F.Pr γ (ofBox e x)) D F.par (F.n γ) (maskL e r) (ofBox e x) 0
        (F.plus L) (decH r.1) t).st.k)
      (LR.fRun (F.Pr γ (ofBox e x)) D F.par (F.n γ) (maskL e r) (ofBox e x) 0 (F.plus L)
        (decH r.1) t) := by
    rw [hk]
    exact hM
  have hG := (LR.minv_gpassF' hP hM').1
  rw [hk] at hG
  obtain ⟨e'⟩ := (QULe.sameRoster_run (par := par') (W := WT F par' γ (ofBox e x)) (D := D)
    (ω := ofBox e x) (o := 0)
    (Y0 := FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L))
    (F0 := I1Geom.reg0) (H := decH r.1) rfl (decH_sorted r.1) hP h0.pendGF t).2
  exact posGeo_rIso e' (posGeo_of_minv hG)

/-- **A cell of the local partition meeting `B` lies in the guard `S`** (every clock `t ≤ j`): its
stored cells are witness cells, and the witness's guard is a union of its cells ((A2′)). -/
theorem cell_sub_guard_loc (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ)
    {t : ℕ} (ht : t ≤ j) (τ : TIx L (birthsAt (decH r.1) t))
    (c : Fin (QUGCdStmt.passD F par' γ L e r D x t).st.part.n)
    (hc : ((QUGCdStmt.passD F par' γ L e r D x t).st.part.cell c ∩ clip L (tB τ)).Nonempty) :
    (QUGCdStmt.passD F par' γ L e r D x t).st.part.cell c ⊆ clip L (I1VCompose.tS τ) := by
  have hA := QUGSep.admG_wit hW
  obtain ⟨β, hβ, hk, he⟩ := GF.rec_of_tix (H := decH r.1) τ
  have hB : tB τ = β.B := by
    show ((birthsAt (decH r.1) t).get τ.1).2.1 = β.B
    rw [he]
  have hS : I1VCompose.tS τ = β.S := by
    show ((birthsAt (decH r.1) t).get τ.1).2.2 = β.S
    rw [he]
  have hβH : β ∈ H := ((QUGSep.mem_loc hW).1 hβ).1
  have hR := hA.2.2 β hβH
  rw [hB] at hc
  rw [hS]
  have hpc0 := QUGCdReg2.pcoh_runLD hW D x t (by omega)
  have hpc : PCoh (QUGCdStmt.passD F par' γ L e r D x t).st (QUGCbStmt.runLD F par' γ L e r D x t).F :=
    ⟨hpc0.stored, hpc0.free⟩
  rcases hb : (QUGCdStmt.passD F par' γ L e r D x t).st.isPart c with _ | _
  · obtain ⟨i, hi, -⟩ := hpc.free c hb
    rw [hi] at hc ⊢
    obtain ⟨y, hy⟩ := hc
    rw [Finset.mem_inter, Finset.mem_singleton] at hy
    rw [Finset.singleton_subset_iff, ← hy.1]
    exact clip_mono hR.BS hy.2
  · obtain ⟨d, hd, he'⟩ := hpc.stored c hb
    rw [he'] at hc ⊢
    have hF : (QUGCbStmt.runLD F par' γ L e r D x t).F = I1Geom.fReg F.par (decH r.1) t :=
      QUGCdPair.runLD_F D x t
    rw [hF, QUGCdReg.fReg_decH hW (by omega), (I1HistLoc.fReg_restrict hA (Qiv e) t).2] at hd
    have hdH := (List.mem_filter.1 hd).1
    have hm : d.Meets β.B := I1UBirth.meets_of_clip (Finset.not_disjoint_iff_nonempty_inter.mpr hc)
    have hmS : d.Meets β.S := by
      obtain ⟨h1, h2⟩ := hR.BS
      obtain ⟨m1, m2⟩ := hm
      exact ⟨by omega, by omega⟩
    rw [← hk] at hdH
    exact clip_mono (hR.guard d hdH hmS)

/-- **`ClockLoc.one` on the local run**: a bare or positive atom of the local state after the pass of
clock `t ≤ j` is assigned to at most one birth of the clock (any sample, any rule), from `LegalRunHyp`,
the row witness and the parameter condition `C_ph q₊ + 2 G ≤ A`. -/
theorem one_loc {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hCA : (F.P γ).Cph * F.par.qp + 2 * F.par.G ≤ F.par.A)
    (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ) {t : ℕ} (ht : t ≤ j) :
    ∀ (τ τ' : TIx L (birthsAt (decH r.1) t)) (i : (QUGCdStmt.passD F par' γ L e r D x t).st.aIdx),
      AsgAtom (QUGCdStmt.passD F par' γ L e r D x t) (tB τ) i →
      AsgAtom (QUGCdStmt.passD F par' γ L e r D x t) (tB τ') i →
      ¬ ((QUGCdStmt.passD F par' γ L e r D x t).st.atom i).IsTable → τ = τ' := by
  intro τ τ' i ha ha' hnt
  by_contra hne
  have hA := QUGSep.admG_wit hW
  obtain ⟨β, hβ, hk, he⟩ := GF.rec_of_tix (H := decH r.1) τ
  obtain ⟨β', hβ', hk', he'⟩ := GF.rec_of_tix (H := decH r.1) τ'
  have hS : I1VCompose.tS τ = β.S := by
    show ((birthsAt (decH r.1) t).get τ.1).2.2 = β.S
    rw [he]
  have hS' : I1VCompose.tS τ' = β'.S := by
    show ((birthsAt (decH r.1) t).get τ'.1).2.2 = β'.S
    rw [he']
  have hβH : β ∈ H := ((QUGSep.mem_loc hW).1 hβ).1
  have hβH' : β' ∈ H := ((QUGSep.mem_loc hW).1 hβ').1
  -- distinct births of a clock come from distinct records (their guards are apart)
  have hap := (QUGCdReg.clockH_decH hW (t := t) (by omega)).apart τ.1 τ'.1 (fun h => hne (Subtype.ext h))
  have hne' : β ≠ β' := by
    intro h
    apply hap
    rw [he, he', ← h]
    exact ⟨β.S.le, β.S.le⟩
  -- (A4), (A5)
  have hR := hA.2.2 β hβH
  have hR' := hA.2.2 β' hβH'
  have hgap := hR.apart β' hβH' (Ne.symm hne') (hk'.trans hk.symm)
  have hlen' : (β'.S.len : ℝ) ≤ F.par.G * (F.par.cfg β.k).a := by
    rw [hk, ← hk']
    exact hR'.len
  -- the two booking cells, inside the two guards
  obtain ⟨c1, hc1, hm1⟩ := (I1UBirth.asgAtom_iff hnt).1 ha
  obtain ⟨c2, hc2, hm2⟩ := (I1UBirth.asgAtom_iff hnt).1 ha'
  have hs1 := cell_sub_guard_loc hW D x ht τ c1 hm1
  have hs2 := cell_sub_guard_loc hW D x ht τ' c2 hm2
  rw [hS] at hs1
  rw [hS'] at hs2
  have hfar : ∀ y ∈ (QUGCdStmt.passD F par' γ L e r D x t).st.part.cell c1,
      ∀ y' ∈ (QUGCdStmt.passD F par' γ L e r D x t).st.part.cell c2,
      F.par.A * ((F.par.cfg β.k).a : ℝ) ^ F.par.p + 1 - 2 * (F.par.G * (F.par.cfg β.k).a) <
        ((|(y.val : ℤ) - y'.val| : ℤ) : ℝ) := by
    intro y hy y' hy'
    exact far_of_gap hR.BS hR'.BS hR.len hlen' hgap (mem_clip.1 (hs1 hy)) (mem_clip.1 (hs2 hy'))
  -- the scale `a = a_{t+1}`
  have h1a : 1 ≤ (F.par.cfg β.k).a := F.par.a_pos (β.k + 1)
  have ha1 : (1 : ℝ) ≤ (F.par.cfg β.k).a := by exact_mod_cast h1a
  have hbig := (PP.A4d.sep_big F.par β.k ((F.par.cfg β.k).a) h1a).1
  have hA0 := PP.A5Constants.A_pos F.par
  have hpow : ((F.par.cfg β.k).a : ℝ) ≤ ((F.par.cfg β.k).a : ℝ) ^ F.par.p :=
    Real.self_le_rpow_of_one_le ha1 F.par.p_gt.le
  rcases hkind : ((QUGCdStmt.passD F par' γ L e r D x t).st.atom i).kind with src | ⟨p, x0, α, I0⟩ | ⟨K0, ρ⟩
  · -- a bare atom: its sites are at most one apart
    have hbc := bareCell_loc hW D x ht
    obtain ⟨y1, hy1⟩ := hbc i src hkind c1 hc1
    obtain ⟨y2, hy2⟩ := hbc i src hkind c2 hc2
    rw [Finset.mem_inter] at hy1 hy2
    have hcl : ((|(y1.val : ℤ) - y2.val| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast bareSites_close hy1.2 hy2.2
    have hf := hfar y1 hy1.1 y2 hy2.1
    linarith
  · -- a positive atom: its booking cells meet `I⁰`, an interval of at most `C_ph p` sites
    have hpg := posGeo_loc hL hW D x ht
    obtain ⟨y1, hy1⟩ := hpg.cell i p x0 α I0 hkind c1 hc1
    obtain ⟨y2, hy2⟩ := hpg.cell i p x0 α I0 hkind c2 hc2
    rw [Finset.mem_inter] at hy1 hy2
    have hsp : ((|(y1.val : ℤ) - y2.val| : ℤ) : ℝ) + 1 ≤ (I0.card : ℝ) := by
      exact_mod_cast interval_span (hpg.iv i p x0 α I0 hkind) hy1.2 hy2.2
    have hlen : (I0.card : ℝ) ≤ (F.P γ).Cph * p := hpg.len i p x0 α I0 hkind
    have hgr : p < (F.P γ).a (1 + t + 1) := hpg.grade i p x0 α I0 hkind
    rw [hL.sched.a, show 1 + t + 1 = t + 1 + 1 by omega] at hgr
    have hka : (F.par.cfg β.k).a = F.par.a (t + 1) := by
      rw [hk]
      rfl
    have hr := F.par.hi_ratio (t + 1)
    have hp1 : (p : ℝ) ≤ F.par.qp * (F.par.cfg β.k).a := by
      rw [hka]
      exact (by exact_mod_cast hgr.le : (p : ℝ) ≤ F.par.a (t + 1 + 1)).trans hr
    have hCph : (0 : ℝ) ≤ (F.P γ).Cph := by linarith [hL.valid.Cph]
    have h1 : (F.P γ).Cph * p ≤ (F.P γ).Cph * (F.par.qp * (F.par.cfg β.k).a) :=
      mul_le_mul_of_nonneg_left hp1 hCph
    have h2 : ((F.P γ).Cph * F.par.qp + 2 * F.par.G) * ((F.par.cfg β.k).a : ℝ) ≤
        F.par.A * ((F.par.cfg β.k).a : ℝ) :=
      mul_le_mul_of_nonneg_right hCA (by positivity)
    have h3 : F.par.A * ((F.par.cfg β.k).a : ℝ) ≤ F.par.A * ((F.par.cfg β.k).a : ℝ) ^ F.par.p :=
      mul_le_mul_of_nonneg_left hpow hA0.le
    have hf := hfar y1 hy1.1 y2 hy2.1
    linarith
  · exact hnt ⟨K0, ρ, hkind⟩

end Loc

end QUSur
