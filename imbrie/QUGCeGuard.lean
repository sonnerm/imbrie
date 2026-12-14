import imbrie.QUGCeH1
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QUGCbStmt
import imbrie.QUGCeRun
import imbrie.QUGCeZone
import imbrie.QUGCeRoster
import imbrie.QUGCeJ4

/-! # QUGCeGuard · every guard lies in one cell of the final partition, from the register facts

Round of 2026-12-07 20:00, row `QUGCe`. Log: `imbrie/QU_GCE_log.md` §3.

The field `guards` of `QUGCeH1.ZoneIn5` ((H3): the guard of every birth of the local history before the
row's clock lies in one cell of the final partition) follows from the register facts already in it: by
`ClockH` the guards of one clock are not nested, so each becomes a stored cell after its step
(`I1TAdm.guard_mem_commitBs`); stored cells only grow (`QUGCeRoster.cells_sub_later`); the final stored
cells are pairwise disjoint and the final partition is coherent with them (`PCoh`), so the clip of a final
stored cell is a cell (`cell_of_stored`).

* `cell_of_stored`, **`guard_in_cell`**, `ZoneIn6` (= `ZoneIn5` without `guards`, with `0 < L`),
  **`zoneIn5_of_zoneIn6`**, **`ringInertStmt_F3_final`**. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP

namespace QUGCeGuard

open I1OpRun I1WRun PX.FC PX.GF
open QPRun QPT1Def QPT1Price QPRLT1 QPRLK QUGCbStmt QUGCeRun QUGCeZone
  QUGCeRoster QUGCeJ4 QUGCeH1

variable {L : ℕ}

/-- **The clip of a stored cell is a cell** of a partition coherent with a register whose stored cells
are pairwise disjoint. -/
theorem cell_of_stored {X : State L} {R : PP.Reg} (hP : PCoh X R)
    (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c')) {d : PP.Iv} (hdm : d ∈ R.cells) {i : Fin L}
    (hi : i ∈ clip L d) : X.part.cell (X.part.cellOf i) = clip L d := by
  rcases hb : X.isPart (X.part.cellOf i) with _ | _
  · obtain ⟨i', hi', hno⟩ := hP.free _ hb
    exfalso
    have hmem : i ∈ X.part.cell (X.part.cellOf i) := X.part.mem_cellOf i
    rw [hi', Finset.mem_singleton] at hmem
    subst hmem
    exact hno d hdm hi
  · obtain ⟨d'', hd'', he''⟩ := hP.stored _ hb
    have hid'' : i ∈ clip L d'' := he'' ▸ X.part.mem_cellOf i
    have hm : d''.Meets d := by
      rw [mem_clip] at hi hid''
      exact ⟨by omega, by omega⟩
    rw [he'', eq_of_meets hd hd'' hdm hm]

/-- **Every guard of the local history before the row's clock lies in one cell of the final
partition**, from GF's start, `Valid`, (A0) and the register facts `hfd`, `hck`. -/
theorem guard_in_cell {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}
    {x : coords e → ℝ} (hL : 0 < L)
    (hs : StartM (F.Pr γ (ofBox e x)) (startL F par' γ L e r x) I1Geom.reg0)
    (hv : (F.Pr γ (ofBox e x)).Valid) (hA : ∀ β ∈ decH r.1, β.C.Sub β.B ∧ β.B.Sub β.S)
    (hfd : ∀ j ≤ jOf F.par e,
      (I1Geom.fReg F.par (decH r.1) j).cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hck : ∀ j < jOf F.par e, I1TStep.ClockH (I1Geom.fReg F.par (decH r.1) j) (birthsAt (decH r.1) j)) :
    ∀ j < jOf F.par e, ∀ c ∈ (decH r.1).trips j,
      ∃ f, clip L c.2.2 ⊆ (partF F par' γ L e r x).cell f := by
  intro j hj c hc
  have hM := runM_of_reg (par := par') (W := WT F par' γ (ofBox e x)) (D := F.D L) (ω := ofBox e x)
    (o := 0) hv hs (decH_sorted r.1) hA (jOf F.par e) hfd hck
  -- the guard is a stored cell after the step of clock `j`
  have hC : I1TStep.ClockH (wRunC par' (WT F par' γ (ofBox e x)) (F.D L) (ofBox e x) 0
      (startL F par' γ L e r x) I1Geom.reg0 (decH r.1) j).F (birthsAt (decH r.1) j) := by
    rw [(hM j hj.le).F]; exact hck j hj
  have hmem : c.2.2 ∈ (wRunC par' (WT F par' γ (ofBox e x)) (F.D L) (ofBox e x) 0
      (startL F par' γ L e r x) I1Geom.reg0 (decH r.1) (j + 1)).F.cells :=
    I1TAdm.guard_mem_commitBs _ (birthsAt (decH r.1) j) _ (I1TAdm.guards_notSub hC) c hc
  -- it lies in a final stored cell
  obtain ⟨d', hd'm, hsub⟩ := cells_sub_later (par := par') (W := WT F par' γ (ofBox e x))
    (D := F.D L) (ω := ofBox e x) (o := 0) (Y0 := startL F par' γ L e r x) (F0 := I1Geom.reg0)
    (H := decH r.1) (j + 1) (jOf F.par e) (by omega) c.2.2 hmem
  have hpc := (hM (jOf F.par e) le_rfl).pcoh
  have hdF : (wRunC par' (WT F par' γ (ofBox e x)) (F.D L) (ofBox e x) 0 (startL F par' γ L e r x)
      I1Geom.reg0 (decH r.1) (jOf F.par e)).F.cells.Pairwise (fun c c' => ¬ c.Meets c') := by
    rw [(hM (jOf F.par e) le_rfl).F]; exact hfd _ le_rfl
  by_cases hne : (clip L c.2.2).Nonempty
  · obtain ⟨i, hi⟩ := hne
    refine ⟨(partF F par' γ L e r x).cellOf i, ?_⟩
    have hcell := cell_of_stored hpc hdF hd'm (clip_mono hsub hi)
    show clip L c.2.2 ⊆ (partF F par' γ L e r x).cell ((partF F par' γ L e r x).cellOf i)
    have e1 : (partF F par' γ L e r x).cell ((partF F par' γ L e r x).cellOf i) = clip L d' := hcell
    rw [e1]
    exact clip_mono hsub
  · refine ⟨(partF F par' γ L e r x).cellOf ⟨0, hL⟩, ?_⟩
    intro y hy
    exact absurd ⟨y, hy⟩ hne

/-- **`ZoneIn5` without `guards`** (with `0 < L`, true at every witnessed row). -/
structure ZoneIn6 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (x : coords e → ℝ) (D' : Diag L) : Prop where
  hL : 0 < L
  start : StartM (F.Pr γ (ofBox e x)) (startL F par' γ L e r x) I1Geom.reg0
  valid : (F.Pr γ (ofBox e x)).Valid
  j4start : PosLt (startL F par' γ L e r x) ((F.Pr γ (ofBox e x)).a (startL F par' γ L e r x).st.k)
  hfd : ∀ j ≤ jOf F.par e, (I1Geom.fReg F.par (decH r.1) j).cells.Pairwise (fun c c' => ¬ c.Meets c')
  hck : ∀ j < jOf F.par e, I1TStep.ClockH (I1Geom.fReg F.par (decH r.1) j) (birthsAt (decH r.1) j)
  clock : ∀ j < jOf F.par e, ClockA5 par' (WT F par' γ (ofBox e x)) (F.D L) D' (ofBox e x) 0
    (startL F par' γ L e r x) I1Geom.reg0 (decH r.1) (Kz F par' γ L e r x)
    (fun j => Kz F par' γ L e r x (j + 1)) j
  h2 : ∀ j ≤ jOf F.par e, H2Rest4 (runLD F par' γ L e r (F.D L) x j).Y
  h2' : ∀ j ≤ jOf F.par e, H2Rest4 (runLD F par' γ L e r D' x j).Y
  hA : ∀ β ∈ decH r.1, β.C.Sub β.B ∧ β.B.Sub β.S

theorem zoneIn5_of_zoneIn6 {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}
    {x : coords e → ℝ} {D' : Diag L} (h : ZoneIn6 F par' γ L e r x D') : ZoneIn5 F par' γ L e r x D' :=
  ⟨h.start, h.valid, h.j4start, h.hfd, h.hck, h.clock, h.h2, h.h2',
    guard_in_cell h.hL h.start h.valid h.hA h.hfd h.hck, h.hA⟩

/-- **`RingInertStmt` at `F3`: the final form of the reduction.** From the state half of QUGCd's (H1)
(`H1StateStmt`) and, at every witnessed row, point `x` of `Dr''` and rule `D'` agreeing with `F.D L` on the
tested births, `ZoneIn6`: GF's metadata start of the local start, `Valid`, (J4) of the start, (H3) per
clock (`hfd`, `hck`), the analytic clock facts `ClockA5` at the zone boxes, `H2Rest4` on both runs, (A0). -/
theorem ringInertStmt_F3_final (P : DisorderLaw) (q : QXFinal3.Par) (par' : I1FRun.Params) (γ : ℝ)
    (hH1 : H1StateStmt (QXFinal3.F3 P q) par' γ)
    (hz : ∀ L e n (r : RowKey''), (rowBase'' (QXFinal3.F3 P q) par' γ L e n r).Nonempty →
      ∀ x ∈ Dr'' (QXFinal3.F3 P q) par' γ L e n r, ∀ D' : Diag L,
        TestedAgree (QXFinal3.F3 P q) γ L e r.1 x ((QXFinal3.F3 P q).D L) D' →
        ZoneIn6 (QXFinal3.F3 P q) par' γ L e r.1 x D') :
    RingInertStmt (QXFinal3.F3 P q) par' γ :=
  ringInertStmt_F3_H1 P q par' γ hH1 fun L e n r hne x hx D' hag =>
    zoneIn5_of_zoneIn6 (hz L e n r hne x hx D' hag)

end QUGCeGuard
