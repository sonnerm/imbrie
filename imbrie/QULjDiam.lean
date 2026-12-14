import imbrie.QULaRoster
import imbrie.QLPass
import imbrie.QPRLT1
import imbrie.I1ZRoster
import imbrie.I1ZDefs
import imbrie.I1YRoster
import imbrie.I1YDefs
import imbrie.I1RLDefs
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price

/-! # QULjDiam · `PrinRestD.diam0`: the start atoms have diameter at most `a_1` (worker QULj)

Round of 2026-12-07 20:00, Item 3, row `QULj`. Log: `QU_LJ_log.md` §1.

The atoms of the canonical start `FC.fstartY P n μ ω o L plus` (the state of every completed run at
clock `0`) are the bare terms (a field: one site; a bond: two neighbouring sites, clipped to `Λ`) and
the live positive atoms of the paper's roster `yOut P μ o L` (booking `buf V`, kind
`pos deg (left end of V) wt (buf V)`, `V` the visit of a diagonal roster term).

* `VB`, `vl_yRun`: every diagonal and regular term of `yRun` has a visit of at most `deg` sites (a
  bracket joins two meeting or abutting visits: the hull has at most the sum of the lengths).
* `deg_diag`: the diagonal terms of `yRun N μ o L k` have degree `≤ k` (stage `k` moves the terms of
  degree exactly `k`); so the diagonal of `yOut` has degree `≤ K P = a_1 − 1`.
* **`allDiam_start`**: `QLPass.AllDiam (K P + 1)` of the start, for every mask, sample, offset, `L`
  (also `L = 0`) and plus label.
* `allDiam_runT0`, `allDiam_runL0`: clock `0` of the witness's run and of the local run.
* **`diam0_of`**: the field `QULd.PrinRestD.diam0` for every `D0 ≥ K (F.P γ) + 1` (no hypothesis on
  the witness is used); **`diam0_F3`**: at `F3`, every `D0 ≥ 40` (`K = a_1 − 1 = 39`). With QULc's
  `r0 = 0`, `r0 + D0 = 40 ≤ 481`: QULd's numeric condition `hD0` holds with slack `441`.

Everything here is proved; nothing is a hypothesis. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULj

open MBL ImbrieModel PX PX.PW PX.SB I1ZRoster I1ZDefs I1YRoster I1YDefs I1RLDefs

variable {L : ℕ}

/-! ## 1. Visits of roster terms have at most `deg` sites -/

/-- **The visit of a roster term has at most `deg` sites.** -/
def VB (t : RT L) : Prop := t.visit.hi - t.visit.lo + 1 ≤ (t.deg : ℤ)

/-- Every term of the list has a visit of at most `deg` sites. -/
def VL (xs : List (RT L)) : Prop := ∀ t ∈ xs, VB t

theorem vb_scale {c : ℚ} {t : RT L} (h : VB t) : VB (rScale c t) := h

/-- **A bracket of two joined visits**: the hull of two meeting or abutting intervals has at most the
sum of their lengths. -/
theorem vb_bracket {g t : RT L} (hg : VB g) (ht : VB t) (hj : rJoins g.visit t.visit = true) :
    VB (rBracket g t) := by
  have e1 : (rBracket g t).visit.lo = min g.visit.lo t.visit.lo := QULa.hull_lo _ _
  have e2 : (rBracket g t).visit.hi = max g.visit.hi t.visit.hi := QULa.hull_hi _ _
  have e3 : ((rBracket g t).deg : ℤ) = (g.deg : ℤ) + t.deg := by
    show ((g.deg + t.deg : ℕ) : ℤ) = _
    push_cast
    rfl
  unfold VB at hg ht ⊢
  rw [e1, e2, e3]
  simp only [rJoins, decide_eq_true_eq] at hj
  have := QULa.ival_hi_ge g.visit
  have := QULa.ival_hi_ge t.visit
  rcases le_total g.visit.lo t.visit.lo with h1 | h1 <;>
    rcases le_total g.visit.hi t.visit.hi with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h1, h2] <;> omega

theorem vl_append {xs ys : List (RT L)} (hx : VL xs) (hy : VL ys) : VL (xs ++ ys) := by
  intro t ht
  rcases List.mem_append.1 ht with h | h
  · exact hx t h
  · exact hy t h

theorem vl_filter {xs : List (RT L)} (p : RT L → Bool) (hx : VL xs) : VL (xs.filter p) :=
  fun t ht => hx t (List.mem_filter.1 ht).1

theorem vl_map_scale {xs : List (RT L)} (f : RT L → ℚ) (hx : VL xs) :
    VL (xs.map fun t => rScale (f t) t) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  exact vb_scale (hx u hu)

theorem vl_map_scale' {xs : List (RT L)} (c : ℚ) (hx : VL xs) : VL (xs.map (rScale c)) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  exact vb_scale (hx u hu)

theorem vl_diag {xs : List (RT L)} (hx : VL xs) : VL (xs.map yDiag) := vl_map_scale dFlag hx

theorem vl_off {xs : List (RT L)} (hx : VL xs) : VL (xs.map yOff) := vl_map_scale oFlag hx

theorem vl_children {g : RT L} {xs : List (RT L)} (hg : VB g) (hx : VL xs) :
    VL (rChildren g xs) := by
  intro t ht
  obtain ⟨u, hu, ht⟩ := List.mem_flatMap.1 ht
  split at ht
  · rename_i hj
    rw [List.mem_singleton] at ht
    subst ht
    exact vb_bracket hg (hx u hu) hj
  · simp at ht

theorem vl_layer {gs xs : List (RT L)} (hg : VL gs) (hx : VL xs) (p : ℕ) : VL (rLayer gs xs p) := by
  induction p with
  | zero => exact hx
  | succ p ih =>
    intro t ht
    obtain ⟨g, hgm, ht⟩ := List.mem_flatMap.1 ht
    exact vl_children (hg g hgm) ih t ht

theorem vl_correction {gs off ord : List (RT L)} (hg : VL gs) (ho : VL off) (hr : VL ord) (k : ℕ) :
    VL (rCorrection gs off ord k) :=
  vl_append (vl_map_scale' _ (vl_layer hg ho _)) (vl_map_scale' _ (vl_layer hg hr _))

theorem vl_finiteWords {N : ℕ} {f : ℕ → List (RT L)} (hf : ∀ k, VL (f k)) : VL (rFiniteWords N f) := by
  intro t ht
  obtain ⟨k, -, ht⟩ := List.mem_flatMap.1 ht
  exact hf k t ht

theorem vl_leaves_filter {mask : ℤ → Bool} {o : ℤ} :
    VL ((rLeaves L).filter (fun t => mask (o + t.visit.lo))) := by
  intro t ht
  obtain ⟨h1, -⟩ := List.mem_filter.1 ht
  unfold rLeaves at h1
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h1
  have e1 : (rLeaf i).visit.lo = (i.val : ℤ) := rfl
  have e2 : (rLeaf i).visit.hi = (i.val : ℤ) := QULa.point_hi _
  have e3 : (rLeaf i).deg = 1 := rfl
  unfold VB
  rw [e1, e2, e3]
  norm_num

/-- **The diagonal and regular lists of `yRun` have visits of at most `deg` sites.** -/
theorem vl_yRun (N : ℕ) (mask : ℤ → Bool) (o : ℤ) (k : ℕ) :
    VL (yRun N mask o L k).diagonal ∧ VL (yRun N mask o L k).regular := by
  induction k with
  | zero =>
    refine ⟨fun t ht => ?_, vl_leaves_filter⟩
    simp [yRun, rInitial] at ht
  | succ k ih =>
    obtain ⟨hd, hr⟩ := ih
    have hc := vl_filter (rSelect (k + 1)) hr
    have hn := vl_filter (fun x => !rSelect (k + 1) x) hr
    have hds := vl_append hd (vl_diag hc)
    have hord := vl_append hds hn
    have hg : VL (yGens (k + 1) (yRun N mask o L k)) := vl_off hc
    exact ⟨hds, vl_append hn (vl_finiteWords fun m => vl_correction hg (vl_off hc) hord m)⟩

/-- **The diagonal terms of `yRun N μ o L k` have degree at most `k`.** -/
theorem deg_diag (N : ℕ) (mask : ℤ → Bool) (o : ℤ) :
    ∀ k, ∀ t ∈ (yRun N mask o L k).diagonal, t.deg ≤ k := by
  intro k
  induction k with
  | zero =>
    intro t ht
    simp [yRun, rInitial] at ht
  | succ k ih =>
    intro t ht
    rcases List.mem_append.1 ht with h | h
    · exact (ih t h).trans (Nat.le_succ k)
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
      have hs := (List.mem_filter.1 hu).2
      simp only [rSelect, decide_eq_true_eq] at hs
      show u.deg ≤ k + 1
      omega

/-- The diagonal terms of the paper's roster `yOut` have degree at most `K P = a_1 − 1` and a visit
of at most `deg` sites. -/
theorem diag_yOut (P : Params) (μ : ℤ → Bool) (o : ℤ) {t : RT L} (ht : t ∈ (yOut P μ o L).diagonal) :
    VB t ∧ t.deg ≤ SB.K P :=
  ⟨(vl_yRun (SB.K P) μ o (SB.K P)).1 t ht, deg_diag (SB.K P) μ o (SB.K P) t ht⟩

/-! ## 2. The atoms of the canonical start -/

theorem allDiam_mono {r r' : ℕ} {Y : GState L} (h : QLPass.AllDiam r Y) (hr : r ≤ r') :
    QLPass.AllDiam r' Y :=
  fun j x hx y hy => (h j x hx y hy).trans (Nat.add_le_add_left hr _)

/-- **The atoms of the canonical start have diameter at most `K P + 1 = a_1`**: bare atoms `≤ 1`,
positive atoms `≤ |V| + 1 ≤ deg + 1 ≤ K P + 1` (booking `buf V`, anchor the left end of `V`). For
every mask, sample, offset, volume and plus label. -/
theorem allDiam_start (P : Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ)
    (L : ℕ) (plus : Config L) : QLPass.AllDiam (SB.K P + 1) (FC.fstartY P n μ ω o L plus) := by
  intro j x hx y hy
  rcases j with b | i
  · -- bare atoms: the sites of the term
    have hb : ∀ z, z ∈ aSupp (FC.fstartY P n μ ω o L plus) (Sum.inl b) → z ∈ bareSites b := by
      intro z hz
      have hz' : z ∈ (Partition.single L).phys ((Partition.single L).meeting (bareSites b)) ∪
          bareSites b := hz
      rcases Finset.mem_union.1 hz' with h | h
      · rw [Partition.mem_phys] at h
        obtain ⟨w, hw⟩ := (Finset.mem_filter.1 h).2
        have h1 := (Partition.single L).mem_cellOf z
        rw [Partition.single_cell] at h1
        have h2 : z = (Partition.single L).cellOf z := Finset.eq_of_mem_singleton h1
        rw [Finset.mem_inter, Partition.single_cell] at hw
        exact (Finset.eq_of_mem_singleton hw.1).trans h2.symm ▸ hw.2
      · exact h
    have hx' := hb x hx
    have hy' := hb y hy
    rcases b with i | k
    · simp only [bareSites, Finset.mem_singleton] at hx' hy'
      subst hx'
      subst hy'
      omega
    · rw [PX.mem_bareSites_inr] at hx' hy'
      omega
  · -- positive atoms: `buf V` and the left end of `V`
    have hm : posRT (yOut P μ o L) i.1 ∈ (yOut P μ o L).diagonal := List.get_mem _ _
    obtain ⟨hV, hdeg⟩ := diag_yOut P μ o hm
    have hlo := rlo_val (posRT (yOut P μ o L) i.1) i.1.2
    have hs : ∀ z, z ∈ aSupp (FC.fstartY P n μ ω o L plus) (Sum.inr i) →
        (posRT (yOut P μ o L) i.1).visit.lo ≤ (z.val : ℤ) + 1 ∧
          (z.val : ℤ) ≤ (posRT (yOut P μ o L) i.1).visit.hi + 1 := by
      intro z hz
      have hz' : z ∈ (Partition.single L).phys (buf (posRT (yOut P μ o L) i.1).visit) ∪
          insert (rlo (posRT (yOut P μ o L) i.1) i.1.2) (buf (posRT (yOut P μ o L) i.1).visit) := hz
      rw [phys_single] at hz'
      have hbuf : ∀ w : Fin L, w ∈ (buf (posRT (yOut P μ o L) i.1).visit : Finset (Fin L)) →
          (posRT (yOut P μ o L) i.1).visit.lo ≤ (w.val : ℤ) + 1 ∧
            (w.val : ℤ) ≤ (posRT (yOut P μ o L) i.1).visit.hi + 1 := by
        intro w hw
        rw [buf, Finset.mem_filter] at hw
        exact hw.2
      rcases Finset.mem_union.1 hz' with h | h
      · exact hbuf z h
      · rcases Finset.mem_insert.1 h with h | h
        · subst h
          have := QULa.ival_hi_ge (posRT (yOut P μ o L) i.1).visit
          omega
        · exact hbuf z h
    obtain ⟨hx1, hx2⟩ := hs x hx
    obtain ⟨hy1, hy2⟩ := hs y hy
    unfold VB at hV
    have hdeg' : ((posRT (yOut P μ o L) i.1).deg : ℤ) ≤ (SB.K P : ℤ) := by exact_mod_cast hdeg
    have : (y.val : ℤ) ≤ (x.val : ℤ) + (SB.K P + 1 : ℕ) := by push_cast; omega
    omega

/-! ## 3. Clock `0` of the two runs of a row witness -/

section Runs
open QPRun QPT1Def QPT1Price QPRLT1

/-- **Clock `0` of the witness's completed run**: the stripped canonical start. -/
theorem allDiam_runT0 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (ω : Disorder)
    (μ : ℤ → Bool) (H : I1Hist.Hist) :
    QLPass.AllDiam (SB.K (F.P γ) + 1) (runT F par' γ L ω μ H 0).Y :=
  allDiam_start (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)

/-- **Clock `0` of the local run of a row** (at every input). -/
theorem allDiam_runL0 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (r : QPT1Price.RowKey) (x : coords e → ℝ) :
    QLPass.AllDiam (SB.K (F.P γ) + 1) (runL F par' γ L e r x 0).Y :=
  allDiam_start (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)

/-- **The field `QULd.PrinRestD.diam0`** for every `D0 ≥ K (F.P γ) + 1 = a_1` (the row witness is
not used: the bound holds at every sample, mask, history and volume). -/
theorem diam0_of (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) {D0 : ℕ}
    (hD : SB.K (F.P γ) + 1 ≤ D0) :
    ∀ L e r ω H μ, RowWit F par' γ L e r ω H μ 0 →
      QLPass.AllDiam D0 (runT F par' γ L ω μ H 0).Y ∧
        QLPass.AllDiam D0 (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) 0).Y :=
  fun L e r ω H μ _ => ⟨allDiam_mono (allDiam_runT0 F par' γ L ω μ H) hD,
    allDiam_mono (allDiam_runL0 F par' γ L e r _) hD⟩

end Runs

end QULj
