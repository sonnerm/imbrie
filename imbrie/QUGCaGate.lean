import imbrie.QUDRBirth

/-! # QUGCaGate · ring births, gate-collapse route: the gate of a birth reads its gaps

Round of 2026-12-07 19:00, item 2, row `QUGCa` (`UP_BRIEF2.md`; upstream's paused package DR-GC,
`handoff_DRGC.md`). Log: `QU_GCA_log.md`.

The completed run stores, for every birth `q = (C, B, S)` of clock `k`, the gate
`χ_B = ϑ(𝖲_B)` and the threshold `g_B` of its birth matrix `K_B` read on the state after the
completed pass of clock `k` (`I1WRun.birthGate`, `I1WRun.setGates`). Proved here:

* `gap_of_gateOf_pos` (from `I1Gate.gap_of_gate_pos`), `pos_of_gateOf_pos` (a positive gate forces
  `g > 0` when `g ≥ 0` and `B ≠ ∅`);
* at the local run of a row: `gateL`, `gL` (the stored `(χ_B, g_B)` at the input `x`), `gL_eq`
  (`2 g_B = r_{Q_B} ε^{κ_B a_{k+1}}`), `gL_nonneg`;
* **`gap_of_birthGate_pos`**: where a birth's gate is positive at `x`, `g_B > 0`, every slice of `K_B`
  is Hermitian and every gap of every slice exceeds `g_B` at `x` (no box condition: this is the
  open side of gate collapse for ring births, whose gaps `Dr''` does not test);
* **`slice_gaps_Dr`** (the gap input `GapsOnDr` of `handoff_DRO2.md`, corrected for ring births): at a
  point of `Dr`, a birth of the local history has gaps `≥ 2 g_B` if its box lies in `Q` (tested,
  `QUDRBirth.gap_of_gapOK`), and gaps `> g_B` wherever its gate is positive (any box). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.RS PX.RP

namespace QUGCaGate

/-! ## 1. The gate of a family of slices -/

section Abstract
variable {L : ℕ}

/-- **A positive gate forces every gap of every slice to exceed `g`** (`I1Gate.gap_of_gate_pos` for
the gate of the completed run). -/
theorem gap_of_gateOf_pos {ϑ : ℝ → ℝ} (hϑ : ∀ s, 1 / 2 ≤ s → ϑ s = 0) {K : Op L}
    {B S : Finset (Fin L)} {g : ℝ} (hg : 0 < g) (h : 0 < I1WRun.gateOf ϑ K B S g) :
    ∀ y a a', a ≠ a' → g < |I1WRun.lam K B S y a - I1WRun.lam K B S y a'| :=
  I1Gate.gap_of_gate_pos _ hg (I1WRun.lam K B S) ϑ hϑ h

/-- At `g = 0` every term of `𝖲` is `f_p(0) = 1`; one pair of labels gives `𝖲 ≥ 1`. -/
theorem one_le_gateSum_zero {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d] (p : ℕ)
    (lam : ι → d → ℝ) (y : ι) {a a' : d} (haa : a ≠ a') : 1 ≤ I1Gate.gateSum p 0 lam := by
  have hF : ∀ y a a', 0 ≤ I1Gate.fp p ((lam y a - lam y a') / 0) := fun _ _ _ =>
    I1Gate.fp_nonneg _ _
  have hin : ∀ y a, 0 ≤ ∑ b ∈ Finset.univ.erase a, I1Gate.fp p ((lam y a - lam y b) / 0) :=
    fun y a => Finset.sum_nonneg fun b _ => hF y a b
  have hhalf : ∀ b b' : d, (1 : ℝ) / 2 ≤ I1Gate.fp p ((lam y b - lam y b') / 0) := fun b b' =>
    I1Gate.half_le_fp p (by rw [div_zero, abs_zero]; norm_num)
  have h3 : I1Gate.fp p ((lam y a - lam y a') / 0) ≤
      ∑ b ∈ Finset.univ.erase a, I1Gate.fp p ((lam y a - lam y b) / 0) :=
    Finset.single_le_sum (f := fun b => I1Gate.fp p ((lam y a - lam y b) / 0)) (fun b _ => hF y a b)
      (Finset.mem_erase.2 ⟨haa.symm, Finset.mem_univ _⟩)
  have h4 : I1Gate.fp p ((lam y a' - lam y a) / 0) ≤
      ∑ b ∈ Finset.univ.erase a', I1Gate.fp p ((lam y a' - lam y b) / 0) :=
    Finset.single_le_sum (f := fun b => I1Gate.fp p ((lam y a' - lam y b) / 0))
      (fun b _ => hF y a' b) (Finset.mem_erase.2 ⟨haa, Finset.mem_univ _⟩)
  have h5 : (∑ b ∈ Finset.univ.erase a, I1Gate.fp p ((lam y a - lam y b) / 0)) +
      ∑ b ∈ Finset.univ.erase a', I1Gate.fp p ((lam y a' - lam y b) / 0) ≤
      ∑ c, ∑ b ∈ Finset.univ.erase c, I1Gate.fp p ((lam y c - lam y b) / 0) := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun c => ∑ b ∈ Finset.univ.erase c, I1Gate.fp p ((lam y c - lam y b) / 0))
      (Finset.subset_univ {a, a'}) (fun c _ _ => hin y c)
    rwa [Finset.sum_pair haa] at h
  have h6 : ∑ c, ∑ b ∈ Finset.univ.erase c, I1Gate.fp p ((lam y c - lam y b) / 0) ≤
      I1Gate.gateSum p 0 lam :=
    Finset.single_le_sum
      (f := fun y => ∑ c, ∑ b ∈ Finset.univ.erase c, I1Gate.fp p ((lam y c - lam y b) / 0))
      (fun y _ => Finset.sum_nonneg fun c _ => hin y c) (Finset.mem_univ y)
  have := hhalf a a'
  have := hhalf a' a
  linarith

/-- Two distinct labels of a nonempty block. -/
theorem two_labels {B : Finset (Fin L)} (hB : B.Nonempty) :
    ∃ a a' : BHFibers.Inside B, a ≠ a' := by
  obtain ⟨i₀, hi₀⟩ := hB
  refine ⟨Function.update (fun _ => 0) ⟨i₀, hi₀⟩ 1, fun _ => 0, fun h => ?_⟩
  have := congrFun h ⟨i₀, hi₀⟩
  simp at this

/-- **A positive gate forces `g > 0`** (for `g ≥ 0` and `B ≠ ∅`): at `g = 0` the gate is closed. -/
theorem pos_of_gateOf_pos {ϑ : ℝ → ℝ} (hϑ : ∀ s, 1 / 2 ≤ s → ϑ s = 0) {K : Op L}
    {B S : Finset (Fin L)} (hB : B.Nonempty) {g : ℝ} (hg : 0 ≤ g)
    (h : 0 < I1WRun.gateOf ϑ K B S g) : 0 < g := by
  rcases hg.lt_or_eq with hg | hg
  · exact hg
  · exfalso
    obtain ⟨a, a', haa⟩ := two_labels hB
    have h1 := one_le_gateSum_zero (I1FRun.pGate B (S \ B)) (I1WRun.lam K B S) (fun _ => 0) haa
    have h2 : I1WRun.gateOf ϑ K B S g = 0 := by
      unfold I1WRun.gateOf I1WRun.gSum
      rw [← hg]
      exact hϑ _ (by linarith)
    rw [h2] at h
    exact lt_irrefl _ h

end Abstract

/-! ## 2. The gate of a birth of the local run of a row -/

section Run
variable (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
  (r : QPT1Price.RowKey) (k : ℕ) (q : PP.Iv × PP.Iv × PP.Iv)

/-- **The gate `χ_B` of the birth `q` of clock `k` of the local run at the input `x`**: the value the
run stores (`I1WRun.setGates`), read on the state after the completed pass of clock `k`. -/
def gateL (x : QPT1Price.coords e → ℝ) : ℝ :=
  (I1WRun.birthGate (QPT1Def.WT F par' γ (QPRLT1.ofBox e x)) (QPRLT1.ofBox e x) 0
    (QUDRBirth.zL F par' γ L e r k x) q).1

/-- **The threshold `g_B`** of the same birth at `x`. -/
def gL (x : QPT1Price.coords e → ℝ) : ℝ :=
  (I1WRun.birthGate (QPT1Def.WT F par' γ (QPRLT1.ofBox e x)) (QPRLT1.ofBox e x) 0
    (QUDRBirth.zL F par' γ L e r k x) q).2

/-- `2 g_B = r_{Q_B} ε^{κ_B a_{k+1}}`. -/
theorem gL_eq (x : QPT1Price.coords e → ℝ) :
    2 * gL F par' γ L e r k q x =
      QUDRBirth.birthRad F par' γ L e r k q x * (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (k + 1) : ℝ)) := by
  have hk := QUDRBirth.zL_k F par' γ L e r k x
  unfold gL I1WRun.birthGate I1WRun.gB QUDRBirth.birthRad
  rw [hk]
  show 2 * (rad (QPRLT1.ofBox e x) (I1WRun.boxS F.bp (F.Pr γ (QPRLT1.ofBox e x)) 0 L (k + 1) q.2.2) *
      (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (k + 1) : ℝ)) / 2) =
    rad (QPRLT1.ofBox e x) (I1WRun.boxS F.bp (F.Pr γ (QPRLT1.ofBox e x)) 0 L (k + 1) q.2.2) *
      (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (k + 1) : ℝ))
  ring

/-- `g_B ≥ 0` (the radius is a Euclidean norm). -/
theorem gL_nonneg (hε : 0 ≤ (F.P γ).ε) (x : QPT1Price.coords e → ℝ) :
    0 ≤ gL F par' γ L e r k q x := by
  have h := gL_eq F par' γ L e r k q x
  have hr : 0 ≤ QUDRBirth.birthRad F par' γ L e r k q x := by
    unfold QUDRBirth.birthRad rad Birth.Records.radius
    exact Real.sqrt_nonneg _
  have hp : 0 ≤ (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (k + 1) : ℝ)) := Real.rpow_nonneg hε _
  nlinarith [mul_nonneg hr hp]

variable {F par' γ L e r k q}

/-- The spectrum `lam` that the gate reads is the spectrum of the birth slice (`QUDRBirth`). -/
theorem lam_eq_slice (x : QPT1Price.coords e → ℝ)
    (y : I1FEmb.Cfg (RS.clip L q.2.2 \ RS.clip L q.2.1))
    (a : BHFibers.Inside (RS.clip L q.2.1)) :
    I1WRun.lam
        (birthOp (QPT1Def.WT F par' γ (QPRLT1.ofBox e x)).P (QUDRBirth.zL F par' γ L e r k x) q.1 q.2.1)
        (RS.clip L q.2.1) (RS.clip L q.2.2) y a =
      (if h : (QUDRBirth.birthSlice F par' γ L e r k q y x).IsHermitian then h.eigenvalues
        else fun _ => 0) a := rfl

/-- **`gap_of_birthGate_pos`.** Where the gate of a birth of the local run is positive at `x`:
`g_B > 0`, every slice of the birth matrix is Hermitian, and every gap of every slice exceeds `g_B`
at `x`. No condition on the birth's box: this holds for ring births, whose gaps `Dr''` does not
test. -/
theorem gap_of_birthGate_pos {x : QPT1Price.coords e → ℝ} (hB : (RS.clip L q.2.1).Nonempty)
    (hε : 0 ≤ (F.P γ).ε) (h : 0 < gateL F par' γ L e r k q x)
    (y : I1FEmb.Cfg (RS.clip L q.2.2 \ RS.clip L q.2.1)) :
    0 < gL F par' γ L e r k q x ∧
      ∃ hA : (QUDRBirth.birthSlice F par' γ L e r k q y x).IsHermitian, ∀ c c', c ≠ c' →
        gL F par' γ L e r k q x < |hA.eigenvalues c - hA.eigenvalues c'| := by
  have hg : 0 < gL F par' γ L e r k q x :=
    pos_of_gateOf_pos par'.ϑ_zero hB (gL_nonneg F par' γ L e r k q hε x) h
  have hgap := gap_of_gateOf_pos par'.ϑ_zero hg h
  refine ⟨hg, ?_⟩
  by_cases hH : (QUDRBirth.birthSlice F par' γ L e r k q y x).IsHermitian
  · refine ⟨hH, fun c c' hcc => ?_⟩
    have := hgap y c c' hcc
    rw [lam_eq_slice, lam_eq_slice] at this
    simpa only [hH, ↓reduceDIte] using this
  · exfalso
    obtain ⟨a, a', haa⟩ := two_labels hB
    have := hgap y a a' haa
    rw [lam_eq_slice, lam_eq_slice] at this
    simp only [hH, ↓reduceDIte, sub_self, abs_zero] at this
    exact lt_irrefl _ (hg.trans this)

/-- **The gap input of the late route, corrected for ring births** (`GapsOnDr` of
`handoff_DRO2.md`). At a point of `Dr`, a birth of the local history: (tested) if its box lies in
`Q`, every slice gap is `≥ 2 g_B` (`Dr`'s birth test); (any box) wherever its gate is positive,
every slice gap is `> g_B`. -/
theorem slice_gaps_Dr {x : QPT1Price.coords e → ℝ} (hx : x ∈ QPRLT1.Dr F par' γ L e r)
    (hq : q ∈ I1OpRun.birthsAt (QPRLT1.decH r.1) k) (hB : (RS.clip L q.2.1).Nonempty)
    (hε : 0 ≤ (F.P γ).ε) (y : I1FEmb.Cfg (RS.clip L q.2.2 \ RS.clip L q.2.1)) :
    ((I1WRun.boxS F.bp (F.Pr γ (QPRLT1.ofBox e x)) 0 L (QUDRBirth.zL F par' γ L e r k x).st.k
        q.2.2).sites ⊆ QPT1Def.resBox e →
      ∃ hA : (QUDRBirth.birthSlice F par' γ L e r k q y x).IsHermitian, ∀ c c', c ≠ c' →
        2 * gL F par' γ L e r k q x ≤ |hA.eigenvalues c - hA.eigenvalues c'|) ∧
    (0 < gateL F par' γ L e r k q x →
      ∃ hA : (QUDRBirth.birthSlice F par' γ L e r k q y x).IsHermitian, ∀ c c', c ≠ c' →
        gL F par' γ L e r k q x < |hA.eigenvalues c - hA.eigenvalues c'|) := by
  refine ⟨fun hbox => ?_, fun h => (gap_of_birthGate_pos hB hε h y).2⟩
  obtain ⟨hA, hgap⟩ := QUDRBirth.gap_of_gapOK y hB (QUDRBirth.gapOK_of_Dr hx hq hbox)
  refine ⟨hA, fun c c' hcc => ?_⟩
  rw [gL_eq]
  exact hgap c c' hcc

end Run

end QUGCaGate
