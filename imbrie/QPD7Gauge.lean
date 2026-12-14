import imbrie.QPD7Run
import imbrie.QPGaugeStrong
import imbrie.I1OpStep
import imbrie.QUO2aRun
import imbrie.QUP3Gauge
import imbrie.QUP3Frame
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey

/-! # QPD7Gauge · D7: P3b (`QUO2a.GaugeStmt`) at route B with several new tables per clock

Roadmap item D7 (`QA_ROADMAP.md`). Log: `QP_D7_log.md`.

QUP3 (`QUP3Gauge.gaugeStmt_routeA_of`, `QUP3F3.gaugeStmt_routeA_F3`) reduced P3b at route B to, at every clock:
(FL) the frame law of BOTH runs, (1T) at most one new table, (S)/(G) simple tested slices, (AD) diagonal
unassigned atoms, (TC) canonical tables. (1T) is the missing case (T) of the roadmap, and (FL) for the gauge run
is a hypothesis about the gauge run itself. Here both go:

* **(T), several new tables** (`tallT_gauge`): QUO2a's step datum `stepDataT` with any two rotation lists whose
  cell rotations are supported on their cells and related birth by birth (`t_g = r t_a Ψ*`), with `Ψ` factorised
  along a partition refining the step's: `Tall_g = Ψ' Tall_a Ψ*`, `Ψ'` factorised along the step's partition
  (`QPGauge.tall_gauge`). No bound on the number of births.
* **Cell support of the gauge run, derived** (`cj_supp_of_factorised`, `rotAc_supp`, `provG_supp`): if the
  birth matrix of the local run is supported on its cell (upstream's (BL) `I1VFrame.BirthLoc`) and the phase is
  factorised, the gauge run's birth matrix `Ψ K Ψ*` is supported on the cell; an in-run birth's rotation
  (`sRot`, any rule) and a tested birth's aligned rotation (`QUO2b.rotAc`, reference supported on the cell:
  `RefLoc`) are then supported on the cell.
* **(FL) of both runs, derived** inside the induction (`stepHypF_row`) from (F-a) of the local post-pass state,
  the coarsening `I1VCompose.Coarsen` and (BL), by QUP3's `S_outT` (upstream's `I1VCompose.S_out`); (F-a) of the
  gauge run is carried along by `QPD7Run.GRelF`.
* **(UA)** from (AD) (QUP3's route; (AD) from upstream's (F-c) `I1VFrame.FC`, `QUP3.diagUnassigned_of_FC`).

**Headlines**: `gaugeStmt_routeA_loc`, `gaugeStmt_routeART_loc` (any family with rule `D_full`), and at `F3 P q`
(every `q`, in particular `qStar`) `gaugeStmt_routeA_F3_loc`, `gaugeStmt_routeART_F3_loc`, from the named clock
bundle `ClockLoc` (all of it about the LOCAL run at `y`, plus `RefLoc` about the local run at `x`):
(F-a), coarsening, (BL), `RefLoc`, (S) [or QUO2b's `SlicesOnGuard` at `F3`], (AD), (TC).
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QPD7

open MBL Matrix ImbrieModel PX PX.PW PX.RS QPGauge I1OpStep QUO2aRun QUP3
open QPRun QPT1Price QPRLT1 QPRLK

variable {L : ℕ}

/-! ## 1. Supports under a factorised phase -/

/-- **A factorised phase keeps an operator on its cell.** If `Ψ` is factorised along a partition refining `Q`
and `K` is supported on the cell `c` of `Q`, then `Ψ K Ψ*` is supported on that cell. -/
theorem cj_supp_of_factorised {old Q : Partition L} (href : old.Refines Q) {Ψ : Phase (Config L)}
    (hf : Factorised old Ψ) (c : Fin Q.n) {K : Op L} (hK : MFI.SupportedOn (Q.cell c) K) :
    MFI.SupportedOn (Q.cell c) (cj Ψ.U K) := by
  obtain ⟨f, hfr, hfn, hfp⟩ := hf
  let inC : Fin old.n → Prop := fun c0 => old.cell c0 ⊆ Q.cell c
  have hdisj : ∀ c0, ¬ inC c0 → Disjoint (old.cell c0) (Q.cell c) := fun c0 hc0 => by
    obtain ⟨c', hc'⟩ := href c0
    have hne : c' ≠ c := fun h => hc0 (by subst h; exact hc')
    exact Finset.disjoint_of_subset_left hc' (Q.cell_disjoint hne)
  let A : Phase (Config L) := ⟨fun x => ∏ c0 ∈ univ.filter inC, f c0 x, fun x => by
    rw [norm_prod]; exact Finset.prod_eq_one fun c0 _ => hfn c0 x⟩
  let B : Phase (Config L) := ⟨fun x => ∏ c0 ∈ univ.filter (fun c0 => ¬ inC c0), f c0 x, fun x => by
    rw [norm_prod]; exact Finset.prod_eq_one fun c0 _ => hfn c0 x⟩
  have hAB : Ψ.U.val = A.U.val * B.U.val := by
    rw [← Phase.mul_U]
    congr 2
    apply Phase.ext'
    funext x
    show Ψ.φ x = (∏ c0 ∈ univ.filter inC, f c0 x) * ∏ c0 ∈ univ.filter (fun c0 => ¬ inC c0), f c0 x
    rw [hfp x]
    exact (Finset.prod_filter_mul_prod_filter_not univ inC (fun c0 => f c0 x)).symm
  have hA : MFI.SupportedOn (Q.cell c) A.U.val := diag_supp _ _ fun x y h => by
    show (∏ c0 ∈ univ.filter inC, f c0 x) = ∏ c0 ∈ univ.filter inC, f c0 y
    exact Finset.prod_congr rfl fun c0 hc0 => hfr c0 x y fun i hi =>
      h i ((show old.cell c0 ⊆ Q.cell c from (Finset.mem_filter.1 hc0).2) hi)
  have hB : MFI.SupportedOn (Q.cell c)ᶜ B.U.val := diag_supp _ _ fun x y h => by
    show (∏ c0 ∈ univ.filter (fun c0 => ¬ inC c0), f c0 x) =
      ∏ c0 ∈ univ.filter (fun c0 => ¬ inC c0), f c0 y
    exact Finset.prod_congr rfl fun c0 hc0 => hfr c0 x y fun i hi => h i (Finset.mem_compl.2 fun hic =>
      Finset.disjoint_left.1 (hdisj c0 (Finset.mem_filter.1 hc0).2) hi hic)
  have hBK : Commute B.U.val K := QPCI.Sc.commute_disj hB hK disjoint_compl_left
  have hBB : B.U.val * star B.U.val = 1 := Unitary.mul_star_self_of_mem B.U.2
  have e : cj Ψ.U K = A.U.val * K * star A.U.val := by
    unfold cj
    rw [hAB, star_mul]
    calc A.U.val * B.U.val * K * (star B.U.val * star A.U.val)
        = A.U.val * (B.U.val * K) * star B.U.val * star A.U.val := by simp only [Matrix.mul_assoc]
      _ = A.U.val * (K * B.U.val) * star B.U.val * star A.U.val := by rw [hBK.eq]
      _ = A.U.val * K * (B.U.val * star B.U.val) * star A.U.val := by simp only [Matrix.mul_assoc]
      _ = A.U.val * K * star A.U.val := by rw [hBB, Matrix.mul_one]
  rw [e]
  exact IntervalAverage.SupportedOn.mul' (IntervalAverage.SupportedOn.mul' hA hK)
    (IntervalAverage.SupportedOn.star' hA)

/-- **The aligned rotation is supported on a set containing its block** when the birth matrix and the
reference are. -/
theorem rotAc_supp {X Q : Finset (Fin L)} (hQ : Q ⊆ X) {ref : unitaryGroup (Config L) ℂ} {K : Op L}
    (hr : MFI.SupportedOn X ref.val) (hK : MFI.SupportedOn X K) :
    MFI.SupportedOn X (QUO2b.rotAc Q ref K).val := by
  unfold QUO2b.rotAc
  apply PX.RS.controlled_supported hQ
  intro e e' hee
  have h1 := PX.RS.slice_congr hr e e' hee
  have h2 := PX.RS.slice_congr hK e e' hee
  exact Subtype.ext (by dsimp only; rw [h1, h2])

/-! ## 2. (T): the total rotation at a clock with any number of new tables -/

section Tall
variable (P : Params) (Za Zg : GState L) (R' : PP.Reg) (bs : List Trip)
  (ta tg : Fin bs.length → unitaryGroup (Config L) ℂ)

/-- The cell rotation of QUO2a's step datum. -/
theorem T_eqT (c : Fin (sPart L R').n) :
    ((stepDataT P Za R' bs ta).T c : unitaryGroup (Config L) ℂ) =
      if h : ∃ τ : TIx L bs, sCell R' bs τ = c then ta (Classical.choose h).1 else 1 := rfl

/-- **(T) at a clock with any number of new tables.** Cell rotations of both step data supported on their
cells, related birth by birth (`t_g = r t_a Ψ*`, `r` a phase), `Ψ` factorised along a partition of `Za` that
refines the step's partition: `Tall_g = Ψ' Tall_a Ψ*` with `Ψ'` factorised along the step's partition. -/
theorem tallT_gauge {Ψ : Phase (Config L)} (hco : Za.st.part.Refines (sPart L R'))
    (hf : Factorised Za.st.part Ψ)
    (hTA : ∀ c, MFI.SupportedOn ((sPart L R').cell c) ((stepDataT P Za R' bs ta).T c).val)
    (hTG : ∀ c, MFI.SupportedOn ((sPart L R').cell c) ((stepDataT P Zg R' bs tg).T c).val)
    (hb : ∀ τ : TIx L bs, ∃ r : Phase (Config L), (tg τ.1).val = r.U.val * (ta τ.1).val * star Ψ.U.val) :
    ∃ Ψ' : Phase (Config L), Factorised (sPart L R') Ψ' ∧
      ((stepDataT P Zg R' bs tg).Tall : Op L) =
        Ψ'.U.val * ((stepDataT P Za R' bs ta).Tall : Op L) * star Ψ.U.val := by
  have hrel : ∀ c : Fin (sPart L R').n, ∃ r : Phase (Config L),
      ((stepDataT P Zg R' bs tg).T c).val = r.U.val * ((stepDataT P Za R' bs ta).T c).val *
        star Ψ.U.val := by
    intro c
    rw [T_eqT P Zg R' bs tg c, T_eqT P Za R' bs ta c]
    by_cases h : ∃ τ : TIx L bs, sCell R' bs τ = c
    · rw [dite_eq_left h, dite_eq_left h]
      exact hb _
    · rw [dite_eq_right h, dite_eq_right h]
      refine ⟨Ψ, ?_⟩
      show (1 : Op L) = Ψ.U.val * 1 * star Ψ.U.val
      rw [Matrix.mul_one, Unitary.mul_star_self_of_mem Ψ.U.2]
  obtain ⟨q, hq, hT⟩ := tall_gauge (Q := sPart L R') hco hf (stepDataT P Za R' bs ta).T
    (stepDataT P Zg R' bs tg).T hTA hTG hrel
  exact ⟨q, hq, hT⟩

/-- The cell rotations of a step datum are on their cells when each birth's rotation is on its cell. -/
theorem T_suppT (h : ∀ τ : TIx L bs, MFI.SupportedOn ((sPart L R').cell (sCell R' bs τ)) (ta τ.1).val)
    (c : Fin (sPart L R').n) :
    MFI.SupportedOn ((sPart L R').cell c) ((stepDataT P Za R' bs ta).T c).val := by
  rw [T_eqT P Za R' bs ta c]
  by_cases hex : ∃ τ : TIx L bs, sCell R' bs τ = c
  · rw [dite_eq_left hex]
    have hc := Classical.choose_spec hex
    have h1 := h (Classical.choose hex)
    rw [hc] at h1
    exact h1
  · rw [dite_eq_right hex]
    exact IntervalAverage.supportedOn_one _

/-- (F-a) of the output of a step datum of the copy, from (F-a) of the post-pass state and the cell
rotations on their cells. -/
theorem FA_outR (cn : TIx L bs → Bool) (hZ : I1VFrame.FA Za.st)
    (hT : ∀ c, MFI.SupportedOn ((sPart L R').cell c) ((stepDataT P Za R' bs ta).T c).val) :
    I1VFrame.FA (outR (stepDataT P Za R' bs ta) cn).st := by
  intro c'
  show MFI.SupportedOn ((sPart L R').cell c')
    (((stepDataT P Za R' bs ta).T c' : Op L) * ((stepDataT P Za R' bs ta).oldGates c' : Op L))
  exact IntervalAverage.SupportedOn.mul' (hT c')
    (I1VFrame.oldGates_supp' Za hZ (stepDataT P Za R' bs ta).toStrongData c')

end Tall

/-! ## 3. The row: the local run at `y`, the gauge run of base `x` at `y` -/

section Row
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'')
  (x y : coords e → ℝ) (cn : TabMode)

/-- The register of the step of clock `j` (shared by both runs). -/
abbrev Rj (j : ℕ) : PP.Reg := regAt (Wy F par' γ e y) (bsj r j) (runAy F par' γ L e r y j)

/-- **`RefLoc` (named hypothesis)**: at a tested birth of clock `j`, the reference of the aligned provider of
base `x` (the local run's own rotation of that birth at `x`, `QUO2b.refB`) is supported on the birth's new cell
of the step at `y`. Under (BL) of the local run at `x` (`I1VFrame.sRot_supp`) this holds when the step's
partition at `x` and at `y` agree on that cell. -/
def RefLoc (j : ℕ) : Prop :=
  ∀ τ : TIx L (bsj r j), QUO2a.Tst F γ L e r.1 (j, (bsj r j).get τ.1) →
    MFI.SupportedOn ((sPart L (Rj F par' γ L e r y j)).cell (sCell (Rj F par' γ L e r y j) (bsj r j) τ))
      (QUO2b.refB F par' γ L e r.1 j ((bsj r j).get τ.1) x).val

/-- **The clock bundle of D7** at a clock `j` (all about the local run at `y`, except `RefLoc`, about the local
run at `x`): (F-a) of the post-pass state, the coarsening, (BL), `RefLoc`, (S), (AD), (TC). -/
structure ClockLoc (j : ℕ) : Prop where
  fa : I1VFrame.FA (ZAy F par' γ L e r y j).st
  coarsen : I1VCompose.Coarsen (ZAy F par' γ L e r y j) (Rj F par' γ L e r y j)
  birthLoc : I1VFrame.BirthLoc (F.Pr γ (ofBox e y)) (ZAy F par' γ L e r y j) (Rj F par' γ L e r y j)
    (bsj r j)
  refLoc : RefLoc F par' γ L e r x y j
  simple : SimpleTested F par' γ L e r y j
  diagUA : DiagUnassigned F par' γ L e r y j
  tabCanon : TabCanon F par' γ L e r y cn j

/-- The gauge run's rotation of a birth, at the conjugated post-pass state: aligned at a tested birth,
the rule's otherwise. -/
theorem provG_eval (hD : F.D L = QPDFull.Dfull L) (j : ℕ) (Ψ : Phase (Config L))
    (gs : Fin (ZAy F par' γ L e r y j).st.part.n → unitaryGroup (Config L) ℂ)
    (U : unitaryGroup (Config L) ℂ)
    (hZ : ZGy F par' γ L e n r x y cn j = cjG Ψ (ZAy F par' γ L e r y j) gs U) (q : Trip) :
    provG F par' γ L e n r x y j q (ZGy F par' γ L e n r x y cn j) =
      if QUO2a.Tst F γ L e r.1 (j, q) then
        QUO2b.rotAc (clip L q.2.1) (QUO2b.refB F par' γ L e r.1 j q x)
          (cj Ψ.U (birthOp (F.Pr γ (ofBox e y)) (ZAy F par' γ L e r y j) q.1 q.2.1))
      else sRot (F.Pr γ (ofBox e y)) (QPDFull.Dfull L) (cjG Ψ (ZAy F par' γ L e r y j) gs U) q.1 q.2.1 := by
  show QUO2aRun.mixProv (QUO2a.Tst F γ L e r.1) (QUO2b.pvA F par' γ L e n r x)
    (ownAt F γ L e y) j q (ZGy F par' γ L e n r x y cn j) = _
  unfold QUO2aRun.mixProv
  rw [hZ]
  by_cases hT : QUO2a.Tst F γ L e r.1 (j, q)
  · simp only [hT, ↓reduceIte]
    show QUO2b.rotAc (clip L q.2.1) (QUO2b.refB F par' γ L e r.1 j q x)
      (birthOp (F.Pr γ (ofBox e x)) (cjG Ψ (ZAy F par' γ L e r y j) gs U) q.1 q.2.1) = _
    rw [birthOp_cjG (F.Pr γ (ofBox e x)) Ψ (ZAy F par' γ L e r y j) gs U q.1 q.2.1,
      birthOp_Pr F γ (ofBox e x) (ofBox e y)]
  · simp only [hT, ↓reduceIte]
    show sRot (F.Pr γ (ofBox e y)) (F.D L) (cjG Ψ (ZAy F par' γ L e r y j) gs U) q.1 q.2.1 = _
    rw [hD]

/-- **The clock hypotheses of D7 (factorised form) from the clock bundle.** -/
theorem stepHypF_row (hD : F.D L = QPDFull.Dfull L) (j : ℕ) (h : ClockLoc F par' γ L e r x y cn j) :
    StepHypF (Wy F par' γ e y) (ownAt F γ L e y) (provG F par' γ L e n r x y) cn j (bsj r j)
      (ZAy F par' γ L e r y j) (ZGy F par' γ L e n r x y cn j) (Rj F par' γ L e r y j) := by
  have hTA : ∀ c', MFI.SupportedOn ((sPart L (Rj F par' γ L e r y j)).cell c')
      ((gAy F par' γ L e r y j).T c' : Op L) := fun c' =>
    I1VFrame.T_supp (F.Pr γ (ofBox e y)) (F.D L) (ZAy F par' γ L e r y j) (Rj F par' γ L e r y j)
      (bsj r j) h.birthLoc c'
  refine ⟨fun Ψ hp hfac hFAg => ?_, congrArg Subtype.val (S_outT (Wy F par' γ e y).P
    (ZAy F par' γ L e r y j) (Rj F par' γ L e r y j) (bsj r j)
    (fun i => ownAt F γ L e y j ((bsj r j).get i) (ZAy F par' γ L e r y j)) (fun _ => false)
    h.fa hTA h.coarsen)⟩
  obtain ⟨gs, U, hZ, -⟩ := hp
  have hev := provG_eval F par' γ L e n r x y cn hD j Ψ gs U hZ
  -- each birth of the gauge run: related to the local run's, and supported on its cell
  have hbirth : ∀ τ : TIx L (bsj r j),
      (∃ q' : Phase (Config L),
        (provG F par' γ L e n r x y j ((bsj r j).get τ.1) (ZGy F par' γ L e n r x y cn j)).val =
          q'.U.val * (ownAt F γ L e y j ((bsj r j).get τ.1) (ZAy F par' γ L e r y j)).val *
            star Ψ.U.val) ∧
      MFI.SupportedOn ((sPart L (Rj F par' γ L e r y j)).cell (sCell (Rj F par' γ L e r y j) (bsj r j) τ))
        (provG F par' γ L e n r x y j ((bsj r j).get τ.1) (ZGy F par' γ L e n r x y cn j)).val := by
    intro τ
    set q := (bsj r j).get τ.1 with hq
    obtain ⟨hcl, hKs⟩ := h.birthLoc τ
    have hKg := cj_supp_of_factorised h.coarsen hfac _ hKs
    have hown : (ownAt F γ L e y j q (ZAy F par' γ L e r y j)).val =
        (QPDFull.rotF (clip L q.2.1) (birthOp (F.Pr γ (ofBox e y)) (ZAy F par' γ L e r y j) q.1
          q.2.1)).val := by
      show (sRot (F.Pr γ (ofBox e y)) (F.D L) (ZAy F par' γ L e r y j) q.1 q.2.1).val = _
      rw [hD, QPDFull.sRot_Dfull]
    rw [hev q, hown]
    by_cases hT : QUO2a.Tst F γ L e r.1 (j, q)
    · simp only [hT, ↓reduceIte]
      exact ⟨rotAc_cjG_phase (clip L q.2.1) (QUO2b.refB F par' γ L e r.1 j q x)
          (birthOp (F.Pr γ (ofBox e y)) (ZAy F par' γ L e r y j) q.1 q.2.1) Ψ (h.simple τ hT),
        rotAc_supp hcl (h.refLoc τ hT) hKg⟩
    · simp only [hT, ↓reduceIte]
      obtain ⟨q', hq'⟩ := sRot_cjG_phase (F.Pr γ (ofBox e y)) Ψ (ZAy F par' γ L e r y j) gs U q.1 q.2.1
      refine ⟨⟨q', by rw [hq', QPDFull.sRot_Dfull]⟩, ?_⟩
      refine I1VFrame.sRot_supp (F.Pr γ (ofBox e y)) (QPDFull.Dfull L)
        (cjG Ψ (ZAy F par' γ L e r y j) gs U) hcl ?_
      rw [birthOp_cjG]
      exact hKg
  have hTG : ∀ c', MFI.SupportedOn ((sPart L (Rj F par' γ L e r y j)).cell c')
      ((gGy F par' γ L e n r x y cn j).T c' : Op L) :=
    T_suppT _ _ _ _ _ fun τ => (hbirth τ).2
  obtain ⟨Ψ', hfac', hT⟩ := tallT_gauge (Wy F par' γ e y).P (ZAy F par' γ L e r y j)
    (ZGy F par' γ L e n r x y cn j) (Rj F par' γ L e r y j) (bsj r j)
    (fun i => ownAt F γ L e y j ((bsj r j).get i) (ZAy F par' γ L e r y j))
    (fun i => provG F par' γ L e n r x y j ((bsj r j).get i) (ZGy F par' γ L e n r x y cn j))
    h.coarsen hfac hTA hTG fun τ => (hbirth τ).1
  have hcoG : I1VCompose.Coarsen (ZGy F par' γ L e n r x y cn j) (Rj F par' γ L e r y j) := by
    rw [hZ]
    exact h.coarsen
  refine ⟨Ψ', hfac', hT, fun a ha => ?_, fun τ hc => ?_, ?_, ?_⟩
  · exact (cj_of_isDiag Ψ (h.diagUA a ha)).trans (cj_of_isDiag Ψ' (h.diagUA a ha)).symm
  · rw [h.tabCanon τ hc, canonTab_cj, cj_of_isDiag Ψ' (canonTab_isDiag _ _)]
  · exact congrArg Subtype.val (S_outT (Wy F par' γ e y).P (ZGy F par' γ L e n r x y cn j)
      (Rj F par' γ L e r y j) (bsj r j)
      (fun i => provG F par' γ L e n r x y j ((bsj r j).get i) (ZGy F par' γ L e n r x y cn j))
      (fun τ => cn j ((bsj r j).get τ.1)) hFAg hTG hcoG)
  · exact FA_outR _ _ _ _ _ _ hFAg hTG

/-- **The row value of the gauge run is the row value of the local run**, from the clock bundle at every clock
before the row's (at least one). -/
theorem fe_eq_gauge_loc (hD : F.D L = QPDFull.Dfull L) (h0 : jOf F.par e ≠ 0)
    (h : ∀ j < jOf F.par e, ClockLoc F par' γ L e r x y cn j) :
    QUT1Ref.Fe F par' γ L e r.1 y = FeR F par' γ L e r.1 (provG F par' γ L e n r x y) cn y := by
  have hFA0 : I1VFrame.FA (Y0y F par' γ L e r y).st := (h 0 (Nat.pos_of_ne_zero h0)).fa
  have hz := eref_runF par' (Wy F par' γ e y) (ownAt F γ L e y) (provG F par' γ L e n r x y)
    cn (ofBox e y) 0 (Y0y F par' γ L e r y) I1Geom.reg0 (decH r.1.1) (jOf F.par e) hFA0
    (fun j hj => stepHypF_row F par' γ L e n r x y cn hD j (h j hj))
  exact (FeR_own F par' γ L e r.1 y).symm.trans
    (congrArg₂ (· - ·) (hz (labL r.1.2.2.1)).symm (hz (labL r.1.2.2.2)).symm)

end Row

/-! ## 4. P3b at route B -/

/-- **P3b at route B (`QUO2b.routeA` = `QUO2a.routeB` with the aligned provider, canonical tables on the tested
births)**, any number of new tables per clock, from the rule `D_full` and the clock bundle `ClockLoc` at every
clock before the row's. -/
theorem gaugeStmt_routeA_loc (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (hD : ∀ L, F.D L = QPDFull.Dfull L)
    (h : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r, ∀ j < jOf F.par e,
        ClockLoc F par' γ L e r x y (modeOf (QUO2a.Tst F γ L e r.1)) j) :
    QUO2a.GaugeStmt F par' γ (QUO2b.routeA F par' γ) :=
  fun L e n r hr h0 x hx y hy =>
    fe_eq_gauge_loc F par' γ L e n r x y _ (hD L) h0 (h L e n r hr h0 x hx y hy)

/-- **P3b for `QUO2b.routeART`** (route B's frozen births, the run's tables), from `ClockLoc` with the run's
tables ((TC) is then void, `QUP3.tabCanon_false`). -/
theorem gaugeStmt_routeART_loc (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (hD : ∀ L, F.D L = QPDFull.Dfull L)
    (h : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r, ∀ j < jOf F.par e,
        ClockLoc F par' γ L e r x y (fun _ _ => false) j) :
    QUO2a.GaugeStmt F par' γ (QUO2b.routeART F par' γ) :=
  fun L e n r hr h0 x hx y hy =>
    fe_eq_gauge_loc F par' γ L e n r x y _ (hD L) h0 (h L e n r hr h0 x hx y hy)

end QPD7
