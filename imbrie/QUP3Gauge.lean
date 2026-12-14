import imbrie.QUP3Step
import imbrie.QUO2bEndRT
import imbrie.QPGaugeAlg
import imbrie.I1OpStep
import imbrie.QUO2aRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey

/-! # QUP3Gauge · P3b (`QUO2a.GaugeStmt`) for the route with the run's tables, from named clock hypotheses

Round of 2026-12-07 21:00, row `QUP3`. Log: `QU_P3_log.md`. Pass: `QUP3Pass`; step and run: `QUP3Step`;
`D_full` at every spectrum: `QUP3Phase`.

* `fe_eq_gauge`, **`gaugeStmt_routeART`**: `QUO2a.GaugeStmt F par' γ (QUO2b.routeART F par' γ)` (tested births
  rotated by QUO2b's aligned provider `pvA`, every table written as the run writes it) from the clock hypotheses
  `ClockHyps` (QUP3Step's `StepHyp` at every clock before the row's, for the local run at `y` and the gauge run
  of base `x` at `y`).
* Discharge of the gauge part of a clock with at most one new table (`tall_single`, `tall_none`):
  **`gaugePart_single`** from (D) the rule is `D_full`, (S) the tested birth of the clock has simple Hermitian
  slices at `y` (as `Dr''` gives with QUO2b's `SlicesOnGuard`), (AD) the unassigned atoms of the post-pass
  state are diagonal. An in-run (ring) birth needs NO condition (`QUP3Phase.rotF_cj_phase`).
* **`gaugeStmt_routeART_of`**: `GaugeStmt` for `routeART` from (D), and at every clock before the row's: the
  frame law of both runs (FL), at most one new table (1T), (S), (AD).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUP3

open MBL Matrix ImbrieModel PX PX.PW PX.RS QPGauge I1OpStep QUO2aRun
open QPRun QPT1Def QPT1Price QPRLT1 QPRLK

variable {L : ℕ}

/-! ## 1. Products with one nontrivial factor, the total rotation of a clock with one new table -/

theorem prod_ofFn_single {M : Type*} [Monoid M] (n : ℕ) :
    ∀ (f : Fin n → M) (c : Fin n), (∀ d, d ≠ c → f d = 1) → (List.ofFn f).prod = f c := by
  induction n with
  | zero => intro f c; exact c.elim0
  | succ n ih =>
    intro f c h
    rw [List.ofFn_succ, List.prod_cons]
    by_cases hc : c = 0
    · subst hc
      have h1 : (List.ofFn fun i : Fin n => f i.succ).prod = 1 := by
        refine List.prod_eq_one fun z hz => ?_
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hz
        exact h i.succ (Fin.succ_ne_zero i)
      rw [h1, mul_one]
    · obtain ⟨c', rfl⟩ := Fin.exists_succ_eq.2 hc
      rw [h 0 (Fin.succ_ne_zero c').symm, one_mul]
      exact ih (fun i => f i.succ) c' (fun d hd => h d.succ fun e => hd (Fin.succ_injective _ e))

theorem prod_ofFn_one {M : Type*} [Monoid M] {n : ℕ} (f : Fin n → M) (h : ∀ d, f d = 1) :
    (List.ofFn f).prod = 1 := by
  refine List.prod_eq_one fun z hz => ?_
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hz
  exact h i

theorem gates_val' (Q : PX.Partition L) (T : Fin Q.n → unitaryGroup (Config L) ℂ) :
    ((BHComponents.gates (Q.parts T) : unitaryGroup (Config L) ℂ) : Op L) =
      (List.ofFn fun c => ((T c : unitaryGroup (Config L) ℂ) : Op L)).prod := by
  unfold BHComponents.gates PX.Partition.parts
  simp only [SubmonoidClass.coe_list_prod, List.map_ofFn, Function.comp_def]

/-- A `dite` of unitaries with the negative branch `1`, at a false condition. -/
theorem val_dite_neg {c : Prop} {_ : Decidable c} (t : c → unitaryGroup (Config L) ℂ) (hc : ¬ c) :
    (((if h : c then t h else 1 : unitaryGroup (Config L) ℂ)) : Op L) = 1 := by
  simp [hc]

/-- A `dite` of unitaries at a true condition. -/
theorem val_dite_pos {c : Prop} {_ : Decidable c} (t : c → unitaryGroup (Config L) ℂ) (hc : c) :
    (((if h : c then t h else 1 : unitaryGroup (Config L) ℂ)) : Op L) = (t hc : Op L) := by
  rw [dite_eq_left hc]

section Tall
variable (P : Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)
  (t : Fin bs.length → unitaryGroup (Config L) ℂ)

/-- **At a clock with exactly one new table the total rotation is the birth's rotation.** -/
theorem tall_single (τ0 : TIx L bs) (hone : ∀ τ : TIx L bs, τ = τ0) :
    ((stepDataT P Z R' bs t).Tall : Op L) = (t τ0.1 : Op L) := by
  unfold PX.StrongData.Tall
  rw [gates_val']
  refine (prod_ofFn_single _ (fun c => (((stepDataT P Z R' bs t).T c : unitaryGroup (Config L) ℂ) :
    Op L)) (sCell R' bs τ0) fun d hd => ?_).trans ?_
  · exact val_dite_neg (fun h : ∃ τ : TIx L bs, sCell R' bs τ = d => t (Classical.choose h).1)
      fun ⟨τ, hτ⟩ => hd (hτ.symm.trans (congrArg (sCell R' bs) (hone τ)))
  · have hex : ∃ τ : TIx L bs, sCell R' bs τ = sCell R' bs τ0 := ⟨τ0, rfl⟩
    exact (val_dite_pos (fun h : ∃ τ : TIx L bs, sCell R' bs τ = sCell R' bs τ0 =>
      t (Classical.choose h).1) hex).trans
        (congrArg (fun τ : TIx L bs => ((t τ.1 : unitaryGroup (Config L) ℂ) : Op L)) (hone _))

/-- **At a clock with no new table the total rotation is `1`.** -/
theorem tall_none (hnone : TIx L bs → False) : ((stepDataT P Z R' bs t).Tall : Op L) = 1 := by
  unfold PX.StrongData.Tall
  rw [gates_val']
  refine prod_ofFn_one (fun c => (((stepDataT P Z R' bs t).T c : unitaryGroup (Config L) ℂ) :
    Op L)) fun d => ?_
  exact val_dite_neg (fun h : ∃ τ : TIx L bs, sCell R' bs τ = d => t (Classical.choose h).1)
    fun ⟨τ, _⟩ => hnone τ

end Tall

/-! ## 2. One birth, under the phase -/

/-- **An in-run birth (rule `D_full`) of the conjugated state is phase covariant at every spectrum.** -/
theorem sRot_cjG_phase (P : Params) (Ψ : Phase (Config L)) (Za : GState L)
    (gs : Fin Za.st.part.n → unitaryGroup (Config L) ℂ) (U : unitaryGroup (Config L) ℂ) (C B : PP.Iv) :
    ∃ q : Phase (Config L), (sRot P (QPDFull.Dfull L) (cjG Ψ Za gs U) C B).val =
      q.U.val * (sRot P (QPDFull.Dfull L) Za C B).val * star Ψ.U.val := by
  rw [QPDFull.sRot_Dfull, QPDFull.sRot_Dfull, birthOp_cjG P Ψ Za gs U C B]
  exact rotF_cj_phase _ _ Ψ

private theorem birthOp_congr_b (P P' : Params) (Z : GState L) (C B : PP.Iv)
    (hb : P.b = P'.b) : birthOp P Z C B = birthOp P' Z C B := by
  unfold birthOp
  refine congrArg (_ + ·) (tsum_congr fun q => ?_)
  have he : AsgPend P Z C q ↔ AsgPend P' Z C q := by unfold AsgPend; rw [hb]
  exact if_congr he rfl rfl

/-- The birth matrix reads its parameter record only through `b`, which `F.Pr γ ω` does not change. -/
theorem birthOp_Pr (F : RuleFam) (γ : ℝ) (ω ω' : Disorder) (Z : GState L) (C B : PP.Iv) :
    birthOp (F.Pr γ ω) Z C B = birthOp (F.Pr γ ω') Z C B :=
  birthOp_congr_b (F.Pr γ ω) (F.Pr γ ω') Z C B rfl

/-- **A birth rotated by the aligned provider is phase covariant at simple slices.** -/
theorem rotAc_cjG_phase (Q : Finset (Fin L)) (ref : unitaryGroup (Config L) ℂ) (H : Op L)
    (Ψ : Phase (Config L))
    (hsimp : ∀ e, ∃ h : (BHFibers.slice Q H e).IsHermitian, Function.Injective h.eigenvalues) :
    ∃ q : Phase (Config L), (QUO2b.rotAc Q ref (cj Ψ.U H)).val =
      q.U.val * (QPDFull.rotF Q H).val * star Ψ.U.val :=
  QUO2b.rotAc_gauge Q ref H Ψ hsimp

/-! ## 3. The row: the local run at `y` and the gauge run of base `x` at `y` -/

/-- `canonTab` reads only slice eigenvalues: invariant under a phase. -/
theorem canonTab_cj (Ψ : Phase (Config L)) (Q : Finset (Fin L)) (A : Op L) :
    canonTab Q (cj Ψ.U A) = canonTab Q A := by
  unfold canonTab
  exact congrArg (BHFibers.join Q) (funext fun e => by rw [slice_cj, eig_cj])

/-- `canonTab` is diagonal. -/
theorem canonTab_isDiag (Q : Finset (Fin L)) (A : Op L) : (canonTab Q A).IsDiag := by
  intro x y hxy
  unfold canonTab
  rw [BHFibers.entry]
  split_ifs with h
  · exact diagonal_apply_ne _ fun h1 => hxy ((BHFibers.labels Q).injective (Prod.ext h1 h))
  · rfl

section Row
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'')
  (x y : coords e → ℝ) (cn : TabMode)

/-- The run's parameters at `y`. -/
abbrev Wy : I1WRun.WPar := WT F par' γ (ofBox e y)

/-- The canonical start of the local run at `y`. -/
abbrev Y0y : GState L := FC.fstartY (WT F par' γ (ofBox e y)).P (F.n γ) (maskL e r.1) (ofBox e y) 0 L (F.plus L)

/-- The provider of the gauge run of base `x` at `y` (tested births: QUO2b's aligned provider). -/
abbrev provG : Prov L := QUO2a.gaugeProv F γ L e (QUO2a.Tst F γ L e r.1) (QUO2b.pvA F par' γ L e n r) x y

/-- The births of clock `j` of the row's history. -/
abbrev bsj (j : ℕ) : List Trip := I1OpRun.birthsAt (decH r.1.1) j

/-- The local run at `y` as a provider copy (its own provider and tables; `runR_own`: it is `runL`). -/
abbrev runAy (j : ℕ) : I1WRun.WSt L :=
  wRunR par' (Wy F par' γ e y) (ownAt F γ L e y) (fun _ _ => false) (ofBox e y) 0 (Y0y F par' γ L e r y)
    I1Geom.reg0 (decH r.1.1) j

/-- The gauge run of base `x` at `y`, tables by `cn`. -/
abbrev runGy (j : ℕ) : I1WRun.WSt L :=
  wRunR par' (Wy F par' γ e y) (provG F par' γ L e n r x y) cn (ofBox e y) 0
    (Y0y F par' γ L e r y) I1Geom.reg0 (decH r.1.1) j

/-- **The clock hypotheses of a row at the points `x, y`** (QUP3Step's `StepHyp` at every clock before the
row's clock), for the gauge run with table modes `cn`. -/
def ClockHyps : Prop :=
  ∀ j < jOf F.par e, StepHyp (Wy F par' γ e y) (ownAt F γ L e y) (provG F par' γ L e n r x y)
    cn j (bsj r j)
    (PX.FC.wPassC par' (Wy F par' γ e y) (runAy F par' γ L e r y j))
    (PX.FC.wPassC par' (Wy F par' γ e y) (runGy F par' γ L e n r x y cn j))
    (regAt (Wy F par' γ e y) (bsj r j) (runAy F par' γ L e r y j))

/-- **The row value of the gauge run is the row value of the local run**, from the clock hypotheses. -/
theorem fe_eq_gauge (h : ClockHyps F par' γ L e n r x y cn) :
    QUT1Ref.Fe F par' γ L e r.1 y = FeR F par' γ L e r.1 (provG F par' γ L e n r x y) cn y := by
  have hz := eref_run par' (Wy F par' γ e y) (ownAt F γ L e y) (provG F par' γ L e n r x y)
    cn (ofBox e y) 0 (Y0y F par' γ L e r y) I1Geom.reg0 (decH r.1.1) (jOf F.par e) h
  exact (FeR_own F par' γ L e r.1 y).symm.trans
    (congrArg₂ (· - ·) (hz (labL r.1.2.2.1)).symm (hz (labL r.1.2.2.2)).symm)

end Row

/-- **P3b for the route with the run's tables (`QUO2b.routeART`), from the clock hypotheses.** -/
theorem gaugeStmt_routeART (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (h : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
        ClockHyps F par' γ L e n r x y (fun _ _ => false)) :
    QUO2a.GaugeStmt F par' γ (QUO2b.routeART F par' γ) :=
  fun L e n r hr h0 x hx y hy => fe_eq_gauge F par' γ L e n r x y _ (h L e n r hr h0 x hx y hy)

/-- **P3b for route B with the aligned provider and canonical tables on the tested births
(`QUO2b.routeA`), from the clock hypotheses.** -/
theorem gaugeStmt_routeA (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (h : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
        ClockHyps F par' γ L e n r x y (modeOf (QUO2a.Tst F γ L e r.1))) :
    QUO2a.GaugeStmt F par' γ (QUO2b.routeA F par' γ) :=
  fun L e n r hr h0 x hx y hy => fe_eq_gauge F par' γ L e n r x y _ (h L e n r hr h0 x hx y hy)

/-! ## 4. Discharge of the gauge part at a clock with at most one new table -/

section Discharge
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'')
  (x y : coords e → ℝ) (cn : TabMode)

/-- The post-pass state of the local run at clock `j`. -/
abbrev ZAy (j : ℕ) : GState L := PX.FC.wPassC par' (Wy F par' γ e y) (runAy F par' γ L e r y j)

/-- The post-pass state of the gauge run at clock `j`. -/
abbrev ZGy (j : ℕ) : GState L := PX.FC.wPassC par' (Wy F par' γ e y) (runGy F par' γ L e n r x y cn j)

/-- The step datum of the local run at clock `j`. -/
abbrev gAy (j : ℕ) : GData (ZAy F par' γ L e r y j) :=
  stepDataT (Wy F par' γ e y).P (ZAy F par' γ L e r y j)
    (regAt (Wy F par' γ e y) (bsj r j) (runAy F par' γ L e r y j)) (bsj r j)
    (fun i => ownAt F γ L e y j ((bsj r j).get i) (ZAy F par' γ L e r y j))

/-- The step datum of the gauge run at clock `j`. -/
abbrev gGy (j : ℕ) : GData (ZGy F par' γ L e n r x y cn j) :=
  stepDataT (Wy F par' γ e y).P (ZGy F par' γ L e n r x y cn j)
    (regAt (Wy F par' γ e y) (bsj r j) (runAy F par' γ L e r y j)) (bsj r j)
    (fun i => provG F par' γ L e n r x y j ((bsj r j).get i) (ZGy F par' γ L e n r x y cn j))

/-- **(S)** the tested births of clock `j` have Hermitian slices with simple spectrum at `y`. -/
def SimpleTested (j : ℕ) : Prop :=
  ∀ τ : TIx L (bsj r j), QUO2a.Tst F γ L e r.1 (j, (bsj r j).get τ.1) →
    ∀ e' : BHFibers.Outside (clip L ((bsj r j).get τ.1).2.1),
      ∃ h : (BHFibers.slice (clip L ((bsj r j).get τ.1).2.1)
          (birthOp (F.Pr γ (ofBox e y)) (ZAy F par' γ L e r y j) ((bsj r j).get τ.1).1
            ((bsj r j).get τ.1).2.1) e').IsHermitian, Function.Injective h.eigenvalues

/-- **(AD)** the atoms left unassigned by the births of clock `j` are diagonal. -/
def DiagUnassigned (j : ℕ) : Prop :=
  ∀ a, (gAy F par' γ L e r y j).asgA a = none → ((ZAy F par' γ L e r y j).st.atom a).op.IsDiag

/-- **(TC)** at the births whose table the gauge run writes canonically, the local run's table is the canonical
table of its assigned sum (true under (S3): `QUO2aRun.conj_canonTab`). -/
def TabCanon (j : ℕ) : Prop :=
  ∀ τ : TIx L (bsj r j), cn j ((bsj r j).get τ.1) = true →
    (gAy F par' γ L e r y j).Ftab τ = canonTab (clip L (tB τ)) ((gAy F par' γ L e r y j).Atab τ)

/-- **The gauge part of the clock hypotheses at a clock with at most one new table**, from (D), (S), (AD),
(TC). -/
theorem gaugePart_single (hD : F.D L = QPDFull.Dfull L) (j : ℕ)
    (hone : ∀ τ τ' : TIx L (bsj r j), τ = τ') (hS : SimpleTested F par' γ L e r y j)
    (hAD : DiagUnassigned F par' γ L e r y j) (hTCn : TabCanon F par' γ L e r y cn j) :
    ∀ Ψ : Phase (Config L), PRel Ψ (ZAy F par' γ L e r y j) (ZGy F par' γ L e n r x y cn j) →
      ∃ Ψ' : Phase (Config L),
        ((gGy F par' γ L e n r x y cn j).Tall : Op L) =
          Ψ'.U.val * ((gAy F par' γ L e r y j).Tall : Op L) * star Ψ.U.val ∧
        (∀ a, (gAy F par' γ L e r y j).asgA a = none →
          cj Ψ.U ((ZAy F par' γ L e r y j).st.atom a).op =
            cj Ψ'.U ((ZAy F par' γ L e r y j).st.atom a).op) ∧
        (∀ τ : TIx L (bsj r j), cn j ((bsj r j).get τ.1) = true →
          canonTab (clip L (tB τ)) (cj Ψ.U ((gAy F par' γ L e r y j).Atab τ)) =
            cj Ψ'.U ((gAy F par' γ L e r y j).Ftab τ)) := by
  intro Ψ hp
  obtain ⟨gs, U, hZ, -⟩ := hp
  have hTC : ∀ Ψ' : Phase (Config L), ∀ τ : TIx L (bsj r j), cn j ((bsj r j).get τ.1) = true →
      canonTab (clip L (tB τ)) (cj Ψ.U ((gAy F par' γ L e r y j).Atab τ)) =
        cj Ψ'.U ((gAy F par' γ L e r y j).Ftab τ) := fun Ψ' τ hc => by
    rw [hTCn τ hc, canonTab_cj, cj_of_isDiag Ψ' (canonTab_isDiag _ _)]
  by_cases hne : Nonempty (TIx L (bsj r j))
  · obtain ⟨τ0⟩ := hne
    have hone' : ∀ τ : TIx L (bsj r j), τ = τ0 := fun τ => hone τ τ0
    set q := (bsj r j).get τ0.1
    have hA : ((gAy F par' γ L e r y j).Tall : Op L) =
        (QPDFull.rotF (clip L q.2.1) (birthOp (F.Pr γ (ofBox e y)) (ZAy F par' γ L e r y j) q.1 q.2.1)).val := by
      rw [tall_single _ _ _ _ _ τ0 hone']
      show (sRot (F.Pr γ (ofBox e y)) (F.D L) (ZAy F par' γ L e r y j) q.1 q.2.1).val = _
      rw [hD, QPDFull.sRot_Dfull]
    have hG : ((gGy F par' γ L e n r x y cn j).Tall : Op L) =
        (provG F par' γ L e n r x y j q (ZGy F par' γ L e n r x y cn j)).val :=
      tall_single _ _ _ _ _ τ0 hone'
    have hUA : ∀ Ψ' : Phase (Config L), ∀ a, (gAy F par' γ L e r y j).asgA a = none →
        cj Ψ.U ((ZAy F par' γ L e r y j).st.atom a).op = cj Ψ'.U ((ZAy F par' γ L e r y j).st.atom a).op :=
      fun Ψ' a ha => (cj_of_isDiag Ψ (hAD a ha)).trans (cj_of_isDiag Ψ' (hAD a ha)).symm
    by_cases hT : QUO2a.Tst F γ L e r.1 (j, q)
    · -- a tested birth: the aligned provider, simple slices
      have hpv : provG F par' γ L e n r x y j q (ZGy F par' γ L e n r x y cn j) =
          QUO2b.rotAc (clip L q.2.1) (QUO2b.refB F par' γ L e r.1 j q x)
            (cj Ψ.U (birthOp (F.Pr γ (ofBox e y)) (ZAy F par' γ L e r y j) q.1 q.2.1)) := by
        show QUO2aRun.mixProv (QUO2a.Tst F γ L e r.1) (QUO2b.pvA F par' γ L e n r x)
          (ownAt F γ L e y) j q (ZGy F par' γ L e n r x y cn j) = _
        unfold QUO2aRun.mixProv
        rw [ite_eq_left hT, hZ]
        show QUO2b.rotAc (clip L q.2.1) (QUO2b.refB F par' γ L e r.1 j q x)
          (birthOp (F.Pr γ (ofBox e x)) (cjG Ψ (ZAy F par' γ L e r y j) gs U) q.1 q.2.1) = _
        rw [birthOp_cjG (F.Pr γ (ofBox e x)) Ψ (ZAy F par' γ L e r y j) gs U q.1 q.2.1,
          birthOp_Pr F γ (ofBox e x) (ofBox e y)]
      obtain ⟨q', hq'⟩ := rotAc_cjG_phase (clip L q.2.1) (QUO2b.refB F par' γ L e r.1 j q x)
        (birthOp (F.Pr γ (ofBox e y)) (ZAy F par' γ L e r y j) q.1 q.2.1) Ψ (hS τ0 hT)
      refine ⟨q', ?_, hUA q', hTC q'⟩
      rw [hG, hA, hpv]
      exact hq'
    · -- an in-run birth: the rule `D_full`, every spectrum
      have hown : provG F par' γ L e n r x y j q (ZGy F par' γ L e n r x y cn j) =
          sRot (F.Pr γ (ofBox e y)) (QPDFull.Dfull L) (cjG Ψ (ZAy F par' γ L e r y j) gs U) q.1 q.2.1 := by
        show QUO2aRun.mixProv (QUO2a.Tst F γ L e r.1) (QUO2b.pvA F par' γ L e n r x)
          (ownAt F γ L e y) j q (ZGy F par' γ L e n r x y cn j) = _
        unfold QUO2aRun.mixProv
        rw [ite_eq_right hT, hZ]
        show sRot (F.Pr γ (ofBox e y)) (F.D L) (cjG Ψ (ZAy F par' γ L e r y j) gs U) q.1 q.2.1 = _
        rw [hD]
      obtain ⟨q', hq'⟩ := sRot_cjG_phase (F.Pr γ (ofBox e y)) Ψ (ZAy F par' γ L e r y j) gs U q.1 q.2.1
      refine ⟨q', ?_, hUA q', hTC q'⟩
      rw [hG, hA, hown, hq', QPDFull.sRot_Dfull]
  · -- no new table: both total rotations are `1`
    have hnone : TIx L (bsj r j) → False := fun τ => hne ⟨τ⟩
    refine ⟨Ψ, ?_, fun _ _ => rfl, hTC Ψ⟩
    rw [tall_none _ _ _ _ _ hnone, tall_none _ _ _ _ _ hnone, Matrix.mul_one,
      Unitary.mul_star_self_of_mem Ψ.U.2]

/-- **(FL)** the frame law `S' = Tall · S` of both runs at clock `j`. -/
structure FrameLaw (j : ℕ) : Prop where
  A : ((outR (gAy F par' γ L e r y j) (fun _ => false)).st.S : Op L) =
    ((gAy F par' γ L e r y j).Tall : Op L) * ((ZAy F par' γ L e r y j).st.S : Op L)
  G : ((outR (gGy F par' γ L e n r x y cn j) (fun τ => cn j ((bsj r j).get τ.1))).st.S : Op L) =
    ((gGy F par' γ L e n r x y cn j).Tall : Op L) * ((ZGy F par' γ L e n r x y cn j).st.S : Op L)

/-- **The clock hypotheses from (D), and at every clock (FL), (1T), (S), (AD), (TC).** -/
theorem clockHyps_of (hD : F.D L = QPDFull.Dfull L)
    (hFL : ∀ j < jOf F.par e, FrameLaw F par' γ L e n r x y cn j)
    (hone : ∀ j < jOf F.par e, ∀ τ τ' : TIx L (bsj r j), τ = τ')
    (hS : ∀ j < jOf F.par e, SimpleTested F par' γ L e r y j)
    (hAD : ∀ j < jOf F.par e, DiagUnassigned F par' γ L e r y j)
    (hTC : ∀ j < jOf F.par e, TabCanon F par' γ L e r y cn j) :
    ClockHyps F par' γ L e n r x y cn := fun j hj =>
  ⟨gaugePart_single F par' γ L e n r x y cn hD j (hone j hj) (hS j hj) (hAD j hj) (hTC j hj),
    (hFL j hj).A, (hFL j hj).G⟩

/-- The local run as a provider copy is the local run `runL` (QUO2a's `runR_own`): its post-pass state at
clock `j` is `QUDRBirth.zL`. -/
theorem ZAy_eq (j : ℕ) : ZAy F par' γ L e r y j = QUDRBirth.zL F par' γ L e r.1 j y :=
  congrArg (PX.FC.wPassC par' (WT F par' γ (ofBox e y))) (runR_own F par' γ L e r.1 y j)

/-- **(S) from `Dr''` and QUO2b's `SlicesOnGuard`**: a tested birth has slice gaps `≥ 2 g_B > 0` at `y`
(`QUGCaGate.slice_gaps_Dr`, `QUDRBirth.gapOK_of_Dr`), so simple Hermitian slices. -/
theorem simpleTested_of (hy : y ∈ Dr'' F par' γ L e n r) (hε : 0 ≤ (F.P γ).ε) (j : ℕ)
    (hctx : ∀ τ : TIx L (bsj r j), QUO2a.Tst F γ L e r.1 (j, (bsj r j).get τ.1) →
      QUO2b.SlicesOnGuard F par' γ L e r.1 j ((bsj r j).get τ.1) y) :
    SimpleTested F par' γ L e r y j := by
  intro τ hT e'
  have hq : (bsj r j).get τ.1 ∈ I1OpRun.birthsAt (decH r.1.1) j := List.get_mem _ _
  have hbox : (I1WRun.boxS F.bp (F.Pr γ (ofBox e y)) 0 L (QUDRBirth.zL F par' γ L e r.1 j y).st.k
      ((bsj r j).get τ.1).2.2).sites ⊆ resBox e := by
    rw [QUDRBirth.zL_k]
    exact hT.2.2
  have hg : 0 < QUGCaGate.gL F par' γ L e r.1 j ((bsj r j).get τ.1) y :=
    (QUDRBirth.gapOK_of_Dr hy.1 hq hbox).1
  obtain ⟨y', hy'⟩ := hctx τ hT e'
  obtain ⟨hA, hgap⟩ := (QUGCaGate.slice_gaps_Dr hy.1 hq τ.2 hε y').1 hbox
  rw [ZAy_eq F par' γ L e r y j]
  rw [show BHFibers.slice (clip L ((bsj r j).get τ.1).2.1)
      (birthOp (F.Pr γ (ofBox e y)) (QUDRBirth.zL F par' γ L e r.1 j y) ((bsj r j).get τ.1).1
        ((bsj r j).get τ.1).2.1) e' = QUDRBirth.birthSlice F par' γ L e r.1 j ((bsj r j).get τ.1) y' y
      from hy']
  exact ⟨hA, QPGauge.injective_of_gap hA (mul_pos two_pos hg) hgap⟩

/-- With the run's tables (TC) is empty. -/
theorem tabCanon_false (j : ℕ) : TabCanon F par' γ L e r y (fun _ _ => false) j :=
  fun _ h => absurd h Bool.false_ne_true

end Discharge

/-- **P3b for `QUO2b.routeART` from the named residuals** (D), (FL), (1T), (S), (AD). -/
theorem gaugeStmt_routeART_of (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (hD : ∀ L, F.D L = QPDFull.Dfull L)
    (hres : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r, ∀ j < jOf F.par e,
        FrameLaw F par' γ L e n r x y (fun _ _ => false) j ∧ (∀ τ τ' : TIx L (bsj r j), τ = τ') ∧
          SimpleTested F par' γ L e r y j ∧ DiagUnassigned F par' γ L e r y j) :
    QUO2a.GaugeStmt F par' γ (QUO2b.routeART F par' γ) :=
  gaugeStmt_routeART F par' γ fun L e n r hr h0 x hx y hy =>
    clockHyps_of F par' γ L e n r x y _ (hD L)
      (fun j hj => (hres L e n r hr h0 x hx y hy j hj).1)
      (fun j hj => (hres L e n r hr h0 x hx y hy j hj).2.1)
      (fun j hj => (hres L e n r hr h0 x hx y hy j hj).2.2.1)
      (fun j hj => (hres L e n r hr h0 x hx y hy j hj).2.2.2)
      (fun j _ => tabCanon_false F par' γ L e r y j)

/-- **P3b for `QUO2b.routeA` (canonical tables on the tested births) from the named residuals** (D), (FL),
(1T), (S), (AD), (TC). -/
theorem gaugeStmt_routeA_of (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (hD : ∀ L, F.D L = QPDFull.Dfull L)
    (hres : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r, ∀ j < jOf F.par e,
        FrameLaw F par' γ L e n r x y (modeOf (QUO2a.Tst F γ L e r.1)) j ∧
          (∀ τ τ' : TIx L (bsj r j), τ = τ') ∧ SimpleTested F par' γ L e r y j ∧
          DiagUnassigned F par' γ L e r y j ∧
          TabCanon F par' γ L e r y (modeOf (QUO2a.Tst F γ L e r.1)) j) :
    QUO2a.GaugeStmt F par' γ (QUO2b.routeA F par' γ) :=
  gaugeStmt_routeA F par' γ fun L e n r hr h0 x hx y hy =>
    clockHyps_of F par' γ L e n r x y _ (hD L)
      (fun j hj => (hres L e n r hr h0 x hx y hy j hj).1)
      (fun j hj => (hres L e n r hr h0 x hx y hy j hj).2.1)
      (fun j hj => (hres L e n r hr h0 x hx y hy j hj).2.2.1)
      (fun j hj => (hres L e n r hr h0 x hx y hy j hj).2.2.2.1)
      (fun j hj => (hres L e n r hr h0 x hx y hy j hj).2.2.2.2)

/-- **P3b for `QUO2b.routeART` at the family's rule**, with (S) supplied by `Dr''` and QUO2b's named
`SlicesOnGuard`: from (D) `D = D_full`, `ε ≥ 0`, and at every clock before the row's: (FL) the frame law of both
runs, (1T) at most one new table, (G) `SlicesOnGuard` at the tested births, (AD) diagonal unassigned atoms. -/
theorem gaugeStmt_routeART_guard (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (hD : ∀ L, F.D L = QPDFull.Dfull L) (hε : 0 ≤ (F.P γ).ε)
    (hres : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r, ∀ j < jOf F.par e,
        FrameLaw F par' γ L e n r x y (fun _ _ => false) j ∧ (∀ τ τ' : TIx L (bsj r j), τ = τ') ∧
          (∀ τ : TIx L (bsj r j), QUO2a.Tst F γ L e r.1 (j, (bsj r j).get τ.1) →
            QUO2b.SlicesOnGuard F par' γ L e r.1 j ((bsj r j).get τ.1) y) ∧
          DiagUnassigned F par' γ L e r y j) :
    QUO2a.GaugeStmt F par' γ (QUO2b.routeART F par' γ) :=
  gaugeStmt_routeART_of F par' γ hD fun L e n r hr h0 x hx y hy j hj =>
    ⟨(hres L e n r hr h0 x hx y hy j hj).1, (hres L e n r hr h0 x hx y hy j hj).2.1,
      simpleTested_of F par' γ L e n r y hy hε j (hres L e n r hr h0 x hx y hy j hj).2.2.1,
      (hres L e n r hr h0 x hx y hy j hj).2.2.2⟩

end QUP3
