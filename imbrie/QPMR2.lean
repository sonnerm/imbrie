import imbrie.QPMRStar
import imbrie.QPCyl
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPMR
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode

/-!
# QPMR2 · package MEASRUN-II: measurability of the Type II run (`D_c`, kept rows)

Audit `QP_MEASAUD_log.md` (gap (c)): `QPDR.KeptRowsDR` carries the two conjuncts
`MeasurableSet (toCert … d).dom` and `∀ i, Measurable ((toCert … d).row i)`, read by
`QPT2Moment.Cert.meas_dom/meas_row` and `law_event_le_raw`. They are proved here, for every class.

## Route: reduce to MEASRUN (Type I) along a measurable extension

* The Type II formal run `QPT2Cat.frun T F γ L Q c ω` is `QPT1Def.runT F T.fp γ L ω (maskFn Q c) c.hist`
  as soon as `T.ϑ = T.fp.ϑ` (`frun_eq_runT`, by `rfl` after rewriting; it holds at `T3 = T2of … q.par1`).
* The Type II sample `ofSample (QuC e) x` is the Type I local sample `ofBox e (extB e x)` of the
  input `extB e x` on the coordinates of the collared box (`ofBox_extB`; the blocks of
  `box e \ QuC e` set to `(0, 1, 0)`), and `extB e` is measurable (`measurable_extB`).
* The class mask `maskFn (Qu e) c` is the Type I local mask `maskL e (rowOf c)` (`rfl`).
* MEASRUN's `run_wpm` is stated for the row history `decH r.1`; its proof is generic in the history.
  `runH_wpm` restates it for an arbitrary history `H` (same proof, reusing `QPMR.pass_pm`,
  `QPMR.step_wpres` and the eleven proved MEASRUN pieces `QPMRFinal.pieces` unchanged).
* Two new readouts along a presentation: the gate values (`WPres.gt`, `measurableSet_gt`) and the
  reference energies `Weak.eref` at a label built from `plus` (`eref_iso`, `measurable_eref`).

No measurable-selection theorem and no hypothesis besides `∀ L, DBorel (F.D L)`, `ParBorel T.fp`,
`T.ϑ = T.fp.ϑ` (all three proved at `F3`, `T3`, `qStar`). `γ` need not be in range.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW QPCyl QPRun QPT1Def QPT1Price QPRLT1 QPMR QPT2Cat

namespace QPMR2

/-! ## §1 The run along an arbitrary history is piecewise presented -/

section Run
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)

/-- **The local formal run** at the input `x` on `coords e`, mask `maskL e r`, history `H`
(`QPRLT1.runL` is the case `H = decH r.1`). -/
def runH (r : RowKey) (H : I1Hist.Hist) (x : coords e → ℝ) : ℕ → I1WRun.WSt L :=
  runT F par' γ L (ofBox e x) (maskL e r) H

/-- **The run is piecewise presented at every clock, for every history** (MEASRUN's `run_wpm`
with the history freed). -/
theorem runH_wpm (h : Pieces F par' γ) (hPar : ParBorel par') (hDB : DBorel (F.D L))
    (r : RowKey) (H : I1Hist.Hist) :
    ∀ j, WPMOn (Set.univ : Set (coords e → ℝ)) fun x => runH F par' γ L e r H x j
  | 0 => by
    refine (h.start L e r h.tsum).mono fun T _ _ ⟨p⟩ => ⟨⟨p.strip, I1OpStep.cc I1Geom.reg0,
      fun _ => rfl, fun _ => measurable_const⟩⟩
  | j + 1 => by
    refine (runH_wpm h hPar hDB r H j).bind fun T hTm _ ⟨p⟩ => ?_
    refine (pass_pm F par' γ e h.tsum h.pv hPar (h.cpass L) (h.primD L e) (h.primA L e) T _ hTm
      p).bind fun T' hT' hsub ⟨q⟩ => ?_
    exact Piecewise.of hT' (step_wpres F par' γ e h.tsum hPar hDB (h.birthOp L) (h.step L)
      (h.gate L e) _ T _ p T' hT' hsub q)

end Run

/-! ## §2 Readouts measurable piecewise -/

section Readout
variable {Ω : Type} [MeasurableSpace Ω]

/-- **A function measurable on every piece of a countable measurable cover is measurable.** -/
theorem measurable_of_piecewise {Q : Set Ω → Prop} {β : Type*} [MeasurableSpace β] {f : Ω → β}
    (h : Piecewise Q Set.univ)
    (hf : ∀ T, MeasurableSet T → Q T → Measurable fun x : T => f x) : Measurable f := by
  intro s hs
  have := h.measurableSet (A := f ⁻¹' s) fun T hT _ hq =>
    measurableSet_inter_of_subtype hT ((hf T hT hq) hs)
  simpa using this

/-- **A set measurable on every piece is measurable.** -/
theorem measurableSet_of_piecewise {Q : Set Ω → Prop} {A : Set Ω} (h : Piecewise Q Set.univ)
    (hA : ∀ T, MeasurableSet T → Q T → MeasurableSet {x : T | (x : Ω) ∈ A}) : MeasurableSet A := by
  have := h.measurableSet (A := A) fun T hT _ hq => measurableSet_inter_of_subtype hT (hA T hT hq)
  simpa using this

variable {L : ℕ}

theorem plus_eq {Y Y' : GState L} (r : I1QRel.RIso Y Y') : Y'.st.plus = Y.st.plus :=
  (congrArg I1ZDefs.Roster.plus r.view).symm

/-- **The reference energy through a renaming**: a sum over the atoms of the reference. -/
theorem eref_iso {Y Y' : GState L} (r : I1QRel.RIso Y Y') (s : Config L) :
    Weak.eref Y'.st s = ∑ j, ((Y'.st.atom (r.ea j)).op s s).re := by
  unfold Weak.eref State.D
  rw [Matrix.sum_apply, Complex.re_sum]
  exact (Fintype.sum_equiv r.ea _ _ fun _ => rfl).symm

/-- **The reference energy at a label read from `plus` is measurable along a presentation.** -/
theorem measurable_eref_of_wpres {T : Set Ω} {w : Ω → I1WRun.WSt L} (p : WPres T w)
    (u : Config L → Config L) :
    Measurable fun x : T => Weak.eref (w x).Y.st (u (w x).Y.st.plus) := by
  have : (fun x : T => Weak.eref (w x).Y.st (u (w x).Y.st.plus)) = fun x : T =>
      ∑ j, (((w x).Y.st.atom ((p.pres.e x).ea j)).op (u p.pres.Y₀.st.plus)
        (u p.pres.Y₀.st.plus)).re := by
    funext x
    rw [eref_iso (p.pres.e x), plus_eq (p.pres.e x)]
  rw [this]
  exact Finset.measurable_sum _ fun j _ => Complex.measurable_re.comp (p.pres.atom j _ _)

/-- **The reference energy at a label read from `plus`, piecewise.** -/
theorem measurable_eref {w : Ω → I1WRun.WSt L} (h : WPMOn Set.univ w) (u : Config L → Config L) :
    Measurable fun x => Weak.eref (w x).Y.st (u (w x).Y.st.plus) :=
  measurable_of_piecewise h fun _ _ ⟨p⟩ => measurable_eref_of_wpres p u

/-- **The gate test `gt C = 1`, piecewise.** -/
theorem measurableSet_gt {w : Ω → I1WRun.WSt L} (h : WPMOn Set.univ w) (C : PP.Iv) :
    MeasurableSet {x | ((w x).gt C).1 = 1} :=
  measurableSet_of_piecewise h fun _ _ ⟨p⟩ =>
    (measurable_fst.comp (p.gt C)) (measurableSet_singleton 1)

end Readout

/-! ## §3 The Type II sample as a Type I local sample -/

section Ext

/-- **The extension** of an input on `crd (QuC e)` to the coordinates of the collared box: the
blocks of `box e \ QuC e` are `(0, 1, 0)`. -/
def extB (e : CD.Key) (x : crd (QuC e) → ℝ) : coords e → ℝ := fun k =>
  if h : k.1.1 ∈ QuC e then x ⟨k.1, Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩⟩
  else if k.1.2 = 1 then 1 else 0

theorem measurable_extB (e : CD.Key) : Measurable (extB e) := by
  refine measurable_pi_iff.mpr fun k => ?_
  unfold extB
  by_cases h : k.1.1 ∈ QuC e
  · simp only [h, ↓reduceDIte]
    exact measurable_pi_apply _
  · simp only [h, ↓reduceDIte]
    exact measurable_const

theorem ofBox_extB (e : CD.Key) (x : crd (QuC e) → ℝ) : ofBox e (extB e x) = ofSample (QuC e) x := by
  unfold ofBox ofSample extB
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext z <;> by_cases hz : z ∈ QuC e
  all_goals first
    | (have hb : z ∈ CD.box e := QuC_subset_box e hz; simp [hz, hb])
    | (by_cases hb : z ∈ CD.box e <;> simp [hz, hb])

/-- The row key whose mask is the class's mask. -/
def rowOf (c : T2Class) : RowKey := (∅, c.mask, ∅, ∅)

/-- **The Type II formal run is the Type I run** with filter parameters `T.fp`, mask
`maskFn Q c`, history `c.hist` (when the gate of `T` is the gate of `T.fp`). -/
theorem frun_eq_runT (T : T2Par) (hϑ : T.ϑ = T.fp.ϑ) (F : RuleFam) (γ : ℝ) (L : ℕ)
    (Q : Finset ℤ) (c : T2Class) (ω : Disorder) :
    frun T F γ L Q c ω = runT F T.fp γ L ω (maskFn Q c) c.hist := by
  unfold frun runT wpar WT
  rw [hϑ]
  rfl

theorem frun_ofSample (T : T2Par) (hϑ : T.ϑ = T.fp.ϑ) (F : RuleFam) (γ : ℝ) (L : ℕ)
    (e : CD.Key) (c : T2Class) (x : crd (QuC e) → ℝ) :
    frun T F γ L (Qu e) c (ofSample (QuC e) x) = runH F T.fp γ L e (rowOf c) c.hist (extB e x) := by
  rw [frun_eq_runT T hϑ, ← ofBox_extB]
  rfl

end Ext

/-! ## §4 The theorem -/

theorem measurable_ofSample_1 (Q : Finset ℤ) (z : ℤ) :
    Measurable fun x : crd Q → ℝ => (ofSample Q x).1 z := by
  unfold ofSample
  by_cases h : z ∈ Q
  · simp only [h, ↓reduceDIte]; exact measurable_pi_apply _
  · simp only [h, ↓reduceDIte]; exact measurable_const

theorem measurable_ofSample_2 (Q : Finset ℤ) (z : ℤ) :
    Measurable fun x : crd Q → ℝ => (ofSample Q x).2.1 z := by
  unfold ofSample
  by_cases h : z ∈ Q
  · simp only [h, ↓reduceDIte]; exact measurable_pi_apply _
  · simp only [h, ↓reduceDIte]; exact measurable_const

theorem measurable_ofSample_3 (Q : Finset ℤ) (z : ℤ) :
    Measurable fun x : crd Q → ℝ => (ofSample Q x).2.2 z := by
  unfold ofSample
  by_cases h : z ∈ Q
  · simp only [h, ↓reduceDIte]; exact measurable_pi_apply _
  · simp only [h, ↓reduceDIte]; exact measurable_const

section Main
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class)

/-- **MEASRUN-II, the rows.** -/
theorem measurable_rowVal (hD : DBorel (F.D L)) (hPar : ParBorel T.fp) (hϑ : T.ϑ = T.fp.ϑ)
    (h : KRow) :
    Measurable fun x : crd (QuC e) → ℝ => rowVal T F γ L (Qu e) c h (ofSample (QuC e) x) := by
  have hw := runH_wpm F T.fp γ L e (QPMRFinal.pieces F T.fp γ) hPar hD (rowOf c) c.hist h.t
  have h1 := measurable_eref hw (lab h.z h.I)
  have h2 := measurable_eref hw (lab h.z' h.I)
  have : (fun x : crd (QuC e) → ℝ => rowVal T F γ L (Qu e) c h (ofSample (QuC e) x)) =
      (fun y => Weak.eref (runH F T.fp γ L e (rowOf c) c.hist y h.t).Y.st
          (lab h.z h.I (runH F T.fp γ L e (rowOf c) c.hist y h.t).Y.st.plus) -
        Weak.eref (runH F T.fp γ L e (rowOf c) c.hist y h.t).Y.st
          (lab h.z' h.I (runH F T.fp γ L e (rowOf c) c.hist y h.t).Y.st.plus)) ∘ extB e := by
    funext x
    simp only [rowVal, Function.comp_apply, frun_ofSample T hϑ]
  rw [this]
  exact (h1.sub h2).comp (measurable_extB e)

/-- **MEASRUN-II, the domain `D_c`.** -/
theorem measurableSet_dom (hD : DBorel (F.D L)) (hPar : ParBorel T.fp) (hϑ : T.ϑ = T.fp.ϑ) :
    MeasurableSet {x : crd (QuC e) → ℝ | ofSample (QuC e) x ∈ Dom T F γ L (Qu e) c} := by
  have hg : MeasurableSet {y : coords e → ℝ | ∀ p ∈ c.piv,
      ((runH F T.fp γ L e (rowOf c) c.hist y (p.k + 1)).gt p.B).1 = 1} := by
    have : {y : coords e → ℝ | ∀ p ∈ c.piv,
        ((runH F T.fp γ L e (rowOf c) c.hist y (p.k + 1)).gt p.B).1 = 1} =
        ⋂ p ∈ c.piv, {y | ((runH F T.fp γ L e (rowOf c) c.hist y (p.k + 1)).gt p.B).1 = 1} := by
      ext y; simp
    rw [this]
    exact MeasurableSet.biInter (List.finite_toSet _).countable fun p _ =>
      measurableSet_gt (runH_wpm F T.fp γ L e (QPMRFinal.pieces F T.fp γ) hPar hD (rowOf c)
        c.hist (p.k + 1)) p.B
  have hU : MeasurableSet {x : crd (QuC e) → ℝ | ∀ z ∈ Qu e, BlockUnit (ofSample (QuC e) x) z} := by
    have : {x : crd (QuC e) → ℝ | ∀ z ∈ Qu e, BlockUnit (ofSample (QuC e) x) z} =
        ⋂ z ∈ Qu e, ({x | |(ofSample (QuC e) x).1 z| ≤ 1} ∩ {x | |(ofSample (QuC e) x).2.1 z| ≤ 1} ∩
          {x | |(ofSample (QuC e) x).2.2 z| ≤ 1}) := by
      ext x; simp [BlockUnit, field, transverse, bond, and_assoc]
    rw [this]
    exact MeasurableSet.biInter (Set.to_countable _) fun z _ =>
      ((measurableSet_le (measurable_ofSample_1 _ z).abs measurable_const).inter
        (measurableSet_le (measurable_ofSample_2 _ z).abs measurable_const)).inter
        (measurableSet_le (measurable_ofSample_3 _ z).abs measurable_const)
  have hM : MeasurableSet {x : crd (QuC e) → ℝ | ∀ z ∈ c.mask, z ∈ Qu e →
      (F.n γ).τ0 ≤ |transverse (ofSample (QuC e) x) z|} := by
    have : {x : crd (QuC e) → ℝ | ∀ z ∈ c.mask, z ∈ Qu e →
        (F.n γ).τ0 ≤ |transverse (ofSample (QuC e) x) z|} =
        ⋂ z ∈ c.mask, ({x | z ∈ Qu e} ᶜ ∪ {x | (F.n γ).τ0 ≤ |(ofSample (QuC e) x).2.1 z|}) := by
      ext x; simp [transverse, imp_iff_not_or]
    rw [this]
    exact MeasurableSet.biInter (Set.to_countable _) fun z _ =>
      (MeasurableSet.const _).compl.union
        (measurableSet_le measurable_const (measurable_ofSample_2 _ z).abs)
  have : {x : crd (QuC e) → ℝ | ofSample (QuC e) x ∈ Dom T F γ L (Qu e) c} =
      ({x : crd (QuC e) → ℝ | ∀ z ∈ Qu e, BlockUnit (ofSample (QuC e) x) z} ∩
        {x : crd (QuC e) → ℝ | ∀ z ∈ c.mask, z ∈ Qu e →
          (F.n γ).τ0 ≤ |transverse (ofSample (QuC e) x) z|}) ∩
        extB e ⁻¹' {y : coords e → ℝ | ∀ p ∈ c.piv,
          ((runH F T.fp γ L e (rowOf c) c.hist y (p.k + 1)).gt p.B).1 = 1} := by
    ext x
    simp only [Dom, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      ← frun_ofSample T hϑ, and_assoc]
  rw [this]
  exact (hU.inter hM).inter (measurable_extB e hg)

/-- **MEASRUN-II** (the target of the brief): `D_c` is Borel and every kept-row function is Borel
in the local input on `crd (QuC e)`, for every class `c`, every `γ`, `L`, key `e`, at every family
with a Borel rule and every `T` with Borel `ψ, ϑ` of `T.fp` and `T.ϑ = T.fp.ϑ`. -/
theorem meas_dom_row (hD : ∀ L, DBorel (F.D L)) (hPar : ParBorel T.fp) (hϑ : T.ϑ = T.fp.ϑ) :
    MeasurableSet {x : crd (QuC e) → ℝ | ofSample (QuC e) x ∈ Dom T F γ L (Qu e) c} ∧
    ∀ h : KRow, Measurable fun x : crd (QuC e) → ℝ =>
      rowVal T F γ L (Qu e) c h (ofSample (QuC e) x) :=
  ⟨measurableSet_dom T F γ L e c (hD L) hPar hϑ, measurable_rowVal T F γ L e c (hD L) hPar hϑ⟩

/-- **The two measurability conjuncts of `KeptRowsDR`**, for every certificate data `d`
(neither `dom` nor `row` reads `d`). -/
theorem keptRowsDR_meas_gen (hD : ∀ L, DBorel (F.D L)) (hPar : ParBorel T.fp)
    (hϑ : T.ϑ = T.fp.ϑ) (n : ℕ) (d : CertData (QuC e) c.rows.length) :
    MeasurableSet (toCert T F γ L (QuC e) (Qu e) c n d).dom ∧
    ∀ i, Measurable ((toCert T F γ L (QuC e) (Qu e) c n d).row i) :=
  ⟨(meas_dom_row T F γ L e c hD hPar hϑ).1,
    fun i => (meas_dom_row T F γ L e c hD hPar hϑ).2 (c.rows.get i)⟩

end Main

/-! ## §5 At FIN3 -/

/-- At every parameter record `q` with `ParBorel q.par1`. -/
theorem keptRowsDR_meas_q (P : DisorderLaw) (q : QXFinal3.Par) (hPar : ParBorel q.par1) (γ : ℝ)
    (L : ℕ) (e : CD.Key) (c : T2Class) (n : ℕ) (d : CertData (QuC e) c.rows.length) :
    MeasurableSet (toCert (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ L (QuC e) (Qu e) c n d).dom ∧
    ∀ i, Measurable ((toCert (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ L (QuC e) (Qu e) c n d).row i) :=
  keptRowsDR_meas_gen _ _ γ L e c (dBorel_F3 P q) hPar rfl n d

/-- **The corollary at `qStar`**: no hypothesis at all (not even `γ` in range). -/
theorem keptRowsDR_meas (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) (n : ℕ)
    (d : CertData (QuC e) c.rows.length) :
    MeasurableSet (toCert (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ L (QuC e)
      (Qu e) c n d).dom ∧
    ∀ i, Measurable ((toCert (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ L (QuC e)
      (Qu e) c n d).row i) :=
  keptRowsDR_meas_q P QUConst.qStar QPMRStar.parBorel_qStar γ L e c n d

end QPMR2

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPMR2
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem keptRowsDR_meas_qg (P : DisorderLaw) (q : QXFinal3.Par) (hPar : ParBorel q.par1) (γ : ℝ)
    (L : ℕ) (e : CD.Key) (c : T2Class) (n : ℕ) (d : CertData (QuC e) c.rows.length) :
    MeasurableSet (toCert (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ L (QuC e) (Qu e) c n d).dom ∧
    ∀ i, Measurable ((toCert (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ L (QuC e) (Qu e) c n d).row i) :=
  keptRowsDR_meas_gen _ _ γ L e c (dBorel_F3g (Crec := Crec) P q) hPar rfl n d

theorem keptRowsDR_measg (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) (n : ℕ)
    (d : CertData (QuC e) c.rows.length) :
    MeasurableSet (toCert (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ L (QuC e)
      (Qu e) c n d).dom ∧
    ∀ i, Measurable ((toCert (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ L (QuC e)
      (Qu e) c n d).row i) :=
  (keptRowsDR_meas_qg (Crec := Crec)) P QUConst.qStar QPMRStar.parBorel_qStar γ L e c n d

end QPMR2
