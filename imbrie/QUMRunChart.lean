import imbrie.QUMRunBase
import imbrie.QPDFullMeas
import imbrie.QUGaugeBorel
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPRLT1
import imbrie.QPRLKey

/-!
# QUMRunChart · the piecewise-measurability invariant, the readouts, the clock induction (MRUN)

Round "upstream" (2026-12-07), worker MRUN. Log: `QU_MRUN_log.md`.

**The invariant.** A family `Y : Ω → WSt L` of states (a register and gate values included) over a
measurable space `Ω` has a **chart** (`Chart Y`) if there is ONE reference state `ref` and, for every
sample `x`, a skeleton isomorphism `iso x : GIso ref.Y (Y x).Y` (`QUMRunBase`) such that

* the register is constant (`(Y x).F = F`), the index types are countable on the reference
  (`cO`, `cP`), and
* every operator entry read through the isomorphism is entrywise measurable: the atoms
  `(Y x).atom ((iso x).ea j)`, the ordinary records `(iso x).eo i`, the pending records
  `(iso x).ep q`, the cell gates `(iso x).ec c`, and the gate values `(Y x).gt I`.

The family is **piecewise measurable** (`Pw (fun s => Nonempty (Chart (Y on s)))`) if `Ω` is
covered by countably many measurable sets on each of which it has a chart. (`GChart`: the same for a
family of states without register and gate values, e.g. the states after the weak pass.)

**The readouts** (proved here): on a chart, the birth matrix `birthOp` is entrywise measurable
(`GChart.emeas_birthOp`), hence the gap test `GapOK` is a Borel condition (`GChart.measurableSet_gap`);
the principal clause of the window (`IsPrin''` with a bound on `dL`) is Borel
(`Chart.measurableSet_prin`). Through `Pw`, these give the two fields of
`QPDFullMeas.RunMeasT` (`runMeasT_of`) once the start and one clock preserve the invariant
(`StartHyp`, `ClockHyp`: the induction over the clock is `pw_run`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUMRun

open MBL ImbrieModel PX PX.PW PX.RS QUGaugeBorel QPRun QPT1Def QPRLT1 QPRLK

variable {L : ℕ}

/-! ## The readers of a state along a skeleton isomorphism -/

section Readers
variable {Y Y' : GState L} (σ : GIso Y Y')

theorem exists_cell_inter_iff (P : Partition L) (b : Finset (Fin P.n)) (S : Finset (Fin L)) :
    (∃ c ∈ b, (P.cell c ∩ S).Nonempty) ↔ (P.phys b ∩ S).Nonempty := by
  unfold Partition.phys
  rw [Finset.biUnion_inter, Finset.biUnion_nonempty]

/-- The assignment test of an atom to a candidate, read on the erased kind and the physical
booking. -/
def asgS (k : KindS L) (S : Finset (Fin L)) (B : PP.Iv) : Prop :=
  match k with
  | .table K => (K ∩ clip L B).Nonempty
  | _ => (S ∩ clip L B).Nonempty

theorem asgAtom_iff (Z : GState L) (B : PP.Iv) (j : Z.st.aIdx) :
    AsgAtom Z B j ↔ asgS (kindS (Z.st.atom j).kind) (Z.st.part.phys (Z.st.atom j).book) B := by
  unfold AsgAtom
  cases (Z.st.atom j).kind <;> simp only [kindS, asgS, exists_cell_inter_iff]

theorem asgAtom_iso (B : PP.Iv) (j : Y.st.aIdx) : AsgAtom Y' B (σ.ea j) ↔ AsgAtom Y B j := by
  rw [asgAtom_iff, asgAtom_iff, σ.akind, σ.abook, phys_mapB]

theorem asgPend_iso (P : PX.Params) (C : PP.Iv) (q : Y.st.pend.idx) :
    AsgPend P Y' C (σ.ep q) ↔ AsgPend P Y C q := by
  unfold AsgPend GState.ori
  rw [σ.pgrade, σ.hk, σ.plive, σ.pI]

/-- **The birth matrix read through a skeleton isomorphism.** -/
theorem birthOp_iso (P : PX.Params) (C B : PP.Iv) :
    birthOp P Y' C B = (∑ j ∈ univ.filter (fun j => AsgAtom Y B j), (Y'.st.atom (σ.ea j)).op) +
      ∑' q, if AsgPend P Y C q then (Y'.st.pend.entry (σ.ep q)).op else 0 := by
  unfold birthOp
  congr 1
  · rw [Finset.sum_filter, Finset.sum_filter, ← σ.ea.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [asgAtom_iso]
  · rw [← σ.ep.tsum_eq]
    refine tsum_congr fun q => ?_
    rw [asgPend_iso]

theorem near_iso (i : Y.st.ord.idx) :
    PN.near Y'.st (σ.eo i) = (PN.near Y.st i).map σ.ea.toEmbedding := by
  ext j'
  obtain ⟨j, rfl⟩ := σ.ea.surjective j'
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  simp only [PN.near, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [σ.abook, σ.obook, ← mapB_inter, nonempty_mapB]

/-- **The near energy read through a skeleton isomorphism.** -/
theorem enear_iso (i : Y.st.ord.idx) (u : Config L) :
    PN.enear Y'.st (σ.eo i) u = ∑ j ∈ PN.near Y.st i, ((Y'.st.atom (σ.ea j)).op u u).re := by
  unfold PN.enear
  rw [near_iso, Finset.sum_map]
  rfl

theorem selSet_mem_iso {P P' : PX.Params} (ha : P'.a = P.a) (i : Y.st.ord.idx) :
    σ.eo i ∈ Weak.selSet P' Y'.st ↔ i ∈ Weak.selSet P Y.st := by
  simp only [Weak.selSet, Set.mem_ofPred_eq, σ.ograde, σ.hk, Params.b, ha]

theorem selSet_iso {P P' : PX.Params} (ha : P'.a = P.a) :
    Weak.selSet P' Y'.st = σ.eo '' Weak.selSet P Y.st := by
  ext i'
  obtain ⟨i, rfl⟩ := σ.eo.surjective i'
  rw [selSet_mem_iso σ ha, σ.eo.injective.mem_set_image]

/-- **Selection read through a skeleton isomorphism.** -/
theorem mem_sel_iso {P P' : PX.Params} (ha : P'.a = P.a) (i : Y.st.ord.idx) :
    σ.eo i ∈ Weak.sel P' Y'.st ↔ i ∈ Weak.sel P Y.st := by
  have hs := selSet_iso σ ha
  unfold Weak.sel
  by_cases hf : (Weak.selSet P Y.st).Finite
  · have hf' : (Weak.selSet P' Y'.st).Finite := by rw [hs]; exact hf.image _
    simp only [hf, hf', ↓reduceDIte, Set.Finite.mem_toFinset]
    exact selSet_mem_iso σ ha i
  · have hf' : ¬ (Weak.selSet P' Y'.st).Finite := by
      rw [hs]; exact fun h => hf (Set.Finite.of_finite_image h σ.eo.injective.injOn)
    simp only [hf, hf', ↓reduceDIte, Finset.notMem_empty]

theorem bookZ_iso (i : Y.st.ord.idx) : bookZ Y'.st (σ.eo i) = bookZ Y.st i := by
  unfold bookZ
  rw [σ.obook, phys_mapB]

theorem boxG_iso (bp : PX.RP.BoxPar) {P P' : PX.Params} (ha : P'.a = P.a) (o : ℤ) (R : PP.Reg)
    (i : Y.st.ord.idx) : PX.RP.boxG bp P' o R Y'.st (σ.eo i) = PX.RP.boxG bp P o R Y.st i := by
  unfold PX.RP.boxG PX.RP.ctxG PX.RP.reach
  rw [σ.obook, phys_mapB, σ.hk, ha]

/-- **The principal clause read through a skeleton isomorphism** (any two samples). -/
theorem isPrin''_iso (F : RuleFam) (γ : ℝ) (ω ω' : Disorder) (e : CD.Key) (n : ℕ) (Fr : PP.Reg)
    (B : Finset ℤ) (i : Y.st.ord.idx) :
    IsPrin'' F γ ω' e n Y'.st Fr B (σ.eo i) ↔ IsPrin'' F γ ω e n Y.st Fr B i := by
  unfold IsPrin'' IsPrin
  have ha : (F.Pr γ ω').a = (F.Pr γ ω).a := rfl
  rw [mem_sel_iso σ ha, σ.ograde, boxG_iso σ F.bp ha, bookZ_iso]

end Readers

/-! ## Charts -/

/-- **A chart of a family of states** (no register): one reference state, a skeleton isomorphism
from it to every member, countable index types on the reference, and every operator entry
entrywise measurable through the isomorphisms. -/
structure GChart {Ω : Type} [MeasurableSpace Ω] (Z : Ω → GState L) where
  ref : GState L
  iso : ∀ x, GIso ref (Z x)
  cO : Countable ref.st.ord.idx
  cP : Countable ref.st.pend.idx
  atom : ∀ j, EMeas fun x => ((Z x).st.atom ((iso x).ea j)).op
  ord : ∀ i, EMeas fun x => ((Z x).st.ord.entry ((iso x).eo i)).op
  pend : ∀ q, EMeas fun x => ((Z x).st.pend.entry ((iso x).ep q)).op
  gate : ∀ c, EMeas fun x => (((Z x).st.gate ((iso x).ec c)) : Op L)

/-- **A chart of a family of states of the completed run** (register and gate values included):
a chart of the states, a constant register, measurable gate values. -/
structure Chart {Ω : Type} [MeasurableSpace Ω] (Y : Ω → I1WRun.WSt L) extends
    GChart fun x => (Y x).Y where
  F : PP.Reg
  hF : ∀ x, (Y x).F = F
  gt : ∀ I, Measurable fun x => (Y x).gt I

/-- A chart pulled back along a measurable map. -/
def GChart.comp {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {Z : Ω → GState L}
    (ch : GChart Z) (f : Ω' → Ω) (hf : Measurable f) : GChart fun x => Z (f x) where
  ref := ch.ref
  iso := fun x => ch.iso (f x)
  cO := ch.cO
  cP := ch.cP
  atom := fun j u v => (ch.atom j u v).comp hf
  ord := fun i u v => (ch.ord i u v).comp hf
  pend := fun q u v => (ch.pend q u v).comp hf
  gate := fun c u v => (ch.gate c u v).comp hf

def Chart.comp {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {Y : Ω → I1WRun.WSt L}
    (ch : Chart Y) (f : Ω' → Ω) (hf : Measurable f) : Chart fun x => Y (f x) :=
  { ch.toGChart.comp f hf with
    F := ch.F
    hF := fun x => ch.hF (f x)
    gt := fun I => (ch.gt I).comp hf }

/-! ## Piecewise properties -/

/-- `Ω` is covered by countably many measurable sets on each of which `C` holds. -/
def Pw {Ω : Type} [MeasurableSpace Ω] (C : Set Ω → Prop) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (E : ι → Set Ω), (∀ i, MeasurableSet (E i)) ∧
    (∀ x, ∃ i, x ∈ E i) ∧ ∀ i, C (E i)

theorem Pw.mono {Ω : Type} [MeasurableSpace Ω] {C C' : Set Ω → Prop} (h : Pw C)
    (hC : ∀ s, MeasurableSet s → C s → C' s) : Pw C' := by
  obtain ⟨ι, hι, E, hE, hcov, hc⟩ := h
  exact ⟨ι, hι, E, hE, hcov, fun i => hC _ (hE i) (hc i)⟩

/-- A set that is Borel inside every piece is Borel. -/
theorem Pw.measurableSet {Ω : Type} [MeasurableSpace Ω] {C : Set Ω → Prop} (h : Pw C)
    {T : Set Ω} (hT : ∀ s, MeasurableSet s → C s → MeasurableSet {x : s | x.1 ∈ T}) :
    MeasurableSet T := by
  obtain ⟨ι, hι, E, hE, hcov, hc⟩ := h
  have e : T = ⋃ i, Subtype.val '' {x : E i | x.1 ∈ T} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists,
      exists_and_right, exists_eq_right]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := hcov x
      exact ⟨i, hi, hx⟩
    · rintro ⟨i, -, hx⟩
      exact hx
  rw [e]
  exact MeasurableSet.iUnion fun i => (hE i).subtype_image (hT _ (hE i) (hc i))

/-- **Refinement**: pieces of pieces. -/
theorem Pw.bind {Ω : Type} [MeasurableSpace Ω] {C C' : Set Ω → Prop} (h : Pw C)
    (hstep : ∀ s, MeasurableSet s → C s → Pw fun t : Set s => C' (Subtype.val '' t)) : Pw C' := by
  obtain ⟨ι, hι, E, hE, hcov, hc⟩ := h
  have hs := fun i => hstep (E i) (hE i) (hc i)
  choose κ hκ D hD hDcov hDc using hs
  refine ⟨Σ i, κ i, inferInstance, fun p => Subtype.val '' D p.1 p.2, fun p => ?_, fun x => ?_,
    fun p => hDc p.1 p.2⟩
  · exact (hE p.1).subtype_image (hD p.1 p.2)
  · obtain ⟨i, hi⟩ := hcov x
    obtain ⟨k, hk⟩ := hDcov i ⟨x, hi⟩
    exact ⟨⟨i, k⟩, ⟨x, hi⟩, hk, rfl⟩

/-- The point of the image-subtype in the nested subtype. -/
def imgPt {Ω : Type} {s : Set Ω} {t : Set s} (x : Subtype.val '' t) : t :=
  ⟨⟨x.1, by obtain ⟨y, -, hy⟩ := x.2; rw [← hy]; exact y.2⟩, by
    obtain ⟨y, hyt, hy⟩ := x.2
    have : y = ⟨x.1, by rw [← hy]; exact y.2⟩ := Subtype.ext hy
    rw [← this]; exact hyt⟩

theorem measurable_imgPt {Ω : Type} [MeasurableSpace Ω] {s : Set Ω} {t : Set s} :
    Measurable (imgPt (s := s) (t := t)) :=
  (measurable_subtype_coe.subtype_mk).subtype_mk

/-- A chart on a nested piece is a chart on its image. -/
def Chart.img {Ω : Type} [MeasurableSpace Ω] {s : Set Ω} {t : Set s} {Y : Ω → I1WRun.WSt L}
    (ch : Chart fun y : t => Y y.1.1) : Chart fun x : Subtype.val '' t => Y x.1 :=
  ch.comp imgPt measurable_imgPt

def GChart.img {Ω : Type} [MeasurableSpace Ω] {s : Set Ω} {t : Set s} {Z : Ω → GState L}
    (ch : GChart fun y : t => Z y.1.1) : GChart fun x : Subtype.val '' t => Z x.1 :=
  ch.comp imgPt measurable_imgPt

/-! ## The readouts on a chart -/

section ReadoutsOnChart
variable {Ω : Type} [MeasurableSpace Ω]

/-- **The birth matrix is entrywise measurable on a chart.** -/
theorem GChart.emeas_birthOp {Z : Ω → GState L} (ch : GChart Z) (P : PX.Params) (C B : PP.Iv) :
    EMeas fun x => birthOp P (Z x) C B := by
  have := ch.cP
  refine emeas_of_eq ((emeas_finsetSum (univ.filter fun j => AsgAtom ch.ref B j)
    fun j _ => ch.atom j).add (emeas_tsum fun q => ?_)) (fun x => (birthOp_iso (ch.iso x) P C B).symm)
  by_cases hq : AsgPend P ch.ref C q
  · simp only [hq, ↓reduceIte]
    exact ch.pend q
  · simp only [hq, ↓reduceIte]
    exact emeas_const 0

theorem measurable_rad {ω : Ω → Disorder} (hω : DMeas ω) (Q : Birth.Geometry.Ival) :
    Measurable fun x => PX.RP.rad (ω x) Q := by
  unfold PX.RP.rad Birth.Records.radius
  refine Measurable.sqrt (Measurable.add ?_ ?_)
  · exact Finset.measurable_sum _ fun z _ =>
      ((hω z).1.pow_const 2).add ((hω z).2.1.pow_const 2)
  · exact Finset.measurable_sum _ fun z _ => (hω z).2.2.pow_const 2

/-- **The gap test of a birth is a Borel condition on a chart.** -/
theorem GChart.measurableSet_gap {Z : Ω → GState L} (ch : GChart Z) (F : RuleFam)
    (par' : I1FRun.Params) (γ : ℝ) {ω : Ω → Disorder} (hω : DMeas ω)
    (q : PP.Iv × PP.Iv × PP.Iv) :
    MeasurableSet {x | I1WAgree.GapOK (WT F par' γ (ω x)) (ω x) 0 (Z x) q} := by
  have hk : ∀ x, (Z x).st.k = ch.ref.st.k := fun x => (ch.iso x).hk
  have hg : Measurable fun x => I1WRun.gB (WT F par' γ (ω x)) (ω x) 0 L ch.ref.st.k q.2.2 := by
    have e : (fun x => I1WRun.gB (WT F par' γ (ω x)) (ω x) 0 L ch.ref.st.k q.2.2) = fun x =>
        PX.RP.rad (ω x) (I1WRun.boxS F.bp (F.P γ) 0 L ch.ref.st.k q.2.2) *
          (F.P γ).ε ^ (F.bp.κB * (F.P γ).a ch.ref.st.k) / 2 := rfl
    rw [e]
    exact ((measurable_rad hω _).mul measurable_const).div_const _
  have hK : EMeas fun x => birthOp (WT F par' γ (ω x)).P (Z x) q.1 q.2.1 :=
    ch.emeas_birthOp (F.P γ) q.1 q.2.1
  have e : {x | I1WAgree.GapOK (WT F par' γ (ω x)) (ω x) 0 (Z x) q} =
      {x | 0 < I1WRun.gB (WT F par' γ (ω x)) (ω x) 0 L ch.ref.st.k q.2.2 ∧ ∀ y a a', a ≠ a' →
        2 * I1WRun.gB (WT F par' γ (ω x)) (ω x) 0 L ch.ref.st.k q.2.2 ≤
          |I1WRun.lam (birthOp (WT F par' γ (ω x)).P (Z x) q.1 q.2.1) (clip L q.2.1)
              (clip L q.2.2) y a -
            I1WRun.lam (birthOp (WT F par' γ (ω x)).P (Z x) q.1 q.2.1) (clip L q.2.1)
              (clip L q.2.2) y a'|} := by
    ext x
    simp only [Set.mem_ofPred_eq, I1WAgree.GapOK, hk x]
  rw [e]
  exact QUGaugeMeas.measurableSet_gap hK hg _ _

/-- **The principal clause of the window is a Borel condition on a chart.** -/
theorem Chart.measurableSet_prin {Y : Ω → I1WRun.WSt L} (ch : Chart Y) (F : RuleFam) (γ : ℝ)
    (ω : Ω → Disorder) (e : CD.Key) (n : ℕ) (B : Finset ℤ) (u v : Config L) (t : ℝ) :
    MeasurableSet {x | ∃ i, IsPrin'' F γ (ω x) e n (Y x).Y.st (Y x).F B i ∧
      |PN.enear (Y x).Y.st i u - PN.enear (Y x).Y.st i v| ≤ t} := by
  have := ch.cO
  have e1 : {x | ∃ i, IsPrin'' F γ (ω x) e n (Y x).Y.st (Y x).F B i ∧
      |PN.enear (Y x).Y.st i u - PN.enear (Y x).Y.st i v| ≤ t} =
      ⋃ i : ch.ref.st.ord.idx, {x | IsPrin'' F γ (ω x) e n ch.ref.st ch.F B i ∧
        |(∑ j ∈ PN.near ch.ref.st i, (((Y x).Y.st.atom ((ch.iso x).ea j)).op u u).re) -
          ∑ j ∈ PN.near ch.ref.st i, (((Y x).Y.st.atom ((ch.iso x).ea j)).op v v).re| ≤ t} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨i', hi', hv⟩
      obtain ⟨i, rfl⟩ := ((ch.iso x).eo).surjective i'
      refine ⟨i, ?_, ?_⟩
      · rw [ch.hF x] at hi'
        exact (isPrin''_iso (ch.iso x) F γ (ω x) (ω x) e n ch.F B i).1 hi'
      · rwa [enear_iso, enear_iso] at hv
    · rintro ⟨i, hi, hv⟩
      refine ⟨(ch.iso x).eo i, ?_, ?_⟩
      · rw [ch.hF x]
        exact (isPrin''_iso (ch.iso x) F γ (ω x) (ω x) e n ch.F B i).2 hi
      · rwa [enear_iso, enear_iso]
  rw [e1]
  refine MeasurableSet.iUnion fun i => ?_
  by_cases hp : ∀ x, IsPrin'' F γ (ω x) e n ch.ref.st ch.F B i
  · have hm : Measurable fun x =>
        |(∑ j ∈ PN.near ch.ref.st i, (((Y x).Y.st.atom ((ch.iso x).ea j)).op u u).re) -
          ∑ j ∈ PN.near ch.ref.st i, (((Y x).Y.st.atom ((ch.iso x).ea j)).op v v).re| :=
      ((Finset.measurable_sum _ fun j _ => Complex.measurable_re.comp (ch.atom j u u)).sub
        (Finset.measurable_sum _ fun j _ => Complex.measurable_re.comp (ch.atom j v v))).abs
    have e2 : {x | IsPrin'' F γ (ω x) e n ch.ref.st ch.F B i ∧
        |(∑ j ∈ PN.near ch.ref.st i, (((Y x).Y.st.atom ((ch.iso x).ea j)).op u u).re) -
          ∑ j ∈ PN.near ch.ref.st i, (((Y x).Y.st.atom ((ch.iso x).ea j)).op v v).re| ≤ t} =
        {x | |(∑ j ∈ PN.near ch.ref.st i, (((Y x).Y.st.atom ((ch.iso x).ea j)).op u u).re) -
          ∑ j ∈ PN.near ch.ref.st i, (((Y x).Y.st.atom ((ch.iso x).ea j)).op v v).re| ≤ t} := by
      ext x
      simp only [Set.mem_ofPred_eq, hp x, true_and]
    rw [e2]
    exact measurableSet_le hm measurable_const
  · -- the clause does not read the sample (`IsPrin''` reads only `(F.Pr γ ω).a = (F.P γ).a`)
    have hp' : ∀ x, ¬ IsPrin'' F γ (ω x) e n ch.ref.st ch.F B i := by
      intro x hx
      apply hp
      intro x'
      exact hx
    have e2 : {x | IsPrin'' F γ (ω x) e n ch.ref.st ch.F B i ∧
        |(∑ j ∈ PN.near ch.ref.st i, (((Y x).Y.st.atom ((ch.iso x).ea j)).op u u).re) -
          ∑ j ∈ PN.near ch.ref.st i, (((Y x).Y.st.atom ((ch.iso x).ea j)).op v v).re| ≤ t} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, hp' x, false_and, Set.mem_empty_iff_false]
    rw [e2]
    exact MeasurableSet.empty

end ReadoutsOnChart

/-! ## The clock induction -/

/-- **The start is piecewise measurable** (the canonical start `fstartY` at the mask `μ`, with the
empty formal register; for every measurable family of samples). -/
def StartHyp (F : RuleFam) (γ : ℝ) (L : ℕ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (ω : Ω → Disorder), DMeas ω → ∀ μ : ℤ → Bool,
    Pw fun s : Set Ω => Nonempty (Chart fun x : s =>
      I1WRun.wStart (FC.fstartY (F.Pr γ (ω x)) (F.n γ) μ (ω x) 0 L (F.plus L)) I1Geom.reg0)

/-- **One clock preserves piecewise measurability**: from a chart of the states, the states after the
completed weak pass and after the clock have charts on the pieces of a countable measurable cover. -/
def ClockHyp (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (ω : Ω → Disorder), DMeas ω →
    ∀ (bs : List (PP.Iv × PP.Iv × PP.Iv)) (Y : Ω → I1WRun.WSt L), Chart Y →
      Pw fun s : Set Ω =>
        Nonempty (GChart fun x : s => FC.wPassC par' (WT F par' γ (ω x.1)) (Y x.1)) ∧
        Nonempty (Chart fun x : s => FC.wStepC par' (WT F par' γ (ω x.1)) (F.D L) (ω x.1) 0 bs
          (Y x.1))

section Run
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **The clock induction**: under `StartHyp` and `ClockHyp`, at every clock the run and the state
after its completed pass are piecewise measurable. -/
theorem pw_run (hS : StartHyp F γ L) (hC : ClockHyp F par' γ L) {Ω : Type} [MeasurableSpace Ω]
    {ω : Ω → Disorder} (hω : DMeas ω) (μ : ℤ → Bool) (H : I1Hist.Hist) :
    ∀ j, Pw (fun s : Set Ω => Nonempty (Chart fun x : s => runT F par' γ L (ω x.1) μ H j)) ∧
      Pw (fun s : Set Ω => Nonempty (GChart fun x : s =>
        FC.wPassC par' (WT F par' γ (ω x.1)) (runT F par' γ L (ω x.1) μ H j))) := by
  -- the run, clock by clock
  have hrun : ∀ j, Pw (fun s : Set Ω => Nonempty (Chart fun x : s =>
      runT F par' γ L (ω x.1) μ H j)) := by
    intro j
    induction j with
    | zero => exact hS ω hω μ
    | succ j ih =>
      refine ih.bind fun s hs hc => ?_
      obtain ⟨ch⟩ := hc
      have h := hC (fun x : s => ω x.1) (hω.comp measurable_subtype_coe) (I1OpRun.birthsAt H j)
        (fun x : s => runT F par' γ L (ω x.1) μ H j) ch
      refine h.mono fun t _ ht => ?_
      obtain ⟨-, ⟨ch'⟩⟩ := ht
      exact ⟨Chart.img (Y := fun x => runT F par' γ L (ω x) μ H (j + 1)) ch'⟩
  refine fun j => ⟨hrun j, (hrun j).bind fun s hs hc => ?_⟩
  obtain ⟨ch⟩ := hc
  have h := hC (fun x : s => ω x.1) (hω.comp measurable_subtype_coe) (I1OpRun.birthsAt H j)
    (fun x : s => runT F par' γ L (ω x.1) μ H j) ch
  refine h.mono fun t _ ht => ?_
  obtain ⟨⟨ch'⟩, -⟩ := ht
  exact ⟨GChart.img (Z := fun x => FC.wPassC par' (WT F par' γ (ω x)) (runT F par' γ L (ω x) μ H j))
    ch'⟩

/-- **`RunMeasT` from the start and one clock** (every family). -/
theorem runMeasT_of (hS : ∀ L, StartHyp F γ L) (hC : ∀ L, ClockHyp F par' γ L) :
    QPDFullMeas.RunMeasT F par' γ := by
  refine ⟨fun L e r => ?_, fun L e n r t => ?_⟩
  · -- the birth tests
    have hω := dmeas_ofBox e
    have hP := fun j => (pw_run (hS L) (hC L) hω (maskL e r) (decH r.1) j).2
    have e1 : QPMeasRun.testsSet F par' γ L e r = ⋂ j, ⋂ q ∈ I1OpRun.birthsAt (decH r.1) j,
        {x | (I1WRun.boxS F.bp (F.Pr γ (ofBox e x)) 0 L
          (FC.wPassC par' (WT F par' γ (ofBox e x))
            (runT F par' γ L (ofBox e x) (maskL e r) (decH r.1) j)).st.k q.2.2).sites ⊆ resBox e →
          I1WAgree.GapOK (WT F par' γ (ofBox e x)) (ofBox e x) 0
            (FC.wPassC par' (WT F par' γ (ofBox e x))
              (runT F par' γ L (ofBox e x) (maskL e r) (decH r.1) j)) q} := by
      ext x
      simp only [QPMeasRun.testsSet, BirthTestsIn, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [e1]
    refine MeasurableSet.iInter fun j => MeasurableSet.biInter (List.finite_toSet _).countable
      fun q _ => ?_
    refine (hP j).measurableSet fun s hs hc => ?_
    obtain ⟨ch⟩ := hc
    have hk : ∀ x : s, (FC.wPassC par' (WT F par' γ (ofBox e x.1))
        (runT F par' γ L (ofBox e x.1) (maskL e r) (decH r.1) j)).st.k = ch.ref.st.k :=
      fun x => (ch.iso x).hk
    have hg := ch.measurableSet_gap F par' γ ((dmeas_ofBox e).comp measurable_subtype_coe) q
    by_cases hb : (I1WRun.boxS F.bp (F.P γ) 0 L ch.ref.st.k q.2.2).sites ⊆ resBox e
    · have e2 : {x : s | x.1 ∈ {x | (I1WRun.boxS F.bp (F.Pr γ (ofBox e x)) 0 L
          (FC.wPassC par' (WT F par' γ (ofBox e x))
            (runT F par' γ L (ofBox e x) (maskL e r) (decH r.1) j)).st.k q.2.2).sites ⊆ resBox e →
          I1WAgree.GapOK (WT F par' γ (ofBox e x)) (ofBox e x) 0
            (FC.wPassC par' (WT F par' γ (ofBox e x))
              (runT F par' γ L (ofBox e x) (maskL e r) (decH r.1) j)) q}} =
          {x : s | I1WAgree.GapOK (WT F par' γ (ofBox e x.1)) (ofBox e x.1) 0
            (FC.wPassC par' (WT F par' γ (ofBox e x.1))
              (runT F par' γ L (ofBox e x.1) (maskL e r) (decH r.1) j)) q} := by
        ext x
        simp only [Set.mem_ofPred_eq, hk x]
        exact ⟨fun h => h hb, fun h _ => h⟩
      rw [e2]
      exact hg
    · have e2 : {x : s | x.1 ∈ {x | (I1WRun.boxS F.bp (F.Pr γ (ofBox e x)) 0 L
          (FC.wPassC par' (WT F par' γ (ofBox e x))
            (runT F par' γ L (ofBox e x) (maskL e r) (decH r.1) j)).st.k q.2.2).sites ⊆ resBox e →
          I1WAgree.GapOK (WT F par' γ (ofBox e x)) (ofBox e x) 0
            (FC.wPassC par' (WT F par' γ (ofBox e x))
              (runT F par' γ L (ofBox e x) (maskL e r) (decH r.1) j)) q}} = Set.univ := by
        ext x
        simp only [Set.mem_ofPred_eq, hk x, Set.mem_univ, iff_true]
        exact fun h => absurd h hb
      rw [e2]
      exact MeasurableSet.univ
  · -- the principal clause
    have hω := dmeas_ofBox e
    have hR := (pw_run (hS L) (hC L) hω (maskL e r.1) (decH r.1.1) (QPT1Price.jOf F.par e)).1
    refine hR.measurableSet fun s hs hc => ?_
    obtain ⟨ch⟩ := hc
    exact ch.measurableSet_prin F γ (fun x : s => ofBox e x.1) e n r.2 (labL r.1.2.2.1)
      (labL r.1.2.2.2) t

end Run

end QUMRun
