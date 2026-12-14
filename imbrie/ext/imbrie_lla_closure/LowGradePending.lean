import imbrie.QFTyIFacts
import imbrie.I1OpStep
import imbrie.I1RLDefs
import imbrie.I1WRun
import imbrie.QPRLKey
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QRS4CInv
import imbrie.QUNvRun
import imbrie.QUO2aRun

/-! At a frozen Type I row the completed pass has only finitely many pending records
below the birth cutoff. The exact fibre of the assignment map includes zero operators. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS QPRun
open QPT1Price QPRLT1 QUO2aRun I1OpStep I1WRun
open QUNv QRS4C QPRLK I1RLDefs

namespace ImbrieClosure.LowGradePending

variable {L : ℕ}

/-- Transport per-grade finiteness through the roster equivalence after a provider pass.
This holds at every clock, for every provider and table mode, along each chronologically ordered history. -/
theorem pendGF_provider_pass {W : WPar} (D : Diag L) (par : I1FRun.Params) (R : Prov L)
    (cn : TabMode) (ω : Disorder) (o : ℤ) {Y0 : GState L} (F0 : PP.Reg) {H : I1Hist.Hist}
    (hk : Y0.st.k = 1) (hs : H.Pairwise (fun β β' => β.k ≤ β'.k))
    (hP : W.P.Valid) (hgf : I1QPass.PendGF Y0.st) (j : ℕ) :
    I1QPass.PendGF (FC.wPassC par W (wRunR par W R cn ω o Y0 F0 H j)).st := by
  obtain ⟨e⟩ := (QRS5Z.sameRoster_runR (par := par) (W := W) (D := D) (ω := ω)
    (o := o) (Y0 := Y0) (F0 := F0) (H := H) (R := R) (cn := cn) hk hs hP hgf j).2
  exact QULe.pendGF_of_rIso e (I1JIso.pendGF_gpassF hP _
    (I1JRun.pendGF_runF hP D _ Y0 _ H hgf j))

/-- Per-grade finiteness holds on the actual frozen left-hand run of S4,
at every input, before imposing any perturbative envelope inequality. -/
theorem pendGF_frozen {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}
    {C θ β : ℝ} {K : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ β K)
    (cn : TabMode) (p : Bix → unitaryGroup (Config L) ℂ) (x y : coords e → ℝ) (j : ℕ) :
    I1QPass.PendGF ((frzTwo F par' γ L e r cn p x y).zA j).st :=
  pendGF_provider_pass (F.D L) par' (frzProv p) cn (ofBox e x) 0 I1Geom.reg0
    rfl (decH_sorted r.1) (PX.SJ.withRq_valid F.bp (F.P γ) (ofBox e x) 0 hL.valid)
    (QULh.minv_start hL (ofBox e x) (maskL e r) (ofBox e x) 0 (F.plus L)).pendGF j

/-- The exact fibres of the chosen birth assignment, including pending terms
with zero operator and positive bookkeeping weight. -/
def fibre (T : TwoRun L) (j : ℕ) (τ : TIx L (T.bs j)) : Set (T.zA j).st.pend.idx :=
  {q | (stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).asgQ q = some τ}

theorem fibre_finite (T : TwoRun L) (j : ℕ) (hgf : I1QPass.PendGF (T.zA j).st)
    (τ : TIx L (T.bs j)) : (fibre T j τ).Finite := by
  apply (I1JIso.finite_le_of_pendGF hgf (T.W.P.b (T.zA j).st.k)).subset
  intro q hq
  change (if h : ∃ s : TIx L (T.bs j), AsgPend T.W.P (T.zA j) (tC s) q then
    some (Classical.choose h) else none) = some τ at hq
  split at hq
  · rename_i h
    obtain ⟨s, hs⟩ := h
    exact hs.1.le
  · contradiction

/-- The unique minimal pending stock for each birth. -/
def stock (T : TwoRun L) (j : ℕ) (hgf : I1QPass.PendGF (T.zA j).st)
    (τ : TIx L (T.bs j)) : Finset (T.zA j).st.pend.idx :=
  (fibre_finite T j hgf τ).toFinset

@[simp] theorem mem_stock (T : TwoRun L) (j : ℕ) (hgf : I1QPass.PendGF (T.zA j).st)
    (τ : TIx L (T.bs j)) (q : (T.zA j).st.pend.idx) :
    q ∈ stock T j hgf τ ↔ (stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).asgQ q = some τ :=
  Set.Finite.mem_toFinset _

/-- Two distinct births charge disjoint pending stocks at this clock. -/
theorem stock_disjoint (T : TwoRun L) (j : ℕ) (hgf : I1QPass.PendGF (T.zA j).st)
    {τ σ : TIx L (T.bs j)} (hne : τ ≠ σ) : Disjoint (stock T j hgf τ) (stock T j hgf σ) := by
  apply Finset.disjoint_left.mpr
  intro q hq hq'
  exact hne (Option.some.inj ((mem_stock _ _ _ _ _).mp hq |>.symm.trans ((mem_stock _ _ _ _ _).mp hq')))

/-- Total envelope of the atoms assigned to a birth. At table constant zero this
retains precisely the contributions of bare and positive atoms. -/
def atomLoad (T : TwoRun L) (W ε us Ct : ℝ) (ψ : Fin L → ℝ) (j : ℕ)
    (τ : (stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).tIdx) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => (stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).asgA i = some τ),
    QPS2.env W ε us (tW Ct ((T.zA j).st.atom i)) ((T.zA j).st.atom i).grade 0
      (sFloor ψ (aSupp (T.zA j) i))

/-- Total envelope charged by the chosen pending records. -/
def pendingLoad (T : TwoRun L) (W ε us : ℝ) (ψ : Fin L → ℝ) (j : ℕ) (Sq : Finset (T.zA j).st.pend.idx) : ℝ :=
  ∑ q ∈ Sq, QPS2.env W ε us ((T.zA j).st.pend.entry q).weight ((T.zA j).st.pend.entry q).grade 0
    (ψ ((T.zA j).st.pend.entry q).anchor)

/-- Envelope of the new table at its prescribed core and support. -/
def tableBudget (T : TwoRun L) (W ε us Ct : ℝ) (ψ : Fin L → ℝ) (j : ℕ) (τ : TIx L (T.bs j)) : ℝ :=
  let D := stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)
  QPS2.env W ε us (Ct * (D.tCore τ).card) 0 0 (sFloor ψ (D.part.phys {D.tCell τ} ∪ D.tCore τ))

/-- The S4 numerical inequality evaluated on an explicit family of pending stocks. -/
def budget {κ : Type} (T : TwoRun L) (W ε us Ct : ℝ) (S : Finset κ)
    (φ : κ → Fin L → ℝ) (j : ℕ) (Sq : TIx L (T.bs j) → Finset (T.zA j).st.pend.idx) : Prop :=
  ∀ τ, ∀ c ∈ S, atomLoad T W ε us Ct (φ c) j τ + pendingLoad T W ε us (φ c) j (Sq τ) ≤
    tableBudget T W ε us Ct (φ c) j τ

/-- With nonnegative envelopes, the exact assigned stock minimizes the left side of S4.
Thus the original existential assignment field is equivalent to one numerical inequality
per birth and test direction. -/
theorem asg_iff_budget {κ : Type} (T : TwoRun L) {W ε us Ct : ℝ} (hW : 0 ≤ W)
    (hε : 0 ≤ ε) (S : Finset κ) (φ : κ → Fin L → ℝ) (j : ℕ) (hgf : I1QPass.PendGF (T.zA j).st) :
    QFTyIFacts.AsgStmt T W ε us Ct S φ j ↔ budget T W ε us Ct S φ j (stock T j hgf) := by
  unfold budget atomLoad pendingLoad tableBudget
  constructor
  · rintro ⟨Sq, hsub, hb⟩ τ c hc
    apply le_trans _ (hb τ c hc)
    apply add_le_add le_rfl
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun q hq => hsub τ q ((mem_stock _ _ _ _ _).mp hq))
      (fun q _ _ => QPS2.env_nonneg hW hε _ _ _ _)
  · exact fun hb => ⟨_, fun τ q hq => (mem_stock _ _ _ _ _).mpr hq, hb⟩

private theorem env_atom_affine {n : ℕ} (d : PX.Atom L n) (W ε us Ct f : ℝ) (hCt : 0 ≤ Ct) :
    QPS2.env W ε us (tW Ct d) d.grade 0 f =
      QPS2.env W ε us (tW 0 d) d.grade 0 f + Ct *
        (QPS2.env W ε us (tW 1 d) d.grade 0 f - QPS2.env W ε us (tW 0 d) d.grade 0 f) := by
  cases hk : d.kind <;> simp [tW, hk, QPS2.env, abs_mul, abs_of_nonneg hCt]
  ring

theorem atomLoad_affine (T : TwoRun L) (W ε us Ct : ℝ) (hCt : 0 ≤ Ct) (ψ : Fin L → ℝ)
    (j : ℕ) (τ : TIx L (T.bs j)) :
    atomLoad T W ε us Ct ψ j τ = atomLoad T W ε us 0 ψ j τ +
      Ct * (atomLoad T W ε us 1 ψ j τ - atomLoad T W ε us 0 ψ j τ) := by
  unfold atomLoad
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => env_atom_affine _ _ _ _ _ _ hCt)

private theorem tableBudget_scale (T : TwoRun L) (W ε us Ct : ℝ) (hCt : 0 ≤ Ct) (ψ : Fin L → ℝ)
    (j : ℕ) (τ : TIx L (T.bs j)) :
    tableBudget T W ε us Ct ψ j τ = Ct * tableBudget T W ε us 1 ψ j τ := by
  simp [tableBudget, QPS2.env, abs_mul, abs_of_nonneg hCt]
  ring

/-- Budget per unit table constant left after paying inherited tables.
All supports and grades are read on this clock's actual pass. -/
def available (T : TwoRun L) (W ε us : ℝ) (ψ : Fin L → ℝ) (j : ℕ) (τ : TIx L (T.bs j)) : ℝ :=
  tableBudget T W ε us 1 ψ j τ - (atomLoad T W ε us 1 ψ j τ - atomLoad T W ε us 0 ψ j τ)

/-- The charge independent of the adjustable table constant. -/
def fixedCharge (T : TwoRun L) (W ε us : ℝ) (ψ : Fin L → ℝ) (j : ℕ) (hgf : I1QPass.PendGF (T.zA j).st)
    (τ : TIx L (T.bs j)) : ℝ :=
  atomLoad T W ε us 0 ψ j τ + pendingLoad T W ε us ψ j (stock T j hgf τ)

/-- The exact price on the assigned fibre is linear in the explicit table constant
once the inherited tables are moved to the new table's side of the inequality. -/
theorem asg_iff_capacity {κ : Type} (T : TwoRun L) {W ε us Ct : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hCt : 0 ≤ Ct) (S : Finset κ) (φ : κ → Fin L → ℝ) (j : ℕ) (hgf : I1QPass.PendGF (T.zA j).st) :
    QFTyIFacts.AsgStmt T W ε us Ct S φ j ↔
      ∀ τ, ∀ c ∈ S, fixedCharge T W ε us (φ c) j hgf τ ≤ Ct * available T W ε us (φ c) j τ := by
  rw [asg_iff_budget T hW hε S φ j hgf]
  unfold budget fixedCharge available
  constructor <;> intro h τ c hc <;> have hh := h τ c hc
  · rw [atomLoad_affine T W ε us Ct hCt (φ c) j τ, tableBudget_scale T W ε us Ct hCt (φ c) j τ] at hh
    linarith only [hh]
  · rw [atomLoad_affine T W ε us Ct hCt (φ c) j τ, tableBudget_scale T W ε us Ct hCt (φ c) j τ]
    linarith only [hh]

theorem fixedCharge_nonneg (T : TwoRun L) {W ε us : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (ψ : Fin L → ℝ) (j : ℕ) (hgf : I1QPass.PendGF (T.zA j).st) (τ : TIx L (T.bs j)) :
    0 ≤ fixedCharge T W ε us ψ j hgf τ := by
  unfold fixedCharge atomLoad pendingLoad
  apply add_nonneg <;> exact Finset.sum_nonneg (fun _ _ => QPS2.env_nonneg hW hε _ _ _ _)

/-- At one finite clock, a positive choice of the table constant exists exactly when
all inherited-table budgets fit and every exhausted budget has zero remaining charge.
The constructed constant is common to every birth and test at this clock. -/
theorem exists_constant_iff {κ : Type} (T : TwoRun L) {W ε us : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (S : Finset κ) (φ : κ → Fin L → ℝ) (j : ℕ) (hgf : I1QPass.PendGF (T.zA j).st) :
    (∃ Ct : ℝ, 0 < Ct ∧ QFTyIFacts.AsgStmt T W ε us Ct S φ j) ↔
      ∀ τ, ∀ c ∈ S, 0 ≤ available T W ε us (φ c) j τ ∧
        (available T W ε us (φ c) j τ = 0 → fixedCharge T W ε us (φ c) j hgf τ = 0) := by
  let A := fun τ c => available T W ε us (φ c) j τ
  let G := fun τ c => fixedCharge T W ε us (φ c) j hgf τ
  have hG : ∀ τ c, 0 ≤ G τ c := fun τ c => fixedCharge_nonneg T hW hε (φ c) j hgf τ
  constructor
  · rintro ⟨Ct, hCt, hh⟩ τ c hc
    have hpay : G τ c ≤ Ct * A τ c := (asg_iff_capacity T hW hε hCt.le S φ j hgf).mp hh τ c hc
    have hA : 0 ≤ A τ c := nonneg_of_mul_nonneg_right ((hG _ _).trans hpay) hCt
    refine ⟨hA, fun hz => ?_⟩
    change A τ c = 0 at hz
    rw [hz, mul_zero] at hpay
    exact hpay.antisymm (hG _ _)
  · intro h
    let R := fun τ c => |G τ c / A τ c|
    let B := ∑ τ : TIx L (T.bs j), ∑ c ∈ S, R τ c
    have hRn : ∀ τ c, 0 ≤ R τ c := fun _ _ => abs_nonneg _
    have hBn : 0 ≤ B := Finset.sum_nonneg (fun τ _ => Finset.sum_nonneg (fun c _ => hRn τ c))
    have hC : 0 < 1 + B := by linarith
    refine ⟨1 + B, hC, (asg_iff_capacity T hW hε hC.le S φ j hgf).mpr ?_⟩
    intro τ c hc
    change G τ c ≤ (1 + B) * A τ c
    obtain ⟨ha, hz⟩ := h τ c hc
    change 0 ≤ A τ c at ha
    change A τ c = 0 → G τ c = 0 at hz
    rcases ha.eq_or_lt with h0 | hp
    · rw [hz h0.symm, ← h0, mul_zero]
    · have hrow : R τ c ≤ ∑ d ∈ S, R τ d :=
        Finset.single_le_sum (fun d _ => hRn τ d) hc
      have hfull : (∑ d ∈ S, R τ d) ≤ B :=
        Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun d _ => hRn a d)) (Finset.mem_univ τ)
      apply (div_le_iff₀ hp).mp
      linarith only [(le_abs_self (G τ c / A τ c)).trans (hrow.trans hfull)]

/-- Core size contributed by one inherited table to the flat-profile charge. -/
def tableCard {n : ℕ} (d : PX.Atom L n) : ℕ :=
  match d.kind with
  | .table K _ => K.card
  | _ => 0

private theorem sFloor_zero (K : Finset (Fin L)) : sFloor (fun _ : Fin L => (0 : ℝ)) K = 0 := by
  unfold sFloor
  split
  · exact Finset.inf'_const _ _
  · rfl

private theorem flat_atom_difference {n : ℕ} (d : PX.Atom L n) (W ε us : ℝ) :
    QPS2.env W ε us (tW 1 d) d.grade 0 0 - QPS2.env W ε us (tW 0 d) d.grade 0 0 =
      W * (tableCard d : ℝ) := by
  cases hk : d.kind <;> simp [tW, tableCard, PX.Atom.grade, QPS2.env, hk]

/-- For the zero profile, the old and new table charges are exactly their core
cardinalities. Multiplicities are counted when two assigned table atoms have equal cores. -/
theorem available_flat (T : TwoRun L) (W ε us : ℝ) (j : ℕ)
    (τ : (stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).tIdx) :
    available T W ε us (fun _ => 0) j τ = W *
      (((clip L (tB τ)).card : ℝ) -
        ∑ i ∈ Finset.univ.filter (fun i =>
          (stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).asgA i = some τ),
          (tableCard ((T.zA j).st.atom i) : ℝ)) := by
  unfold available atomLoad tableBudget
  simp only [sFloor_zero, ← Finset.sum_sub_distrib, flat_atom_difference, ← Finset.mul_sum]
  change QPS2.env W ε us (1 * ((clip L (tB τ)).card : ℝ)) 0 0 0 - _ = _
  simp [QPS2.env, mul_sub]

/-- At a flat test a single assigned bare atom costs at least W, including when
its operator happens to vanish. This is the literal weight read by S4. -/
theorem bare_le_fixed_flat (T : TwoRun L) {W ε us : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (j : ℕ) (hgf : I1QPass.PendGF (T.zA j).st)
    (τ : (stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).tIdx)
    (i : (T.zA j).st.aIdx) {b : Fin L ⊕ Fin (L + 1)}
    (hb : ((T.zA j).st.atom i).kind = .bare b)
    (hi : (stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).asgA i = some τ) :
    W ≤ fixedCharge T W ε us (fun _ => 0) j hgf τ := by
  unfold fixedCharge
  apply le_add_of_le_of_nonneg _ (Finset.sum_nonneg fun _ _ => QPS2.env_nonneg hW hε _ _ _ _)
  unfold atomLoad
  calc
    W = QPS2.env W ε us (tW 0 ((T.zA j).st.atom i)) ((T.zA j).st.atom i).grade 0
        (sFloor (fun _ => 0) (aSupp (T.zA j) i)) := by
      simp [tW, PX.Atom.weight, PX.Atom.grade, hb, QPS2.env, sFloor_zero]
    _ ≤ _ := by
      apply Finset.single_le_sum (a := i)
      · exact fun _ _ => QPS2.env_nonneg hW hε _ _ _ _
      · let D := stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)
        exact (@Finset.mem_filter _ (fun a => D.asgA a = some τ)
          (fun a => (D.asgA a).instDecidableEq (some τ)) _ i).mpr ⟨Finset.mem_univ i, hi⟩

/-- If inherited tables exhaust the new core at a flat test, any additional positive
charge contradicts S4 for every nonnegative choice of Ct. -/
theorem not_asg_of_flat_tiling {κ : Type} (T : TwoRun L) {W ε us Ct : ℝ}
    (hW : 0 ≤ W) (hε : 0 ≤ ε) (hCt : 0 ≤ Ct) (S : Finset κ) (φ : κ → Fin L → ℝ)
    (j : ℕ) (hgf : I1QPass.PendGF (T.zA j).st)
    (τ : (stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).tIdx)
    {c : κ} (hc : c ∈ S) (hflat : φ c = fun _ => 0)
    (htile : ((clip L (tB τ)).card : ℝ) =
      ∑ i ∈ Finset.univ.filter (fun i =>
        (stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).asgA i = some τ),
        (tableCard ((T.zA j).st.atom i) : ℝ))
    (hpos : 0 < fixedCharge T W ε us (φ c) j hgf τ) :
    ¬ QFTyIFacts.AsgStmt T W ε us Ct S φ j := by
  intro hh
  have h := (asg_iff_capacity T hW hε hCt S φ j hgf).mp hh τ c hc
  have hz : available T W ε us (φ c) j τ = 0 := by
    rw [hflat, available_flat, htile, sub_self, mul_zero]
  rw [hz, mul_zero] at h
  exact hpos.not_ge h

/-- At an actual bounded-disorder F3g row all the structural fields of SStepFacts,
including existence of the exact finite pending stock, follow once its budget is paid. -/
theorem sStepFacts_F3g_of_budget {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw}
    {γ : ℝ} (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) {e : CD.Key} {n : ℕ} {r : RowKey''}
    {x y : coords e → ℝ}
    (hx : x ∈ Dr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    (hy : y ∈ Dr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    (cn : TabMode) (p : Bix → unitaryGroup (Config L) ℂ) {κ : Type} {W ε us Ct : ℝ}
    (hW : 0 ≤ W) (hε : 0 ≤ ε) (S : Finset κ) (φ : κ → Fin L → ℝ) (j : ℕ)
    (hb : budget (frzTwo (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 cn p x y)
      W ε us Ct S φ j (stock _ j (pendGF_frozen (QUDRFin.legal_F3g P QUConst.qStar hγ) cn p x y j))) :
    SStepFacts (frzTwo (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 cn p x y)
      W ε us Ct S φ j :=
  QFTyIFacts.sStepFacts_of_asg _ _ γ hx hy cn p W ε us Ct S φ j
    ((asg_iff_budget _ hW hε S φ j _).mpr hb)

end ImbrieClosure.LowGradePending
