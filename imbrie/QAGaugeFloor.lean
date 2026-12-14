import imbrie.QFEcFrz
import imbrie.QFGeoHA
import imbrie.QFInrRegDef

/-! # The geometric part of the birth entry estimate

Inside the assignment zone the support of each assigned atom and
the anchor of every record in the exact stock belong to the new table.
For the atom inclusion it suffices to have the local guard assignment.
The pending claim uses the full metadata assignment, including records
whose operators happen to vanish.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL Matrix PX PX.PW PX.RS

namespace QAGauge

section Generic
variable {L : ℕ}

theorem assigned_nonempty {Z : GState L} {B : PP.Iv} {j : Z.st.aIdx}
    (ha : AsgAtom Z B j) : (I1RLDefs.aSupp Z j).Nonempty := by
  unfold AsgAtom at ha
  cases h : (Z.st.atom j).kind <;> rw [h] at ha
  · obtain ⟨c,hc,s,hs⟩ := ha
    exact ⟨s,Finset.mem_union.2 (.inl (Z.st.part.cell_subset_phys hc (Finset.mem_inter.1 hs).1))⟩
  · obtain ⟨c,hc,s,hs⟩ := ha
    exact ⟨s,Finset.mem_union.2 (.inl (Z.st.part.cell_subset_phys hc (Finset.mem_inter.1 hs).1))⟩
  · obtain ⟨s,hs⟩ := ha
    refine ⟨s,Finset.mem_union.2 (.inr ?_)⟩
    rw [h,I1RLDefs.kindSupp]
    exact (Finset.mem_inter.1 hs).1

variable (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List QUO2aRun.Trip)
  (tr : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : I1OpStep.TIx L bs → Bool)

/-- One table's clauses of the engine's `FloorIn`. -/
def FloorAt (τ : I1OpStep.TIx L bs) : Prop :=
    (∀ j, (QUO2aRun.stepDataT P Z R' bs tr).asgA j = some τ →
      (I1RLDefs.aSupp Z j).Nonempty ∧
        I1RLDefs.aSupp Z j ⊆ I1RLDefs.aSupp (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn) (Sum.inr τ)) ∧
    ∀ q ∈ QFEcFrz.stockC P Z R' bs tr τ,
      I1RLDefs.pSupp Z q ⊆ I1RLDefs.aSupp (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn) (Sum.inr τ) ∧
        (Z.ori q).I.Nonempty ∧ (Z.st.pend.entry q).grade < P.b Z.st.k

theorem table_support (τ : I1OpStep.TIx L bs)
    (hcell : (I1OpStep.sPart L R').cell (I1OpStep.sCell R' bs τ) = clip L (I1VCompose.tS τ))
    (hBS : clip L (I1OpStep.tB τ) ⊆ clip L (I1VCompose.tS τ)) :
    I1RLDefs.aSupp (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn) (Sum.inr τ) =
      clip L (I1VCompose.tS τ) := by
  obtain ⟨hk,hb⟩ := QRS4C.out_inr_kind (P := P) (Z := Z) (R' := R') (tr := tr) cn τ
  unfold I1RLDefs.aSupp
  rw [hk,hb]
  change (I1OpStep.sPart L R').phys {I1OpStep.sCell R' bs τ} ∪ clip L (I1OpStep.tB τ) = _
  rw [Partition.phys,Finset.singleton_biUnion,hcell,Finset.union_eq_left.2 hBS]

theorem floorAt (τ : I1OpStep.TIx L bs)
    (hcell : (I1OpStep.sPart L R').cell (I1OpStep.sCell R' bs τ) = clip L (I1VCompose.tS τ))
    (ha : QULe.AsgInM P (clip L (I1VCompose.tS τ)) Z (I1OpStep.tC τ) (I1OpStep.tB τ)) :
    FloorAt P Z R' bs tr cn τ := by
  let g := QUO2aRun.stepDataT P Z R' bs tr
  have hsub : clip L (I1VCompose.tS τ) ⊆ I1RLDefs.aSupp (QUO2aRun.outR g cn) (Sum.inr τ) := by
    have hb : ((QUO2aRun.outR g cn).st.atom (Sum.inr τ)).book = {g.tCell τ} :=
      (QRS4C.out_inr_kind (P := P) (Z := Z) (R' := R') (tr := tr) cn τ).2
    unfold I1RLDefs.aSupp
    rw [hb,← hcell]
    exact Finset.Subset.trans ((I1OpStep.sPart L R').cell_subset_phys (Finset.mem_singleton_self (I1OpStep.sCell R' bs τ)))
      Finset.subset_union_left
  constructor
  · intro j hj
    have he := QUSv.asgA_some P (QPDFull.Dfull L) Z R' bs (τ := τ) (j := j) hj
    exact ⟨assigned_nonempty he,(ha.atom j he).trans hsub⟩
  · intro q hq
    have he : (QUO2aRun.stepDataT P Z R' bs tr).asgQ q = some τ := by
      unfold QFEcFrz.stockC at hq
      split at hq
      next h => exact (Set.Finite.mem_toFinset h).1 hq
      next => exact False.elim (Finset.notMem_empty _ hq)
    have he' := QUSv.asgQ_some P (QPDFull.Dfull L) Z R' bs (τ := τ) (q := q) he
    obtain ⟨hp,hn⟩ := ha.pend q he'
    exact ⟨hp.trans hsub,hn,he'.1⟩

end Generic

section Row
variable {ρ : QPFRow.FormalRow} {x : ρ.κ → ℝ} {N j : ℕ}

theorem two_asg (hR : QFInrRegDef.RowRegII ρ x N)
    (cn : QUO2aRun.TabMode) (p : QUO2aRun.Bix → QUO2a.Frm ρ.L) (y : ρ.κ → ℝ) {V : Finset (Fin ρ.L)}
    (ha : QULh.AsgMR (QPFRow.W ρ x).P (QRLE.zst ρ.par' 0 ρ.hist (QFGeoHA.ownS ρ x) j) (I1OpRun.birthsAt ρ.hist j) V) :
    let t := QFEcFrz.two ρ cn p x y
    QULh.AsgMR t.W.P (t.zA j) (t.bs j) V := by
  have h := fun R cn' => (QRS5Z.sameRoster_runR (par := ρ.par') (W := QPFRow.W ρ x) (D := ρ.F.D ρ.L)
    (ω := ρ.emb x) (o := 0) (Y0 := QPFRow.start ρ x) (F0 := I1Geom.reg0) (H := ρ.hist)
    (R := R) (cn := cn') hR.start.k hR.hs hR.valid hR.start.roster.st.pendGF j).2
  obtain ⟨e₁⟩ := h (QUO2aRun.frzProv p) cn
  obtain ⟨e₂⟩ := h (QPFRow.ownG ρ x) (fun _ _ => false)
  rw [QFGeoHA.zst_ownS] at ha
  exact ha.rIso (e₂.trans e₁.symm)

end Row

end QAGauge
