import imbrie.QATestsArmProjection
import imbrie.QATestsObstruction

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open ImbrieModel PX PX.RS

variable {L : ℕ} {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {ω : Disorder} {j s t : ℕ}
    {e : CD.Key} {r : QPT1Price.RowKey} {H : I1Hist.Hist} {μ : ℤ → Bool}
    {C θ0 β' : ℝ} {Kc : Count.Consts}


theorem local_grows (hw : QPRLT1.RowWit F par' γ L e r ω H μ j)
    (D : Diag L) (u : QPT1Price.coords e → ℝ) (hst : s ≤ t) (ht : t ≤ j) :
    (QUGCbStmt.runLD F par' γ L e r D u s).Y.st.part.Refines
      (QUGCbStmt.runLD F par' γ L e r D u t).Y.st.part := by
  induction t, hst using Nat.le_induction with
  | base => exact Partition.Refines.refl _
  | succ t _ ih =>
    have ht' : t ≤ j := by omega
    exact (ih ht').trans (QUSur.coarsen_loc hw D u ht')

theorem contact_carried (hw : QPRLT1.RowWit F par' γ L e r ω H μ j)
    (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1) t)) {A : Finset (Fin L)}
    (hc : Carried (QRCLS.Wp F par' γ L ω μ H t) (QPT1Def.runT F par' γ L ω μ H t).F A)
    (hA : (A ∩ clip L (I1OpStep.tB τ)).Nonempty) : A ⊆ clip L (I1VCompose.tS τ) := by
  obtain ⟨b,hb⟩ := hA
  obtain ⟨hb,hbB⟩ := Finset.mem_inter.mp hb
  refine Finset.Subset.trans ?_ (QRCLS.wSites_sub_tS hw τ)
  rcases hc with ⟨a', hnt', h⟩ | ⟨d, hd, h⟩
  · refine h.trans (QRCLS.phys_sub_wSites ?_ hnt')
    apply (I1RLStep.asgAtom_iff _ _ _).2
    rw [QULa.aset_of_not_table hnt']
    exact ⟨b, Finset.mem_inter.mpr ⟨h hb, hbB⟩⟩
  exact h.trans (QRCLS.cell_sub_wSites hd
    (I1UBirth.meets_of_clip (Finset.not_disjoint_iff.mpr ⟨b, h hb, hbB⟩)))

/-- A selected generator touching the future inner collar is absorbed
by the full guard, even when selected strictly before retirement. -/
theorem core_absorbed (hw : QPRLT1.RowWit F par' γ L e r ω H μ j)
    (D : Diag L) (u : QPT1Price.coords e → ℝ) (ht : t ≤ j)
    (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1) t))
    {X : Partition L} {K : Finset (Fin X.n)}
    (hc : Carried (QRCLS.Wp F par' γ L ω μ H t) (QPT1Def.runT F par' γ L ω μ H t).F (X.phys K)) :
    let Y := (QUGCbStmt.runLD F par' γ L e r D u t).Y.st.part
    X.Refines Y → (X.rebook Y K ∩ Y.meeting (clip L (I1OpStep.tB τ))).Nonempty →
    K ⊆ earlierZone X Y (Y.meeting (clip L (I1VCompose.tS τ))) := by
  intro Y hr hm
  have hca : Carried (QRCLS.Wp F par' γ L ω μ H t) (QPT1Def.runT F par' γ L ω μ H t).F
      (Y.phys (X.rebook Y K)) :=
    carried_coarsen (Z := (QUGCbStmt.runLD F par' γ L e r D u t).Y)
      (local_refines_witness hw D u ht) (stored_witness hw t) hc
  obtain ⟨c,hc⟩ := hm
  obtain ⟨hck,hcb⟩ := Finset.mem_inter.mp hc
  obtain ⟨-,x,hx⟩ := Finset.mem_filter.mp hcb
  obtain ⟨hxc,hxb⟩ := Finset.mem_inter.mp hx
  have hh := contact_carried hw τ hca ⟨x,Finset.mem_inter.mpr ⟨Y.cell_subset_phys hck hxc,hxb⟩⟩
  apply (earlier_image hr).mpr
  intro k hk
  obtain ⟨y,hy⟩ := Y.cell_nonempty k
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,Finset.mem_inter.mpr
    ⟨hy,hh (Y.cell_subset_phys hk hy)⟩⟩

end QATests
