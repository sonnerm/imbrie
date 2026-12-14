import imbrie.QATestsLiveFront
import imbrie.QPRLT1

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open ImbrieModel PX PX.PW PX.RS QPRLT1

variable {L : ℕ} {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {ω : Disorder} {j t : ℕ}
    {e : CD.Key} {r : QPT1Price.RowKey} {H : I1Hist.Hist} {μ : ℤ → Bool}
    {C θ0 β' : ℝ} {Kc : Count.Consts}

variable {D : Diag L} {u : QPT1Price.coords e → ℝ}

theorem guard_of_copy (hw : RowWit F par' γ L e r ω H μ j)
    {Z : GState L} (τ : I1OpStep.TIx L (I1OpRun.birthsAt (decH r.1) t)) {a : Z.st.aIdx}
    (ha : AsgAtom Z (I1OpStep.tB τ) a) (hp : (Z.st.atom a).IsPos)
    (h : PosCopy Z.st (QRCLS.Wp F par' γ L ω μ H t).st a) :
    Z.st.part.phys (Z.st.atom a).book ⊆ clip L (I1VCompose.tS τ) := by
  have hnt : ¬ (Z.st.atom a).IsTable := by
    obtain ⟨p,x,α,I0,hk⟩ := hp
    rintro ⟨K,ρ,he⟩
    cases he.symm.trans hk
  apply book_sub_guard_of_carried hw τ ha hnt
  let V := QRCLS.Wp F par' γ L ω μ H t
  let B := Z.st.part.rebook V.st.part (Z.st.atom a).book
  have hsub : Z.st.part.phys (Z.st.atom a).book ⊆ V.st.part.phys B :=
    Z.st.part.phys_subset_rebook _ _
  rcases h with h1 | ⟨b,⟨p,x,α,I0,hk⟩,he,-⟩
  · obtain ⟨b,hb,-⟩ := QFT2sPadGeoAbs.asg_site ha hnt
    refine carried_mono (carried_cells (Z := V) (Partition.Refines.refl _) (stored_witness hw t)
      (carried_bare hw t (Sum.inl b)) ?_) hsub
    intro c hc
    have he : c = V.st.part.cellOf b := Finset.card_le_one.mp h1 c hc _ (V.st.part.mem_phys.mp (hsub hb))
    rw [he]
    exact ⟨b,Finset.mem_inter.mpr ⟨V.st.part.mem_cellOf b,Finset.mem_singleton_self b⟩⟩
  refine Or.inl ⟨b,?_,by rw [he]; exact hsub⟩
  rintro ⟨K,ρ,h⟩
  cases h.symm.trans hk

/-- At every local clock a nonzero assigned positive atom lies entirely inside
its recorded guard if its coupled sites have no mask mismatch. -/
theorem guarded_live (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hw : RowWit F par' γ L e r ω H μ j) (R : LocalRoute F par' γ L e r D u)
    (ht : t ≤ j) (hpar : F.par = QPConstEx.parT)
    (hA : Schedule (F.Pr γ ω)) (hA' : Schedule (F.Pr γ (ofBox e u)))
    (τ : I1OpStep.TIx L (I1OpRun.birthsAt (decH r.1) t)) {a : (R.post t).st.aIdx}
    (ha : AsgAtom (R.post t) (I1OpStep.tB τ) a) (hp : ((R.post t).st.atom a).IsPos)
    (hn : ((R.post t).st.atom a).op ≠ 0) :
    let Z := R.post t
    CoupledAgreement (ofBox e u) (maskL e r) μ (Z.st.part.phys (Z.st.atom a).book) →
      Z.st.part.phys (Z.st.atom a).book ⊆ clip L (I1VCompose.tS τ) := by
  intro Z hm
  exact guard_of_copy hw τ ha hp
    ((live_all hL hw R ht hpar hA hA' hm).pos a hp hn (Finset.Subset.refl _))

theorem guarded_post (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hw : RowWit F par' γ L e r ω H μ j) (R : LocalRoute F par' γ L e r D u)
    (ht : t ≤ j) (hpar : F.par = QPConstEx.parT)
    (hA : Schedule (F.Pr γ ω)) (hA' : Schedule (F.Pr γ (ofBox e u)))
    (τ : I1OpStep.TIx L (I1OpRun.birthsAt (decH r.1) t)) {Z : GState L} (he : R.post t = Z)
    {a : Z.st.aIdx} (ha : AsgAtom Z (I1OpStep.tB τ) a) (hp : (Z.st.atom a).IsPos)
    (hn : (Z.st.atom a).op ≠ 0) :
    CoupledAgreement (ofBox e u) (maskL e r) μ (Z.st.part.phys (Z.st.atom a).book) →
      Z.st.part.phys (Z.st.atom a).book ⊆ clip L (I1VCompose.tS τ) := by
  subst Z
  exact guarded_live hL hw R ht hpar hA hA' τ ha hp hn

end QATests
