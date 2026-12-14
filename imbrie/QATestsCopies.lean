import imbrie.QATestsGuard

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open ImbrieModel PX.RS

variable {L : ℕ} {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {ω : Disorder} {j : ℕ}
    {e : CD.Key} {r : QPT1Price.RowKey} {H : I1Hist.Hist} {μ : ℤ → Bool}

/-- A strong step either keeps the witness positive exactly or
assigns it to a single new stored cell. -/
theorem assigned_one (hw : QPRLT1.RowWit F par' γ L e r ω H μ j) (s : ℕ)
    (a : (QRCLS.Wp F par' γ L ω μ H s).st.aIdx)
    (hp : ((QRCLS.Wp F par' γ L ω μ H s).st.atom a).IsPos)
    (ha : (QRCLS.Sd F par' γ L ω μ H s).asgA a ≠ none) :
    ((QRCLS.Wp F par' γ L ω μ H s).st.part.rebook (QRCLS.Sd F par' γ L ω μ H s).part
      ((QRCLS.Wp F par' γ L ω μ H s).st.atom a).book).card ≤ 1 := by
  let Z := QRCLS.Wp F par' γ L ω μ H s
  let X := (QRCLS.Sd F par' γ L ω μ H s).part
  obtain ⟨τ,hτ⟩ := Option.ne_none_iff_exists'.mp ha
  have hnt : ¬ (Z.st.atom a).IsTable := by
    obtain ⟨p,x,α,I0,hk⟩ := hp
    rintro ⟨b,ρ,hb⟩
    cases hb.symm.trans hk
  have ha' := QRCLS.asgA_some s a hτ
  have hs : Z.st.part.phys (Z.st.atom a).book ⊆ clip L (I1VCompose.tS τ) :=
    (QRCLS.phys_sub_wSites (R := (QPT1Def.runT F par' γ L ω μ H s).F) ha' hnt).trans
      (QRCLS.wSites_sub_tS_of_mem hw (t := s) τ (List.get_mem _ _))
  have hd : I1VCompose.tS τ ∈ (QPT1Def.runT F par' γ L ω μ H (s+1)).F.cells := by
    rw [QRCLS.runT_succ_F, I1OpStep.cc_cells]
    exact I1TAdm.guard_mem_commitBs _ _ _ (I1TAdm.guards_notSub (QRCLS.clockH_runT hw s)) _ (List.get_mem _ _)
  apply Finset.card_le_one.mpr
  intro c hc d hd'
  obtain ⟨-,x,hx⟩ := Finset.mem_filter.mp hc
  obtain ⟨-,y,hy⟩ := Finset.mem_filter.mp hd'
  obtain ⟨hx,hx'⟩ := Finset.mem_inter.mp hx
  obtain ⟨hy,hy'⟩ := Finset.mem_inter.mp hy
  have he : X.cell (X.cellOf x) = clip L (I1VCompose.tS τ) := stored_witness hw (s+1) _ hd _ (hs hx')
  rw [X.cellOf_eq hx] at he
  have hyc : y ∈ X.cell c := he.symm ▸ hs hy'
  exact (X.cellOf_eq hyc).symm.trans (X.cellOf_eq hy)

end QATests
