import imbrie.QATestsCrossing
import imbrie.QATestsExits
import imbrie.QUSurMeta

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open ImbrieModel PX PX.RS

variable {L : ℕ} {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {ω : Disorder} {j s t : ℕ}
    {e : CD.Key} {r : QPT1Price.RowKey} {H : I1Hist.Hist} {μ : ℤ → Bool}
    {C θ0 β' : ℝ} {Kc : Count.Consts}


/-- Collars are measured in the current quotient. A single interval between
a core cell and an exterior cell already costs the whole collar. -/
theorem cell_margin {X : State L} {R : PP.Reg} (hP : PCoh X R)
    (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    {I G : Finset (Fin L)} (C : PP.Iv) (d : ℕ)
    (hi : I ⊆ clip L C) (hg : clip L (PP.preimage R.cells C d) ⊆ G) :
    Margin (X.part.meeting I) (X.part.meeting G) (d-1) := by
  have hv (a b : Fin X.part.n) : PV.IsIval (Finset.Icc a b) := by
    intro x y z hx hy hxz hzy
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1.trans hxz,hzy.trans
      (Finset.mem_Icc.mp hy).2⟩
  intro c hc
  obtain ⟨x,hx⟩ := X.part.cell_nonempty c
  have hn : x ∉ clip L (PP.preimage R.cells C d) := fun h =>
    hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,Finset.mem_inter.mpr ⟨hx,hg h⟩⟩)
  have hs {a} (ha : a ∈ X.part.meeting I) :
      ∃ y ∈ X.part.cell a, (y : Fin L) ∈ clip L C := by
    obtain ⟨-,y,hy⟩ := Finset.mem_filter.mp ha
    obtain ⟨hya,hyi⟩ := Finset.mem_inter.mp hy
    exact ⟨y,hya,hi hyi⟩
  rw [mem_clip] at hn
  simp only [PP.preimage] at hn
  rcases not_and_or.mp hn with h | h
  · left
    intro a ha
    obtain ⟨y,hya,hy⟩ := hs ha
    have h1 := mem_clip.mp hy
    have h2' : (PP.snap R.cells C).lo ≤ C.lo := PP.foldl_min_le _ _
    have h3 := PP.iterL_le R.cells d (PP.snap R.cells C).lo
    have hca : c ≤ a := le_of_not_gt fun hh => by
      have := X.part.cell_lt hh hya hx
      omega
    have h4 := rsG_left hP hd _ (hv c a) {y} C
      (Finset.singleton_subset_iff.mpr (X.part.cell_subset_phys
        (Finset.mem_Icc.mpr ⟨hca,le_rfl⟩) hya))
      (Finset.singleton_subset_iff.mpr hy) y (Finset.mem_singleton_self _)
      d x (X.part.cell_subset_phys (Finset.mem_Icc.mpr ⟨le_rfl,hca⟩) hx) (not_le.mp h)
    have h5 : d ≤ (Finset.Icc c a).card :=
      h4.trans (Finset.card_le_card Finset.sdiff_subset)
    rw [Fin.card_Icc] at h5
    omega
  right
  intro a ha
  obtain ⟨y,hya,hy⟩ := hs ha
  have h1 := mem_clip.mp hy
  have h2 : C.hi ≤ (PP.snap R.cells C).hi := PP.le_foldl_max _ _
  have h3 := PP.le_iterR R.cells d (PP.snap R.cells C).hi
  have hac : a ≤ c := le_of_not_gt fun hh => by
    have := X.part.cell_lt hh hx hya
    omega
  have h4 := rsG_right hP hd _ (hv a c) {y} C
    (Finset.singleton_subset_iff.mpr (X.part.cell_subset_phys
      (Finset.mem_Icc.mpr ⟨le_rfl,hac⟩) hya))
    (Finset.singleton_subset_iff.mpr hy) y (Finset.mem_singleton_self _)
    d x (X.part.cell_subset_phys (Finset.mem_Icc.mpr ⟨hac,le_rfl⟩) hx) (not_le.mp h)
  have h5 : d ≤ (Finset.Icc a c).card :=
    h4.trans (Finset.card_le_card Finset.sdiff_subset)
  rw [Fin.card_Icc] at h5
  omega

theorem guard_cell_margin (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hw : QPRLT1.RowWit F par' γ L e r ω H μ j) (D : Diag L) (u : QPT1Price.coords e → ℝ)
    (hpar : F.par = QPConstEx.parT) (hs : s ≤ j)
    (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1) s))
    {I : Finset (Fin L)} (hi : I ⊆ clip L (I1OpStep.tC τ)) :
    let X := (QUGCbStmt.runLD F par' γ L e r D u s).Y.st.part
    Margin (X.meeting I) (X.meeting (clip L (I1OpStep.tB τ))) (8*QPConstEx.aT (s+1)-1) := by
  intro X
  have hM := QUSur.runM_loc hL hw D u s (by omega)
  have hF : (QUGCbStmt.runLD F par' γ L e r D u s).F = I1Geom.fReg F.par (QPRLT1.decH r.1) s := hM.F
  have hPC : PCoh (QUGCbStmt.runLD F par' γ L e r D u s).Y.st (I1Geom.fReg F.par (QPRLT1.decH r.1) s) := by
    rw [← hF]
    exact ⟨hM.pcoh.stored,hM.pcoh.free⟩
  have hc := QUSur.collar_loc hw (by omega) τ
  have h := cell_margin hPC (QUGCdReg.cells_decH hw (by omega)) _ _ hi
    (clip_mono hc)
  rw [show (F.par.cfg s).collar = 8 * QPConstEx.aT (s+1) by rw [hpar,collar_exact]] at h
  exact h

end QATests
