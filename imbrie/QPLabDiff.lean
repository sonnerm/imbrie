import imbrie.QPDerPref3

/-! # QPLabDiff · `LabDiff` at `F3` (package LABDIFF)

A witnessed row has `u ≠ v` agreeing off the principal's physical booking, which lies in
`Q = resBox e` (`QPRLK.bookZ_sub_resBox`); on `Q` the label configurations agree with `u`, `v`. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QPLabDiff

/-- Labels of any witnessed row (any rule family, any clock) differ at some site. -/
theorem labDiff_row {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {r : QPRLK.RowKey''} (hne : (QPRLK.rowBase'' F par' γ L e n r).Nonempty) :
    ∃ d : Fin L, (QPRLT1.labL r.1.2.2.1 : MBL.Config L) d ≠ QPRLT1.labL r.1.2.2.2 d := by
  obtain ⟨ω, -, H, μ, -, -, -, j, -, -, -, i, -, -, hlo, hhi, hB, u, v, huv, hoff, -, hu1, hv1⟩ :=
    hne
  obtain ⟨y, hy⟩ : ∃ y, u y ≠ v y := by
    by_contra h
    exact huv (funext fun x => by_contra fun hx => h ⟨x, hx⟩)
  have hyb : y ∈ (QPT1Def.runT F par' γ L ω μ H j).Y.st.part.phys
      ((QPT1Def.runT F par' γ L ω μ H j).Y.st.ord.entry i).book := by
    by_contra hc
    apply hy
    refine hoff (Partition.cellOf _ y) ?_ y (Partition.mem_cellOf _ y)
    intro hm
    exact hc ((Partition.mem_phys _).2 hm)
  have hQ : ((y : ℕ) : ℤ) ∈ QPT1Def.resBox e :=
    QPRLK.bookZ_sub_resBox hlo hhi (Finset.mem_image_of_mem _ hyb)
  refine ⟨y, ?_⟩
  rw [← hu1, ← hv1, QUT1Ref.labL_labSet e u hQ, QUT1Ref.labL_labSet e v hQ]
  exact hy

theorem labDiff_F3 {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (_hγ : (QXFinal3.F3 P q).InRange γ) :
    QPDerPref3.LabDiff (QXFinal3.F3 P q) q.par1 γ :=
  fun _ _ _ _ hne _ => labDiff_row hne

end QPLabDiff
