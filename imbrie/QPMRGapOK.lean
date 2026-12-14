import imbrie.QPMR
import imbrie.QUGaugeMeas

/-!
# MEASRUN, row GAPOK

The gated condition of one birth is measurable along a presentation: on `T` the clock is constant
(`RIso.k_eq`), so the box clause is constant and the rest is the gap test
`QUGaugeMeas.measurableSet_gap` for the Borel birth matrix (`BirthOpStmt`).
-/

open scoped Classical
open ImbrieModel PX.RS

namespace QPMRGapOK

theorem gapOK (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) :
    QPMR.GapOKStmt F par' γ L e := by
  intro hT hB T Z hTm p q
  have hk : ∀ x : T, (Z x).st.k = p.Y₀.st.k := fun x => (p.e x).k_eq
  have hK : QUGaugeBorel.EMeas fun x : T => birthOp (F.Pr γ (QPRLT1.ofBox e x)) (Z x) q.1 q.2.1 :=
    hB hT T Z (F.P γ) (fun x => F.Pr γ (QPRLT1.ofBox e x)) (QPMR.rqVar_Pr F γ _) p q.1 q.2.1
  have hg : Measurable fun x : T => I1WRun.gB (QPT1Def.WT F par' γ (QPRLT1.ofBox e x)) (QPRLT1.ofBox e x) 0 L
      p.Y₀.st.k q.2.2 := by
    have h : (fun x : T => I1WRun.gB (QPT1Def.WT F par' γ (QPRLT1.ofBox e x)) (QPRLT1.ofBox e x) 0 L
        p.Y₀.st.k q.2.2) = fun x : T =>
        PX.RP.rad (QPRLT1.ofBox e x) (I1WRun.boxS F.bp (F.P γ) 0 L p.Y₀.st.k q.2.2) *
          (F.P γ).ε ^ (F.bp.κB * (F.P γ).a p.Y₀.st.k) / 2 := rfl
    rw [h]
    exact (((QUGaugeMeas.measurable_rad_ofBox e _).comp measurable_subtype_coe).mul
      measurable_const).div_const _
  have key := QUGaugeMeas.measurableSet_gap hK hg (clip L q.2.1) (clip L q.2.2)
  by_cases hc : (I1WRun.boxS F.bp (F.P γ) 0 L p.Y₀.st.k q.2.2).sites ⊆
      QPT1Def.resBox e
  · convert key using 1
    ext x
    have hb : ∀ x : T, I1WRun.boxS F.bp (F.Pr γ (QPRLT1.ofBox e x)) 0 L p.Y₀.st.k q.2.2 =
        I1WRun.boxS F.bp (F.P γ) 0 L p.Y₀.st.k q.2.2 := fun _ => rfl
    simp only [Set.mem_ofPred_eq, I1WAgree.GapOK, hk x, hb x]
    exact ⟨fun h => h hc, fun h _ => h⟩
  · convert MeasurableSet.univ using 1
    ext x
    have hb : I1WRun.boxS F.bp (F.Pr γ (QPRLT1.ofBox e x)) 0 L p.Y₀.st.k q.2.2 =
        I1WRun.boxS F.bp (F.P γ) 0 L p.Y₀.st.k q.2.2 := rfl
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hk x, hb]
    exact fun h => absurd h hc

end QPMRGapOK
