import imbrie.QPMR
import imbrie.QUGaugeMeas

/-!
# MEASRUN, row GATE: the gate values after the births are measurable
-/

open scoped Classical
open ImbrieModel PX.RS

namespace QPMRGate

variable {L : ℕ}

theorem measurable_fp (p : ℕ) : Measurable (I1Gate.fp p) := by
  unfold I1Gate.fp
  exact measurable_const.div (measurable_const.add (measurable_id.pow_const _))

/-- **The spectrum is measurable**: `lam` of an entrywise measurable family. -/
theorem measurable_lam {Ω : Type*} [MeasurableSpace Ω] {K : Ω → MBL.Op L}
    (hK : QUGaugeBorel.EMeas K) (B S : Finset (Fin L)) (y : I1FEmb.Cfg (S \ B))
    (a : BHFibers.Inside B) : Measurable fun ω => I1WRun.lam (K ω) B S y a := by
  simp only [QUGaugeMeas.lam_eq_eig]
  exact QUGaugeBorel.measurable_eig (QUGaugeBorel.emeas_slice B hK (I1WRun.ctxOut B S y)) a

/-- **The gate sum is measurable** along an entrywise measurable family and a measurable `g`. -/
theorem measurable_gSum {Ω : Type*} [MeasurableSpace Ω] {K : Ω → MBL.Op L}
    (hK : QUGaugeBorel.EMeas K) {g : Ω → ℝ} (hg : Measurable g) (B S : Finset (Fin L)) :
    Measurable fun ω => I1WRun.gSum (K ω) B S (g ω) := by
  unfold I1WRun.gSum I1Gate.gateSum
  refine Finset.measurable_sum _ fun y _ => Finset.measurable_sum _ fun a _ =>
    Finset.measurable_sum _ fun a' _ => ?_
  exact (measurable_fp _).comp (((measurable_lam hK B S y a).sub (measurable_lam hK B S y a')).div hg)

theorem measurable_gate {Ω : Type*} [MeasurableSpace Ω] {K : Ω → MBL.Op L}
    (hK : QUGaugeBorel.EMeas K) {g : Ω → ℝ} (hg : Measurable g) (B S : Finset (Fin L))
    {ϑ : ℝ → ℝ} (hϑ : Measurable ϑ) :
    Measurable fun ω => I1WRun.gateOf ϑ (K ω) B S (g ω) :=
  hϑ.comp (measurable_gSum hK hg B S)

theorem gate (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) :
    QPMR.GateStmt F par' γ L e := by
  intro hT hB hPar T Z gt bs hTm p
  induction bs generalizing gt with
  | nil => intro hgt C; exact hgt C
  | cons q bs ih =>
    intro hgt
    have hK : QUGaugeBorel.EMeas fun x : T =>
        birthOp (F.Pr γ (QPRLT1.ofBox e x)) (Z x) q.1 q.2.1 :=
      hB hT T Z (F.P γ) (fun x => F.Pr γ (QPRLT1.ofBox e x)) (QPMR.rqVar_Pr F γ _) p q.1 q.2.1
    have hk : ∀ x : T, (Z x).st.k = p.Y₀.st.k := fun x => (p.e x).k_eq
    have hg : Measurable fun x : T =>
        I1WRun.gB (QPT1Def.WT F par' γ (QPRLT1.ofBox e x)) (QPRLT1.ofBox e x) 0 L (Z x).st.k q.2.2 := by
      have h : (fun x : T => I1WRun.gB (QPT1Def.WT F par' γ (QPRLT1.ofBox e x)) (QPRLT1.ofBox e x) 0 L (Z x).st.k q.2.2)
          = fun x : T => PX.RP.rad (QPRLT1.ofBox e x) (I1WRun.boxS F.bp (F.P γ) 0 L p.Y₀.st.k q.2.2) *
            (F.P γ).ε ^ (F.bp.κB * (F.P γ).a p.Y₀.st.k) / 2 := by
        funext x
        rw [hk x]
        rfl
      rw [h]
      exact (((QUGaugeMeas.measurable_rad_ofBox e _).comp measurable_subtype_coe).mul
        measurable_const).div_const _
    have hbg : Measurable fun x : T => I1WRun.birthGate (QPT1Def.WT F par' γ (QPRLT1.ofBox e x)) (QPRLT1.ofBox e x) 0
        (Z x) q := by
      refine Measurable.prodMk ?_ hg
      exact measurable_gate hK hg _ _ hPar.2
    refine ih (fun x => Function.update (gt x) q.2.1
      (I1WRun.birthGate (QPT1Def.WT F par' γ (QPRLT1.ofBox e x)) (QPRLT1.ofBox e x) 0 (Z x) q)) ?_
    intro C
    by_cases hC : C = q.2.1
    · subst hC
      simpa using hbg
    · simpa [Function.update_of_ne hC] using hgt C

end QPMRGate
