import imbrie.QAWideClock

/-! # Visible positive terms at reduced spatial slope
Use the scaled pivot charge for determining how far an original
positive term must travel. The cardinality estimate uses unscaled
interval lengths. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.PW

namespace QAWide

section Geom
variable {L : ℕ} {Y : GState L} {F : QPRun.RuleFam} {γ : ℝ} {c : QPT2Cat.T2Class}
  {T : QPT2Cat.T2Par} {e : CD.Key} {n : ℕ} {v : Fin c.rows.length}
  {C : I1BRun.Consts} {dstar : ℝ} {Pl : QPBXTCCert.Plan T F γ L e n c C dstar}
  {G : QPBXTCCertP.DRGeoP} {o : QPBXTCCertP.OwnW} {h : QPT2Cat.KRow}
  {j : Y.st.aIdx} {p : ℕ} {s y : Fin L} {α : ℝ} {I : Finset (Fin L)}

theorem kind_contact (hbox : 2 ≤ C.Cbox)
    (hD : G.dist = fun c h k => QPGeoFz.distK c h k / 512)
    (hSafe : ∀ a, G.safe c (c.rows.get v) a → QPGeoFz.safeK F γ 1024 c (c.rows.get v) a)
    (hP : QPBXTCCertP.AdmP G Pl) (ho : QPBXTCCertP.OwnAt G Pl v o)
    (hact : QRM11N.ActInLam L c) (hBS : ∀ a ∈ c.piv, a ∈ c.hist ∧ a.B.Sub a.S)
    (hs : QAGauge.Survivor (F.P γ) c.hist (c.rows.get v).t Y) (hm : Monotone (F.P γ).a)
    (hj : (Y.st.atom j).kind = .pos p s α I) (hp : 1 ≤ p) (hy : y ∈ I)
    (ha : (y.val : ℤ) ∈ QPBXTCCert.act (c.rows.get v))
    (k : QPT2Cat.crd (QPT2Cat.QuC e)) (hk : k ∈ QPDR.piv (Pl.d.pivot (Pl.d.group v))) :
    2 * (512 * QPGeoFz.floorK C dstar (Pl.kind v k)) ≤ 1024 * (p : ℝ) ∨
      2 * (512 * QPGeoFz.floorK C dstar (Pl.kind v k)) ≤ |((k.1.1 - (y.val : ℤ) : ℤ) : ℝ)| := by
  exact kind_window hbox hD hSafe hP ho hact hBS hp (QPGeoFz.act_sub_S0 c (c.rows.get v) ha)
    (fun _ _ ha ht => hs.tag (h := c.rows.get v) (c := c) hm hj ha ht hy) k hk

end Geom

variable {W ε us r a f : ℝ} {M : ℕ}

theorem posTail_small (hW : 0 ≤ W) (hε : 0 < ε) (hsmall : ε ≤ 1 / 10^12)
    (hD : 8 * (32 * QPConstExCI.DsT) ^ 2 * ε ≤ 1) (hM : M ≤ 200000)
    (ha : 0 ≤ a) (hw : W ≤ ε ^ (-a)) (hus : a + 2 ≤ us) :
    QAGauge.posTail W ε us M f ≤ 1 / 100 := by
  have hD1 := QPConstExCI.one_le_DsT
  have hε1 : ε ≤ 1 := by linarith
  have hsq : QPConstExCI.DsT ≤ QPConstExCI.DsT ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_right (by linarith) hD1
  have h4 : 4 * QPConstExCI.DsT ≤ 8 * (32 * QPConstExCI.DsT) ^ 2 := by
    rw [mul_pow]; linarith
  have hd : 4 * QPConstExCI.DsT * ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right h4 hε.le).trans hD
  let q := 4 * QPConstExCI.DsT * ε ^ us
  have hq : q ≤ ε ^ (a + 1) := by
    have h := Real.rpow_le_rpow_of_exponent_ge hε hε1 hus
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4 * QPConstExCI.DsT)).trans ?_
    rw [show a + 2 = 1 + (a + 1) by ring,Real.rpow_add hε,Real.rpow_one,← mul_assoc]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hε.le _) hd
  have hqε : q ≤ ε := hq.trans ((Real.rpow_le_rpow_of_exponent_ge hε hε1
    (show 1 ≤ a + 1 by linarith)).trans_eq (Real.rpow_one _))
  have hq0 : 0 ≤ q := by unfold q; positivity
  have hq1 : q ≤ 1 := hqε.trans hε1
  have hpow : q ^ QAGauge.exitGrade M f ≤ q :=
    (pow_le_pow_of_le_one hq0 hq1 (le_max_left 1 _)).trans_eq (pow_one _)
  have hwq : W * q ^ QAGauge.exitGrade M f ≤ ε := by
    refine (mul_le_mul hw (hpow.trans hq) (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hε,show -a + (a + 1) = 1 by ring,Real.rpow_one]
  change 2 * W * (2 * M + 1) * q ^ QAGauge.exitGrade M f / (1 - q) ≤ _
  rw [div_le_iff₀ (by linarith : 0 < 1 - q)]
  calc
    _ = 2 * (2 * M + 1) * (W * q ^ QAGauge.exitGrade M f) := by ring
    _ ≤ 2 * (2 * (200000 : ℝ) + 1) * ε :=
      mul_le_mul (by have h : (M : ℝ) ≤ 200000 := by exact_mod_cast hM
                     linarith) hwq (by positivity) (by norm_num)
    _ ≤ _ := by linarith

variable
  {C : I1BRun.Consts} {Ld : QPGeoFz.Ledg} {dstar : ℝ}

theorem posContribution_frame (hL : QAGauge.Ranges Ld C dstar ε)
    (hD : 8 * (32 * QPConstExCI.DsT) ^ 2 * ε ≤ 1) (hW : 0 ≤ W) (hM : M ≤ 200000)
    (ha : 0 ≤ a) (hw : W ≤ ε ^ (-a)) (hus : a + 2 ≤ us - Ld.r / 512 * M / 2)
    (k : QUBxRowsDR.PK) :
    QAGauge.posContribution W ε us (Ld.r / 512) M (512 * QPGeoFz.floorK C dstar k) ≤
      QPGeoFz.frameFz C dstar k * (1 / 100) := by
  have hε := hL.ok.eps_pos.trans_eq hL.eq
  have hr : ε ^ (Ld.r / 512 * (512 * QPGeoFz.floorK C dstar k)) ≤ QPGeoFz.frameFz C dstar k := by
    rw [show Ld.r / 512 * (512 * QPGeoFz.floorK C dstar k) = Ld.r * QPGeoFz.floorK C dstar k by ring,← hL.eq]
    exact hL.ok.fr k
  exact (mul_le_mul_of_nonneg_left (posTail_small hW hε hL.small hD hM ha hw hus)
    (Real.rpow_nonneg hε.le _)).trans (mul_le_mul_of_nonneg_right hr (by norm_num))

theorem row_scalar {βN βT : ℝ} (hL : QAGauge.Ranges Ld C dstar ε)
    (hD : 8 * (32 * QPConstExCI.DsT) ^ 2 * ε ≤ 1) (hW : 0 ≤ W) (hM : M ≤ 200000)
    (ha : 0 ≤ a) (hw : W ≤ ε ^ (-a)) (hus : a + 2 ≤ us - Ld.r / 512 * M / 2)
    (k : QUBxRowsDR.PK) (ht : βN + βT ≤ QPGeoFz.frameFz C dstar k * (99 / 100)) :
    βN + (QAGauge.lowCost k +
        QAGauge.posContribution W ε us (Ld.r / 512) M (512 * QPGeoFz.floorK C dstar k) + βT) +
      QPGeoFz.frameFz C dstar k ≤ QPGeoFz.betaFz C dstar k := by
  have hp := posContribution_frame hL hD hW hM ha hw hus k
  have hrest : QAGauge.lowCost k + 2 * QPGeoFz.frameFz C dstar k ≤ QPGeoFz.betaFz C dstar k := by
    cases k <;> norm_num [QAGauge.lowCost,QPGeoFz.frameFz,QPGeoFz.betaFz]
  linarith

end QAWide
