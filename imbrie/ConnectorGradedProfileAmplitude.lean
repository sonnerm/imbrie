import imbrie.ConnectorGradedProfile
import imbrie.ConnectorGradedAmplitude2

/-! # Amplitudes of the profile surrogate are automatic

`ConnectorGradedAmplitude2.lean` (`srate`, `surr_bound`, `cappedShell_eq_ushell`) for
`psnap` with a floor profile `η` and arbitrary positive caps `A`.

* `psrate η γ k = Amplitude.rate (shellConst 6144) η γ k
  = |γ| ∏_{j<k} 6144^(1/cut j)/η_j³` (`Profile` needs `0 < η j ≤ 1`).
* `psurr_bound`: at **every** sample with `|transverse| ≤ 1`, for **any** positive caps,
  rows and atoms of `psnap … k` are `≤ psrate k ^ degree`; the uncapped floored shell
  of rotation `k` is `≤ psrate (k+1) ^ grade` (`psurr_shell_bound`). The cap only ever
  lowers a value by a bounded factor (`cap_le`), so its level does not matter here.
* `pcap_inactive`: if `psrate (k+1) ≤ A k` the cap of rotation `k` is the identity on
  `psnap`, at every sample.
* Canonical caps `canonCap η γ j = psrate η γ (j+1)`: positive for `γ ≠ 0`, nondecreasing,
  and `|γ| ≤ 6·canonCap 0` (`canonCap_props`) — exactly the cap hypotheses of
  `prun_field_slope`/`FloorHyp`. With them no cap is ever active
  (`psurrAmpFail_canon_empty`), so the surrogate test of rotation `k` fails exactly when its
  floor does.
-/

noncomputable section
open MBL Finset MeasureTheory
namespace ImbrieModel.GraphRotation.ConnectorGraded.Prof
open ImbrieModel.GraphRotation.ConnectorGraded.Positive GraphFloorResponse Bounds
open GraphPhysicalClasses
open Amplitude (rate Profile rate_nonneg rate_succ_ge rate_mono shellConst shellConst_one
  shellConst_pow shell_arith2 layer_bound2 cap_le ushell ushell_det)
attribute [local instance] Classical.propDecidable
variable {L N : ℕ}

/-- The floored, uncapped shell with floor base `η`. -/
def pushell (η : ℝ) (F : CFamily L) (hi : ℕ) (X : CState F N) : Rows (shells F hi) :=
  fun q t => X.rows q.1.val t *
    coefWith (floorInv (η ^ F.degree q.1.val / 2)) X.con
      (F.flip q.1.val) (F.left q.1.val) (F.right q.1.val) t q.2

theorem pcappedShell_pushell (η A : ℝ) (F : CFamily L) (hi : ℕ) (X : CState F N)
    (q : (shells F hi).Label) (t : Config L) :
    pcappedShell η A F hi X q t = cap (A ^ (shells F hi).degree q) (pushell η F hi X q t) := rfl

theorem pushell_eq_ushell (η : ℝ) (F : CFamily L) (hi : ℕ) (X : CState F N) :
    pushell η F hi X = ushell η 1 F hi X := by
  unfold pushell ushell
  rw [Real.rpow_one]

/-- The surrogate rate with a floor profile. -/
def psrate (η : ℕ → ℝ) (γ : ℝ) (k : ℕ) : ℝ := rate (shellConst 6144) η γ k

theorem pprofile {η : ℕ → ℝ} (hη : ∀ j, 0 < η j) (hη1 : ∀ j, η j ≤ 1) :
    Profile (shellConst 6144) η :=
  ⟨shellConst_one (by norm_num), fun j => by rw [shellConst_pow (by norm_num)]; norm_num,
    hη, hη1⟩

section Run
variable {η A : ℕ → ℝ} (hη : ∀ j, 0 < η j) (hη1 : ∀ j, η j ≤ 1) (hA : ∀ j, 0 < A j)
    (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)

include hη hη1 hA

/-- The uncapped shell of rotation `k`, tripled and doubled, against the next rate. -/
theorem psurr_step (k : ℕ)
    (hrow : ∀ i t, |(psnap η A γ ω o L N k).rows i t| ≤
      psrate η γ k ^ (cfamily L N k).degree i)
    (hatom : ∀ Y t, |(psnap η A γ ω o L N k).atomRows Y t| ≤
      psrate η γ k ^ (cfamily L N k).atoms.degree Y)
    (q : (shells (cfamily L N k) (cut (k+1))).Label) (t : Config L) :
    2 * (3 * |pushell (η k) (cfamily L N k) (cut (k+1)) (psnap η A γ ω o L N k) q t|) ≤
      psrate η γ (k+1) ^ (shells (cfamily L N k) (cut (k+1))).degree q := by
  have hP := pprofile hη hη1
  have r0 : 0 ≤ psrate η γ k := rate_nonneg hP γ k
  have sd := ushell_det (psnap_good hA γ ω o L N k) (hη k) (hη1 k) zero_le_one r0 hrow hatom q t
  rw [Real.rpow_one, ← pushell_eq_ushell] at sd
  have ar : 2 * (3072 * psrate η γ k ^ (shells (cfamily L N k) (cut (k+1))).degree q *
      ((η k ^ (cfamily L N k).degree q.1.val)⁻¹) ^ 3) ≤
      psrate η γ (k+1) ^ (shells (cfamily L N k) (cut (k+1))).degree q :=
    shell_arith2 (A := 3072) (hP.pos k) (hP.le k) r0 (hP.one k)
      (by rw [shellConst_pow (by norm_num)]; norm_num)
      (clower L N k q.1.val)
      (Nat.le_add_right ((cfamily L N k).degree q.1.val)
        (q.2.conDeg (conDeg (cfamily L N k))))
  refine le_trans ?_ ar
  calc 2 * (3 * |pushell (η k) (cfamily L N k) (cut (k+1)) (psnap η A γ ω o L N k) q t|) ≤
        2 * (3 * (16 * psrate η γ k ^ (shells (cfamily L N k) (cut (k+1))).degree q *
          (4 * (η k ^ (cfamily L N k).degree q.1.val)⁻¹) ^ 3)) := by linarith
    _ = _ := by ring

/-- **The deficit recursion for the profile surrogate, at every sample**, for any
positive caps. -/
theorem psurr_bound (hω : ∀ z, |transverse ω z| ≤ 1) (k : ℕ) :
    (∀ (i : (cfamily L N k).Label) t, |(psnap η A γ ω o L N k).rows i t| ≤
      psrate η γ k ^ (cfamily L N k).degree i) ∧
    (∀ (Y : (cfamily L N k).atoms.Label) t, |(psnap η A γ ω o L N k).atomRows Y t| ≤
      psrate η γ k ^ (cfamily L N k).atoms.degree Y) := by
  have hP := pprofile hη hη1
  induction k with
  | zero =>
    refine ⟨fun i t => ?_, fun Y => Empty.elim Y⟩
    change |γ * transverse ω (o + i.val)| ≤ |γ| ^ 1
    rw [abs_mul, pow_one]
    calc |γ| * |transverse ω (o + i.val)| ≤ |γ| * 1 := by
          gcongr
          exact hω _
      _ = |γ| := mul_one _
  | succ k ih =>
    obtain ⟨hrow, hatom⟩ := ih
    have r0 : 0 ≤ psrate η γ k := rate_nonneg hP γ k
    have r1 : 0 ≤ psrate η γ (k+1) := rate_nonneg hP γ (k+1)
    have mono : psrate η γ k ≤ psrate η γ (k+1) := rate_succ_ge hP γ k
    let F := cfamily L N k
    let X := psnap η A γ ω o L N k
    let hi := cut (k+1)
    have hshell : ∀ q s, 2 * |pcappedShell (η k) (A k) F hi X q s| ≤
        psrate η γ (k+1) ^ (shells F hi).degree q := by
      intro q s
      have c := cap_le (pow_pos (hA k) ((shells F hi).degree q)) (pushell (η k) F hi X q s)
      rw [pcappedShell_pushell]
      have st := psurr_step hη hη1 hA γ ω o L N k hrow hatom q s
      linarith
    have rows : ∀ (i : (cfamily L N (k+1)).Label) t,
        |(psnap η A γ ω o L N (k+1)).rows i t| ≤
          psrate η γ (k+1) ^ (cfamily L N (k+1)).degree i := by
      intro i t
      rcases i with i | ⟨j, cc⟩
      · exact (hrow i.val t).trans (pow_le_pow_left₀ r0 mono _)
      · have b := layer_bound2 (shells F hi) F.toFamily (pcappedShell (η k) (A k) F hi X) X.rows
          (fun i => weight (accepted F.toFamily hi i) (j.val+1))
          (fun i => psrate η γ k ^ F.degree i) r1 hshell hrow (j.val+1)
          (fun i => weight_le _ _) cc t
        refine b.trans ?_
        change _ ≤ psrate η γ (k+1) ^
          (F.degree cc.val.1 + (cc.val.2.map (shells F hi).degree).sum)
        rw [pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r0 mono _) (pow_nonneg r1 _)
    refine ⟨rows, fun Y t => ?_⟩
    rcases Y with Y | i
    · exact (hatom Y t).trans (pow_le_pow_left₀ r0 mono _)
    · exact (hrow i.val t).trans (pow_le_pow_left₀ r0 mono _)

/-- **The uncapped profile shell of rotation `k`, at every sample.** -/
theorem psurr_shell_bound (hω : ∀ z, |transverse ω z| ≤ 1) (k : ℕ)
    (q : (shells (cfamily L N k) (cut (k+1))).Label) (t : Config L) :
    |pushell (η k) (cfamily L N k) (cut (k+1)) (psnap η A γ ω o L N k) q t| ≤
      psrate η γ (k+1) ^ (shells (cfamily L N k) (cut (k+1))).degree q := by
  obtain ⟨hrow, hatom⟩ := psurr_bound hη hη1 hA γ ω o L N hω k
  have st := psurr_step hη hη1 hA γ ω o L N k hrow hatom q t
  have a0 := abs_nonneg (pushell (η k) (cfamily L N k) (cut (k+1)) (psnap η A γ ω o L N k) q t)
  linarith

/-- **The cap of rotation `k` is inactive** at every sample once `psrate (k+1) ≤ A k`. -/
theorem pcap_inactive (hω : ∀ z, |transverse ω z| ≤ 1) (k : ℕ)
    (hcap : psrate η γ (k+1) ≤ A k)
    (q : (shells (cfamily L N k) (cut (k+1))).Label) (t : Config L) :
    pcappedShell (η k) (A k) (cfamily L N k) (cut (k+1)) (psnap η A γ ω o L N k) q t =
      pushell (η k) (cfamily L N k) (cut (k+1)) (psnap η A γ ω o L N k) q t := by
  rw [pcappedShell_pushell]
  exact cap_eq (pow_pos (hA k) _) ((psurr_shell_bound hη hη1 hA γ ω o L N hω k q t).trans
    (pow_le_pow_left₀ (rate_nonneg (pprofile hη hη1) γ (k+1)) hcap _))

end Run

/-! ## Canonical caps -/

/-- The deterministic caps: the cap of rotation `j` is the rate after it. -/
def canonCap (η : ℕ → ℝ) (γ : ℝ) (j : ℕ) : ℝ := psrate η γ (j+1)

/-- **Canonical caps meet every cap hypothesis** of `prun_field_slope` and `FloorHyp`:
positive (for `γ ≠ 0`), nondecreasing, `|γ| ≤ 6·A 0`, and inactive by construction. -/
theorem canonCap_props {η : ℕ → ℝ} (hη : ∀ j, 0 < η j) (hη1 : ∀ j, η j ≤ 1) {γ : ℝ}
    (hγ : γ ≠ 0) :
    (∀ j, 0 < canonCap η γ j) ∧ Monotone (canonCap η γ) ∧ |γ| ≤ 2 * (3 * canonCap η γ 0) := by
  have hP := pprofile hη hη1
  have pos : ∀ k, 0 < psrate η γ k := by
    intro k
    induction k with
    | zero => exact abs_pos.mpr hγ
    | succ k ih =>
      change 0 < shellConst 6144 k * psrate η γ k / η k ^ 3
      have := hP.one k
      have := hη k
      positivity
  refine ⟨fun j => pos (j+1), fun i j hij => rate_mono hP γ (by omega), ?_⟩
  have h1 : |γ| ≤ canonCap η γ 0 := rate_succ_ge hP γ 0
  have := pos 1
  change |γ| ≤ psrate η γ 1 at h1
  change |γ| ≤ 2 * (3 * psrate η γ 1)
  linarith

/-- The surrogate amplitude failure of rotation `k`: some uncapped floored shell exceeds its
cap (so the cap acts). No pass event. -/
def PSurrAmpFail (η A : ℕ → ℝ) (γ : ℝ) (ω : Disorder) (o : ℤ) (L N k : ℕ) : Prop :=
  ∃ (q : (shells (cfamily L N k) (cut (k+1))).Label) (t : Config L),
    A k ^ (shells (cfamily L N k) (cut (k+1))).degree q <
      |pushell (η k) (cfamily L N k) (cut (k+1)) (psnap η A γ ω o L N k) q t|

/-- **With canonical caps the cap never acts**, at any rotation and any sample with
`|transverse| ≤ 1`. -/
theorem psurrAmpFail_canon_empty {η : ℕ → ℝ} (hη : ∀ j, 0 < η j) (hη1 : ∀ j, η j ≤ 1)
    {γ : ℝ} (hγ : γ ≠ 0) (ω : Disorder) (hω : ∀ z, |transverse ω z| ≤ 1) (o : ℤ)
    (L N k : ℕ) : ¬ PSurrAmpFail η (canonCap η γ) γ ω o L N k := by
  rintro ⟨q, t, lt⟩
  exact absurd (psurr_shell_bound hη hη1 (canonCap_props hη hη1 hγ).1 γ ω o L N hω k q t)
    (not_le.mpr lt)

/-- With canonical caps the profile surrogate uses the uncapped floored shells at every
rotation and every sample with `|transverse| ≤ 1`. -/
theorem pcanon_uncapped {η : ℕ → ℝ} (hη : ∀ j, 0 < η j) (hη1 : ∀ j, η j ≤ 1)
    {γ : ℝ} (hγ : γ ≠ 0) (ω : Disorder) (hω : ∀ z, |transverse ω z| ≤ 1) (o : ℤ)
    (L N k : ℕ) (q : (shells (cfamily L N k) (cut (k+1))).Label) (t : Config L) :
    pcappedShell (η k) (canonCap η γ k) (cfamily L N k) (cut (k+1))
        (psnap η (canonCap η γ) γ ω o L N k) q t =
      pushell (η k) (cfamily L N k) (cut (k+1)) (psnap η (canonCap η γ) γ ω o L N k) q t :=
  pcap_inactive hη hη1 (canonCap_props hη hη1 hγ).1 γ ω o L N hω k le_rfl q t

/-- **The surrogate amplitude failure has probability zero** with canonical caps, for every
disorder law, box, cutoff, origin and rotation. -/
theorem law_psurrAmpFail_canon_zero (P : DisorderLaw) {η : ℕ → ℝ} (hη : ∀ j, 0 < η j)
    (hη1 : ∀ j, η j ≤ 1) {γ : ℝ} (hγ : γ ≠ 0) (o : ℤ) (L N k : ℕ) :
    law P {ω | PSurrAmpFail η (canonCap η γ) γ ω o L N k} = 0 := by
  refine le_antisymm ((measure_mono_ae ?_).trans measure_empty.le) zero_le
  filter_upwards [ae_transverse_bound P] with ω hω
  exact fun h => psurrAmpFail_canon_empty hη hη1 hγ ω hω o L N k h

end ImbrieModel.GraphRotation.ConnectorGraded.Prof
