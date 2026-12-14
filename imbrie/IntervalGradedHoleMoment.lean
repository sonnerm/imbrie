import imbrie.IntervalGradedHoleBridge
import imbrie.IntervalGradedRowSlopeFloor

/-! # The amplitude test of a one-child key with a hole, priced by its bridge

`law_holed_amplitude_failure`: for a new key of rotation `K+1` with seed `P`
and one child `Q` whose masks are separated, the probability that the run
passes through rotation `K+1`, the two numerators do not read the opposite
masks at the row `s`, and the amplitude test of the new key fails at `s`, is at
most

  `(|γ|·(2ε^19)^(order P − 1) · ε^(19·degree Q) · bridgeWeight / ε^(19·degree))^p · cost²`

for every `0 < p < 1`. Two divisors are integrated: the new key's own divisor
and the child's divisor at the row shifted by the seed's mask. The column
bound is `HoleSlope.columnV`; there is no hypothesis on (V).
-/

noncomputable section
open MBL Finset MeasureTheory BoundedMBL.Interaction BoundedMBL.DressedWindowMoment
open BoundedMBL (pad)
open scoped ENNReal
namespace ImbrieModel.GraphRotation.IntervalGraded.Hole
open GraphPhysicalClasses GraphPivotReservation GraphReadWindowColumn Column
open _root_.ImbrieModel.GraphRotation.IntervalGraded.Erased
attribute [local instance] Classical.propDecidable
variable {L N : ℕ} (γ : ℝ) (o : ℤ)

/-- The mask of a one-child key is the sum of the two masks. -/
theorem one_child_flip (K : ℕ) (j : Fin N)
    (c : (layer (generators (family L N K).toFamily (cut (K+1))) (family L N K).toFamily
      (j.val+1)).Label)
    (Q : (generators (family L N K).toFamily (cut (K+1))).Label) (hc : c.val.2 = {Q}) :
    (family L N (K+1)).flip (Sum.inr ⟨j,c⟩) =
      (family L N K).flip c.val.1 + (family L N K).flip Q.val := by
  change (family L N K).flip c.val.1 +
    (c.val.2.map (generators (family L N K).toFamily (cut (K+1))).flip).sum = _
  rw [hc, Multiset.map_singleton, Multiset.sum_singleton]
  rfl

/-- The price of a one-child key for any bound `Wb`, valid on the pass event,
on the change of the child's divisor under the seed's mask. -/
theorem law_holed_amplitude_failure_of_bridge (P : DisorderLaw) {ε : ℝ} (he : 0 < ε) (small : ε ≤ 1)
    (coupling : |γ| ≤ ε^19) (K : ℕ) (j : Fin N)
    (c : (layer (generators (family L N K).toFamily (cut (K+1))) (family L N K).toFamily
      (j.val+1)).Label)
    (Q : (generators (family L N K).toFamily (cut (K+1))).Label) (hc : c.val.2 = {Q})
    (s : Config L)
    {Wb : ℝ} (Wb0 : 0 ≤ Wb)
    (bridge : ∀ ω, passing γ ω o L N ε (K+1) →
      (∀ i : Fin L, |γ * transverse ω (o+i.val)| ≤ |γ|) →
      |gap (snapshot γ ω o L N physical K).energy ((family L N K).flip Q.val)
          (s + (family L N K).flip c.val.1) -
        gap (snapshot γ ω o L N physical K).energy ((family L N K).flip Q.val) s| ≤ Wb)
    (m : ℕ) (sites : Fin m → Fin L) (σ : ℕ → Config L)
    (path : ∀ i : Fin m, flip (σ i.val) (sites i) = σ (i.val+1))
    (inj : Function.Injective sites) (mid : ℕ)
    (start : σ 0 = s) (middle : σ mid = s + (family L N K).flip c.val.1)
    (stop : σ m = s + (family L N K).flip c.val.1 + (family L N K).flip Q.val)
    (zP zQ : Fin m) (hP : zP.val < mid) (hQ : mid ≤ zQ.val)
    (room : 15*(readBase*(22*Real.sqrt ε)) < 1/100)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let F := family L N K
    let a := F.flip Q.val
    let b := F.flip c.val.1
    let x : (family L N (K+1)).Label := Sum.inr ⟨j,c⟩
    let η := 198*(15*(readBase*(22*Real.sqrt ε))/(1-15*(readBase*(22*Real.sqrt ε))))
    law P {ω | passing γ ω o L N ε (K+1) ∧
        (snapshot γ ω o L N physical K).rows Q.val (s+b) =
          (snapshot γ ω o L N physical K).rows Q.val s ∧
        (snapshot γ ω o L N physical K).rows c.val.1 (s+a) =
          (snapshot γ ω o L N physical K).rows c.val.1 s ∧
        ¬ |(snapshot γ ω o L N physical (K+1)).rows x s /
            gap (snapshot γ ω o L N physical (K+1)).energy ((family L N (K+1)).flip x) s| ≤
          ε ^ (19 * (family L N (K+1)).degree x)} ≤
      ENNReal.ofReal ((|γ| * (2*ε^19)^(order L N K c.val.1 - 1) * ε^(19*F.degree Q.val) *
          Wb * (ε ^ (19 * (family L N (K+1)).degree x))⁻¹) ^ p) *
        cost ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (1/(2-η))) p ^ 2 := by
  intro F a b x η
  classical
  -- the column bound and the good pivots
  let v := fun i : Fin m => o + ((sites i).val : ℤ)
  have vinj : Function.Injective v := by
    intro i l h
    apply inj
    apply Fin.ext
    have h' : o+((sites i).val : ℤ) = o+((sites l).val : ℤ) := h
    omega
  let t := readBase*(22*Real.sqrt ε)
  have T0 : 0 ≤ t := mul_nonneg (zero_le_one.trans readBase_one_le)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg ε))
  have C0 : 0 ≤ 15*t/(1-15*t) := div_nonneg (by positivity) (by linarith)
  have η0 : 0 ≤ η := mul_nonneg (by norm_num) C0
  have η2 : η < 2 := GraphFloorResponse.column_lt_two room
  let good := onceVisited v \ overloadedWith v (kernel (cut (K+1)) (fun m => 7*m) t)
    (15*t/(1-15*t)) 32
  have col : Moment.ColumnV (fun ω k => (snapshot γ ω o L N (extended ε) k).energy) γ ε o (K+1)
      sites (fun i => σ i.val) good η :=
    HoleSlope.columnV (γ := γ) (o := o) ε L N (K+1) m sites (fun i => σ i.val) he small room
  have allgood (i : Fin m) : v i ∈ good := HoleSlope.injective_good v vinj _ C0 32 i
  -- the two divisors
  let eP := v zP
  let eQ := v zQ
  have zne : zP ≠ zQ := fun h => by rw [h] at hP; omega
  have ne : eP ≠ eQ := fun h => zne (vinj h)
  let S : Finset ℤ := {eP, eQ}
  have cases (u : S) : u.val = eP ∨ u.val = eQ := by
    exact (mem_insert.mp u.property).imp id mem_singleton.mp
  let lo' : ℤ → ℕ := fun e => if e = eP then 0 else mid
  let st' : ℤ → ℕ := fun e => if e = eP then K+1 else K
  let pv' : ℤ → Fin m := fun e => if e = eP then zP else zQ
  have midm : mid ≤ m := hQ.trans zQ.isLt.le
  have lo_le (e : ℤ) : lo' e ≤ m := by
    dsimp only [lo']; split_ifs <;> omega
  have lo_zero (e : ℤ) : lo' e = 0 ↔ e = eP := by
    dsimp only [lo']; split_ifs with h
    · simp [h]
    · constructor
      · intro z; omega
      · intro z; exact absurd z h
  have fits (u : S) : m ≤ m := le_rfl
  let J : S → Finset (Fin m) := fun u =>
    (Ico (lo' u.val) m).attachFin (fun _ hj => (mem_Ico.mp hj).2.trans_le (fits u))
  have memJ (u : S) (i : Fin m) : i ∈ J u ↔ lo' u.val ≤ i.val := by
    simp [J, mem_attachFin, mem_Ico, i.isLt]
  have zPmem (u : S) : zP ∈ J u ↔ u.val = eP := by
    rw [memJ, ← lo_zero]
    dsimp only [lo']
    split_ifs <;> omega
  have sub_of_le (u w : S) (le : lo' u.val ≤ lo' w.val) : J w ⊆ J u := by
    intro i hi
    rw [memJ] at hi ⊢
    exact le.trans hi
  have strict (u w : S) (h : J u ⊂ J w) : w.val = eP ∧ u.val ≠ eP := by
    have lt : lo' w.val < lo' u.val := by
      by_contra not
      exact h.2 (sub_of_le u w (not_lt.mp not))
    have wz : lo' w.val = 0 := by
      by_contra nz
      have hw : w.val ≠ eP := fun e => nz ((lo_zero _).mpr e)
      have hu : u.val ≠ eP := by
        intro e
        rw [(lo_zero _).mpr e] at lt
        omega
      have e1 : lo' w.val = mid := ite_eq_right hw
      have e2 : lo' u.val = mid := ite_eq_right hu
      omega
    refine ⟨(lo_zero _).mp wz, fun e => ?_⟩
    rw [(lo_zero _).mpr e] at lt
    omega
  have moment := Moment.law_endpoint_moment γ o P S ε L N (K+1) sites σ path
    (fun u => lo' u.val) (fun _ => m) (fun u => st' u.val) (fun u => lo_le u.val) fits
    (fun u => pv' u.val)
    (fun u => by dsimp only [st']; split_ifs <;> omega)
    (fun u => by
      dsimp only [pv']
      rcases cases u with h | h
      · rw [ite_eq_left h, h]
      · rw [ite_eq_right (by rw [h]; exact ne.symm), h])
    good
    (fun u => by rcases cases u with h | h <;> rw [h] <;> exact allgood _)
    (fun u => by
      rcases cases u with h | h <;> rw [h] <;> exact (mem_sdiff.mp (allgood _)).1)
    he coupling η0 η2 col hp0 hp1
    (fun u w => by
      rcases le_total (lo' u.val) (lo' w.val) with le | le
      · exact Or.inr (Or.inr (sub_of_le u w le))
      · exact Or.inr (Or.inl (sub_of_le w u le)))
    (fun u w h => by
      apply Subtype.ext
      have iff : u.val = eP ↔ w.val = eP := by
        rw [← zPmem u, ← zPmem w, show J u = J w from h]
      rcases cases u with hu | hu <;> rcases cases w with hw | hw
      · rw [hu, hw]
      · exact absurd (hw.symm.trans (iff.mp hu)) ne.symm
      · exact absurd (hu.symm.trans (iff.mpr hw)) ne.symm
      · rw [hu, hw])
    (fun u w h => by
      have := (strict u w h).1
      dsimp only [st']
      rw [ite_eq_left this]
      split_ifs <;> omega)
    (fun u => by
      rw [memJ]
      dsimp only [lo', pv']
      split_ifs
      · exact Nat.zero_le _
      · exact hQ)
    (fun e w h => by
      obtain ⟨he', hw⟩ := strict w e h
      rw [memJ]
      dsimp only [lo', pv']
      rw [ite_eq_left he', ite_eq_right hw]
      omega)
  -- the measurable majorant
  let A : Set Disorder := {ω | passing γ ω o L N ε (K+1)}
  have hA : MeasurableSet A := Moment.passing_measurable γ o ε he L N (K+1)
  let E1 := fun ω => (snapshot γ ω o L N (extended ε) (K+1)).energy
  let E0 := fun ω => (snapshot γ ω o L N (extended ε) K).energy
  have mE1 (u : Config L) : Measurable fun ω => E1 ω u :=
    (Moment.snapshot_measurable γ o ε L N (K+1)).1 u
  have mE0 (u : Config L) : Measurable fun ω => E0 ω u :=
    (Moment.snapshot_measurable γ o ε L N K).1 u
  let Y : Disorder → ℝ := fun ω => |E1 ω (σ m) - E1 ω (σ 0)|⁻¹
  let Z : Disorder → ℝ := fun ω => |E0 ω (σ m) - E0 ω (σ mid)|⁻¹
  have mY : Measurable Y := ((mE1 _).sub (mE1 _)).norm.inv
  have mZ : Measurable Z := ((mE0 _).sub (mE0 _)).norm.inv
  let θ := ε ^ (19 * (family L N (K+1)).degree x)
  have θ0 : 0 < θ := pow_pos he _
  let W := |γ| * (2*ε^19)^(order L N K c.val.1 - 1) * ε^(19*F.degree Q.val) *
    Wb
  have W0 : 0 ≤ W := mul_nonneg (by positivity) Wb0
  let C := W * θ⁻¹
  have C0' : 0 ≤ C := mul_nonneg W0 (inv_nonneg.mpr θ0.le)
  let G : Disorder → ℝ≥0∞ := fun ω => ENNReal.ofReal (Y ω ^ p) * ENNReal.ofReal (Z ω ^ p)
  have mG : Measurable G :=
    (ENNReal.measurable_ofReal.comp (mY.pow_const p)).mul
      (ENNReal.measurable_ofReal.comp (mZ.pow_const p))
  let Fm : Disorder → ℝ≥0∞ := fun ω => ENNReal.ofReal (C ^ p) * G ω
  have mF : Measurable Fm := mG.const_mul _
  have flipx : (family L N (K+1)).flip x = b + a := one_child_flip K j c Q hc
  have incl : ∀ᵐ ω ∂law P, ω ∈ {ω | passing γ ω o L N ε (K+1) ∧
        (snapshot γ ω o L N physical K).rows Q.val (s+b) =
          (snapshot γ ω o L N physical K).rows Q.val s ∧
        (snapshot γ ω o L N physical K).rows c.val.1 (s+a) =
          (snapshot γ ω o L N physical K).rows c.val.1 s ∧
        ¬ |(snapshot γ ω o L N physical (K+1)).rows x s /
            gap (snapshot γ ω o L N physical (K+1)).energy ((family L N (K+1)).flip x) s| ≤
          ε ^ (19 * (family L N (K+1)).degree x)} → ω ∈ {ω | 1 ≤ Fm ω} ∩ A := by
    filter_upwards [ae_transverse_bound P] with ω bound
    rintro ⟨pass, hb, hu, fail⟩
    refine ⟨?_, pass⟩
    have seed (i : Fin L) : |γ * transverse ω (o+i.val)| ≤ |γ| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (bound _)
    have ag1 : E1 ω = (snapshot γ ω o L N physical (K+1)).energy :=
      congrArg State.energy (Moment.snapshot_agrees γ o he ω L N (K+1) pass)
    have ag0 : E0 ω = (snapshot γ ω o L N physical K).energy :=
      congrArg State.energy (Moment.snapshot_agrees γ o he ω L N K pass.1)
    have hb' : (snapshot γ ω o L N physical K).rows Q.val (s + (family L N K).flip c.val.1) =
        (snapshot γ ω o L N physical K).rows Q.val s := hb
    have hu' : (snapshot γ ω o L N physical K).rows c.val.1 (s + (family L N K).flip Q.val) =
        (snapshot γ ω o L N physical K).rows c.val.1 s := hu
    have rowb : |(snapshot γ ω o L N physical (K+1)).rows x s| ≤
        W * |gap (snapshot γ ω o L N physical K).energy a (s+b)|⁻¹ := by
      have h := holed_row_of_bridge γ ω o (abs_nonneg γ) he small seed K pass j c Q hc s
        (bridge ω pass seed)
      simp only [hb', hu', sub_self, abs_zero, mul_zero, zero_mul, zero_add] at h
      exact h.trans_eq (by dsimp only [W]; ring)
    have large : θ < |(snapshot γ ω o L N physical (K+1)).rows x s /
        gap (snapshot γ ω o L N physical (K+1)).energy ((family L N (K+1)).flip x) s| :=
      not_le.mp fail
    have yEq : |gap (snapshot γ ω o L N physical (K+1)).energy ((family L N (K+1)).flip x) s|⁻¹
        = Y ω := by
      dsimp only [Y]
      rw [ag1, start, stop, flipx, gap, abs_sub_comm, add_assoc]
    have zEq : |gap (snapshot γ ω o L N physical K).energy a (s+b)|⁻¹ = Z ω := by
      dsimp only [Z]
      rw [ag0, middle, stop, gap, abs_sub_comm]
    rw [abs_div, div_eq_mul_inv, yEq] at large
    rw [zEq] at rowb
    have Y0 : 0 ≤ Y ω := inv_nonneg.mpr (abs_nonneg _)
    have Z0 : 0 ≤ Z ω := inv_nonneg.mpr (abs_nonneg _)
    have lt : θ < W * Z ω * Y ω := large.trans_le (mul_le_mul_of_nonneg_right rowb Y0)
    have one : 1 ≤ C * (Y ω * Z ω) := by
      have : 1 < θ⁻¹ * (W * Z ω * Y ω) := by
        rw [← inv_mul_cancel₀ θ0.ne']
        exact mul_lt_mul_of_pos_left lt (inv_pos.mpr θ0)
      dsimp only [C]
      nlinarith
    have onep : 1 ≤ C ^ p * (Y ω ^ p * Z ω ^ p) := by
      rw [← Real.mul_rpow Y0 Z0, ← Real.mul_rpow C0' (mul_nonneg Y0 Z0)]
      exact Real.one_le_rpow one hp0.le
    change 1 ≤ ENNReal.ofReal (C ^ p) * (ENNReal.ofReal (Y ω ^ p) * ENNReal.ofReal (Z ω ^ p))
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg Y0 _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg C0' _)]
    exact ENNReal.one_le_ofReal.mpr onep
  have markov : (law P).restrict A {ω | 1 ≤ Fm ω} ≤ (∫⁻ ω, Fm ω ∂(law P).restrict A) / 1 :=
    meas_ge_le_lintegral_div mF.aemeasurable one_ne_zero ENNReal.one_ne_top
  -- the moment of the two divisors
  have two : ∫⁻ ω, G ω ∂(law P).restrict A ≤
      cost ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (1/(2-η))) p ^ 2 := by
    have card : S.card = 2 := card_pair ne
    rw [card] at moment
    refine le_trans (le_of_eq ?_) moment
    refine setLIntegral_congr_fun hA fun ω hω => ?_
    have ag1 : E1 ω = (snapshot γ ω o L N physical (K+1)).energy :=
      congrArg State.energy (Moment.snapshot_agrees γ o he ω L N (K+1) hω)
    have ag0 : E0 ω = (snapshot γ ω o L N physical K).energy :=
      congrArg State.energy (Moment.snapshot_agrees γ o he ω L N K hω.1)
    let Gf : ℤ → ℝ≥0∞ := fun e =>
      ENNReal.ofReal ((|(snapshot γ ω o L N physical (st' e)).energy (σ m) -
        (snapshot γ ω o L N physical (st' e)).energy (σ (lo' e))|⁻¹) ^ p)
    change G ω = ∏ u : S, Gf u.val
    rw [Finset.prod_coe_sort S Gf, prod_pair ne]
    dsimp only [Gf, G, Y, Z, st', lo']
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right ne.symm, ite_eq_right ne.symm, ag1, ag0]
  calc law P _ ≤ law P ({ω | 1 ≤ Fm ω} ∩ A) := measure_mono_ae incl
    _ = (law P).restrict A {ω | 1 ≤ Fm ω} :=
        (Measure.restrict_apply (measurableSet_le measurable_const mF)).symm
    _ ≤ ∫⁻ ω, Fm ω ∂(law P).restrict A := by simpa using markov
    _ = ENNReal.ofReal (C ^ p) * ∫⁻ ω, G ω ∂(law P).restrict A :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right two _

theorem law_holed_amplitude_failure (P : DisorderLaw) {ε : ℝ} (he : 0 < ε) (small : ε ≤ 1)
    (coupling : |γ| ≤ ε^19) (K : ℕ) (j : Fin N)
    (c : (layer (generators (family L N K).toFamily (cut (K+1))) (family L N K).toFamily
      (j.val+1)).Label)
    (Q : (generators (family L N K).toFamily (cut (K+1))).Label) (hc : c.val.2 = {Q})
    (s : Config L)
    (sep : Disjoint (pad 1 (maskSites ((family L N K).flip Q.val)))
      (maskSites ((family L N K).flip c.val.1)))
    (m : ℕ) (sites : Fin m → Fin L) (σ : ℕ → Config L)
    (path : ∀ i : Fin m, flip (σ i.val) (sites i) = σ (i.val+1))
    (inj : Function.Injective sites) (mid : ℕ)
    (start : σ 0 = s) (middle : σ mid = s + (family L N K).flip c.val.1)
    (stop : σ m = s + (family L N K).flip c.val.1 + (family L N K).flip Q.val)
    (zP zQ : Fin m) (hP : zP.val < mid) (hQ : mid ≤ zQ.val)
    (room : 15*(readBase*(22*Real.sqrt ε)) < 1/100)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let F := family L N K
    let a := F.flip Q.val
    let b := F.flip c.val.1
    let x : (family L N (K+1)).Label := Sum.inr ⟨j,c⟩
    let η := 198*(15*(readBase*(22*Real.sqrt ε))/(1-15*(readBase*(22*Real.sqrt ε))))
    law P {ω | passing γ ω o L N ε (K+1) ∧
        (snapshot γ ω o L N physical K).rows Q.val (s+b) =
          (snapshot γ ω o L N physical K).rows Q.val s ∧
        (snapshot γ ω o L N physical K).rows c.val.1 (s+a) =
          (snapshot γ ω o L N physical K).rows c.val.1 s ∧
        ¬ |(snapshot γ ω o L N physical (K+1)).rows x s /
            gap (snapshot γ ω o L N physical (K+1)).energy ((family L N (K+1)).flip x) s| ≤
          ε ^ (19 * (family L N (K+1)).degree x)} ≤
      ENNReal.ofReal ((|γ| * (2*ε^19)^(order L N K c.val.1 - 1) * ε^(19*F.degree Q.val) *
          bridgeWeight L N |γ| ε K a b * (ε ^ (19 * (family L N (K+1)).degree x))⁻¹) ^ p) *
        cost ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (1/(2-η))) p ^ 2 :=
  law_holed_amplitude_failure_of_bridge γ o P he small coupling K j c Q hc s
    (bridgeWeight_nonneg (abs_nonneg γ) he.le K _ _)
    (fun ω pass seed => gap_change_le γ ω o (abs_nonneg γ) he.le small seed K pass.1 _ _ s sep)
    m sites σ path inj mid start middle stop zP zQ hP hQ room hp0 hp1

/-- Arithmetic of the price: a seed without hole charge of degree `d+1`, a
child of degree `dQ`, `h` charged hole sites, coupling `ε^20` and bridging
labels of order at least two. -/
theorem price_arith {γ ε bw cnt : ℝ} (he : 0 < ε) (hγ : |γ| ≤ ε^20)
    (hbw : bw ≤ 8 * |γ| * ε^19 * cnt) (bw0 : 0 ≤ bw) (cnt0 : 0 ≤ cnt) (d dQ h : ℕ)
    (hh : 19*h ≤ 40) :
    |γ| * (2*ε^19)^d * ε^(19*dQ) * bw * (ε^(19*(d+1+dQ+h)))⁻¹ ≤
      2^(d+3) * cnt * ε^(40-19*h) := by
  have e : ε^(19*(d+1+dQ+h)) * ε^(40-19*h) = ε^(19*d+19*dQ+59) := by
    rw [← pow_add]; congr 1; omega
  have bw' : bw ≤ 8*ε^20*ε^19*cnt := by
    refine hbw.trans ?_
    have : 0 ≤ ε^19*cnt := by positivity
    nlinarith
  have top : |γ| * (2*ε^19)^d * ε^(19*dQ) * bw ≤ 2^(d+3) * cnt * ε^(19*d+19*dQ+59) := by
    calc _ ≤ ε^20 * (2*ε^19)^d * ε^(19*dQ) * (8*ε^20*ε^19*cnt) := by gcongr
      _ = _ := by rw [mul_pow, ← pow_mul]; ring
  rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos he _)]
  refine top.trans_eq ?_
  rw [← e]; ring

/-- **Closed form for a seed without hole charge and at most two hole sites.**
With `|γ| ≤ ε^20` the price is `(2^(degree P + 2) · bridgeCount · ε^(40−19h))^p · cost²`:
exponent `21p` for a one-site hole and `2p` for a two-site hole. -/
theorem law_holed_amplitude_failure_closed (P : DisorderLaw) {ε : ℝ} (he : 0 < ε)
    (small : ε ≤ 1) (tiny : 2*ε^19 ≤ 1) (coupling : |γ| ≤ ε^20) (K : ℕ) (j : Fin N)
    (c : (layer (generators (family L N K).toFamily (cut (K+1))) (family L N K).toFamily
      (j.val+1)).Label)
    (Q : (generators (family L N K).toFamily (cut (K+1))).Label) (hc : c.val.2 = {Q})
    (s : Config L)
    (sep : Disjoint (pad 1 (maskSites ((family L N K).flip Q.val)))
      (maskSites ((family L N K).flip c.val.1)))
    (m : ℕ) (sites : Fin m → Fin L) (σ : ℕ → Config L)
    (path : ∀ i : Fin m, flip (σ i.val) (sites i) = σ (i.val+1))
    (inj : Function.Injective sites) (mid : ℕ)
    (start : σ 0 = s) (middle : σ mid = s + (family L N K).flip c.val.1)
    (stop : σ m = s + (family L N K).flip c.val.1 + (family L N K).flip Q.val)
    (zP zQ : Fin m) (hP : zP.val < mid) (hQ : mid ≤ zQ.val)
    (room : 15*(readBase*(22*Real.sqrt ε)) < 1/100)
    (full : order L N K c.val.1 = (family L N K).degree c.val.1)
    (h : ℕ) (hh : 19*h ≤ 40)
    (deg : (family L N (K+1)).degree (Sum.inr ⟨j,c⟩) =
      (family L N K).degree c.val.1 + (family L N K).degree Q.val + h)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let F := family L N K
    let a := F.flip Q.val
    let b := F.flip c.val.1
    let x : (family L N (K+1)).Label := Sum.inr ⟨j,c⟩
    let η := 198*(15*(readBase*(22*Real.sqrt ε))/(1-15*(readBase*(22*Real.sqrt ε))))
    law P {ω | passing γ ω o L N ε (K+1) ∧
        (snapshot γ ω o L N physical K).rows Q.val (s+b) =
          (snapshot γ ω o L N physical K).rows Q.val s ∧
        (snapshot γ ω o L N physical K).rows c.val.1 (s+a) =
          (snapshot γ ω o L N physical K).rows c.val.1 s ∧
        ¬ |(snapshot γ ω o L N physical (K+1)).rows x s /
            gap (snapshot γ ω o L N physical (K+1)).energy ((family L N (K+1)).flip x) s| ≤
          ε ^ (19 * (family L N (K+1)).degree x)} ≤
      ENNReal.ofReal ((2^(F.degree c.val.1 + 2) * (bridgeCount L N K a b : ℝ) *
          ε^(40-19*h)) ^ p) *
        cost ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (1/(2-η))) p ^ 2 := by
  intro F a b x η
  have c19 : |γ| ≤ ε^19 := coupling.trans (pow_le_pow_of_le_one he.le small (by norm_num))
  refine (law_holed_amplitude_failure γ o P he small c19 K j c Q hc s sep m sites σ path inj
    mid start middle stop zP zQ hP hQ room hp0 hp1).trans ?_
  have bw0 := bridgeWeight_nonneg (L := L) (N := N) (abs_nonneg γ) he.le K a b
  have hbw := bridgeWeight_le (L := L) (N := N) (abs_nonneg γ) he.le tiny K a b
  have pos : 1 ≤ F.degree c.val.1 := (cut_pos K).trans (lower L N K c.val.1)
  obtain ⟨d, hd⟩ : ∃ d, F.degree c.val.1 = d+1 := ⟨F.degree c.val.1 - 1, by omega⟩
  have key := price_arith (γ := γ) he coupling hbw bw0 (Nat.cast_nonneg _) d
    (F.degree Q.val) h hh
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow (mul_nonneg (mul_nonneg (by positivity) bw0) (by positivity)) _ hp0.le
  change |γ| * (2*ε^19)^(order L N K c.val.1 - 1) * ε^(19*F.degree Q.val) *
      bridgeWeight L N |γ| ε K a b * (ε ^ (19 * (family L N (K+1)).degree x))⁻¹ ≤
    2^(F.degree c.val.1 + 2) * (bridgeCount L N K a b : ℝ) * ε^(40-19*h)
  rw [full, deg, hd]
  simpa using key

end ImbrieModel.GraphRotation.IntervalGraded.Hole
