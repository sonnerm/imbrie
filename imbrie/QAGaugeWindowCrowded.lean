import imbrie.QAGaugeWindowMajor
import imbrie.QAGaugeWindowCap
import imbrie.QAGaugeWindowWeights
import imbrie.QPTwoCopyAverage

/-! Crowded shell estimates adapted from AstraCrowded. Only the sizes of
records whose physical booking lies in the local pass domain are needed. -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW

namespace QAGauge

variable {L : ℕ}

private theorem abs_prod_map {ι : Type*} (l : List ι) (f : ι → ℝ) :
    |(l.map f).prod| = (l.map fun x => |f x|).prod := by
  induction l with
  | nil => simp
  | cons x l ih => simp [abs_mul, ih]

/-- The completed-state convex average preserves a uniform pure-label norm bound.
Its core gates may vary anywhere in `[0,1]`. -/
theorem norm_shellS_le_of_pure (P : Params) (cs : I1WPrim.Units L)
    (hd : cs.Pairwise (fun c c' => Disjoint c.1 c'.1))
    (hg : ∀ c ∈ cs, 0 ≤ c.2 ∧ c.2 ≤ 1) (X : State L) (i : X.ord.idx)
    (t : ShellIx X.aIdx) {M : ℝ} (h : ∀ y : Config L, ‖Weak.A P { X with plus := y } i t‖ ≤ M) :
    ‖I1WPrim.shellS P cs X i t‖ ≤ M := by
  unfold I1WPrim.shellS
  simpa only [smul_zero, Finset.sum_const_zero, sub_zero] using
    TwoCopyAverage.average_two cs hd hg X.plus (fun _ => (0 : Op L))
      (fun y => Weak.A P { X with plus := y } i t)
      (fun y => by simpa only [sub_zero] using h y)

/-- Crowding arithmetic with its full grade-dependent margin. This uses only
the actual connector norms, and needs no table estimate or diagonality assumption. -/
theorem shellS_le {P : Params} {X : State L} (hP : P.Valid) (h4 : J4 P X)
    (cs : I1WPrim.Units L) (hd : cs.Pairwise (fun c c' => Disjoint c.1 c'.1))
    (hg : ∀ c ∈ cs, 0 ≤ c.2 ∧ c.2 ≤ 1) {i : X.ord.idx}
    (hc : Weak.Crowded P X i) {t : ShellIx X.aIdx} (ht : t ∈ Weak.shells X i)
    (hord : ‖(X.ord.entry i).op‖ ≤ |(X.ord.entry i).weight| * P.Γ ^ (X.ord.entry i).grade)
    (hconn : ∀ j ∈ t.conns, ‖(X.atom j).op‖ ≤ |(X.atom j).weight| * P.Γ ^ (X.atom j).grade)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hrq : ρ ≤ P.rq L X.part (X.ord.entry i).book X.k) (haux : P.ε ≤ P.δaux)
    (hsmall : 2 * PZ.Ksh P.χ * (ρ⁻¹) ^ 3 *
      P.ε ^ (2 + ((P.B - 1) * (1 - P.β) - 3 - 3 * P.κ) * (X.ord.entry i).grade) ≤ P.Ksh) :
    ‖I1WPrim.shellS P cs X i t‖ ≤ |Weak.tWeight P X i t| * P.γ ^ Weak.tGrade P X i t := by
  have hδ : 0 < P.δ (X.ord.entry i).grade := Real.rpow_pos_of_pos hP.ε_pos _
  have hwin : ρ * P.δ (X.ord.entry i).grade ≤ Weak.win P X i :=
    mul_le_mul_of_nonneg_right hrq hδ.le
  have hwpos := (mul_pos hρ hδ).trans_le hwin
  have hreset := Weak.reset_le_grade P X hP (h4.ord i)
  have hβ : (Weak.reset P X i : ℝ) ≤ P.β * (X.ord.entry i).grade := by
    have ht := Weak.reset_le_floor P X hP hc (h4.ord i)
    exact (Nat.cast_le.mpr ht).trans (Nat.floor_le (by positivity [hP.β_pos]))
  have hgrade := PZ.grade_add_conn_sum_le hP h4 i ht
  have hgrade' : (((t.conns.map fun j => (X.atom j).grade).sum + 2 : ℕ) : ℝ) ≤
      ((2 * (X.ord.entry i).grade : ℕ) : ℝ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hH : I1Shell.CrowdHyp P.ε P.κ P.B P.β P.δaux P.Ksh (PZ.Ksh P.χ) ρ
      (Weak.win P X i) (X.ord.entry i).grade (Weak.reset P X i)
      (t.conns.map fun j => (X.atom j).grade).sum :=
    ⟨hP.ε_pos, hP.ε_lt_one.le, hP.κ_pos.le, hP.one_lt_B.le, haux, hρ, hρ1, hwin,
      PZ.Ksh_nonneg P.χ, hsmall, hreset, hβ, by exact_mod_cast hgrade'⟩
  apply norm_shellS_le_of_pure P cs hd hg X i t
  intro y
  let Xy : State L := { X with plus := y }
  have hpure : ‖Weak.A P Xy i t‖ ≤ PZ.Ksh P.χ * ((Weak.win P X i)⁻¹) ^
      (t.conns.length + 1) * ‖Weak.goff X i‖ * (t.conns.map fun j => ‖(X.atom j).op‖).prod := by
    have he : PZ.ShellIx.res t = t.conns.length + 1 := by cases t <;> rfl
    have hA := PZ.T2g_general P.χ Xy i (δ := Weak.win P X i) hwpos t
    have hw : Weak.win P Xy i = Weak.win P X i := rfl
    rw [he, ← hw, PZ.Ad_eq_A P Xy i t (hw ▸ hwpos.ne')] at hA
    exact hA
  have hgoff : ‖Weak.goff X i‖ ≤ 2 * (|(X.ord.entry i).weight| * P.Γ ^ (X.ord.entry i).grade) :=
    (PX.NormR.norm_goff_le i).trans (mul_le_mul_of_nonneg_left hord (by norm_num))
  have h := I1Shell.crowded_arith t.conns (fun j => |(X.atom j).weight|)
    (fun j => ‖(X.atom j).op‖) (fun j => (X.atom j).grade)
    hH (ShellIx.conns_length t) (norm_nonneg _) hgoff (fun _ _ => norm_nonneg _) hconn hpure
  refine h.trans_eq ?_
  unfold Weak.tWeight Weak.tGrade
  rw [← abs_prod_map]
  have hK : 0 ≤ P.Ksh := by linarith [hP.Ksh]
  have haux' : 0 ≤ P.δaux := hP.ε_pos.le.trans haux
  simp only [abs_mul, abs_of_nonneg hK, abs_of_nonneg (pow_nonneg haux' _)]
  rfl

/-- The stronger `γ`-majorant implies the bound used by the size induction. -/
theorem majorant_le {P : Params} (hP : P.Valid) (X : State L) (i : X.ord.idx)
    (t : ShellIx X.aIdx) :
    |Weak.tWeight P X i t| * P.γ ^ Weak.tGrade P X i t ≤
      |Weak.tWeight P X i t| * P.Γ ^ Weak.tGrade P X i t := by
  have hγ : 0 ≤ P.γ := Real.rpow_nonneg hP.ε_pos.le _
  have hγΓ : P.γ ≤ P.Γ :=
    Real.rpow_le_rpow_of_exponent_ge hP.ε_pos hP.ε_lt_one.le (by linarith)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ hγΓ _) (abs_nonneg _)

/-- A sufficient radius floor at the canonical family when `ε ≤ 1/4`.
The exponent spends the grade-40 crowding margin, reserving an exponent of
one half to pay the factor of two in the kernel bound. -/
def radiusFloor (ε : ℝ) : ℝ := ε ^ (212497 / 15000 : ℝ)

theorem radiusFloor_small {P : Params} (hmeta : P = { QPConstEx.PT P.ε with rq := P.rq })
    (hε : 0 < P.ε) (hquarter : P.ε ≤ 1 / 4) {n : ℕ} (hn : 40 ≤ n) :
    2 * PZ.Ksh P.χ * ((radiusFloor P.ε)⁻¹) ^ 3 *
      P.ε ^ (2 + ((P.B - 1) * (1 - P.β) - 3 - 3 * P.κ) * n) ≤ P.Ksh := by
  have hB : P.B = 162 := congrArg Params.B hmeta
  have hβ : P.β = 39 / 40 := congrArg Params.β hmeta
  have hκ : P.κ = QPConstEx.κT := congrArg Params.κ hmeta
  have hχ : P.χ = Birth.Stage.Cutoff.witness := congrArg Params.χ hmeta
  have hK : P.Ksh = PZ.Ksh P.χ := by
    rw [hχ]
    exact congrArg Params.Ksh hmeta
  have hK0 : 0 ≤ P.Ksh := hK ▸ PZ.Ksh_nonneg P.χ
  have hp : (radiusFloor P.ε)⁻¹ ^ (3 : ℕ) = P.ε ^ (-212497 / 5000 : ℝ) := by
    unfold radiusFloor
    rw [← Real.rpow_neg hε.le, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    congr 1
    norm_num
  let e : ℝ := 2 + ((P.B - 1) * (1 - P.β) - 3 - 3 * P.κ) * n
  have he : (1 / 2 : ℝ) ≤ -212497 / 5000 + e := by
    have hn' : (40 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [e]
    rw [hB, hβ, hκ]
    norm_num [QPConstEx.κT]
    linarith
  have hsqrt : P.ε ^ (1 / 2 : ℝ) ≤ 1 / 2 := by
    calc P.ε ^ (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hε.le hquarter (by norm_num)
    _ = _ := by rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1)]; norm_num
  have hpow := (Real.rpow_le_rpow_of_exponent_ge hε (hquarter.trans (by norm_num)) he).trans hsqrt
  change 2 * PZ.Ksh P.χ * ((radiusFloor P.ε)⁻¹) ^ 3 * P.ε ^ e ≤ P.Ksh
  rw [← hK, hp]
  calc 2 * P.Ksh * P.ε ^ (-212497 / 5000 : ℝ) * P.ε ^ e =
      P.Ksh * (2 * (P.ε ^ (-212497 / 5000 : ℝ) * P.ε ^ e)) := by ring
    _ = P.Ksh * (2 * P.ε ^ (-212497 / 5000 + e)) := by rw [← Real.rpow_add hε]
    _ ≤ P.Ksh * 1 := mul_le_mul_of_nonneg_left (by linarith) hK0
    _ = P.Ksh := mul_one _

/-- A crowded record at the parameters of record is at least grade 40. -/
theorem crowded_grade_ge {P : Params} {X : State L} (hmeta : P = {QPConstEx.PT P.ε with rq := P.rq})
    (h4 : J4 P X) {i : X.ord.idx} (hc : Weak.Crowded P X i) : 40 ≤ (X.ord.entry i).grade := by
  have ha : P.a = QPConstEx.aT := congrArg Params.a hmeta
  have hk : P.kc = 1 := congrArg Params.kc hmeta
  have h := hc.1
  rw [hk] at h
  have hk' : 1 ≤ X.k := by exact_mod_cast h
  have h1 : 40 ≤ P.a X.k := by
    rw [ha, ← QPConstEx.aT_one]
    exact QPConstEx.aT_strictMono.monotone hk'
  exact h1.trans (h4.ord i)

/-- The crowded primitive estimate on the actual completed pass of a state
with the canonical parameters and the quantitative radius floor. -/
theorem completed_PT {P : Params} {Y : GState L} (par : I1FRun.Params)
    {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ}
    (hmeta : P = { QPConstEx.PT P.ε with rq := P.rq })
    (hP : P.Valid) (hquarter : P.ε ≤ 1 / 4) (haux : P.ε ≤ P.δaux)
    (h4 : J4 P Y.st) {V : Finset (Fin L)} (ho : Major V Y P.Γ)
    (hw : NonnegWeights Y) (ha : I1RPShell.Book Y)
    (hd : (I1WPrim.coreUnits (L := L) F gt).Pairwise (fun c c' => Disjoint c.1 c'.1))
    (hg : ∀ c ∈ I1WPrim.coreUnits (L := L) F gt, 0 ≤ c.2 ∧ c.2 ≤ 1)
    (hr : ∀ i, radiusFloor P.ε ≤ P.rq L Y.st.part (Y.st.ord.entry i).book Y.st.k)
    (t : QULocNF.AccN P Y.st (QUNv.lF P Y)) (hc : Weak.Crowded P Y.st t.1.1)
    (hv : Y.st.part.phys (QULocNF.tbN P Y.st (QUNv.lF P Y) t) ⊆ V) :
    ‖rawShell (I1WTRun.compPrimT par P F gt Y.st) t‖ ≤ radius t := by
  have ht : t.1.2 ∈ Weak.shells Y.st t.1.1 :=
    (Finset.mem_filter.mp ((I1JNat.mem_accSet P Y.st (QUNv.lF P Y) t.1).mp t.2).2).1
  have hconn : ∀ j ∈ t.1.2.conns,
      ‖(Y.st.atom j).op‖ ≤ |(Y.st.atom j).weight| * P.Γ ^ (Y.st.atom j).grade :=
    fun j hj => ho.positive j (PZ.isPos_of_mem_conn Y.st t.1.1 (PZ.mem_conn_of_mem_shells Y.st t.1.1 ht hj))
      ((Y.st.part.phys_mono (QUTreeWord.conn_sub_tBook _ _ _ hj)).trans hv)
  have hsub := (Y.st.part.phys_mono (QUTreeWord.book_sub_tBook Y.st t.1.1 t.1.2)).trans hv
  have hord := ho.ord t.1.1 (Finset.insert_subset (hsub (ha.anchor _)) hsub)
  have hρ : 0 < radiusFloor P.ε := Real.rpow_pos_of_pos hP.ε_pos _
  have hρ1 : radiusFloor P.ε ≤ 1 := Real.rpow_le_one hP.ε_pos.le hP.ε_lt_one.le (by norm_num [radiusFloor])
  have hsmall := radiusFloor_small hmeta hP.ε_pos hquarter (crowded_grade_ge hmeta h4 hc)
  have hm := (shellS_le hP h4 _ hd hg hc ht hord hconn hρ hρ1 (hr _) haux hsmall).trans
    (majorant_le hP Y.st t.1.1 t.1.2)
  rw [abs_of_nonneg (show 0 ≤ Weak.tWeight P Y.st t.1.1 t.1.2 from hw.shell hP t)] at hm
  exact hm


end QAGauge
