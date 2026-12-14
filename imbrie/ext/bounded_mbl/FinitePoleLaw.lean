import imbrie.ext.bounded_mbl.EndpointResampling
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Analysis.Polynomial.Basic

/-! # Weak-type estimate for a signed sum of simple poles with positive residues -/

open Polynomial MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace BoundedMBL
namespace PoleLaw

private def base (S : Finset ℝ) := ∏ a ∈ S, (X - C a : ℝ[X])
private def shifted (S : Finset ℝ) (w : ℝ → ℝ) :=
  base S - ∑ a ∈ S, C (w a) * base (S.erase a)

private lemma base_monic (S : Finset ℝ) : (base S).IsMonicOfDegree S.card :=
  ⟨natDegree_finsetProd_X_sub_C_eq_card .., monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a⟩

private lemma shifted_monic (S : Finset ℝ) (w : ℝ → ℝ) (hs : S.Nonempty) :
    (shifted S w).IsMonicOfDegree S.card := by
  apply (base_monic S).sub
  have b := natDegree_sum_le_of_forall_le (n := S.card-1) S
    (fun a => C (w a) * base (S.erase a)) (fun a ha => by
      apply (natDegree_C_mul_le ..).trans
      rw [(base_monic _).natDegree_eq,Finset.card_erase_of_mem ha])
  exact b.trans_lt (Nat.sub_lt (Finset.card_pos.mpr hs) (by decide))

private lemma at_pole (S : Finset ℝ) (w : ℝ → ℝ) {a : ℝ} (ha : a ∈ S) :
    (shifted S w).eval a = -(w a) * ∏ b ∈ S.erase a, (a-b) := by
  simp only [shifted,base,eval_sub,eval_prod,eval_X,eval_C,eval_finsetSum,eval_mul]
  have zero (T : Finset ℝ) (h : a ∈ T) : ∏ b ∈ T, (a-b) = 0 :=
    Finset.prod_eq_zero h (sub_self a)
  rw [zero S ha,Finset.sum_eq_single a]
  · ring
  · intro b hb ne
    rw [zero _ (Finset.mem_erase.mpr ⟨ne.symm,ha⟩),mul_zero]
  · exact fun h => (h ha).elim

private lemma at_regular (S : Finset ℝ) (w : ℝ → ℝ) {x : ℝ} (hx : x ∉ S) :
    (shifted S w).eval x = (∏ b ∈ S, (x-b)) * (1 - ∑ a ∈ S, w a/(x-a)) := by
  simp only [shifted,base,eval_sub,eval_prod,eval_X,eval_C,eval_finsetSum,eval_mul,mul_sub,mul_one,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.mul_prod_erase S (fun b => x-b) ha]
  have ne : x-a ≠ 0 := sub_ne_zero.mpr (fun e => hx (e ▸ ha))
  field_simp

private lemma next_root (S : Finset ℝ) (w : ℝ → ℝ) (pos : ∀ a ∈ S, 0 < w a)
    (a : ℝ) (ha : a ∈ S) : ∃ r, a < r ∧ (∀ b ∈ S, a < b → r < b) ∧ (shifted S w).eval r=0 := by
  let Q := shifted S w
  let T := S.filter (a < ·)
  by_cases hn : T.Nonempty
  · let b := T.min' hn
    obtain ⟨hb,lt⟩ := Finset.mem_filter.mp (T.min'_mem hn)
    have eqb : b ∈ S := hb
    have ab : a < b := lt
    have next (c) (hc : c ∈ S) (ac : a<c) : b ≤ c := T.min'_le _ (Finset.mem_filter.mpr ⟨hc,ac⟩)
    have hp : Q.eval a * Q.eval b < 0 := by
      rw [show Q=shifted S w from rfl,at_pole S w ha,at_pole S w eqb,
        ← Finset.mul_prod_erase (S.erase a) (fun c => a-c) (Finset.mem_erase.mpr ⟨ab.ne',eqb⟩),
        ← Finset.mul_prod_erase (S.erase b) (fun c => b-c) (Finset.mem_erase.mpr ⟨ab.ne,ha⟩),
        show (S.erase b).erase a = (S.erase a).erase b by ext; simp [and_left_comm]]
      have hpos : 0 < ∏ c ∈ (S.erase a).erase b, ((a-c)*(b-c)) := by
        apply Finset.prod_pos
        intro c hc
        obtain ⟨cb,ca,hc'⟩ := (show c≠b ∧ c≠a ∧ c∈S by simpa using hc)
        rcases lt_or_gt_of_ne ca with low|high
        · exact mul_pos (sub_pos.mpr low) (sub_pos.mpr (low.trans ab))
        · exact mul_pos_of_neg_of_neg (sub_neg.mpr high) (sub_neg.mpr ((next c hc' high).lt_of_ne cb.symm))
      rw [Finset.prod_mul_distrib] at hpos
      have neg := mul_neg_of_neg_of_pos (sub_neg.mpr ab) (sub_pos.mpr ab)
      convert mul_neg_of_neg_of_pos neg (mul_pos (mul_pos (pos a ha) (pos b eqb)) hpos) using 1
      ring
    have existsZero : ∃ r ∈ Set.Icc a b, Q.eval r=0 := by
      rcases mul_neg_iff.mp hp with ⟨ap,bn⟩|⟨an,bp⟩
      · exact intermediate_value_Icc' ab.le Q.continuous.continuousOn ⟨bn.le,ap.le⟩
      · exact intermediate_value_Icc ab.le Q.continuous.continuousOn ⟨an.le,bp.le⟩
    obtain ⟨r,hr,zero⟩ := existsZero
    have na : a ≠ r := fun e => by rw [← e] at zero; simp [zero] at hp
    have nb : r ≠ b := fun e => by rw [e] at zero; simp [zero] at hp
    exact ⟨r,hr.1.lt_of_ne na,fun c hc h => (hr.2.lt_of_ne nb).trans_le (next c hc h),zero⟩
  · have last (b) (hb : b ∈ S) : b ≤ a := le_of_not_gt fun h => hn ⟨b,Finset.mem_filter.mpr ⟨hb,h⟩⟩
    have neg : Q.eval a < 0 := by
      rw [show Q=shifted S w from rfl,at_pole S w ha]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (pos a ha)) (Finset.prod_pos fun b hb =>
        sub_pos.mpr ((last b (Finset.mem_erase.mp hb).2).lt_of_ne (Finset.mem_erase.mp hb).1))
    have mon := shifted_monic S w ⟨a,ha⟩
    have deg : 0 < Q.degree := by
      rw [degree_eq_natDegree mon.monic.ne_zero,mon.natDegree_eq]
      exact_mod_cast Finset.card_pos.mpr (show S.Nonempty from ⟨a,ha⟩)
    have tend := Q.tendsto_atTop_of_leadingCoeff_nonneg deg (by rw [mon.monic.leadingCoeff]; norm_num)
    obtain ⟨b,ab,bp⟩ := ((Filter.eventually_gt_atTop a).and (tend.eventually_gt_atTop 0)).exists
    obtain ⟨r,hr,zero⟩ := intermediate_value_Icc ab.le Q.continuous.continuousOn ⟨neg.le,bp.le⟩
    exact ⟨r,hr.1.lt_of_ne (fun e => by rw [← e] at zero; linarith),fun c hc ac => ((last c hc).not_gt ac).elim,zero⟩

private lemma interlaced (S : Finset ℝ) (w : ℝ → ℝ) (pos : ∀ a ∈ S, 0 < w a) :
    ∃ r : ℝ → ℝ, (∀ a ∈ S, a<r a ∧ (∀ b ∈ S, a<b → r a<b) ∧ (shifted S w).eval (r a)=0) ∧
      ∑ a ∈ S, (r a-a) = ∑ a ∈ S,w a := by
  classical
  by_cases hs : S.Nonempty
  · choose f hf using fun a : S => next_root S w pos a a.property
    let r (x : ℝ) := if hx : x ∈ S then f ⟨x,hx⟩ else x
    have prop (a) (ha : a ∈ S) := hf ⟨a,ha⟩
    have h (a) (ha : a ∈ S) : a<r a ∧ (∀ b ∈ S, a<b → r a<b) ∧ (shifted S w).eval (r a)=0 := by
      simpa [r,ha] using prop a ha
    refine ⟨r,h,?_⟩
    let R := ∏ a ∈ S,(X - C (r a) : ℝ[X])
    have mono : R.IsMonicOfDegree S.card :=
      ⟨natDegree_finsetProd_X_sub_C_eq_card .., monic_prod_of_monic _ _ fun a _ => monic_X_sub_C _⟩
    have inj : Function.Injective (fun a : S => r a) := by
      intro a b eq
      apply Subtype.ext
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact (ne_of_lt (((h _ a.property).2.1 _ b.property lt).trans (h _ b.property).1)) eq
      · exact (ne_of_lt (((h _ b.property).2.1 _ a.property gt).trans (h _ a.property).1)) eq.symm
    have factor : shifted S w = R := by
      apply sub_eq_zero.mp
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj
      · intro a
        rw [eval_sub,(h _ a.property).2.2,show R.eval (r a)=0 by
          simp only [R,eval_prod,eval_sub,eval_X,eval_C]; exact Finset.prod_eq_zero a.property (sub_self _),sub_self]
      · rw [Fintype.card_coe]
        exact (shifted_monic S w hs).natDegree_sub_lt (Finset.card_pos.mpr hs).ne' mono
    have coef := congrArg (fun P : ℝ[X] => P.coeff (S.card-1)) factor
    change (shifted S w).coeff (S.card-1) = R.coeff (S.card-1) at coef
    have top (a) (ha : a ∈ S) : (base (S.erase a)).coeff (S.card-1)=1 := by
      rw [← Finset.card_erase_of_mem ha,← (base_monic _).natDegree_eq]
      exact (base_monic _).monic.coeff_natDegree
    simp only [shifted,coeff_sub,finsetSum_coeff,coeff_C_mul,base,R,
      prod_X_sub_C_coeff_card_pred S _ (Finset.card_pos.mpr hs)] at coef
    change -(∑ a ∈ S,a) - (∑ a ∈ S,w a * (base (S.erase a)).coeff (S.card-1)) = -(∑ a ∈ S,r a) at coef
    have eqsum : ∑ a ∈ S, w a * (base (S.erase a)).coeff (S.card-1) = ∑ a ∈ S,w a :=
      Finset.sum_congr rfl fun a ha => by rw [top a ha,mul_one]
    rw [eqsum] at coef
    rw [Finset.sum_sub_distrib]; linarith
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hs,Finset.notMem_empty,IsEmpty.forall_iff,implies_true,Finset.sum_empty,and_self]
    exact ⟨id,trivial⟩

/-- One-sided Boole bound for the signed resolvent on the entire real line. -/
theorem volume_ge_one (S : Finset ℝ) (w : ℝ → ℝ) (pos : ∀ a ∈ S, 0 < w a) :
    volume {x : ℝ | 1 ≤ ∑ a ∈ S, w a/(x-a)} ≤ ENNReal.ofReal (∑ a ∈ S,w a) := by
  classical
  obtain ⟨r,hr,widths⟩ := interlaced S w pos
  have cover : {x : ℝ | 1 ≤ ∑ a ∈ S, w a/(x-a)} ⊆ ⋃ a ∈ S, Set.Icc a (r a) := by
    intro x hit
    change 1 ≤ ∑ a ∈ S, w a/(x-a) at hit
    simp only [Set.mem_iUnion,Set.mem_Icc]
    by_cases hx : x ∈ S
    · exact ⟨x,hx,le_rfl,(hr x hx).1.le⟩
    let T := S.filter (· < x)
    have nonempty : T.Nonempty := by
      by_contra h
      have le (a) (ha : a ∈ S) : x ≤ a := le_of_not_gt fun lt => h ⟨a,Finset.mem_filter.mpr ⟨ha,lt⟩⟩
      have := Finset.sum_nonpos (s := S) fun a ha =>
        div_nonpos_of_nonneg_of_nonpos (pos a ha).le (sub_nonpos.mpr (le a ha))
      linarith
    let a := T.max' nonempty
    obtain ⟨ha,ax⟩ : a∈S ∧ a<x := Finset.mem_filter.mp (T.max'_mem nonempty)
    refine ⟨a,ha,ax.le,?_⟩
    by_contra! rx
    have nr : r a ∉ S := fun mem => lt_irrefl _ ((hr a ha).2.1 _ mem (hr a ha).1)
    have nz : ∏ b ∈ S,(r a-b) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b hb =>
      sub_ne_zero.mpr fun eq => nr (eq ▸ hb)
    have zero := (hr a ha).2.2
    rw [at_regular S w nr,mul_eq_zero] at zero
    have one := zero.resolve_left nz
    have lt : ∑ b ∈ S,w b/(x-b) < ∑ b ∈ S,w b/(r a-b) := by
      apply Finset.sum_lt_sum_of_nonempty ⟨a,ha⟩
      intro b hb
      have den : 0 < (r a-b)*(x-b) := by
        by_cases bx : b<x
        · have ba : b≤a := T.le_max' b (Finset.mem_filter.mpr ⟨hb,bx⟩)
          exact mul_pos (sub_pos.mpr (ba.trans_lt (hr a ha).1)) (sub_pos.mpr bx)
        · have xb := (le_of_not_gt bx).lt_of_ne (fun eq => hx (eq ▸ hb))
          exact mul_pos_of_neg_of_neg (sub_neg.mpr (rx.trans xb)) (sub_neg.mpr xb)
      apply sub_pos.mp
      have e : w b/(r a-b)-w b/(x-b) = w b*(x-r a)/((r a-b)*(x-b)) := by
        field_simp [left_ne_zero_of_mul den.ne',right_ne_zero_of_mul den.ne']
        ring
      rw [e]
      exact div_pos (mul_pos (pos b hb) (sub_pos.mpr rx)) den
    linarith
  calc
    _ ≤ volume (⋃ a ∈ S, Set.Icc a (r a)) := measure_mono cover
    _ ≤ ∑ a ∈ S, volume (Set.Icc a (r a)) := measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal (∑ a ∈ S,w a) := by
      simp only [Real.volume_Icc]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a ha => sub_nonneg.mpr (hr a ha).1.le),widths]

/-- Repeated spectral labels are combined into one residue at each pole. -/
theorem volume_ge {ι : Type*} [Fintype ι] (p w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    {t : ℝ} (ht : 0 < t) :
    volume {x : ℝ | t ≤ ∑ j, w j/(x-p j)} ≤ ENNReal.ofReal ((∑ j,w j)/t) := by
  classical
  let A := Finset.univ.image p
  let W (a : ℝ) := ∑ j ∈ Finset.univ.filter (fun j => p j=a), w j/t
  let S := A.filter (fun a => 0 < W a)
  have pos a (ha : a∈S) := (Finset.mem_filter.mp ha).2
  have grp (f : ℝ → ℝ) : ∑ a ∈ S,W a*f a = ∑ j,(w j/t)*f (p j) := by
    calc
      _ = ∑ a ∈ A,W a*f a := by
        apply Finset.sum_subset (Finset.filter_subset ..)
        intro a ha absent
        have nonpos : ¬ 0 < W a := fun h => absent (Finset.mem_filter.mpr ⟨ha,h⟩)
        have nonneg : 0 ≤ W a := Finset.sum_nonneg fun j _ => div_nonneg (hw j) ht.le
        rw [le_antisymm (le_of_not_gt nonpos) nonneg,zero_mul]
      _ = ∑ a ∈ A, ∑ j ∈ Finset.univ.filter (fun j => p j=a),(w j/t)*f (p j) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [show W a = _ from rfl,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        rw [(Finset.mem_filter.mp hj).2]
      _ = _ := Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem p) _
  have tot := grp (fun _ => 1)
  simp only [mul_one,← Finset.sum_div] at tot
  rw [← tot]
  apply le_trans (measure_mono _) (volume_ge_one S W pos)
  intro x hx
  change 1 ≤ ∑ a ∈ S, W a/(x-a)
  simp only [div_eq_mul_inv]
  rw [grp]
  have h := (le_div_iff₀ ht).mpr (show 1*t ≤ ∑ j,w j/(x-p j) by simpa using hx)
  rw [Finset.sum_div] at h
  convert h using 2
  ring

/-- Lebesgue measure with the same density as the uniform field inside its support. -/
def halfVolume : Measure ℝ := (2:ℝ≥0∞)⁻¹ • volume

theorem unif_le_halfVolume (A : Set ℝ) : WeakLink.unif A ≤ halfVolume A := by
  simp only [WeakLink.unif,halfVolume,Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul_right (Measure.restrict_le_self A) _

/-- Absolute-value tail for Lebesgue measure with density one half. The constant is independent of the
number of intermediate levels, and the signed denominators are essential. -/
theorem halfVolume_abs {ι : Type*} [Fintype ι] (p w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    {t : ℝ} (ht : 0 < t) :
    halfVolume {x : ℝ | t ≤ |∑ j, w j/(x-p j)|} ≤ ENNReal.ofReal ((∑ j,w j)/t) := by
  let A := {x : ℝ | t ≤ ∑ j, w j/(x-p j)}
  let B := {x : ℝ | t ≤ ∑ j, w j/(x- -p j)}
  have cover : {x : ℝ | t ≤ |∑ j, w j/(x-p j)|} ⊆ A ∪ (fun x : ℝ => -x) ⁻¹' B := by
    intro x hx
    change t ≤ |∑ j, w j/(x-p j)| at hx
    rcases le_abs.mp hx with h|h
    · exact Or.inl h
    · right
      change t ≤ ∑ j,w j/(-x- -p j)
      simpa only [show ∀ a b : ℝ, -a - -b = -(a-b) by intros; ring, div_neg,Finset.sum_neg_distrib] using h
  have vol := (measure_mono cover (μ := volume)).trans (measure_union_le ..)
  rw [Measure.measure_preimage_neg] at vol
  have two := vol.trans (add_le_add (volume_ge p w hw ht) (volume_ge (fun j => -p j) w hw ht))
  rw [halfVolume,Measure.smul_apply,smul_eq_mul]
  apply le_trans (mul_le_mul_right two _)
  rw [← two_mul,← mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_mul]

/-- Signed real residues, split into their positive and negative parts. -/
theorem halfVolume_abs_real {ι : Type*} [Fintype ι] (p w : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    halfVolume {x : ℝ | t ≤ |∑ j,w j/(x-p j)|} ≤ ENNReal.ofReal (2*(∑ j,|w j|)/t) := by
  let u (j : ι) := max (w j) 0
  let v (j : ι) := max (-w j) 0
  have hu (j : ι) : 0 ≤ u j := le_max_right .. 
  have hv (j : ι) : 0 ≤ v j := le_max_right ..
  have diff (j : ι) : w j=u j-v j := by dsimp [u,v]; grind
  have total (j : ι) : |w j|=u j+v j := by dsimp [u,v]; rw [abs_eq_max_neg]; grind
  let E (f : ι → ℝ) := {x : ℝ | t/2 ≤ |∑ j, f j/(x-p j)|}
  have cover : {x : ℝ | t ≤ |∑ j,w j/(x-p j)|} ⊆ E u ∪ E v := by
    intro x hit
    change t ≤ |∑ j,w j/(x-p j)| at hit
    change t/2 ≤ |∑ j,u j/(x-p j)| ∨ t/2 ≤ |∑ j,v j/(x-p j)|
    by_contra! small
    have eq : (∑ j,w j/(x-p j)) = (∑ j,u j/(x-p j))-(∑ j,v j/(x-p j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← sub_div,← diff]
    rw [eq] at hit
    linarith only [hit.trans (abs_sub ..),small.1,small.2]
  apply (measure_mono cover).trans ((measure_union_le ..).trans ((add_le_add
    (halfVolume_abs p u hu (half_pos ht)) (halfVolume_abs p v hv (half_pos ht))).trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  simp only [total,Finset.sum_add_distrib]
  ring

/-- A complex matrix element can have arbitrary phases in its residues. -/
theorem halfVolume_norm {ι : Type*} [Fintype ι] (p : ι → ℝ) (w : ι → ℂ) {t : ℝ} (ht : 0<t) :
    halfVolume {x : ℝ | t ≤ ‖∑ j,w j/((x-p j:ℝ):ℂ)‖} ≤
      ENNReal.ofReal (8*(∑ j,‖w j‖)/t) := by
  let E (f : ι → ℝ) := {x : ℝ | t/2 ≤ |∑ j, f j/(x-p j)|}
  let u (j : ι) := (w j).re
  let v (j : ι) := (w j).im
  have cover : {x : ℝ | t ≤ ‖∑ j,w j/((x-p j:ℝ):ℂ)‖} ⊆ E u ∪ E v := by
    intro x hit
    change t/2 ≤ |∑ j,u j/(x-p j)| ∨ t/2 ≤ |∑ j,v j/(x-p j)|
    by_contra! small
    have h := Complex.norm_le_abs_re_add_abs_im (∑ j,w j/((x-p j:ℝ):ℂ))
    simp only [Complex.re_sum,Complex.im_sum,Complex.div_ofReal_re,Complex.div_ofReal_im] at h
    change t ≤ ‖∑ j,w j/((x-p j:ℝ):ℂ)‖ at hit
    dsimp only [u,v] at small
    linarith
  apply (measure_mono cover).trans ((measure_union_le ..).trans ((add_le_add
    (halfVolume_abs_real p u (half_pos ht)) (halfVolume_abs_real p v (half_pos ht))).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hu := Finset.sum_le_sum (s := Finset.univ) fun j _ => Complex.abs_re_le_norm (w j)
  have hv := Finset.sum_le_sum (s := Finset.univ) fun j _ => Complex.abs_im_le_norm (w j)
  dsimp only [u,v]
  field_simp
  linarith

/-- A finite set of singular parameters is included at zero probability cost. -/
theorem halfVolume_affine {ι : Type*} [Fintype ι] (p : ι → ℝ) (w : ι → ℂ)
    {a : ℝ} (ha : |a|=1) {t : ℝ} (ht : 0<t) :
    halfVolume {x : ℝ | (∃ j,p j+a*(x+1)=0) ∨ t ≤ ‖∑ j,w j/((p j+a*(x+1):ℝ):ℂ)‖} ≤
      ENNReal.ofReal (8*(∑ j,‖w j‖)/t) := by
  classical
  let q (j : ι) := -p j/a-1
  have nz : a ≠ 0 := abs_pos.mp (by linarith)
  have eq j (x : ℝ) : p j+a*(x+1)=a*(x-q j) := by dsimp [q]; field_simp; ring
  have cover : {x : ℝ | (∃ j,p j+a*(x+1)=0) ∨ t ≤ ‖∑ j,w j/((p j+a*(x+1):ℝ):ℂ)‖} ⊆
      Set.range q ∪ {x : ℝ | t ≤ ‖∑ j,(w j/(a:ℂ))/((x-q j:ℝ):ℂ)‖} := by
    intro x hx
    rcases hx with ⟨j,hj⟩|hit
    · rw [eq,mul_eq_zero] at hj
      exact Or.inl ⟨j,(sub_eq_zero.mp (hj.resolve_left nz)).symm⟩
    · right
      change t ≤ ‖∑ j,(w j/(a:ℂ))/((x-q j:ℝ):ℂ)‖
      simpa only [eq,Complex.ofReal_mul,div_mul_eq_div_div] using hit
  have nullset : halfVolume (Set.range q)=0 := by
    rw [halfVolume,Measure.smul_apply,smul_eq_mul]
    rw [(Set.finite_range q).measure_zero,mul_zero]
  apply (measure_mono cover).trans ((measure_union_le ..).trans ?_)
  rw [nullset,zero_add]
  simpa only [norm_div,Complex.norm_real,Real.norm_eq_abs,ha,div_one] using halfVolume_norm q (fun j => w j/(a:ℂ)) ht

/-- Total variation of the complex spectral measure after combining
residues at each distinct energy. -/
def residueMass {ι : Type*} [Fintype ι] (p : ι → ℝ) (w : ι → ℂ) :=
  ∑ u ∈ Finset.univ.image p, ‖∑ j ∈ Finset.univ.filter (fun j => p j=u), w j‖

theorem residueMass_le {ι : Type*} [Fintype ι] (p : ι → ℝ) (w : ι → ℂ) :
    residueMass p w ≤ ∑ j,‖w j‖ := by
  classical
  unfold residueMass
  exact (Finset.sum_le_sum fun u _ => norm_sum_le _ _).trans_eq
    (Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem p) _)

theorem halfVolume_affine_residues {ι : Type*} [Fintype ι] (p : ι → ℝ) (w : ι → ℂ)
    {a : ℝ} (ha : |a|=1) {t : ℝ} (ht : 0<t) :
    halfVolume {x : ℝ | (∃ j,p j+a*(x+1)=0) ∨ t ≤ ‖∑ j,w j/((p j+a*(x+1):ℝ):ℂ)‖} ≤
      ENNReal.ofReal (8*residueMass p w/t) := by
  classical
  let S := Finset.univ.image p
  let W (u : S) := ∑ j ∈ Finset.univ.filter (fun j => p j=u.val),w j
  have collapse (x : ℝ) : ∑ u : S,W u/((u.val+a*(x+1):ℝ):ℂ) = ∑ j,w j/((p j+a*(x+1):ℝ):ℂ) := by
    rw [Finset.sum_coe_sort S (fun u => (∑ j ∈ Finset.univ.filter (fun j => p j=u),w j)/((u+a*(x+1):ℝ):ℂ))]
    simp only [Finset.sum_div]
    calc
      _ = ∑ u ∈ S, ∑ j ∈ Finset.univ.filter (fun j => p j=u), w j/((p j+a*(x+1):ℝ):ℂ) := by
        apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro j hj
        rw [(Finset.mem_filter.mp hj).2]
      _ = _ := Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem p) _
  have est := halfVolume_affine (fun u : S => u.val) W ha ht
  apply (measure_mono _).trans (est.trans_eq ?_)
  · intro x h
    rcases h with ⟨j,hj⟩|large
    · exact Or.inl ⟨⟨p j,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,hj⟩
    · exact Or.inr ((collapse x) ▸ large)
  · rw [Finset.sum_coe_sort S (fun u => ‖∑ j ∈ Finset.univ.filter (fun j => p j=u),w j‖)]
    rfl

theorem unif_abs {ι : Type*} [Fintype ι] (p w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    {t : ℝ} (ht : 0 < t) :
    WeakLink.unif {x : ℝ | t ≤ |∑ j, w j/(x-p j)|} ≤ ENNReal.ofReal ((∑ j,w j)/t) :=
  (unif_le_halfVolume _).trans (halfVolume_abs p w hw ht)

theorem unif_abs_real {ι : Type*} [Fintype ι] (p w : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    WeakLink.unif {x : ℝ | t ≤ |∑ j,w j/(x-p j)|} ≤ ENNReal.ofReal (2*(∑ j,|w j|)/t) :=
  (unif_le_halfVolume _).trans (halfVolume_abs_real p w ht)

theorem unif_norm {ι : Type*} [Fintype ι] (p : ι → ℝ) (w : ι → ℂ) {t : ℝ} (ht : 0<t) :
    WeakLink.unif {x : ℝ | t ≤ ‖∑ j,w j/((x-p j:ℝ):ℂ)‖} ≤
      ENNReal.ofReal (8*(∑ j,‖w j‖)/t) :=
  (unif_le_halfVolume _).trans (halfVolume_norm p w ht)

theorem unif_affine {ι : Type*} [Fintype ι] (p : ι → ℝ) (w : ι → ℂ)
    {a : ℝ} (ha : |a|=1) {t : ℝ} (ht : 0<t) :
    WeakLink.unif {x : ℝ | (∃ j,p j+a*(x+1)=0) ∨ t ≤ ‖∑ j,w j/((p j+a*(x+1):ℝ):ℂ)‖} ≤
      ENNReal.ofReal (8*(∑ j,‖w j‖)/t) :=
  (unif_le_halfVolume _).trans (halfVolume_affine p w ha ht)

end PoleLaw
end BoundedMBL
