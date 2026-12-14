import imbrie.ext.bounded_mbl.SweptRepairTermPass

/-! # Canonical accepted generator in the actual supported first-repair frame -/

open MBL Matrix MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator Classical
noncomputable section
namespace BoundedMBL.SweptRepairGenerator
open Multiscale Interaction PhysicalRatioLookahead SweptRepairTermPass
variable {L : ℕ}

abbrev Label (L : ℕ) := Region L ⊕ Region L

/-- A support is accepted whenever one clear window contains it and passes
the strict bare transition test for all common exterior occupations. -/
def accepted (J Δ x : ℝ) (r : ℕ) (ω : Disorder) (k : Label L) : Prop :=
  let S := (sweepTail J Δ x ω).region k
  S.Nonempty ∧ ∃ a : Fin L, S⊆ball a r ∧ Disjoint (failedMask J Δ x L ω) (ball a (r+4)) ∧
    ∀ s t : Config L,s≠t → (∀ j∉ball a r,s j=t j) →
      massConstant*x < |bareEnergy Δ ω 0 L s-bareEnergy Δ ω 0 L t|

private theorem region_on {J Δ x : ℝ} {r : ℕ} {ω : Disorder} {k : Label L}
    (ok : accepted J Δ x r ω k) :
    ((repairedTail J Δ x ω).offPart).region k=(sweepTail J Δ x ω).region k := by
  obtain ⟨_,a,sub,clear,_⟩ := ok
  exact closure_eq_of_clear J Δ x ω a r clear _ sub

/-- Accepted numerator on the original support. -/
def source (J Δ x : ℝ) (r : ℕ) (ω : Disorder) : Interaction L (Label L) where
  region := (sweepTail J Δ x ω).region
  term k := if accepted J Δ x r ω k then ((repairedTail J Δ x ω).offPart).term k else 0
  supported k := by
    split_ifs with ok
    · exact region_on ok ▸ ((repairedTail J Δ x ω).offPart).supported k
    · exact fun _ _ _ => Commute.zero_right _

private theorem base_subset (S : Region L) : S⊆pad 1 S := fun j hj =>
  Finset.mem_biUnion.mpr ⟨j,hj,by simp [ball]⟩

/-- A changed set reads only itself and its one-site Ising collar. -/
theorem bare_pad (Δ : ℝ) (ω : Disorder) (S : Region L) :
    LocalEnergyDifferences (bareEnergy Δ ω 0 L) S (pad 1 S) := by
  let D := Interaction.physical 0 Δ ω 0 L
  let T (j : Fin L) : Region L := if hj : j.val+1<L then {j,⟨j.val+1,hj⟩} else {j}
  apply local_differences_of_sum _ (fun j s => (D.term j s s).re) T _ _ _ _ _
  · intro s
    change (D.total s s).re=_
    simp [total,Matrix.sum_apply]
  · intro j s t same
    have hj : j∈T j := by dsimp [T]; split_ifs <;> simp
    by_cases has : j.val+1<L
    · have hk : (⟨j.val+1,has⟩ : Fin L)∈T j := by simp [T,has]
      simp [D,physical,cutBond,has,zz,Anderson.siteOp_pauli_two,Matrix.diagonal_mul_diagonal,same _ hj,same _ hk]
    · simp [D,physical,cutBond,has,Anderson.siteOp_pauli_two,same _ hj]
  · intro j hit k hk
    obtain ⟨i,hi,inside⟩ := Finset.not_disjoint_iff.mp hit
    apply Finset.mem_biUnion.mpr
    refine ⟨i,inside,?_⟩
    by_cases live : j.val+1<L
    · simp [T,live] at hi hk
      have nval : ((⟨j.val+1,live⟩ : Fin L):ℕ)=j.val+1 := rfl
      rcases hi with rfl|rfl <;> rcases hk with rfl|rfl <;> simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and] <;> omega
    · simp [T,live] at hi hk
      subst i; subst k; simp [ball]

private theorem agree {S : Region L} {V : Op L} (supp : MFI.SupportedOn S V)
    {s t : Config L} (nz : V s t≠0) (i : Fin L) (hi : i∉S) : s i=t i := by
  by_contra ne
  exact nz (HeavyTail.apply_eq_zero_of_commute_z _ i (supp i hi (pauli 2)).symm s t ne)

/-- Every generator term is supported on the original Lie support enlarged
by one site at each end. The radius of a passing test never enters this support. -/
def generator (J Δ x : ℝ) (r : ℕ) (ω : Disorder) : Interaction L (Label L) where
  region k := pad 1 ((sweepTail J Δ x ω).region k)
  term k := swGenerator (bareEnergy Δ ω 0 L) ((source J Δ x r ω).term k)
  supported k := by
    let V := source (L:=L) J Δ x r ω
    let e := bareEnergy Δ ω 0 L
    let W := pad 1 (V.region k)
    have eq : swGenerator e (V.term k)=swGenerator (fun u => e (splice W u 0)) (V.term k) := by
      ext u v
      by_cases z : V.term k u v=0
      · simp [swGenerator,z]
      · simp only [swGenerator,Matrix.of_apply]
        rw [bare_pad Δ ω (V.region k) u v (agree (V.supported k) z) 0]
    exact eq ▸ swGenerator_frozen_support W e ((V.supported k).mono (base_subset _))

def retained (J Δ x : ℝ) (ω : Disorder) : Op L :=
  let A := failedMask J Δ x L ω
  let c := islandPartition A
  inEigenbasis (LocalChargeRepair.frame A c (islandPartition_cuts A) J Δ (fun j => ω j.val)) (partialHam J Δ ω 0 A)

/-- Both supports of an accepted term are unions of repaired blocks. This
also permits transporting its numerator and generator to the previous frame. -/
theorem accepted_closed {J Δ x : ℝ} {r : ℕ} {ω : Disorder} {k : Label L} (ok : accepted J Δ x r ω k) :
    let c := islandPartition (failedMask J Δ x L ω)
    BlockClosed c ((source J Δ x r ω).region k) ∧ BlockClosed c ((generator J Δ x r ω).region k) := by
  intro c
  obtain ⟨_,a,sub,clear,_⟩ := ok
  let S := (sweepTail (L:=L) J Δ x ω).region k
  have padded : pad 1 S⊆ball a (r+1) := by
    intro j hj
    obtain ⟨i,hi,ij⟩ := Finset.mem_biUnion.mp hj
    have ha := sub hi
    simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and] at ha ij ⊢
    omega
  have closed (Z : Region L) (inside : Z⊆ball a (r+1)) : BlockClosed c Z := by
    intro b
    by_cases sep : Disjoint (HeavyTail.blockSites c b) Z
    · exact Or.inr sep
    obtain ⟨u,ub,hZ⟩ := Finset.not_disjoint_iff.mp sep
    left
    intro j jb
    have eq : c.index j=c.index u := (Finset.mem_filter.mp jb).2.trans (Finset.mem_filter.mp ub).2.symm
    have singleton := SweptRepairClear.singleton_of_clear_two _ c (islandPartition_cuts _) a (r+1)
      (clear.mono_right (fun i hi => by simp [ball] at hi ⊢; omega)) (inside hZ) eq
    exact singleton ▸ hZ
  exact ⟨closed _ ((base_subset S).trans padded),closed _ padded⟩

private theorem retained_eq (J Δ x : ℝ) (ω : Disorder) :
    let A := failedMask J Δ x L ω
    let c := islandPartition A
    retained (L:=L) J Δ x ω=diagonal (fun s =>
      (LocalChargeRepair.energy A c (islandPartition_cuts A) J Δ (fun j => ω j.val) s:ℂ)) := by
  intro A c
  have eq := LocalChargeRepair.energy_exact A c (islandPartition_cuts A) J Δ (fun j => ω j.val)
  simpa only [retained,A,c,partialHam,boxHam,chainHam,RepairedBlockSpectrum.fields,Nat.zero_add,
    Fin.is_lt,↓reduceDIte,Fin.eta] using eq

theorem source_hermitian (J Δ x : ℝ) (r : ℕ) (ω : Disorder) (k : Label L) :
    ((source J Δ x r ω).term k).IsHermitian := by
  change Matrix.IsHermitian (if accepted J Δ x r ω k then ((repairedTail J Δ x ω).offPart).term k else 0)
  split_ifs
  · exact (repairedTail_hermitian J Δ x ω k).sub (Matrix.isHermitian_diagonal_of_self_adjoint _ (by funext s; simp))
  · exact Matrix.isHermitian_zero

theorem generator_skew (J Δ x : ℝ) (r : ℕ) (ω : Disorder) :
    star (generator (L:=L) J Δ x r ω).total= -(generator (L:=L) J Δ x r ω).total := by
  simp only [total,star_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => swGenerator_skew _ (source_hermitian J Δ x r ω k)

theorem term_cancel {J Δ x : ℝ} (hx : 0<x) (r : ℕ) (ω : Disorder) (k : Label L) :
    let A := (generator J Δ x r ω).term k
    let V := (source J Δ x r ω).term k
    let D := retained (L:=L) J Δ x ω
    A*D-D*A = -V := by
  intro A V D
  change A*retained J Δ x ω-retained J Δ x ω*A= -V
  rw [retained_eq]
  ext s t
  simp only [Matrix.sub_apply,mul_diagonal,diagonal_mul,Matrix.neg_apply]
  change ((↑((bareEnergy Δ ω 0 L s-bareEnergy Δ ω 0 L t)⁻¹):ℂ)*V s t)*_-
    _*((↑((bareEnergy Δ ω 0 L s-bareEnergy Δ ω 0 L t)⁻¹):ℂ)*V s t)=_
  by_cases zero : V s t=0
  · simp [zero]
  have ok : accepted J Δ x r ω k := by
    by_contra no; exact zero (by simp [V,source,no])
  obtain ⟨_,a,sub,clear,pass⟩ := (show accepted J Δ x r ω k from ok)
  have diff : s≠t := by
    intro h; subst t
    apply zero
    have real := (repairedTail_hermitian J Δ x ω k).coe_re_apply_self s
    simp only [V,source,ok,ite_true]
    change ((repairedTail J Δ x ω).term k-realDiag ((repairedTail J Δ x ω).term k)) s s=0
    simpa [realDiag] using sub_eq_zero.mpr real.symm
  have outside := agree ((source J Δ x r ω).supported k) zero
  have extAg (j) (hj : j∉ball a r) := outside j (fun inside => hj (sub inside))
  have pos := (mul_pos massConstant_pos hx).trans (pass s t diff extAg)
  have gap := SweptRepairClear.clear_gap _ _ (islandPartition_cuts _) J Δ ω a r clear s t extAg
  let A₀ := failedMask J Δ x L ω
  let c := islandPartition A₀
  let E := LocalChargeRepair.energy A₀ c (islandPartition_cuts A₀) J Δ (fun j => ω j.val)
  change E s-E t=bareEnergy Δ ω 0 L s-bareEnergy Δ ω 0 L t at gap
  have cg := congrArg (fun z : ℝ => (z:ℂ)) gap
  push_cast at cg ⊢
  have nz : (bareEnergy Δ ω 0 L s:ℂ)-bareEnergy Δ ω 0 L t≠0 := by exact_mod_cast (abs_pos.mp pos)
  change (((bareEnergy Δ ω 0 L s:ℂ)-bareEnergy Δ ω 0 L t)⁻¹*V s t)*(E t:ℂ)-
    (E s:ℂ)*(((bareEnergy Δ ω 0 L s:ℂ)-bareEnergy Δ ω 0 L t)⁻¹*V s t)= -V s t
  calc
    _ = -((E s:ℂ)-E t)*((bareEnergy Δ ω 0 L s:ℂ)-bareEnergy Δ ω 0 L t)⁻¹*V s t := by ring
    _ = _ := by rw [cg,neg_mul,mul_inv_cancel₀ nz,neg_one_mul]

theorem generator_cancel {J Δ x : ℝ} (hx : 0<x) (r : ℕ) (ω : Disorder) :
    let A := generator (L:=L) J Δ x r ω
    let V := source (L:=L) J Δ x r ω
    let D := retained (L:=L) J Δ x ω
    A.total*D-D*A.total = -V.total := by
  intro A V D
  change (∑ k,A.term k)*D-D*(∑ k,A.term k)= -∑ k,V.term k
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => term_cancel hx r ω k

theorem source_term_norm (J Δ x : ℝ) (r : ℕ) (ω : Disorder) (k : Label L) :
    ‖(source J Δ x r ω).term k‖≤2*‖(sweepTail J Δ x ω).term k‖ := by
  by_cases ok : accepted J Δ x r ω k
  · simp only [source,ok,ite_true]
    let B := (repairedTail J Δ x ω).term k
    have normB : ‖B‖=‖(sweepTail J Δ x ω).term k‖ := norm_inEigenbasis ..
    change ‖B-realDiag B‖≤_
    exact (norm_sub_le ..).trans (by linarith only [norm_realDiag B,normB])
  · simp [source,ok]

theorem generator_term_norm {J Δ x : ℝ} (hx : 0<x) (r : ℕ) (ω : Disorder) (k : Label L) :
    ‖(generator J Δ x r ω).term k‖≤(36/(massConstant*x))*‖(sweepTail J Δ x ω).term k‖ := by
  by_cases ok : accepted J Δ x r ω k
  · obtain ⟨_,a,sub,clear,pass⟩ := (show accepted J Δ x r ω k from ok)
    have bd := (active_term_pass J Δ x hx ω a r 4 (by decide) clear pass k sub).2
    have eq : ((Interaction.physical 0 Δ ω 0 L).short 4).energy=bareEnergy Δ ω 0 L := by
      funext s
      have small (j : Fin L) : ((Interaction.physical 0 Δ ω 0 L).region j).card<4 :=
        (MFI.card_ball_le j 1).trans_lt (by decide)
      change ((Interaction.physical 0 Δ ω 0 L).short 4).energy s=((Interaction.physical 0 Δ ω 0 L).total s s).re
      simp [Interaction.energy,Interaction.total,Matrix.sum_apply,Complex.re_sum,Interaction.short,Interaction.select,small]
    rw [eq] at bd
    simpa only [generator,source,ok,ite_true] using bd
  · have zero : (generator J Δ x r ω).term k=0 := by ext u v; simp [generator,source,ok,swGenerator]
    rw [zero,norm_zero]; positivity [massConstant_pos]

theorem generator_nonempty {J Δ x : ℝ} {r : ℕ} {ω : Disorder} (k : Label L)
    (nz : (generator J Δ x r ω).term k≠0) : ((generator J Δ x r ω).region k).Nonempty := by
  by_cases ok : accepted J Δ x r ω k
  · exact ok.1.mono (base_subset _)
  · exact (nz (by ext u v; simp [generator,source,ok,swGenerator])).elim

theorem source_nonempty {J Δ x : ℝ} {r : ℕ} {ω : Disorder} (k : Label L)
    (nz : (source J Δ x r ω).term k≠0) : ((source J Δ x r ω).region k).Nonempty := by
  by_cases ok : accepted J Δ x r ω k
  · exact ok.1
  · exact (nz (by simp [source,ok])).elim

private theorem base_live {J Δ x : ℝ} {r : ℕ} {ω : Disorder} (k : Label L)
    (nz : (source J Δ x r ω).term k≠0) : (sweepTail J Δ x ω).term k≠0 := by
  intro zero
  exact nz (norm_le_zero_iff.mp (by simpa only [zero,norm_zero,mul_zero] using source_term_norm J Δ x r ω k))

theorem source_intervals {J Δ x : ℝ} (r : ℕ) (ω : Disorder)
    (ints : (sweepTail (L:=L) J Δ x ω).Intervals) : (source (L:=L) J Δ x r ω).Intervals :=
  fun k nz => ints k (base_live k nz)

theorem generator_intervals {J Δ x : ℝ} (r : ℕ) (ω : Disorder)
    (ints : (sweepTail (L:=L) J Δ x ω).Intervals) : (generator (L:=L) J Δ x r ω).Intervals := by
  intro k nz
  apply pad_interval
  apply source_intervals r ω ints k
  intro z
  exact nz (by ext u v; simp [generator,z,swGenerator])

theorem source_bound_at {J Δ x b μ : ℝ} (r : ℕ) (ω : Disorder)
    (bd : (sweepTail (L:=L) J Δ x ω).Bounded μ b) :
    (source (L:=L) J Δ x r ω).Bounded μ (2*b) := by
  intro i
  apply le_trans _ (mul_le_mul_of_nonneg_left (bd i) (by norm_num : (0:ℝ)≤2))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro k _
  by_cases hit : i∈(sweepTail J Δ x ω).region k
  · change (if i∈(sweepTail J Δ x ω).region k then _ else _)≤_
    simp only [hit,ite_true,weight]
    exact (mul_le_mul_of_nonneg_left (source_term_norm J Δ x r ω k)
      (Real.exp_pos (μ*((sweepTail J Δ x ω).region k).card)).le).trans_eq (by ring)
  · change (if i∈(sweepTail J Δ x ω).region k then _ else _)≤_
    simp [hit]

theorem source_bound {J Δ x b : ℝ} (r : ℕ) (ω : Disorder)
    (bd : (sweepTail (L:=L) J Δ x ω).Bounded 1 b) :
    (source (L:=L) J Δ x r ω).Bounded 1 (2*b) := source_bound_at r ω bd

/-- At weight μ the one-site collar costs exp(2μ) and can touch three times the original mass. -/
theorem generator_bound_at {J Δ x b μ : ℝ} (hμ : 0≤μ) (hx : 0<x) (hb : 0≤b) (r : ℕ) (ω : Disorder)
    (ints : (sweepTail (L:=L) J Δ x ω).Intervals) (bd : (sweepTail (L:=L) J Δ x ω).Bounded μ b) :
    (generator (L:=L) J Δ x r ω).Bounded μ ((Real.exp (μ*2)*(36/(massConstant*x)))*(3*b)) := by
  let R := sweepTail (L:=L) J Δ x ω
  let A := generator (L:=L) J Δ x r ω
  let q := 36/(massConstant*x)
  have hq : 0≤q := by dsimp [q]; positivity [massConstant_pos]
  intro i
  have mass := touch_sum bd (ball i 1)
  have size : ((ball i 1).card:ℝ)≤3 := by exact_mod_cast MFI.card_ball_le i 1
  apply le_trans _ (mul_le_mul_of_nonneg_left (mass.trans (mul_le_mul_of_nonneg_right size hb))
    (mul_nonneg (Real.exp_pos (μ*2)).le hq))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro k _
  by_cases hit : i∈pad 1 (R.region k)
  · obtain ⟨j,hj,ij⟩ := Finset.mem_biUnion.mp hit
    have meet : ¬Disjoint (ball i 1) (R.region k) := Finset.not_disjoint_iff.mpr ⟨j,by simpa [ball,and_comm] using ij,hj⟩
    change (if i∈pad 1 (R.region k) then A.weight μ k else 0)≤
      (Real.exp (μ*2)*q)*(if Disjoint (ball i 1) (R.region k) then 0 else R.weight μ k)
    simp only [hit,ite_true,meet,ite_false,weight]
    have term := generator_term_norm (J:=J) (Δ:=Δ) hx r ω k
    by_cases zero : R.term k=0
    · change ‖A.term k‖≤q*‖R.term k‖ at term
      rw [zero,norm_zero,mul_zero] at term
      simp [zero,norm_le_zero_iff.mp term]
    · have bound := pad_card (ints k zero) 1
      change (pad 1 (R.region k)).card≤(R.region k).card+2*1 at bound
      have card : ((pad 1 (R.region k)).card:ℝ)≤2+(R.region k).card := by exact_mod_cast (by omega : _ ≤ 2+(R.region k).card)
      have growth := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left card hμ)
      rw [mul_add,Real.exp_add] at growth
      exact (mul_le_mul growth term (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · change (if i∈pad 1 (R.region k) then _ else 0)≤_
    simp only [hit,ite_false]
    exact mul_nonneg (mul_nonneg (Real.exp_pos (μ*2)).le hq) (by split_ifs <;> first | exact le_rfl | exact weight_nonneg ..)

theorem generator_bound {J Δ x b : ℝ} (hx : 0<x) (hb : 0≤b) (r : ℕ) (ω : Disorder)
    (ints : (sweepTail (L:=L) J Δ x ω).Intervals) (bd : (sweepTail (L:=L) J Δ x ω).Bounded 1 b) :
    (generator (L:=L) J Δ x r ω).Bounded 1 ((Real.exp 2*(36/(massConstant*x)))*(3*b)) := by
  simpa using generator_bound_at (by norm_num : (0:ℝ)≤1) hx hb r ω ints bd

/-- Uniform physical scale, all volumes and all test radii. -/
theorem physical_bound :
    ∃ δ : ℝ, 0<δ ∧ ∀ {J x : ℝ},0<x → x≤δ → |J|=x^2 → ∀ (Δ : ℝ) (L r : ℕ) (ω : Disorder),
      (generator (L:=L) J Δ x r ω).Bounded 1 ((108*Real.exp 2)*x^2) ∧
      (source (L:=L) J Δ x r ω).Bounded 1 (2*(massConstant*x^3)) ∧
      (generator (L:=L) J Δ x r ω).Intervals ∧ (source (L:=L) J Δ x r ω).Intervals := by
  obtain ⟨δ,hd,run⟩ := scaled_remainder
  refine ⟨δ,hd,?_⟩
  intro J x hx sm hop Δ L r ω
  obtain ⟨_,ints,bd⟩ := run hx sm hop Δ L ω
  refine ⟨?_,source_bound r ω bd,generator_intervals r ω ints,source_intervals r ω ints⟩
  have eq : (Real.exp 2*(36/(massConstant*x)))*(3*(massConstant*x^3))=(108*Real.exp 2)*x^2 := by
    field_simp [massConstant_pos.ne',hx.ne']; ring
  rw [← eq]
  exact generator_bound hx (by positivity [massConstant_pos]) r ω ints bd

end BoundedMBL.SweptRepairGenerator
