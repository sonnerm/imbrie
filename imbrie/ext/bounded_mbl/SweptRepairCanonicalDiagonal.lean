import imbrie.ext.bounded_mbl.LieFieldResponse
import imbrie.ext.bounded_mbl.SweptRepairClassData

/-! # Intrinsic interval differences of a diagonal energy -/

open MBL Matrix
open scoped Classical Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.SweptRepairCanonicalDiagonal
open Interaction
variable {L : ℕ}

def freeze (s : Config L) (a b : ℕ) : Config L :=
  fun j => if a≤j.val ∧ j.val<b then s j else 0

def piece (e : Config L → ℝ) (s : Config L) (a b : ℕ) : ℝ :=
  (e (freeze s a (b+1))-e (freeze s a b))-
  (e (freeze s (a+1) (b+1))-e (freeze s (a+1) b))

/-- A field-independent common scalar and the mixed endpoint differences
recover the entire energy; the sum also works for the empty chain. -/
theorem reconstruct (e : Config L → ℝ) (s : Config L) :
    e 0+∑ a : Fin L,∑ b : Fin L,piece e s a b=e s := by
  let f a b := e (freeze s a b)
  have row (a : ℕ) : ∑ b : Fin L,piece e s a b=(f a L-f a 0)-(f (a+1) L-f (a+1) 0) := by
    rw [Fin.sum_univ_eq_sum_range (fun b => piece e s a b)]
    change (∑ b∈Finset.range L,((f a (b+1)-f a b)-(f (a+1) (b+1)-f (a+1) b)))=_
    rw [Finset.sum_sub_distrib,Finset.sum_range_sub (f a),Finset.sum_range_sub (f (a+1))]
  rw [Finset.sum_congr rfl (fun (a : Fin L) _ => row a),
    Fin.sum_univ_eq_sum_range (fun a => (f a L-f a 0)-(f (a+1) L-f (a+1) 0))]
  have tel := Finset.sum_range_sub (fun a => f a L-f a 0) L
  have rev : ∑ a∈Finset.range L,((f a L-f a 0)-(f (a+1) L-f (a+1) 0))=
      (f 0 L-f 0 0)-(f L L-f L 0) := by
    rw [Finset.sum_sub_distrib] at tel ⊢
    linarith
  rw [rev]
  have z (a) : freeze s a 0=0 := by funext j; simp [freeze]
  have zz : freeze s L L=0 := by funext j; simp [freeze,Nat.not_le_of_lt j.isLt]
  have full : freeze s 0 L=s := by funext j; simp [freeze,j.isLt]
  simp [f,z,zz,full]

def long (e : Config L → ℝ) (d : ℕ) (s : Config L) :=
  ∑ a : Fin L,∑ b : Fin L,if d≤(Finset.Icc a b).card then piece e s a b else 0

theorem long_congr {e f : Config L → ℝ} (same : ∀ s,e s=f s) : long e=long f := by
  rw [funext same]

private def energyTerm {κ : Type*} (A : Interaction L κ) (k : κ) (s : Config L) := (A.term k s s).re

private theorem congr_on {κ : Type*} (A : Interaction L κ) (k : κ) {s t : Config L}
    (same : ∀ j∈A.region k,s j=t j) :
    energyTerm A k s=energyTerm A k t := A.diagonal_entry_congr k s t same

private theorem left_zero {κ : Type*} (A : Interaction L κ) (k : κ) (s : Config L) (a b : Fin L)
    (no : a∉A.region k) : piece (energyTerm A k) s a b=0 := by
  have shift (end_ : ℕ) : energyTerm A k (freeze s a end_)=energyTerm A k (freeze s (a+1) end_) := by
    apply congr_on
    intro j hj
    have ne : j.val≠a.val := fun eq => no (Fin.ext eq ▸ hj)
    simp only [freeze]
    congr 1
    apply propext
    omega
  unfold piece
  rw [shift,shift (b:ℕ),sub_self]

private theorem right_zero {κ : Type*} (A : Interaction L κ) (k : κ) (s : Config L) (a b : Fin L)
    (no : b∉A.region k) : piece (energyTerm A k) s a b=0 := by
  have shift (start : ℕ) : energyTerm A k (freeze s start (b+1))=energyTerm A k (freeze s start b) := by
    apply congr_on
    intro j hj
    have ne : j.val≠b.val := fun eq => no (Fin.ext eq ▸ hj)
    simp only [freeze]
    congr 1
    apply propext
    omega
  simp [piece,shift]

private theorem size_piece {κ : Type*} (A : Interaction L κ) (k : κ) (s : Config L) (a b : Fin L) :
    |piece (energyTerm A k) s a b| ≤ 4*‖A.term k‖ := by
  have val (z : Config L) : |energyTerm A k z|≤‖A.term k‖ := (Complex.abs_re_le_norm _).trans (entry_le_norm _ _ _)
  have v1 := abs_le.mp (val (freeze s a (b+1)))
  have v2 := abs_le.mp (val (freeze s a b))
  have v3 := abs_le.mp (val (freeze s (a+1) (b+1)))
  have v4 := abs_le.mp (val (freeze s (a+1) b))
  unfold piece
  rw [abs_le]
  constructor <;> linarith

private theorem gap_zero {e : Config L → ℝ} {s t : Config L} {i a b : Fin L}
    (ag : ∀ j,j≠i → s j=t j) (out : i∉Finset.Icc a b) :
    piece e s a b=piece e t a b := by
  have h (l u : ℕ) (lo : a.val≤l) (hi : u≤b.val+1) : freeze s l u=freeze t l u := by
    funext j
    by_cases pos : l≤j.val ∧ j.val<u
    · have ne : j≠i := by
        intro eq
        subst j
        apply out
        exact Finset.mem_Icc.mpr ⟨by change a.val ≤ i.val; omega,by change i.val ≤ b.val; omega⟩
      simp [freeze,pos,ag j ne]
    · simp [freeze,pos]
  simp only [piece,h _ _ le_rfl le_rfl,h _ _ le_rfl (Nat.le_succ _),
    h _ _ (Nat.le_succ _) le_rfl,h _ _ (Nat.le_succ _) (Nat.le_succ _)]


def loss (μ ν : ℝ) := 4*(2/(μ-ν))^2

private theorem poly {μ ν : ℝ} (h : ν<μ) (n : ℕ) :
    (n:ℝ)^2*Real.exp (ν*n)≤(2/(μ-ν))^2*Real.exp (μ*n) := by
  have hd : 0<μ-ν := sub_pos.mpr h
  let z := (μ-ν)*(n:ℝ)/2
  have lower : (n:ℝ) ≤ (2/(μ-ν))*Real.exp z := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    have ex := Real.add_one_le_exp z
    dsimp [z] at ex
    linarith
  have sqr := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) n) lower 2
  apply (mul_le_mul_of_nonneg_right sqr (Real.exp_pos _).le).trans_eq
  rw [mul_pow,mul_assoc,← Real.exp_nat_mul,← Real.exp_add]
  dsimp [z]
  congr 2
  ring

private theorem charge {κ : Type*} (A : Interaction L κ) (ints : A.Intervals)
    {μ ν : ℝ} (nonneg : 0≤ν) (h : ν<μ) (i : Fin L) (z : Fin L → Fin L → Config L) (k : κ) :
    (∑ a : Fin L,∑ b : Fin L,if i∈Finset.Icc a b then
      Real.exp (ν*(Finset.Icc a b).card)*|piece (energyTerm A k) (z a b) a b| else 0) ≤
    if i∈A.region k then loss μ ν*A.weight μ k else 0 := by
  let I := A.region k
  let n := I.card
  let C := Real.exp (ν*n)*(4*‖A.term k‖)
  have C0 : 0≤C := by dsimp [C]; positivity
  have point (a b : Fin L) :
      (if i∈Finset.Icc a b then Real.exp (ν*(Finset.Icc a b).card)*|piece (energyTerm A k) (z a b) a b| else 0) ≤
      if i∈I then (if a∈I then (if b∈I then C else 0) else 0) else 0 := by
    by_cases ha : a∈I
    · by_cases hb : b∈I
      · by_cases ix : i∈Finset.Icc a b
        · by_cases nz : A.term k=0
          · have zz : piece (energyTerm A k) (z a b) a b=0 := by simp [piece,energyTerm,nz]
            simp only [zz,abs_zero,mul_zero,ite_self,ha,hb,ite_true]
            split_ifs <;> first | exact C0 | rfl
          have sub := ints k nz a ha b hb
          have hi : i∈I := sub ix
          simp only [ix,hi,ha,hb,ite_true]
          exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (Finset.card_le_card sub)) nonneg)) (size_piece ..) (abs_nonneg _) (Real.exp_pos _).le
        · simp only [ix,ha,hb,ite_false,ite_true]; split_ifs <;> first | exact C0 | rfl
      · simp [hb,right_zero A k (z a b) a b hb]
    · simp [ha,left_zero A k (z a b) a b ha]
  have major := Finset.sum_le_sum (s:=Finset.univ) fun a _ => Finset.sum_le_sum (s:=Finset.univ) fun b _ => point a b
  apply major.trans
  by_cases hit : i∈I
  · simp only [hit,show i∈A.region k from hit,ite_true]
    rw [show (∑ a : Fin L,∑ b : Fin L,if a∈I then (if b∈I then C else 0) else 0)=n^2*C by
      simp [n,Finset.sum_ite_irrel,sq,nsmul_eq_mul,mul_assoc]]
    change (n:ℝ)^2*(Real.exp (ν*n)*(4*‖A.term k‖))≤
      loss μ ν*(Real.exp (μ*n)*‖A.term k‖)
    have paid := mul_le_mul_of_nonneg_right (poly h n) (by positivity : 0 ≤ 4*‖A.term k‖)
    dsimp [loss]
    linarith only [paid]
  · simp [hit,show i∉A.region k from hit]

/-- Every canonical endpoint piece can independently choose its maximizing
configuration. Thus this estimate also controls the sum of operator norms
of the resulting diagonal interval terms. -/
theorem site_bound {κ : Type*} [Fintype κ] (A : Interaction L κ) (ints : A.Intervals)
    {μ ν b : ℝ} (nonneg : 0≤ν) (h : ν<μ) (bank : A.Bounded μ b)
    (i : Fin L) (z : Fin L → Fin L → Config L) :
    (∑ a : Fin L,∑ c : Fin L,if i∈Finset.Icc a c then
      Real.exp (ν*(Finset.Icc a c).card)*|piece A.energy (z a c) a c| else 0) ≤ loss μ ν*b := by
  let cost (a c : Fin L) (k : κ) :=
    if i∈Finset.Icc a c then Real.exp (ν*(Finset.Icc a c).card)*|piece (energyTerm A k) (z a c) a c| else 0
  have major (a c : Fin L) :
      (if i∈Finset.Icc a c then Real.exp (ν*(Finset.Icc a c).card)*|piece A.energy (z a c) a c| else 0)≤∑ k,cost a c k := by
    by_cases hit : i∈Finset.Icc a c
    · simp only [cost,hit,ite_true,← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have lin : piece A.energy (z a c) a c=∑ k,piece (energyTerm A k) (z a c) a c := by
        simp [piece,energy,energyTerm,Finset.sum_sub_distrib]
      rw [lin]
      exact Finset.abs_sum_le_sum_abs ..
    · simp only [cost,hit,ite_false,Finset.sum_const_zero,le_refl]
  apply (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => major a c).trans
  simp_rw [Finset.sum_comm (f:=fun (c : Fin L) (k : κ) => cost _ c k)]
  rw [Finset.sum_comm]
  apply (Finset.sum_le_sum fun k _ => charge A ints nonneg h i z k).trans
  have h0 : 0≤loss μ ν := by unfold loss; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (bank i) h0)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by split_ifs <;> simp


/-- The scalar e(0) is kept separately, so empty supports cost no site
budget. Every other label is an ordered endpoint pair. -/
def canonical (e : Config L → ℝ) : Interaction L (Fin L × Fin L) where
  region k := Finset.Icc k.1 k.2
  term k := diagonal fun s => (piece e s k.1 k.2:ℂ)
  supported k i hi P := by
    change siteOp i P * diagonal _=diagonal _ * siteOp i P
    ext s t
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases same : ∀ j,j≠i → s j=t j
    · rw [gap_zero same hi,mul_comm]
    · simp [siteOp,same]

theorem intervals (e : Config L → ℝ) : (canonical e).Intervals := by
  intro k _ j hj m hm l hl
  exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1.trans (Finset.mem_Icc.mp hl).1,
    (Finset.mem_Icc.mp hl).2.trans (Finset.mem_Icc.mp hm).2⟩

theorem canonical_energy (e : Config L → ℝ) (s : Config L) :
    (canonical e).energy s=e s-e 0 := by
  have reconstructs := reconstruct e s
  simp only [energy,canonical,Matrix.diagonal_apply_eq,Complex.ofReal_re,Fintype.sum_prod_type]
  linarith

theorem canonical_total (e : Config L → ℝ) :
    (canonical e).total=diagonal (fun s => ((e s-e 0:ℝ):ℂ)) := by
  ext s t
  by_cases h : s=t
  · subst t
    have z := congrArg (fun a : ℝ => (a:ℂ)) (canonical_energy e s)
    simpa only [canonical,total,Matrix.sum_apply,energy,Matrix.diagonal_apply_eq,Complex.ofReal_re,
      Complex.ofReal_sum] using z
  · simp [canonical,total,Matrix.sum_apply,Matrix.diagonal_apply_ne _ h]

theorem bounded {κ : Type*} [Fintype κ] (A : Interaction L κ) (ints : A.Intervals)
    {μ ν b : ℝ} (nonneg : 0≤ν) (h : ν<μ) (bank : A.Bounded μ b) :
    (canonical A.energy).Bounded ν (loss μ ν*b) := by
  have max (a c : Fin L) : ∃ s : Config L,∀ t : Config L,
      |piece A.energy t a c|≤|piece A.energy s a c| := by
    obtain ⟨s,_,bound⟩ := Finset.exists_max_image Finset.univ (fun s => |piece A.energy s a c|) Finset.univ_nonempty
    exact ⟨s,fun t => bound t (Finset.mem_univ _)⟩
  choose z cap using max
  intro i
  rw [Fintype.sum_prod_type]
  apply le_trans _ (site_bound A ints nonneg h bank i z)
  apply Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => ?_
  by_cases hit : i∈Finset.Icc a c
  · simp only [canonical,hit,ite_true,weight,Matrix.l2_opNorm_diagonal]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    intro t
    simpa only [Complex.norm_real,Real.norm_eq_abs] using cap a c t
  · simp only [canonical,hit,ite_false,le_refl]

theorem long_energy (e : Config L → ℝ) (d : ℕ) (s : Config L) :
    ((canonical e).long d).energy s=long e d s := by
  simp only [long,energy,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  change ((if d≤(Finset.Icc a c).card then diagonal (fun t : Config L => (piece e t a c:ℂ)) else 0) s s).re=_
  by_cases h : d≤(Finset.Icc a c).card <;> simp only [h,ite_true,ite_false,Matrix.diagonal_apply_eq,Complex.ofReal_re,Matrix.zero_apply,Complex.zero_re]

/-- The long *canonical* diagonal has an exponentially small gap for any
pair differing only in F, independent of volume and of all null
redecompositions. -/
theorem long_gap {κ : Type*} [Fintype κ] (A : Interaction L κ) (ints : A.Intervals)
    {μ ν b : ℝ} (nonneg : 0≤ν) (h : ν<μ) (bank : A.Bounded μ b)
    (d : ℕ) (F : Finset (Fin L)) (s t : Config L) (agree : ∀ j∉F,s j=t j) :
    |long A.energy d s-long A.energy d t|≤
      2*(F.card*(Real.exp (-ν*d)*(loss μ ν*b))) := by
  have bd := Interaction.long_bounded nonneg (bounded A ints nonneg h bank) d
  simpa only [long_energy,sub_zero] using Interaction.energy_difference_le bd agree

/-- Equality of the total diagonal suffices for exact equality of every
canonical term, even when the input index sets and support labels differ. -/
theorem intrinsic {κ ι : Type*} [Fintype κ] [Fintype ι] (A : Interaction L κ) (B : Interaction L ι)
    (same : ∀ s,(A.total s s).re=(B.total s s).re) : canonical A.energy=canonical B.energy := by
  congr 1
  funext s
  simpa only [total,energy,Matrix.sum_apply,Complex.re_sum] using same s


theorem real_diagonal (e : Config L → ℝ) : (canonical e).RealDiagonal := by
  intro k
  simp [canonical]

theorem long_add (e f : Config L → ℝ) (d : ℕ) (s : Config L) :
    long (fun z => e z+f z) d s=long e d s+long f d s := by
  simp only [long,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · unfold piece; ring
  · simp

/-- Truly short input terms have identically zero long canonical part,
regardless of the size of their coefficients. -/
theorem long_zero {κ : Type*} [Fintype κ] (A : Interaction L κ) (ints : A.Intervals)
    (d : ℕ) (short : ∀ k,A.term k≠0 → (A.region k).card<d) (s : Config L) :
    long A.energy d s=0 := by
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro c _
  by_cases large : d≤(Finset.Icc a c).card
  · simp only [large,ite_true]
    have lin : piece A.energy s a c=∑ k,piece (energyTerm A k) s a c := by
      simp [piece,energy,energyTerm,Finset.sum_sub_distrib]
    rw [lin]
    apply Finset.sum_eq_zero
    intro k _
    by_cases nz : A.term k=0
    · simp [piece,energyTerm,nz]
    by_cases ha : a∈A.region k
    · by_cases hc : c∈A.region k
      · exact False.elim ((Nat.not_le.mpr (short k nz)) (large.trans
          (Finset.card_le_card (ints k nz a ha c hc))))
      · exact right_zero A k s a c hc
    · exact left_zero A k s a c ha
  · simp only [large,ite_false]

/-- The physical field-controlled second-step diagonal has an intrinsic
exponential gap tail controlled solely by its sweep remainder. The bare
field and ZZ coefficients can be arbitrarily large. -/
theorem physical {J Δ x b : ℝ} (ω : Disorder)
    (ints : (sweepTail (L:=L) J Δ x ω).Intervals) (raw : (sweepTail (L:=L) J Δ x ω).Bounded 1 b)
    (d : ℕ) (hd : 3<d) (F : Finset (Fin L)) (s t : Config L) (agree : ∀ j∉F,s j=t j) :
    let e := fun z : Config L => ((SweptRepairClassData.installedDiagonal J Δ x ω).total z z).re
    |long e d s-long e d t|≤2*(F.card*(Real.exp (-(1/2:ℝ)*d)*(64*b))) := by
  intro e
  let D := Interaction.physical 0 Δ ω 0 L
  let R := sweepTail (L:=L) J Δ x ω
  have decomp : e=fun z => D.energy z+R.energy z := by
    funext z
    rw [show e z=bareEnergy Δ ω 0 L z+(R.total z z).re from SweptRepairClassData.installed_values ..]
    have base : (D.total z z).re=bareEnergy Δ ω 0 L z := rfl
    rw [← base]
    simp [energy,total,Matrix.sum_apply,Complex.re_sum]
  have bare z := long_zero D (intervals_of_balls id (fun _ => 1) (fun _ => rfl)) d
    (fun j _ => (MFI.card_ball_le j 1).trans_lt hd) z
  rw [decomp,long_add,long_add,bare,bare,zero_add,zero_add]
  simpa only [show loss 1 (1/2:ℝ)=64 by norm_num [loss]] using
    long_gap R ints (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1) raw d F s t agree

/-- Short diagonal selected directly from the spin energy, including its
common scalar. Each cutoff is invariant under changes of interaction labels. -/
def short (e : Config L → ℝ) (d : ℕ) (s : Config L) := e s-long e d s

private theorem long_sub (e f : Config L → ℝ) (d : ℕ) (s : Config L) :
    long (fun z => e z-f z) d s=long e d s-long f d s := by
  simp only [long,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · unfold piece; ring
  · simp

private theorem long_term {ι : Type} (A : Interaction L ι) (j : ι) (d : ℕ) (s : Config L) :
    |long (energyTerm A j) d s|≤4*((A.region j).card:ℝ)^2*‖A.term j‖ := by
  let I := A.region j
  let b := 4*‖A.term j‖
  have nn : 0≤b := by dsimp [b]; positivity
  have per (a c : Fin L) : |if d≤(Finset.Icc a c).card then piece (energyTerm A j) s a c else 0| ≤
      if a∈I then (if c∈I then b else 0) else 0 := by
    by_cases ha : a∈I
    · by_cases hc : c∈I
      · rw [ite_eq_left ha,ite_eq_left hc]; split_ifs
        · exact size_piece A j s a c
        · simpa using nn
      · simp [hc,right_zero A j s a c hc,ha]
    · simp [ha,left_zero A j s a c ha]
  unfold long
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun c _ => per a c)))).trans_eq
  have sum : (∑ a : Fin L,∑ c : Fin L,if a∈I then (if c∈I then b else 0) else 0)=(I.card:ℝ)^2*b := by
    simp [Finset.sum_ite_irrel,sq,nsmul_eq_mul,mul_assoc]
  rw [sum]
  dsimp [I,b]; ring

private theorem long_energy_sum {ι : Type} [Fintype ι] (A : Interaction L ι) (d : ℕ) (s : Config L) :
    long A.energy d s=∑ j,long (energyTerm A j) d s := by
  unfold long
  rw [Finset.sum_comm (f:=fun j (a : Fin L) => ∑ b : Fin L,
    if d≤(Finset.Icc a b).card then piece (energyTerm A j) s a b else 0)]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp [Finset.sum_ite_irrel,piece,energy,energyTerm,Finset.sum_sub_distrib]

/-- A supportwise response controls the intrinsic short diagonal at every
cutoff. The constant pays for the two possible endpoints in each changed
support, and includes the sample-dependent scalar. -/
theorem short_response {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : Interaction L ι) (B : Interaction L κ) {μ : ℝ} (pos : 0<μ) (d : ℕ) (s : Config L) :
    |short A.energy d s-short B.energy d s|≤(1+loss μ 0)*Multiscale.responseMass μ A B := by
  let Z := difference A.bySupport B.bySupport rfl
  have value (u : Config L) : Z.energy u=A.energy u-B.energy u := by
    have en {α : Type} [Fintype α] (V : Interaction L α) : V.energy u=(V.total u u).re := by
      simp [energy,total,Matrix.sum_apply,Complex.re_sum]
    rw [en,en,en,← A.bySupport_total,← B.bySupport_total]
    simp only [Z,difference,total,Matrix.sum_apply,Finset.sum_sub_distrib,Matrix.sub_apply,Complex.sub_re,Complex.re_sum]
  have l : |long Z.energy d s|≤loss μ 0*Multiscale.responseMass μ A B := by
    rw [long_energy_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    unfold Multiscale.responseMass
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro I _
    apply (long_term Z I d s).trans
    change 4*(I.card:ℝ)^2*‖A.piece I-B.piece I‖≤loss μ 0*(Real.exp (μ*I.card)*‖A.piece I-B.piece I‖)
    have b := poly (ν:=0) pos I.card
    simp only [zero_mul,Real.exp_zero,mul_one] at b
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    dsimp [loss]
    linarith only [b]
  have e : |A.energy s-B.energy s|≤Multiscale.responseMass μ A B := by
    have a := (Complex.abs_re_le_norm ((A.total-B.total) s s)).trans
      ((entry_le_norm _ _ _).trans (Multiscale.responseMass_total pos.le A B))
    simpa [energy,total,Matrix.sum_apply,Matrix.sub_apply,Complex.re_sum] using a
  rw [show Z.energy=fun u => A.energy u-B.energy u from funext value,long_sub] at l
  unfold short
  rw [sub_sub_sub_comm,add_mul,one_mul]
  exact (abs_sub _ _).trans (add_le_add e l)

end BoundedMBL.SweptRepairCanonicalDiagonal
