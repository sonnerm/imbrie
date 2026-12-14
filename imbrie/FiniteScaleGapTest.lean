import imbrie.FiniteScaleHull
import imbrie.FrozenSector
import imbrie.FirstTrialWitness

/-! # A local disorder witness for the finite-depth trial

A failed transition of any shorter interval is witnessed by a pair in a
single deterministic box surrounding the anchor. The surrounding box can
reproduce both physical boundary signs as interior spectator spins.
-/
noncomputable section
open MBL MeasureTheory BoundedMBL.Multiscale
open scoped ENNReal Classical
namespace ImbrieModel.Multiscale.FiniteScaleHull
open FrozenSector

def windowEnergy (r : ℕ) (v : Fin 3 × Fin (2*r+1) → ℝ) (s : Config (2*r)) : ℝ :=
  (∑ j : Fin (2*r), v (0,j.succ)*spinSign (s j)) +
    ∑ j : Fin (2*r+1), v (2,j)*leftSpin s j*rightSpin s j

theorem windowEnergy_chunk (r i : ℕ) (o : ℤ) (ω : Disorder) (s : Config (2*r)) :
    windowEnergy r (chunk o i r ω) s = bareEnergy ω (o+i-r+1) s := by
  unfold windowEnergy bareEnergy
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _
  · simp [chunk,field]
    ring_nf
    simp
  · simp [chunk,bond]
    ring_nf
    simp

def gapTest (r : ℕ) (δ : ℝ) : Set (Fin 3 × Fin (2*r+1) → ℝ) :=
  {v | ∃ s u : Config (2*r), s ≠ u ∧ |windowEnergy r v s-windowEnergy r v u| ≤ δ}

theorem measurable_gapTest (r : ℕ) (δ : ℝ) : MeasurableSet (gapTest r δ) := by
  unfold gapTest
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro s
  apply MeasurableSet.iUnion
  intro u
  by_cases h : s=u
  · simp [h]
  · simp [h]
    unfold windowEnergy
    fun_prop

theorem gapTest_price (P : DisorderLaw) (r i : ℕ) (o : ℤ) (δ : ℝ) :
    law P (chunk o i r ⁻¹' gapTest r δ) ≤
      (4:ℝ≥0∞)^(2*r) * ((P.densityBound:ℝ≥0∞)*ENNReal.ofReal δ) := by
  let E (q : Config (2*r) × Config (2*r)) :=
    {ω : Disorder | q.1 ≠ q.2 ∧ |bareEnergy ω (o+i-r+1) q.1-bareEnergy ω (o+i-r+1) q.2| ≤ δ}
  have cover : chunk o i r ⁻¹' gapTest r δ ⊆ ⋃ q, E q := by
    rintro ω ⟨s,u,ne,h⟩
    exact Set.mem_iUnion.mpr ⟨(s,u),ne,by simpa only [windowEnergy_chunk] using h⟩
  apply (measure_mono cover).trans ((measure_iUnion_fintype_le ..).trans ?_)
  have per q : law P (E q) ≤ (P.densityBound:ℝ≥0∞)*ENNReal.ofReal δ := by
    by_cases ne : q.1=q.2
    · simp [E,ne]
    · obtain ⟨j,hit⟩ := Function.ne_iff.mp ne
      simpa [E,ne] using FirstField.law_bare_pair_closed_window P (o+i-r+1) q.1 q.2 j hit 0 δ
  apply (Finset.sum_le_sum (fun q _ => per q)).trans_eq
  simp [nsmul_eq_mul,Fintype.card_prod,←mul_pow]

/-- Reproduce a transition in a physical interval with arbitrary frozen
exterior labels as a transition of the one larger deterministic box.
Both sides have the same longitudinal fields and end bonds. -/
theorem gapTest_of_frozen {L n : ℕ} (I : Interval L n) (ext : Config L)
    (s u : Config n) (ne : s ≠ u) (o : ℤ) (ω : Disorder) (i r : ℕ)
    (left : (i:ℤ)-r+1 < I.start) (right : (I.start:ℤ)+n < (i:ℤ)+r+1)
    {δ : ℝ} (hit : |bareEnergy ω o (I.fill ext s)-bareEnergy ω o (I.fill ext u)| ≤ δ) :
    chunk o i r ω ∈ gapTest r δ := by
  let J : Interval (2*r) n :=
    ⟨((I.start:ℤ)-(i:ℤ)+r-1).toNat, by omega⟩
  have start : o+(i:ℤ)-r+1+J.start = o+I.start := by dsimp [J]; omega
  have jl : 0 < J.start := by dsimp [J]; omega
  have jr : J.start+n < 2*r := by dsimp [J]; omega
  let z : Config (2*r) := fun j => if j.val+1=J.start then I.leftBit ext else I.rightBit ext
  have sl : J.leftBit z = I.leftBit ext := by
    simp [Interval.leftBit,jl,z, Nat.sub_add_cancel jl]
  have sr : J.rightBit z = I.rightBit ext := by
    simp [Interval.rightBit,jr,z,show J.start+n+1 ≠ J.start by omega]
  have eq : J.signedDisorder (o+i-r+1) ω z = I.signedDisorder o ω ext := by
    simp only [Interval.signedDisorder,start,sl,sr]
  refine ⟨J.fill z s,J.fill z u,fun same => ne (funext fun l => ?_),?_⟩
  · simpa only [Interval.fill_site] using congrFun same (J.site l)
  · rw [windowEnergy_chunk,windowEnergy_chunk,J.bare_split,J.bare_split,eq,start]
    rw [I.bare_split,I.bare_split] at hit
    simpa only [add_sub_add_right_eq_sub] using hit

/-- A short interval failing a gap test of the actual first installed
diagonal. The labels on the complement are common and can be chosen
after sampling. -/
def intervalFailure {L n : ℕ} (γ t δ : ℝ) (o : ℤ) (ω : Disorder) (I : Interval L n) : Prop :=
  let ε := Real.exp (-t/20)
  (∀ j : Fin n, Clear (firstCollarComponents ε o L ω) (I.site j)) ∧
    ∃ (ext : Config L) (s u : Config n), s ≠ u ∧
      |FirstField.installed γ ε o ω (I.fill ext s) -
        FirstField.installed γ ε o ω (I.fill ext u)| ≤ δ

/-- Pay every short failed interval and the old resonances together with
all short windows touching their original radius-one collars. -/
def trialMask (γ t δ : ℝ) (o : ℤ) (L w : ℕ) (ω : Disorder) : Finset (Fin L) :=
  oldMask (Real.exp (-t/20)) o L (w+1) ω ∪ Finset.univ.filter fun i =>
    ∃ n ≤ w, ∃ I : Interval L n, I.start ≤ i.val ∧ i.val < I.start+n ∧
      intervalFailure γ t δ o ω I

def widened (t δ : ℝ) (w : ℕ) := δ+2*((w:ℝ)*Real.exp (-(11*t/8)))

theorem trialMask_covered (γ t δ : ℝ) (ht : 1000 ≤ t) (size : |γ|=Real.exp (-t))
    (o : ℤ) {L w : ℕ} (ω : Disorder) (i : Fin L) (h : i ∈ trialMask γ t δ o L w ω) :
    chunk o i.val (w+2) ω ∈ oldTest (Real.exp (-t/20)) (w+1) ∪ gapTest (w+2) (widened t δ w) := by
  rcases Finset.mem_union.mp h with old | fresh
  · exact Or.inl (oldMask_covered _ _ _ _ _ old)
  obtain ⟨n,hn,I,hi,hi',clear,ext,s,u,ne,fail⟩ := (Finset.mem_filter.mp fresh).2
  let S := Finset.univ.image I.site
  have agree (j : Fin L) (hj : j ∉ S) : I.fill ext s j = I.fill ext u j := by
    have away : ¬ (I.start ≤ j.val ∧ j.val < I.start+n) := by
      rintro ⟨lo,up⟩
      let z : Fin n := ⟨j.val-I.start,by omega⟩
      exact hj (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,Fin.ext (by
        change I.start+(j.val-I.start)=j.val
        omega)⟩)
    simp [Interval.fill,away]
  have safe (j : Fin L) (hj : j ∈ S) : Clear (firstCollarComponents (Real.exp (-t/20)) o L ω) j := by
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hj
    exact clear l
  have price := FirstField.bare_witness_of_installed_window γ t ht size o ω S
    (I.fill ext s) (I.fill ext u) agree safe 0 δ (by simpa only [sub_zero] using fail)
  simp only [sub_zero] at price
  have count : S.card ≤ w := (Finset.card_image_le.trans (by simp : (Finset.univ : Finset (Fin n)).card ≤ n)).trans hn
  apply Or.inr (gapTest_of_frozen I ext s u ne o ω i.val (w+2) (by omega) (by omega) (price.trans ?_))
  unfold widened
  gcongr

def trialPrice (P : DisorderLaw) (t δ : ℝ) (w : ℕ) : ℝ≥0∞ :=
  ((2*(w+1)+1:ℕ):ℝ≥0∞)*(4*((P.densityBound:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-t/20)))) +
    (4:ℝ≥0∞)^(2*(w+2))*((P.densityBound:ℝ≥0∞)*ENNReal.ofReal (widened t δ w))

private theorem anchored_of_cover (P : DisorderLaw) (t δ : ℝ) (o : ℤ) {L : ℕ} (w : ℕ)
    (M : Disorder → Finset (Fin L)) (cover : ∀ ω i, i ∈ M ω → chunk o i.val (w+2) ω ∈
      oldTest (Real.exp (-t/20)) (w+1) ∪ gapTest (w+2) (widened t δ w)) (θ : ℝ≥0∞)
    (hθ : θ ≠ 0) (small : θ ≤ 1) {a : ℝ} (ha : 0 < a)
    (room : θ*(1+trialPrice P t δ w/θ^(4*(w+2)+1)) ≤ ENNReal.ofReal (Real.exp (-5*a)))
    (i : Fin L) (m : ℕ) :
    law P {ω | ∃ I ∈ contiguousComponents (M ω), NearHull i I ∧ m ≤ I.card} ≤
      ENNReal.ofReal ((10*Real.exp (9/(2*a)))*Real.exp (-(a/6)*(1+Real.log (1+(m:ℝ))^2))) := by
  let A := oldTest (Real.exp (-t/20)) (w+1)
  let B := gapTest (w+2) (widened t δ w)
  apply anchored P o _ (fun _ : Unit => w+2) (fun _ _ => A ∪ B)
    (fun _ _ => (measurable_oldTest ..).union (measurable_gapTest ..)) (fun _ => trialPrice P t δ w)
    (fun j _ => ?_) (fun ω j hj => ⟨(),cover ω j hj⟩) θ hθ small ha _ i m
  · simpa using room
  · rw [Set.preimage_union]
    exact (measure_union_le ..).trans (add_le_add (oldTest_price P _ _ o j)
      (gapTest_price P _ j o _))

/-- An explicit temperature threshold for each source width. The counting
factor includes every spin pair in an enclosing box and all old marks. -/
def trialCount (P : DisorderLaw) (w : ℕ) : ℝ :=
  ((2*(w+1)+1:ℕ)*4 + (4:ℝ)^(2*(w+2))*(1+2*(w:ℝ))) * (P.densityBound:ℝ)

def trialThreshold (P : DisorderLaw) (w : ℕ) : ℝ :=
  max 1000 (max (200*Real.log (max 1 (trialCount P w)))
    (400*((4*(w+2)+1:ℕ):ℝ)*Real.log 2))

theorem price_count (P : DisorderLaw) (w : ℕ) {t δ : ℝ} (ht : 0 ≤ t)
    (hδ : δ ≤ Real.exp (-t/100)) :
    trialPrice P t δ w ≤ ENNReal.ofReal (trialCount P w * Real.exp (-t/100)) := by
  let ε := Real.exp (-t/100)
  have drift : Real.exp (-(11*t/8)) ≤ ε := Real.exp_le_exp.mpr (by linarith)
  have wide : widened t δ w ≤ (1+2*(w:ℝ))*ε := by
    unfold widened
    have inc := mul_le_mul_of_nonneg_left drift (Nat.cast_nonneg (α := ℝ) w)
    change δ ≤ ε at hδ
    linarith
  unfold trialPrice
  have old : Real.exp (-t/20) ≤ ε := Real.exp_le_exp.mpr (by linarith)
  apply (add_le_add (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal old) _) _) _)
    (mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal wide) _) _)).trans_eq
  dsimp only [trialCount, ε]
  push_cast
  simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_add, ENNReal.ofReal_pow,
    ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
  ring

/-- A single finite-coordinate event with an exponential price pays for
packing disjoint witnesses at the indicated radius. -/
theorem packing_room {t : ℝ} (r : ℕ) (_tp : 0 < t) (p : ℝ≥0∞)
    (bill : p ≤ ENNReal.ofReal (Real.exp (-t/200)))
    (slack : 400*((4*r+1:ℕ):ℝ)*Real.log 2 ≤ t) :
    let D := ((4*r+1:ℕ):ℝ)
    let a := t/(2000*D)
    let θ := ENNReal.ofReal (Real.exp (-t/(200*D)))
    θ*(1+p/θ^(4*r+1)) ≤ ENNReal.ofReal (Real.exp (-5*a)) := by
  intro D a Θ
  let θ := Real.exp (-t/(200*D))
  have pos : 0 < D := by dsimp [D]; positivity
  have hp : 0 < θ := Real.exp_pos _
  change ENNReal.ofReal θ*(1+p/(ENNReal.ofReal θ)^(4*r+1)) ≤ _
  have powθ : θ^(4*r+1) = Real.exp (-t/200) := by
    rw [← Real.exp_nat_mul]
    congr 1
    change D*(-t/(200*D)) = -t/200
    field_simp
  have two : Real.log 2 ≤ t/(400*D) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [slack]
  have scalar : θ*(1+1) ≤ Real.exp (-5*a) := by
    have h : θ * Real.exp (Real.log 2) = Real.exp (-t/(200*D)+Real.log 2) := (Real.exp_add ..).symm
    rw [Real.exp_log (by norm_num : (0:ℝ) < 2)] at h
    rw [show (1+1:ℝ)=2 by norm_num,h]
    apply Real.exp_le_exp.mpr
    dsimp only [a]
    have eq : -t/(200*D)+t/(400*D) = -5*(t/(2000*D)) := by ring
    linarith only [two,eq]
  rw [← ENNReal.ofReal_pow hp.le,powθ]
  have one : p/ENNReal.ofReal (Real.exp (-t/200)) ≤ 1 := by
    have div := ENNReal.div_le_div_right bill (ENNReal.ofReal (Real.exp (-t/200)))
    simpa only [ENNReal.div_self (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)) ENNReal.ofReal_ne_top] using div
  apply (mul_le_mul_right (add_le_add le_rfl one) _).trans
  simpa only [ENNReal.ofReal_mul hp.le, ENNReal.ofReal_add zero_le_one zero_le_one,
    ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal scalar

/-- For every finite width there is a verified physical second-trial hull
law, without a block spacing assumption or an assumed merged-component price.
It covers simultaneously all choices of the short interval and both labels. -/
theorem hull_of_local_tests (P : DisorderLaw) (w : ℕ) (γ t δ : ℝ)
    (cold : trialThreshold P w ≤ t) (_size : |γ| = Real.exp (-t))
    (hδ : δ ≤ Real.exp (-t/100)) (o : ℤ) {L : ℕ} (M : Disorder → Finset (Fin L))
    (cover : ∀ ω i, i ∈ M ω → chunk o i.val (w+2) ω ∈
      oldTest (Real.exp (-t/20)) (w+1) ∪ gapTest (w+2) (widened t δ w)) (i : Fin L) (m : ℕ) :
    let D := ((4*(w+2)+1:ℕ):ℝ)
    let a := t/(2000*D)
    law P {ω | ∃ I ∈ contiguousComponents (M ω), NearHull i I ∧ m ≤ I.card} ≤
      ENNReal.ofReal ((10*Real.exp (9/(2*a)))*Real.exp (-(a/6)*(1+Real.log (1+(m:ℝ))^2))) := by
  intro D a
  have ht : 1000 ≤ t := (le_max_left ..).trans cold
  have rest := (le_max_right ..).trans cold
  have count : 200*Real.log (max 1 (trialCount P w)) ≤ t := (le_max_left ..).trans rest
  have slack : 400*D*Real.log 2 ≤ t := (le_max_right ..).trans rest
  have pos : 0 < D := by dsimp [D]; positivity
  have tp : 0 < t := by linarith
  let θ := Real.exp (-t/(200*D))
  have hp : 0 < θ := Real.exp_pos _
  have hs : θ ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr tp.le) (by positivity))
  have cnt : trialCount P w ≤ Real.exp (t/200) := by
    apply (le_max_right 1 _).trans
    rw [← Real.exp_log (show 0 < max 1 (trialCount P w) from zero_lt_one.trans_le (le_max_left ..))]
    apply Real.exp_le_exp.mpr
    linarith
  have bill : trialPrice P t δ w ≤ ENNReal.ofReal (Real.exp (-t/200)) := by
    apply (price_count P w tp.le hδ).trans (ENNReal.ofReal_le_ofReal ?_)
    apply (mul_le_mul_of_nonneg_right cnt (Real.exp_pos _).le).trans_eq
    rw [← Real.exp_add]
    congr 1
    ring
  apply anchored_of_cover P t δ o w M cover (ENNReal.ofReal θ) (ENNReal.ofReal_ne_zero_iff.mpr hp)
    (by exact_mod_cast ENNReal.ofReal_le_ofReal hs) (div_pos tp (by positivity : 0 < 2000*D)) (packing_room (w+2) tp _ bill slack) i m

/-- The component law for all short tests of the first corrected physical
diagonal and for short contacts with the original resonant sites. -/
theorem physical_trial_hull (P : DisorderLaw) (w : ℕ) (γ t δ : ℝ)
    (cold : trialThreshold P w ≤ t) (size : |γ| = Real.exp (-t))
    (hδ : δ ≤ Real.exp (-t/100)) (o : ℤ) {L : ℕ} (i : Fin L) (m : ℕ) :
    let D := ((4*(w+2)+1:ℕ):ℝ)
    let a := t/(2000*D)
    law P {ω | ∃ I ∈ contiguousComponents (trialMask γ t δ o L w ω), NearHull i I ∧ m ≤ I.card} ≤
      ENNReal.ofReal ((10*Real.exp (9/(2*a)))*Real.exp (-(a/6)*(1+Real.log (1+(m:ℝ))^2))) :=
  hull_of_local_tests P w γ t δ cold size hδ o _
    (trialMask_covered γ t δ ((le_max_left ..).trans cold) size o) i m

end ImbrieModel.Multiscale.FiniteScaleHull
