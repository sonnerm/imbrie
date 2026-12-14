import imbrie.IntervalGradedMoment
import imbrie.IntervalGradedKeyCount

/-! # The column bound (V) for the interval-graded run from a slope bound on its rows

E2a, target 2, as far as it is proved. Everything in (V) except one analytic
input is derived here for the interval-graded run:

* the installed energy is the bare energy plus the installed rows, grouped by
  degree, with a single installation stage per degree (`energy_bands`);
* a row does not change under a flip outside the collar of radius
  `rowRadius r` of its sites, and does not depend on a longitudinal field
  outside it (`locality`);
* at most `A^m` installed keys of degree `m` read a given site (`reading_card_le`,
  `A = 9D`), and two sites read by one key are closer than `7m`
  (`reading_window`), so the read window is `R m = 7m` and `P = 15`.

The missing input is `RowSlope`: along every longitudinal field line of a
seeded sample, every installed extended row of degree `m` has slope at most
`3·(22ε^17)^m`. For the old run this follows from `snapshot_word` (class
words at the degree, which there equals the order in `γ`). For the
interval-graded run the degree includes the hole charge, while the available
class words have the order in `γ`; see the file's report. Given `RowSlope`,
`columnV_of_rowSlope` gives `ColumnV` with `η = 198·(15t/(1-15t))`,
`t = 22·A·ε^17`, under `15t < 1/100`.
-/

noncomputable section
open MBL Finset Matrix BoundedMBL.Interaction
open BoundedMBL (pad)
open BoundedMBL.Multiscale (Region)
namespace ImbrieModel.GraphRotation.IntervalGraded.Column
open GraphPivotReservation GraphReadWindowColumn Multiscale Multiscale.JointWindow
open ImbrieModel.GraphRotation.IntervalGraded.KeyCount
attribute [local instance] Classical.propDecidable

variable {L N : ℕ}

/-- Installed labels keep their stage of installation. -/
abbrev Key (L N : ℕ) := (r : ℕ) × (family L N r).Label

def keyDegree (a : Key L N) := (family L N a.1).degree a.2

def prefixKeys (L N k : ℕ) : Finset (Key L N) :=
  (range k).sigma fun r => univ.filter (installed (family L N r).toFamily (cut (r+1)))

theorem mem_prefix (k : ℕ) (a : Key L N) :
    a ∈ prefixKeys L N k ↔ a.1 < k ∧ installed (family L N a.1).toFamily (cut (a.1+1)) a.2 := by
  simp [prefixKeys]

theorem prefix_degree (k : ℕ) {a : Key L N} (ha : a ∈ prefixKeys L N k) :
    1 ≤ keyDegree a ∧ keyDegree a < cut k := by
  obtain ⟨r, h⟩ := (mem_prefix ..).mp ha
  exact ⟨(cut_pos a.1).trans (lower L N a.1 a.2),
    h.1.trans_le (monotone_nat_of_le_succ cut_mono r)⟩

theorem prefix_filter {k K : ℕ} (hk : k ≤ K) :
    (prefixKeys L N K).filter (fun a => keyDegree a < cut k) = prefixKeys L N k := by
  ext a
  simp only [mem_filter, mem_prefix]
  constructor
  · rintro ⟨⟨_, h⟩, low⟩
    refine ⟨?_, h⟩
    by_contra! late
    exact (not_le.mpr low) ((monotone_nat_of_le_succ cut_mono late).trans (lower L N a.1 a.2))
  · rintro ⟨r,h⟩
    exact ⟨⟨r.trans_le hk,h⟩, (prefix_degree k ((mem_prefix ..).mpr ⟨r,h⟩)).2⟩

def keyRow (γ : ℝ) (ω : Disorder) (o : ℤ) (div : Division) (a : Key L N) :=
  (snapshot γ ω o L N div a.1).rows a.2

theorem energy_prefix (γ : ℝ) (ω : Disorder) (o : ℤ) (div : Division) (k : ℕ) (s : Config L) :
    (snapshot γ ω o L N div k).energy s =
      bareEnergy ω o s + ∑ a ∈ prefixKeys L N k, keyRow γ ω o div a s := by
  simp only [prefixKeys, sum_sigma, sum_filter]
  induction k with
  | zero => simp [snapshot, initial]
  | succ k ih =>
    rw [sum_range_succ, ← add_assoc, ← ih]
    rfl

def degreeKeys (L N k n : ℕ) := (prefixKeys L N k).filter fun a => keyDegree a = n

private theorem sum_degrees (k : ℕ) (f : Key L N → ℝ) :
    ∑ n ∈ range (cut k), ∑ a ∈ degreeKeys L N k (n+1), f a = ∑ a ∈ prefixKeys L N k, f a := by
  simp only [degreeKeys, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  obtain ⟨pos, bound⟩ := prefix_degree k ha
  rw [sum_eq_single (keyDegree a-1)]
  · simp [show keyDegree a-1+1 = keyDegree a by omega]
  · intro n _ ne
    simp [show keyDegree a ≠ n+1 by omega]
  · simp [mem_range, show keyDegree a-1 < cut k by omega]

def bands (K k : ℕ) : Finset (Fin (cut K)) := univ.filter fun i => i.val+1 < cut k

theorem energy_bands (γ : ℝ) (ω : Disorder) (o : ℤ) (div : Division)
    {K k : ℕ} (hk : k ≤ K) (s : Config L) :
    (snapshot γ ω o L N div k).energy s = bareEnergy ω o s +
      ∑ i ∈ bands K k, ∑ a ∈ degreeKeys L N K (i.val+1), keyRow γ ω o div a s := by
  rw [energy_prefix, ← prefix_filter hk, sum_filter, ← sum_degrees K]
  congr 1
  rw [bands, sum_filter, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  by_cases low : j.val+1 < cut k
  · simp only [low, ↓reduceIte]
    apply sum_congr rfl
    intro a ha
    simp only [(mem_filter.mp ha).2, low, ↓reduceIte]
  · simp only [low, ↓reduceIte]
    exact sum_eq_zero (fun a ha => by simp only [(mem_filter.mp ha).2, low, ↓reduceIte])

private theorem same_stage {K m : ℕ} {a b : Key L N}
    (ha : a ∈ degreeKeys L N K m) (hb : b ∈ degreeKeys L N K m) : a.1 = b.1 := by
  have bounds (c : Key L N) (hc : c ∈ degreeKeys L N K m) : cut c.1 ≤ m ∧ m < cut (c.1+1) := by
    obtain ⟨mem,deg⟩ := mem_filter.mp hc
    rw [← deg]
    exact ⟨lower L N c.1 c.2,((mem_prefix ..).mp mem).2.1⟩
  obtain ⟨la,ua⟩ := bounds a ha
  obtain ⟨lb,ub⟩ := bounds b hb
  apply le_antisymm <;> by_contra! late
  · exact (not_le.mpr ub) ((monotone_nat_of_le_succ cut_mono late).trans la)
  · exact (not_le.mpr ua) ((monotone_nat_of_le_succ cut_mono late).trans lb)

/-- The proved read collar of an installed key. -/
def collar (a : Key L N) : Region L := pad (rowRadius a.1) ((family L N a.1).sites a.2)

private theorem radius_le (k : ℕ) : rowRadius k ≤ 3*cut k := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k => exact Nat.mul_le_mul_left _ (cut_mono k)

private theorem collar_sub (a : Key L N) : collar a ⊆ pad (3*cut a.1) ((family L N a.1).sites a.2) := by
  intro x hx
  obtain ⟨i,hi,near⟩ := mem_biUnion.mp hx
  have := radius_le a.1
  exact mem_biUnion.mpr ⟨i,hi,by simp [ball] at near ⊢; omega⟩

def readBase : ℝ := 9*keyBase

theorem readBase_one_le : 1 ≤ readBase := by
  have := one_le_keyBase
  unfold readBase
  linarith

/-- At most `A^m` installed keys of degree `m` read a given site. -/
theorem collar_count (K m : ℕ) (z : Fin L) :
    (((degreeKeys L N K m).filter fun a => z ∈ collar a).card : ℝ) ≤ readBase^m := by
  rcases ((degreeKeys L N K m).filter fun a => z ∈ collar a).eq_empty_or_nonempty with e | ⟨b,hb⟩
  · rw [e, card_empty, Nat.cast_zero]
    exact pow_nonneg (zero_le_one.trans readBase_one_le) _
  have hb' := (mem_filter.mp hb).1
  let r := b.1
  let tag (i : (family L N r).Label) : Key L N := ⟨r,i⟩
  have sub : (degreeKeys L N K m).filter (fun a => z ∈ collar a) ⊆ (reading L N r m z).image tag := by
    rintro ⟨q,i⟩ hi
    obtain ⟨key,read⟩ := mem_filter.mp hi
    obtain rfl : q = r := same_stage key hb'
    apply mem_image.mpr
    refine ⟨i, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp key).2, collar_sub _ read⟩, rfl⟩
  exact (Nat.cast_le.mpr ((card_le_card sub).trans card_image_le)).trans
    (reading_card_le L N r m z)

theorem collar_window {a : Key L N} {x y : Fin L} (hx : x ∈ collar a) (hy : y ∈ collar a) :
    x.val < y.val + 7*keyDegree a :=
  reading_window a.1 a.2 (collar_sub a hx) (collar_sub a hy)

variable (γ : ℝ) (o : ℤ)

/-- The missing analytic input of (V) for the interval-graded run: on every
longitudinal field line of a seeded sample, each installed extended row of
degree `m` has slope at most `3·(22ε^17)^m`. -/
def RowSlope (ε : ℝ) (L N K : ℕ) : Prop :=
  ∀ ω : Disorder, (∀ i : Fin L, |γ * transverse ω (o+i.val)| ≤ ε^19) →
    ∀ a ∈ prefixKeys L N K, ∀ (z : Fin L) (s : Config L) (x : ℝ),
      |deriv (fun x => keyRow γ (vary ω (o+z.val) x) o (extended ε) a s) x| ≤
        3*(22*ε^17)^(keyDegree a)

/-- The same statement with a free base `τ` in place of `22ε^17`: every
installed extended row of degree `m` has slope at most `3·τ^m` on every
longitudinal field line of a seeded sample. -/
def RowSlopeAt (τ ε : ℝ) (L N K : ℕ) : Prop :=
  ∀ ω : Disorder, (∀ i : Fin L, |γ * transverse ω (o+i.val)| ≤ ε^19) →
    ∀ a ∈ prefixKeys L N K, ∀ (z : Fin L) (s : Config L) (x : ℝ),
      |deriv (fun x => keyRow γ (vary ω (o+z.val) x) o (extended ε) a s) x| ≤
        3*τ^(keyDegree a)

theorem rowSlopeAt_iff (ε : ℝ) (L N K : ℕ) :
    RowSlope γ o ε L N K ↔ RowSlopeAt γ o (22*ε^17) ε L N K := Iff.rfl

theorem key_spin (ω : Disorder) (div : Division) (a : Key L N) {y : Fin L}
    (miss : y ∉ collar a) (s : Config L) :
    keyRow γ ω o div a (flip s y) = keyRow γ ω o div a s := by
  have loc := (locality γ ω o L N div a.1).1 a.2
  exact loc ω.1 ω.1 _ _ (fun _ _ => rfl) (fun j hj => by
    have ne : j ≠ y := fun h => miss (h ▸ hj)
    simp [flip, Function.update_of_ne ne])

theorem key_line (ω : Disorder) (div : Division) (a : Key L N) {z : Fin L}
    (miss : z ∉ collar a) (s : Config L) (x : ℝ) :
    keyRow γ (vary ω (o+z.val) x) o div a s = keyRow γ ω o div a s := by
  have loc := (locality γ ω o L N div a.1).1 a.2
  exact loc (Function.update ω.1 (o+z.val) x) ω.1 _ _ (fun j hj => by
    have ne : o + (j.val : ℤ) ≠ o + z.val := fun h => miss (by
      have : j = z := Fin.ext (by omega)
      exact this ▸ hj)
    simp [Function.update_of_ne ne]) (fun _ _ => rfl)

private theorem resample_update (S : Finset ℤ) (ω : Disorder) (x : S → ℝ) (e : ↥S) (t : ℝ) :
    replacePivots S ω (Function.update x e t) = vary (replacePivots S ω x) e.val t := by
  refine Prod.ext ?_ rfl
  funext j
  by_cases eq : j = e.val
  · subst j
    simp [replacePivots,vary,Function.updateFinset,e.property]
  · by_cases mem : j ∈ S
    · have ne : (⟨j,mem⟩ : ↥S) ≠ e := fun h => eq (congrArg Subtype.val h)
      simp [replacePivots,vary,Function.updateFinset,mem,Function.update_of_ne,ne,eq]
    · simp [replacePivots,vary,Function.updateFinset,mem,Function.update_of_ne eq]

theorem width_seven (m : ℕ) (_ : 1 ≤ m) : (2*((7*m : ℕ) : ℝ)+1) ≤ (15:ℝ)^m := by
  have := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 14) m
  push_cast
  norm_num at this
  linarith

/-- **E2a, target 2, from a slope bound with any base.** `RowSlopeAt τ`
implies (V) for the interval-graded run, with window `7m`, `P = 15`, the
anchored constant `A = readBase` and `t = readBase·τ`. -/
theorem columnV_of_slope (τ ε : ℝ) (L N K n : ℕ) (sites : Fin n → Fin L)
    (rows : Fin n → Config L) (hτ : 0 ≤ τ)
    (slope : RowSlopeAt γ o τ ε L N K) (room : 15*(readBase*τ) < 1/100) :
    Moment.ColumnV (fun ω k => (snapshot γ ω o L N (extended ε) k).energy) γ ε o K sites rows
      (onceVisited (fun j => o+((sites j).val : ℤ)) \
        overloadedWith (fun j => o+((sites j).val : ℤ))
          (kernel (cut K) (fun m => 7*m) (readBase*τ))
          (15*(readBase*τ)/(1-15*(readBase*τ))) 32)
      (198*(15*(readBase*τ)/(1-15*(readBase*τ)))) := by
  let t := readBase*τ
  let v := fun j : Fin n => o+((sites j).val : ℤ)
  change 15*t < 1/100 at room
  intro S J stage stages lam inj nested ω seed x e good
  obtain ⟨j₀,_,atSite⟩ := mem_image.mp (mem_filter.mp (mem_sdiff.mp good).1).1
  let z := sites j₀
  change o+(z.val : ℤ) = e.val at atSite
  let Ω := replacePivots S ω x
  let En := fun ω k => (snapshot γ ω o L N (extended ε) k).energy
  let R := Moment.remainder En S ω o sites rows J stage
  have smooth : ∀ (S : Finset ℤ) (ω : Disorder) k s,
      ContDiff ℝ 1 (fun x : S → ℝ => En (replacePivots S ω x) k s) :=
    fun S ω k s => Moment.fiber_smooth γ o ε L N S ω k s
  have hD := ((Moment.remainder_smooth En smooth S ω o sites rows J stage).differentiable
    (by norm_num) x).hasFDerivAt
  change HasFDerivAt R (fderiv ℝ R x) x at hD
  have hD' : HasFDerivAt R (fderiv ℝ R x) (Function.update x e (x e)) := by
    rwa [Function.update_eq_self]
  have along := hD'.comp_hasDerivAt (x e) (hasDerivAt_update x e (x e))
  -- the rows along the line
  let line (a : Key L N) (s : Config L) (u : ℝ) := keyRow γ (vary Ω (o+z.val) u) o (extended ε) a s
  have lineSmooth (a : Key L N) (s : Config L) : ContDiff ℝ 1 (line a s) := by
    have fs (i : Fin L) : ContDiff ℝ 1 (fun u : ℝ => (Function.update Ω.1 (o+z.val) u) (o+i.val)) := by
      by_cases h : o+(i.val : ℤ) = o+z.val
      · simp only [h, Function.update_self]; exact contDiff_id
      · simp only [Function.update_of_ne h]; exact contDiff_const
    exact (Moment.snapshot_contDiff γ o ε Ω L N (fun u => Function.update Ω.1 (o+z.val) u) fs a.1).2 a.2 s
  let F (i : Fin (cut K)) (j : Fin n) (u : ℝ) := ∑ a ∈ degreeKeys L N K (i.val+1),
    (line a (flip (rows j) (sites j)) u - line a (rows j) u)
  let U (u : S) := bands K (stage u)
  have repr (w : S) : (fun u => R (Function.update x e u) w) =
      fun u => ∑ q, GraphTreeJacobian.treeMatrix J w q * ∑ i ∈ U q, ∑ j ∈ J q, F i j u := by
    funext u
    simp only [R, Moment.remainder, resample_update, mulVec, dotProduct]
    apply sum_congr rfl
    intro q _
    congr 1
    simp only [stepGap, ← atSite]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp only [En, energy_bands γ _ o _ (stages q), add_sub_cancel_left, ← sum_sub_distrib, F, line, Ω, U]
  have dF (i : Fin (cut K)) (j : Fin n) : HasDerivAt (F i j) (deriv (F i j) (x e)) (x e) := by
    apply DifferentiableAt.hasDerivAt
    apply DifferentiableAt.fun_sum
    intro a _
    exact ((lineSmooth a _).differentiable (by norm_num) _).sub
      ((lineSmooth a _).differentiable (by norm_num) _)
  have deriv_eq (w : S) := (HasDerivAt.fun_sum fun (q : S) (_ : q ∈ univ) =>
    (HasDerivAt.fun_sum fun i (_ : i ∈ U q) =>
      HasDerivAt.fun_sum fun j (_ : j ∈ J q) => dF i j).const_mul
        (GraphTreeJacobian.treeMatrix J w q)).deriv
  have eq (w : S) : fderiv ℝ R x (Pi.single e 1) w =
      ∑ q, GraphTreeJacobian.treeMatrix J w q * ∑ i ∈ U q, ∑ j ∈ J q, deriv (F i j) (x e) := by
    rw [← deriv_eq w, ← repr w]
    exact ((hasDerivAt_pi.mp along) w).deriv.symm
  change ∑ w, |fderiv ℝ R x (Pi.single e 1) w| ≤ _
  simp only [eq]
  -- one degree, one flip
  have ht : 0 ≤ t := mul_nonneg (zero_le_one.trans readBase_one_le) hτ
  have change (i : Fin (cut K)) (j : Fin n) :
      |deriv (F i j) (x e)| ≤ 6 * window (7*(i.val+1)) (t^(i.val+1)) (v j) (o+z.val) := by
    let m := i.val+1
    let Ks := degreeKeys L N K m
    let both := Ks.filter fun a => z ∈ collar a ∧ sites j ∈ collar a
    have hd : HasDerivAt (F i j) (∑ a ∈ Ks, (deriv (line a (flip (rows j) (sites j))) (x e) -
        deriv (line a (rows j)) (x e))) (x e) :=
      HasDerivAt.fun_sum fun a _ =>
        (((lineSmooth a _).differentiable (by norm_num) _).hasDerivAt).sub
          (((lineSmooth a _).differentiable (by norm_num) _).hasDerivAt)
    rw [hd.deriv]
    have zero (a : Key L N) (ha : a ∈ Ks) (miss : a ∉ both) :
        deriv (line a (flip (rows j) (sites j))) (x e) - deriv (line a (rows j)) (x e) = 0 := by
      by_cases hz : z ∈ collar a
      · have hs : sites j ∉ collar a := fun h => miss (mem_filter.mpr ⟨ha,hz,h⟩)
        have same : line a (flip (rows j) (sites j)) = line a (rows j) := funext fun u =>
          key_spin γ o _ _ a hs _
        rw [same, sub_self]
      · have flat (s : Config L) : line a s = fun _ => keyRow γ Ω o (extended ε) a s :=
          funext fun u => key_line γ o Ω _ a hz s u
        rw [flat, flat, deriv_const, deriv_const, sub_self]
    have restrict : ∑ a ∈ Ks, (deriv (line a (flip (rows j) (sites j))) (x e) -
        deriv (line a (rows j)) (x e)) = ∑ a ∈ both, (deriv (line a (flip (rows j) (sites j))) (x e) -
        deriv (line a (rows j)) (x e)) :=
      (sum_subset (filter_subset _ _) (fun a ha miss => zero a ha miss)).symm
    rw [restrict]
    have Ωseed (i : Fin L) : |γ * transverse Ω (o+i.val)| ≤ ε^19 := seed i
    have each (a : Key L N) (ha : a ∈ both) :
        |deriv (line a (flip (rows j) (sites j))) (x e) - deriv (line a (rows j)) (x e)| ≤
          2*(3*τ^m) := by
      have key := (mem_filter.mp (mem_filter.mp ha).1).1
      have deg : keyDegree a = m := (mem_filter.mp (mem_filter.mp ha).1).2
      have h1 := slope Ω Ωseed a key z (flip (rows j) (sites j)) (x e)
      have h2 := slope Ω Ωseed a key z (rows j) (x e)
      rw [deg] at h1 h2
      have := abs_sub (deriv (line a (flip (rows j) (sites j))) (x e)) (deriv (line a (rows j)) (x e))
      change |deriv (line a _) (x e)| ≤ _ at h1 h2
      linarith
    unfold window
    split_ifs with near
    · have card : (both.card : ℝ) ≤ readBase^m :=
        (Nat.cast_le.mpr (card_le_card (fun a ha => mem_filter.mpr
          ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2.1⟩))).trans (collar_count K m z)
      calc
        _ ≤ ∑ a ∈ both, 2*(3*τ^m) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum each)
        _ = both.card * (6*τ^m) := by rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ readBase^m * (6*τ^m) := by gcongr
        _ = _ := by dsimp only [t, m]; rw [mul_pow]; ring
    · have empty : both = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        obtain ⟨_,hz,hs⟩ := mem_filter.mp ha
        have deg : keyDegree a = m := (mem_filter.mp (mem_filter.mp ha).1).2
        have w1 := collar_window hz hs
        have w2 := collar_window hs hz
        rw [deg] at w1 w2
        apply near
        dsimp only [v]
        rw [abs_le]
        constructor <;> push_cast <;> omega
      simp [empty]
  have col (y : ℤ) (T : Finset ℤ) : ∑ q ∈ T, kernel (cut K) (fun m => 7*m) t q y ≤ 15*t/(1-15*t) := by
    simpa only [kernel, window, abs_sub_comm y] using
      kernel_sum (cut K) (fun m => 7*m) ht (by norm_num) width_seven (by linarith) T y
  have hered (q w : S) (sub : J q ⊂ J w) : U q ⊆ U w := fun i hi =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans_le
      (monotone_nat_of_le_succ cut_mono (nested q w sub))⟩
  have h := column v (o+z.val) (fun m => 7*m) col (by norm_num : (0:ℝ) ≤ 6) (atSite ▸ good)
    J lam inj U hered (fun i j => deriv (F i j) (x e)) change
  exact h.trans_eq (by ring)

/-- **E2a, target 2, conditional.** `RowSlope` implies (V) for the
interval-graded run, with window `7m`, `P = 15` and the anchored constant
`A = readBase`. -/
theorem columnV_of_rowSlope (ε : ℝ) (L N K n : ℕ) (sites : Fin n → Fin L)
    (rows : Fin n → Config L) (he : 0 < ε)
    (slope : RowSlope γ o ε L N K) :
    let t := 22*readBase*ε^17
    let v := fun j => o+((sites j).val : ℤ)
    15*t < 1/100 →
    Moment.ColumnV (fun ω k => (snapshot γ ω o L N (extended ε) k).energy) γ ε o K sites rows
      (onceVisited v \ overloadedWith v (kernel (cut K) (fun m => 7*m) t) (15*t/(1-15*t)) 32)
      (198*(15*t/(1-15*t))) := by
  intro t v room
  have eq : readBase*(22*ε^17) = t := by dsimp only [t]; ring
  have h := columnV_of_slope γ o (22*ε^17) ε L N K n sites rows (by positivity) slope
    (by rw [eq]; exact room)
  rw [eq] at h
  exact h

/-- Joint inverse-gap moment of the selected installed gap sums on the
interval-graded pass event, from a slope bound with any base `τ`. -/
theorem law_gap_moment_of_slope (P : DisorderLaw) (S : Finset ℤ) (τ ε : ℝ) (L N K n : ℕ)
    (sites : Fin n → Fin L) (rows : Fin n → Config L) (J : S → Finset (Fin n))
    (stage : S → ℕ) (piv : S → Fin n)
    (stages : ∀ u, stage u ≤ K)
    (lam : ∀ u v, Disjoint (J u) (J v) ∨ J u ⊆ J v ∨ J v ⊆ J u) (inj : Function.Injective J)
    (nested : ∀ u v, J u ⊂ J v → stage u ≤ stage v)
    (owns : ∀ e, piv e ∈ J e) (priv : ∀ e w, J w ⊂ J e → piv e ∉ J w)
    (address : ∀ e, o+((sites (piv e)).val : ℤ) = e.val)
    (he : 0 < ε) (coupling : |γ| ≤ ε^19) (hτ : 0 ≤ τ) (slope : RowSlopeAt γ o τ ε L N K)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let t := readBase*τ
    let v := fun j => o+((sites j).val : ℤ)
    let η := 198*(15*t/(1-15*t))
    15*t < 1/100 →
    (∀ e : S, e.val ∈ onceVisited v \ overloadedWith v (kernel (cut K) (fun m => 7*m) t)
      (15*t/(1-15*t)) 32) →
    (∫⁻ ω in {ω | passing γ ω o L N ε K}, ∏ u : S, ENNReal.ofReal
      ((|stepGap (snapshot γ ω o L N physical (stage u)).energy sites rows (J u)|⁻¹) ^ p)
        ∂law P) ≤
      (BoundedMBL.DressedWindowMoment.cost
        ((2*(P.densityBound : ENNReal)) * ENNReal.ofReal (1/(2-η))) p) ^ S.card := by
  intro t v η room good
  have ht : 0 ≤ t := mul_nonneg (zero_le_one.trans readBase_one_le) hτ
  have r0 : 0 ≤ 15*t := by positivity
  have η0 : 0 ≤ η := mul_nonneg (by norm_num) (div_nonneg r0 (by linarith))
  exact Moment.law_gap_moment γ o P S ε L N K sites rows J stage piv stages lam inj nested owns
    priv address _ good (fun e => (mem_sdiff.mp (good e)).1) he coupling η0
    (GraphFloorResponse.column_lt_two room)
    (columnV_of_slope γ o τ ε L N K n sites rows hτ slope room) hp0 hp1

/-- E2a, target 3, from `RowSlope`: joint inverse-gap moment of the selected
installed gap sums on the interval-graded pass event, at the surviving pivots
of the kernel with window `7m`. -/
theorem law_gap_moment_of_rowSlope (P : DisorderLaw) (S : Finset ℤ) (ε : ℝ) (L N K n : ℕ)
    (sites : Fin n → Fin L) (rows : Fin n → Config L) (J : S → Finset (Fin n))
    (stage : S → ℕ) (piv : S → Fin n)
    (stages : ∀ u, stage u ≤ K)
    (lam : ∀ u v, Disjoint (J u) (J v) ∨ J u ⊆ J v ∨ J v ⊆ J u) (inj : Function.Injective J)
    (nested : ∀ u v, J u ⊂ J v → stage u ≤ stage v)
    (owns : ∀ e, piv e ∈ J e) (priv : ∀ e w, J w ⊂ J e → piv e ∉ J w)
    (address : ∀ e, o+((sites (piv e)).val : ℤ) = e.val)
    (he : 0 < ε) (coupling : |γ| ≤ ε^19) (slope : RowSlope γ o ε L N K)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let t := 22*readBase*ε^17
    let v := fun j => o+((sites j).val : ℤ)
    let η := 198*(15*t/(1-15*t))
    15*t < 1/100 →
    (∀ e : S, e.val ∈ onceVisited v \ overloadedWith v (kernel (cut K) (fun m => 7*m) t)
      (15*t/(1-15*t)) 32) →
    (∫⁻ ω in {ω | passing γ ω o L N ε K}, ∏ u : S, ENNReal.ofReal
      ((|stepGap (snapshot γ ω o L N physical (stage u)).energy sites rows (J u)|⁻¹) ^ p)
        ∂law P) ≤
      (BoundedMBL.DressedWindowMoment.cost
        ((2*(P.densityBound : ENNReal)) * ENNReal.ofReal (1/(2-η))) p) ^ S.card := by
  intro t v η room good
  have ht : 0 ≤ t := by have := readBase_one_le; dsimp [t]; positivity
  have r0 : 0 ≤ 15*t := by positivity
  have η0 : 0 ≤ η := mul_nonneg (by norm_num) (div_nonneg r0 (by linarith))
  exact Moment.law_gap_moment γ o P S ε L N K sites rows J stage piv stages lam inj nested owns
    priv address _ good (fun e => (mem_sdiff.mp (good e)).1) he coupling η0
    (GraphFloorResponse.column_lt_two room)
    (columnV_of_rowSlope γ o ε L N K n sites rows he slope room) hp0 hp1

end ImbrieModel.GraphRotation.IntervalGraded.Column
