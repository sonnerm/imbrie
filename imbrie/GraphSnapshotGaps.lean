import imbrie.GraphSnapshotWords
import imbrie.GraphQuadraticFiber
import imbrie.GraphColumnSlope

/-! # Installed gaps and their column slope in the finite-key recursion -/

noncomputable section
open MBL Finset
namespace ImbrieModel.GraphRotation
open GraphFloorResponse
attribute [local instance] Classical.propDecidable

variable (L N : ℕ)

/-- Installed keys keep their stage of installation. A common type allows
several snapshots to refer to the same row function. -/
abbrev InstallKey := (r : ℕ) × (families L N r).Label

def keyDegree (a : InstallKey L N) := (families L N a.1).degree a.2

def installedPrefix (k : ℕ) : Finset (InstallKey L N) :=
  (range k).sigma fun r => univ.filter (installed (families L N r) (cut (r+1)))

theorem mem_prefix (k : ℕ) (a : InstallKey L N) :
    a ∈ installedPrefix L N k ↔ a.1 < k ∧ installed (families L N a.1) (cut (a.1+1)) a.2 := by
  simp [installedPrefix]

theorem prefix_degree (k : ℕ) {a : InstallKey L N} (ha : a ∈ installedPrefix L N k) :
    1 ≤ keyDegree L N a ∧ keyDegree L N a < cut k := by
  obtain ⟨r, h⟩ := (mem_prefix ..).mp ha
  exact ⟨(cut_pos a.1).trans (families_lower L N a.1 a.2),
    h.1.trans_le (monotone_nat_of_le_succ cut_mono r)⟩

/-- Once installed, a degree has the same keys in all later snapshots. -/
theorem prefix_filter {k K : ℕ} (hk : k ≤ K) :
    (installedPrefix L N K).filter (fun a => keyDegree L N a < cut k) = installedPrefix L N k := by
  ext a
  simp only [mem_filter, mem_prefix]
  constructor
  · rintro ⟨⟨_, h⟩, low⟩
    refine ⟨?_, h⟩
    by_contra! late
    exact (not_le.mpr low) ((monotone_nat_of_le_succ cut_mono late).trans
      (families_lower L N a.1 a.2))
  · rintro ⟨r,h⟩
    exact ⟨⟨r.trans_le hk,h⟩, (prefix_degree L N k ((mem_prefix ..).mpr ⟨r,h⟩)).2⟩

variable {L N}

def keyRow (γ : ℝ) (ω : Disorder) (o : ℤ) (div : Division) (a : InstallKey L N) :=
  (snapshot γ ω o L N div a.1).rows a.2

theorem snapshot_energy_prefix (γ : ℝ) (ω : Disorder) (o : ℤ) (div : Division)
    (k : ℕ) (s : Config L) :
    (snapshot γ ω o L N div k).energy s =
      bareEnergy ω o s + ∑ a ∈ installedPrefix L N k, keyRow γ ω o div a s := by
  simp only [installedPrefix, sum_sigma, sum_filter]
  induction k with
  | zero => simp [snapshot, initial]
  | succ k ih =>
    rw [sum_range_succ, ← add_assoc, ← ih]
    rfl

variable (γ ε : ℝ) (ω : Disorder) (o : ℤ) (z : Fin L)

def lineRow (a : InstallKey L N) (s : Config L) (x : ℝ) :=
  keyRow γ (Multiscale.vary ω (o+z.val) x) o (extended ε) a s

def degreeKeys (L N k n : ℕ) :=
  (installedPrefix L N k).filter fun a => keyDegree L N a = n

theorem degreeKeys_mono {k K n : ℕ} (hk : k ≤ K) :
    degreeKeys L N k n ⊆ degreeKeys L N K n := by
  intro a ha
  obtain ⟨ha,deg⟩ := mem_filter.mp ha
  obtain ⟨r,h⟩ := (mem_prefix ..).mp ha
  exact mem_filter.mpr ⟨(mem_prefix ..).mpr ⟨r.trans_le hk,h⟩,deg⟩

private theorem sum_degrees (k : ℕ) (f : InstallKey L N → ℝ) :
    ∑ n ∈ range (cut k), ∑ a ∈ degreeKeys L N k (n+1), f a =
      ∑ a ∈ installedPrefix L N k, f a := by
  classical
  simp only [degreeKeys, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  obtain ⟨pos, bound⟩ := prefix_degree L N k ha
  rw [sum_eq_single (keyDegree L N a-1)]
  · simp [show keyDegree L N a-1+1 = keyDegree L N a by omega]
  · intro n _ ne
    simp [show keyDegree L N a ≠ n+1 by omega]
  · simp [mem_range, show keyDegree L N a-1 < cut k by omega]

/-- Every earlier snapshot selects whole degrees from the final prefix. -/
def bands (K k : ℕ) : Finset (Fin (cut K)) := univ.filter fun i => i.val+1 < cut k

theorem energy_bands (γ : ℝ) (ω : Disorder) (o : ℤ) (div : Division)
    {K k : ℕ} (hk : k ≤ K) (s : Config L) :
    (snapshot γ ω o L N div k).energy s = bareEnergy ω o s +
      ∑ i ∈ bands K k, ∑ a ∈ degreeKeys L N K (i.val+1), keyRow γ ω o div a s := by
  classical
  rw [snapshot_energy_prefix, ← prefix_filter L N hk, sum_filter, ← sum_degrees K]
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

/-- For a gap at two arbitrary spin rows each installed key occurs once per
endpoint. A single summation site suffices when counting all keys reading
the pivot, independently of how many spins differ between the endpoints. -/
def gapExpansion (N k : ℕ) (p : Config L × Config L) : GapExpansion (InstallKey L N) where
  bare x := bareEnergy (Multiscale.vary ω (o+z.val) x) o p.1 -
    bareEnergy (Multiscale.vary ω (o+z.val) x) o p.2
  sites := {0}
  cutoff := cut k
  terms _ n := degreeKeys L N k n
  weight _ _ _ := 1
  energy side _ _ a := lineRow γ ε ω o z a (if side then p.1 else p.2)

theorem gapExpansion_eq (N k : ℕ) (p : Config L × Config L) (x : ℝ) :
    (gapExpansion γ ε ω o z N k p).gap x =
      let E := (snapshot γ (Multiscale.vary ω (o+z.val) x) o L N (extended ε) k).energy
      E p.1 - E p.2 := by
  simp only [GapExpansion.gap, GapExpansion.shift, gapExpansion, sum_singleton,
    Bool.false_eq_true, ↓reduceIte, sum_degrees, lineRow, snapshot_energy_prefix]
  ring

private theorem bare_line (N k : ℕ) (p : Config L × Config L) :
    let D := (gapExpansion γ ε ω o z N k p).bare
    ContDiff ℝ 1 D ∧ ∀ x, |deriv D x| ≤ 2 := by
  intro D
  have hd (x : ℝ) : HasDerivAt D (spinSign (p.1 z) - spinSign (p.2 z)) x :=
    (bare_fiber_deriv ω o p.1 z x).sub (bare_fiber_deriv ω o p.2 z x)
  have eq := funext fun x => (hd x).deriv
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, eq ▸ ?_⟩, ?_⟩
  · exact continuous_const
  · intro x
    rw [(hd x).deriv]
    unfold spinSign
    split <;> split <;> norm_num

/-- Physical installed-gap slopes with a pivot-local count of keys per
degree. The rows, their earlier divisors, the bare slope, and the installedPrefix
identity are supplied by the recursion. It suffices to count the final
prefix since it contains all earlier installations. -/
theorem snapshot_gap_response (N : ℕ) {C : ℝ} (he : 0 < ε) (small : ε ≤ 1) (hC : 0 ≤ C)
    (room : 22*C*ε^17 ≤ 1/7)
    (seed : ∀ i : Fin L, |γ * transverse ω (o+i.val)| ≤ ε^19)
    (K : ℕ) (reads : ℕ → Finset (InstallKey L N))
    (outside : ∀ n a, a ∈ degreeKeys L N K n → a ∉ reads n →
      ∀ s x, deriv (lineRow γ ε ω o z a s) x = 0)
    (count : ∀ n, ((degreeKeys L N K n ∩ reads n).card : ℝ) ≤ C^n)
    (k : ℕ) (hk : k ≤ K) (s t : Config L) :
    let F := gapExpansion γ ε ω o z N k (s,t)
    ContDiff ℝ 1 F.gap ∧ (∀ x, |deriv F.gap x| ≤ 3) ∧
      ∀ x, |deriv F.gap x - deriv F.bare x| ≤ 6*(22*C*ε^17)/(1-22*C*ε^17) := by
  let E := fun r => gapExpansion γ ε ω o z N (min r K)
  have words (r : ℕ) (p : Config L × Config L) (side : Bool) (y : ℤ) (_ : y ∈ (E r p).sites)
      (n : ℕ) (a : InstallKey L N) (ha : a ∈ (E r p).terms y n) :
      ClassWord ε (fun D => ∃ j < r, ∃ q, D = (E j q).gap) n 0 ((E r p).energy side y n a) := by
    obtain ⟨mem, deg⟩ := mem_filter.mp ha
    have before : a.1 < min r K := ((mem_prefix ..).mp mem).1
    have w := snapshot_word γ ε ω o (o+z.val) L N seed a.1 a.2 (if side then p.1 else p.2)
    change keyDegree L N a = n at deg
    subst n
    apply w.mono
    rintro _ ⟨j,hj,b,u,rfl⟩
    refine ⟨j, (hj.trans before).trans_le (min_le_left ..), (u, u+(families L N j).flip b.val), ?_⟩
    dsimp only [E]
    rw [min_eq_left ((hj.trans before).le.trans (min_le_right ..))]
    exact funext (fun x => (gapExpansion_eq γ ε ω o z N j (u, u+(families L N j).flip b.val) x).symm)
  have h := column_gap_slope he small hC room E (fun _ _ _ n => reads n)
    (fun r => bare_line γ ε ω o z N (min r K)) words
    (fun r _ _ _ _ n a ha miss x => outside n a (degreeKeys_mono (min_le_right r K) ha) miss _ x)
    (fun r _ n => by
      simp only [E, gapExpansion, sum_singleton]
      apply le_trans _ (count n)
      exact Nat.cast_le.mpr (card_le_card (fun a ha =>
        mem_inter.mpr ⟨degreeKeys_mono (min_le_right r K) (mem_inter.mp ha).1,
          (mem_inter.mp ha).2⟩))) k (s,t)
  dsimp only [E] at h
  rw [min_eq_left hk] at h
  exact h

theorem snapshot_gap_slope (N : ℕ) {C : ℝ} (he : 0 < ε) (small : ε ≤ 1) (hC : 0 ≤ C)
    (room : 22*C*ε^17 ≤ 1/7)
    (seed : ∀ i : Fin L, |γ * transverse ω (o+i.val)| ≤ ε^19)
    (K : ℕ) (reads : ℕ → Finset (InstallKey L N))
    (outside : ∀ n a, a ∈ degreeKeys L N K n → a ∉ reads n →
      ∀ s x, deriv (lineRow γ ε ω o z a s) x = 0)
    (count : ∀ n, ((degreeKeys L N K n ∩ reads n).card : ℝ) ≤ C^n)
    (k : ℕ) (hk : k ≤ K) (s t : Config L) :
    let D := fun x => let E := (snapshot γ (Multiscale.vary ω (o+z.val) x) o L N
      (extended ε) k).energy
      E s - E t
    ContDiff ℝ 1 D ∧ ∀ x, |deriv D x| ≤ 3 := by
  have h := snapshot_gap_response γ ε ω o z N he small hC room seed K reads outside count k hk s t
  have eq := funext (gapExpansion_eq γ ε ω o z N k (s,t))
  exact eq ▸ And.intro h.1 h.2.1

end ImbrieModel.GraphRotation
