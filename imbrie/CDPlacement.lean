import imbrie.CDTree
import imbrie.PRCertificateCount

/-! Reversible ranks for retained relative placements. -/
noncomputable section
namespace ImbrieModel.CD
open Finset Real ReserveFunction

/-- The finite set of placements admitted by the gap and containment cutoffs. -/
def placements (l₁ l₂ g c : ℤ) : Finset ℤ :=
  (Icc (-(l₂ + g + c)) (l₁ + g + c)).filter (PR.Retained l₁ l₂ g c)

/-- Rank in the increasing enumeration of retained placements. -/
def placementRank {l₁ l₂ g c d : ℤ} (h : d ∈ placements l₁ l₂ g c) : ℕ :=
  ((placements l₁ l₂ g c).orderIsoOfFin rfl).symm ⟨d, h⟩

/-- Recover a relative offset from its rank and the four range parameters. -/
def placementDecode (l₁ l₂ g c : ℤ) (n : ℕ) : Option ℤ :=
  if h : n < (placements l₁ l₂ g c).card then
    some (((placements l₁ l₂ g c).orderIsoOfFin rfl) ⟨n, h⟩).val
  else none

theorem placementRank_lt {l₁ l₂ g c d : ℤ} (h : d ∈ placements l₁ l₂ g c) :
    placementRank h < (placements l₁ l₂ g c).card := by
  exact Fin.isLt _

theorem placementDecode_rank {l₁ l₂ g c d : ℤ} (h : d ∈ placements l₁ l₂ g c) :
    placementDecode l₁ l₂ g c (placementRank h) = some d := by
  simp [placementDecode, placementRank]

theorem placements_card {l₁ l₂ g c : ℤ} (h₁ : 1 ≤ l₁) (h₂ : 1 ≤ l₂)
    (hg : 0 ≤ g) (hc : 0 ≤ c) :
    ((placements l₁ l₂ g c).card : ℤ) ≤ 2 * min l₁ l₂ + 2 * g + c :=
  PR.retained_card_le h₁ h₂ hg hc

/-- A containing waiting child may not dominate the other child. -/
def RetainedJoin (a b : Object) : Prop :=
  (a.lo ≤ b.lo → b.hi ≤ a.hi → a.wait = true → a.mass < b.mass) ∧
  (b.lo ≤ a.lo → a.hi ≤ b.hi → b.wait = true → b.mass < a.mass)

lemma object_length (a : Object) : (a.len : ℤ) = a.hi - a.lo + 1 := by
  have h := a.ordered
  unfold Object.len
  omega

lemma retained_of_legal {g : Geometry} {a b : Object} {g₀ c₀ : ℤ}
    (h : Object.Legal g a b) (hp : RetainedJoin a b)
    (hg : (a.gap b : ℤ) ≤ g₀)
    (hc : g.G * min (a.mass : ℝ) b.mass ≤ (c₀ : ℝ)) :
    PR.Retained a.len b.len g₀ c₀ (b.lo - a.lo) := by
  have la := object_length a
  have lb := object_length b
  have laM : a.len ≤ a.mass := le_max_left ..
  have lbM : b.len ≤ b.mass := le_max_left ..
  have hG : 0 ≤ g.G := by linarith [g.hG]
  have hsmallA (hlo : a.lo ≤ b.lo) (hhi : b.hi ≤ a.hi) : (a.mass : ℝ) ≤ (c₀ : ℝ) := by
    cases wa : a.wait with
    | true =>
      have hs := hp.1 hlo hhi wa
      have hm : min (a.mass : ℝ) b.mass = a.mass := by
        apply min_eq_left; exact_mod_cast hs.le
      rw [hm] at hc
      exact (le_mul_of_one_le_left (by positivity) g.hG).trans hc
    | false =>
      have hmixed := h.mixed_left wa
      rcases le_total a.mass b.mass with hs | hs
      · have hm : min (a.mass : ℝ) b.mass = a.mass := by apply min_eq_left; exact_mod_cast hs
        rw [hm] at hc
        exact (le_mul_of_one_le_left (by positivity) g.hG).trans hc
      · have hm : min (a.mass : ℝ) b.mass = b.mass := by apply min_eq_right; exact_mod_cast hs
        rw [hm] at hc
        linarith
  have hsmallB (hlo : b.lo ≤ a.lo) (hhi : a.hi ≤ b.hi) : (b.mass : ℝ) ≤ (c₀ : ℝ) := by
    have hswap : RetainedJoin b a := ⟨hp.2, hp.1⟩
    cases wb : b.wait with
    | true =>
      have hs := hswap.1 hlo hhi wb
      have hm : min (a.mass : ℝ) b.mass = b.mass := by apply min_eq_right; exact_mod_cast hs.le
      rw [hm] at hc
      exact (le_mul_of_one_le_left (by positivity) g.hG).trans hc
    | false =>
      have hmixed := h.mixed_right wb
      rcases le_total b.mass a.mass with hs | hs
      · have hm : min (a.mass : ℝ) b.mass = b.mass := by apply min_eq_right; exact_mod_cast hs
        rw [hm] at hc
        exact (le_mul_of_one_le_left (by positivity) g.hG).trans hc
      · have hm : min (a.mass : ℝ) b.mass = a.mass := by apply min_eq_left; exact_mod_cast hs
        rw [hm] at hc
        linarith
  unfold PR.Retained
  by_cases hn : PR.Nested a.len b.len (b.lo - a.lo)
  · right; refine ⟨hn, ?_⟩
    unfold PR.Nested at hn
    rcases hn with hn | hn
    · have hlo : a.lo ≤ b.lo := by omega
      have hhi : b.hi ≤ a.hi := by omega
      have hs : ((a.mass : ℕ) : ℤ) ≤ c₀ := by exact_mod_cast hsmallA hlo hhi
      have : ((a.len : ℕ) : ℤ) ≤ a.mass := by exact_mod_cast laM
      have : ((b.len : ℕ) : ℤ) ≤ b.mass := by exact_mod_cast lbM
      omega
    · have hlo : b.lo ≤ a.lo := by omega
      have hhi : a.hi ≤ b.hi := by omega
      have hs : ((b.mass : ℕ) : ℤ) ≤ c₀ := by exact_mod_cast hsmallB hlo hhi
      have : ((a.len : ℕ) : ℤ) ≤ a.mass := by exact_mod_cast laM
      have : ((b.len : ℕ) : ℤ) ≤ b.mass := by exact_mod_cast lbM
      omega
  · left; refine ⟨hn, ?_⟩
    unfold PR.gapO Object.gap PR.gapI at *
    omega

lemma geometry_Arec_nonneg (g : Geometry) : 0 ≤ g.Arec := by
  have h := mul_nonneg (show 0 ≤ g.K by linarith [g.hK]) g.hAg
  have h' := mul_nonneg (show 0 ≤ g.G by linarith [g.hG]) (sub_nonneg.mpr g.hK)
  linarith [g.hrec]

lemma geometry_Cs_nonneg (g : Geometry) : 0 ≤ g.Cs :=
  ReserveFunction.Cs_nonneg g.hp g.hp₂ g.hconv

lemma tree_mass_le_exp {ι : Type*} [DecidableEq ι] {g : Geometry} {t : Tree ι}
    (ht : t.Valid g) : (t.obj.mass : ℝ) ≤ exp (g.Cs * (t.weight : ℝ) ^ alpha g.p) := by
  have hr := ht.reserve
  have hm : 0 ≤ (t.obj.mass : ℝ) := by positivity
  have hmass : (t.obj.mass : ℝ) ≤ F g.p g.Arec g.Cs t.weight := by
    unfold Tree.Reserve at hr
    split_ifs at hr with hw
    · exact (le_mul_of_one_le_left hm g.hK).trans hr
    · simpa using hr
  apply hmass.trans
  unfold F
  apply exp_le_exp.mpr
  linarith [cs_nonneg (geometry_Arec_nonneg g) g.hp]

lemma min_mass_le_exp {ι : Type*} [DecidableEq ι] {g : Geometry} {a b : Tree ι}
    (ha : a.Valid g) (hb : b.Valid g) :
    min (a.obj.mass : ℝ) b.obj.mass ≤
      exp (g.Cs * ((min a.weight b.weight : ℕ) : ℝ) ^ alpha g.p) := by
  rcases le_total a.weight b.weight with h | h
  · rw [min_eq_left h]
    exact (min_le_left ..).trans (tree_mass_le_exp ha)
  · rw [min_eq_right h]
    exact (min_le_right ..).trans (tree_mass_le_exp hb)

/-- Uniform gap cutoff determined by geometry and the two subtree weights. -/
def gapCut (g : Geometry) (u v : ℕ) : ℤ :=
  ⌈g.Ag * exp (g.p * g.Cs * ((min u v : ℕ) : ℝ) ^ alpha g.p)⌉₊

/-- Uniform containment cutoff determined by geometry and the two subtree weights. -/
def containCut (g : Geometry) (u v : ℕ) : ℤ :=
  ⌈g.G * exp (g.Cs * ((min u v : ℕ) : ℝ) ^ alpha g.p)⌉₊

lemma gapCut_nonneg (g : Geometry) (u v : ℕ) : 0 ≤ gapCut g u v := by
  unfold gapCut; positivity
lemma containCut_nonneg (g : Geometry) (u v : ℕ) : 0 ≤ containCut g u v := by
  unfold containCut; positivity

lemma cutoff_bounds {ι : Type*} [DecidableEq ι] {g : Geometry} {a b : Tree ι}
    (ha : a.Valid g) (hb : b.Valid g) (h : Object.Legal g a.obj b.obj) :
    a.obj.gap b.obj ≤ gapCut g a.weight b.weight ∧
    g.G * min (a.obj.mass : ℝ) b.obj.mass ≤ (containCut g a.weight b.weight : ℝ) := by
  let t : ℝ := ((min a.weight b.weight : ℕ) : ℝ) ^ alpha g.p
  let r : ℝ := exp (g.Cs * t)
  have hr : min (a.obj.mass : ℝ) b.obj.mass ≤ r := min_mass_le_exp ha hb
  have hm : 0 ≤ min (a.obj.mass : ℝ) b.obj.mass := by positivity
  have hp : 0 ≤ g.p := by linarith [g.hp]
  have hrpow : (min (a.obj.mass : ℝ) b.obj.mass) ^ g.p ≤ exp (g.p * g.Cs * t) := by
    calc _ ≤ r ^ g.p := Real.rpow_le_rpow hm hr hp
      _ = _ := by dsimp [r]; rw [← Real.exp_mul]; congr 1; ring
  constructor
  · have hgap : (a.obj.gap b.obj : ℝ) ≤ (gapCut g a.weight b.weight : ℝ) := by
      calc _ ≤ g.Ag * (min (a.obj.mass : ℝ) b.obj.mass) ^ g.p := h.gap_le
        _ ≤ g.Ag * exp (g.p * g.Cs * t) := mul_le_mul_of_nonneg_left hrpow g.hAg
        _ ≤ _ := Nat.le_ceil _
    exact_mod_cast hgap
  · calc _ ≤ g.G * r := mul_le_mul_of_nonneg_left hr (by linarith [g.hG])
      _ ≤ _ := Nat.le_ceil _

end ImbrieModel.CD
