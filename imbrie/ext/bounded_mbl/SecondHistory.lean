import imbrie.ext.bounded_mbl.SecondScale
import imbrie.ext.bounded_mbl.SweepHistory

/-! # Joint probabilities of defects in the second sweep -/

open MBL MeasureTheory
open scoped ENNReal

noncomputable section
namespace BoundedMBL

/-- Every prescribed center misses its second rotation. The box offset and
length are arbitrary. -/
def secondFailures (J Δ δ γ : ℝ) (o L : ℕ) (S : Finset ℕ) : Set Disorder :=
  {ω | ∀ a ∈ S, ∃ j : Fin L, j.val = a ∧ j ∉ secondGood J Δ ω o L δ γ}

/-- Ticket 53 names the large window. Tickets 0 through 52 name the
short windows at the possible retained hoppings in the clearance test. -/
private def testCenter (a : ℕ) (t : Fin 54) := a+t.val-26

private def testStart (a : ℕ) (t : Fin 54) :=
  if t.val = 53 then a-25 else testCenter a t-1

private def testLength (L a : ℕ) (t : Fin 54) :=
  if t.val = 53 then min L (a+26)-(a-25) else min L (testCenter a t+3)-(testCenter a t-1)

private theorem failed_test {J Δ δ γ : ℝ} {ω : Disorder} {o L : ℕ} (j : Fin L)
    (h : j ∉ secondGood J Δ ω o L δ γ) :
    ∃ t : Fin 54, ¬ BoxSep J Δ ω (o+testStart j.val t) (testLength L j.val t)
      (if t.val = 53 then γ else δ) := by
  classical
  by_cases hg : BoxSep J Δ ω (o+residualStart j 24) (residualLength j 24) γ
  · have hex : ∃ k ∈ ball j 26, k.val+1 < L ∧ k ∉ goodHoppings J Δ ω o L δ := by
      by_contra! hh
      exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh,hg⟩)
    obtain ⟨k,hk,hp,hm⟩ := hex
    simp [ball] at hk
    let t : Fin 54 := ⟨k.val+26-j.val,by omega⟩
    have ht : t.val ≠ 53 := by dsimp [t]; omega
    have hc : testCenter j.val t = k.val := by dsimp [testCenter,t]; omega
    refine ⟨t,?_⟩
    simp only [testStart,testLength,ht,ite_false,hc]
    intro hbox
    exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,hbox⟩)
  · exact ⟨53,by simpa [testStart,testLength,residualStart,residualLength] using hg⟩

/-- Each separated failed center has at most 54 possible physical gap
witnesses. The largest of 56 residue classes consists of disjoint tests,
even when the requested sites include adjacent centers. -/
theorem LLA.law_secondFailures_le {J Δ ν C δ γ : ℝ} (lla : LLA J Δ ν C)
    (hδ : 0 < δ) (hγ : 0 < γ) {p q : ℝ≥0∞} (hq : q ≤ 1) (hcost : 54*p ≤ q^56)
    (hshort : ∀ n ≤ 4, ENNReal.ofReal (δ^ν*C^n) ≤ p)
    (hlong : ∀ n ≤ 51, ENNReal.ofReal (γ^ν*C^n) ≤ p) (o L : ℕ) (S : Finset ℕ) :
    law (secondFailures J Δ δ γ o L S) ≤ q^S.card := by
  classical
  obtain ⟨F,hFS,hcard,hcolor⟩ := largest_color 56 (by decide) S
  let Fail (f : F → Fin 54) := {ω : Disorder | ∀ a ∈ (Finset.univ : Finset F),
    ¬ BoxSep J Δ ω (o+testStart a.val (f a)) (testLength L a.val (f a))
      (if (f a).val = 53 then γ else δ)}
  have sub : secondFailures J Δ δ γ o L S ⊆ ⋃ f, Fail f := by
    intro ω hw
    have pick (a : F) : ∃ t : Fin 54, ¬ BoxSep J Δ ω (o+testStart a.val t)
        (testLength L a.val t) (if t.val = 53 then γ else δ) := by
      obtain ⟨j,he,hj⟩ := hw a (hFS a.property)
      exact he ▸ failed_test j hj
    choose f hf using pick
    exact Set.mem_iUnion.mpr ⟨f,fun a _ => hf a⟩
  have one (f : F → Fin 54) : law (Fail f) ≤ p^F.card := by
    let start (a : F) := o+testStart a.val (f a)
    let len (a : F) := testLength L a.val (f a)
    have extent (a : F) (x : Fin (len a)) : a.val ≤ testStart a.val (f a)+x.val+27 ∧
        testStart a.val (f a)+x.val ≤ a.val+28 := by
      have hx := x.isLt
      have ht := (f a).isLt
      dsimp [len,testLength,testCenter] at hx
      dsimp [testStart,testCenter]
      split_ifs at * <;> omega
    have disj : Function.Injective (fun v : (a : F) × Fin (len a) => start v.1+v.2.val) := by
      rintro ⟨a,x⟩ ⟨b,y⟩ he
      change start a+x.val = start b+y.val at he
      have hx := extent a x
      have hy := extent b y
      have hc := hcolor _ a.property _ b.property
      have hab : a.val = b.val := by dsimp [start] at he; omega
      obtain rfl := Subtype.ext hab
      obtain rfl := Fin.ext (show x.val = y.val by omega)
      rfl
    refine (lla.law_disjoint_box_failures_le start len disj (fun a => if (f a).val = 53 then γ else δ)
      Finset.univ (fun a _ => by split_ifs <;> assumption)).trans ?_
    calc
      _ ≤ ∏ _a : F, p := Finset.prod_le_prod (fun a _ => by
        dsimp [len,testLength]; split_ifs
        · exact hlong _ (by omega)
        · exact hshort _ (by omega))
      _ = _ := by simp
  calc
    _ ≤ _ := (measure_mono sub).trans (measure_iUnion_le _)
    _ ≤ ∑' _f : F → Fin 54, p^F.card := ENNReal.tsum_le_tsum one
    _ = (54*p)^F.card := by simp [nsmul_eq_mul,mul_pow]
    _ ≤ (q^56)^F.card := pow_le_pow_left' hcost _
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_of_le_one (bot_le : 0 ≤ q) hq hcard

/-- Common gap threshold paying for all the physical gap witnesses at the
second sweep. -/
def secondHistoryGap (ν C : ℝ) := (((1/512 : ℝ)^56)/(54*(1+|C|)^51))^(1/ν)

/-- Each prescribed failed center costs a factor of at most one in 512,
including when the specified centers are adjacent. -/
theorem LLA.law_secondFailures_historyGap_le {J Δ ν C : ℝ} (lla : LLA J Δ ν C)
    (hν : 0 < ν) (o L : ℕ) (S : Finset ℕ) :
    let g := secondHistoryGap ν C
    law (secondFailures J Δ g g o L S) ≤ (ENNReal.ofReal (1/512))^S.card := by
  let g := secondHistoryGap ν C
  let q := ENNReal.ofReal (1/512)
  let p := ENNReal.ofReal (((1/512 : ℝ)^56)/54)
  have hg : 0 < g := by dsimp [g,secondHistoryGap]; positivity
  have hr : ∀ n ≤ 51, ENNReal.ofReal (g^ν*C^n) ≤ p := by
    intro n hn
    refine (box_rate hg hn).trans_eq ?_
    apply congrArg ENNReal.ofReal
    dsimp [g,secondHistoryGap]
    rw [← Real.rpow_mul (by positivity),one_div_mul_cancel hν.ne',Real.rpow_one]
    field_simp
  have hc : 54*p ≤ q^56 := by
    dsimp [p,q]
    rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_ofNat (n := 54),
      ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    linarith
  exact lla.law_secondFailures_le hg hg
    (show q ≤ 1 by dsimp [q]; norm_num [ENNReal.ofReal_div_of_pos]) hc (fun n hn => hr n (by omega))
    hr o L S

/-- Trees of the centers carrying the unswept quadratic errors obey the same
stretched-exponential hull bound as first-sweep histories. -/
theorem LLA.law_secondFailureHull_le {J Δ ν C κ : ℝ} (lla : LLA J Δ ν C)
    (hν : 0 < ν) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (o L i r : ℕ) :
    let g := secondHistoryGap ν C
    law (BondHistory.largeHull (secondFailures J Δ g g o L) κ i r) ≤
      (2 : ℝ≥0∞)⁻¹ ^ ⌈(r : ℝ)^collarExponent κ⌉₊ := by
  exact BondHistory.law_largeHull_le (lla.law_secondFailures_historyGap_le hν o L)
    (ENNReal.ofReal_le_ofReal (by norm_num)) hκ hκ1 i r

end BoundedMBL
