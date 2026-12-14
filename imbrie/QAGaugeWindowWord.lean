import imbrie.QAGaugeWindowFresh

/-! # A single visible word from estimates on just its letters

Use the envelope of a word independently in each coordinate. Coordinates
can overlap. Only the shells actually occurring in the word need a norm
estimate. Reversing the order in the commutator estimate uses only
the size of the original seed, with no size hypothesis on its partner.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL

namespace QAGauge

variable {L n : ℕ} {κ : Type} {W W' ε r Γ θ : ℝ}
  {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}

structure WordRates (W W' ε r Γ θ : ℝ) : Prop where
  pos : 0 < ε
  eps : ε ≤ 1
  rate : 0 ≤ r
  mag : 0 ≤ Γ
  mag_le : Γ ≤ ε ^ r
  price : 0 ≤ W
  margin : 0 ≤ θ
  next : (1 + θ) * W ≤ W'

theorem WordRates.le (h : WordRates W W' ε r Γ θ) : W ≤ W' :=
  (le_mul_of_one_le_left h.price (le_add_of_nonneg_right h.margin)).trans h.next

def seedFits (W ε r Γ : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ)
    (α : ℝ) (p : ℕ) (s : Fin L) (F F' : Op L) : Prop :=
  ‖F' - F‖ ≤ pay W ε r S φ dv α p s ∧ ‖F‖ ≤ |α| * Γ ^ p

variable {B A : Type} {K : B → Finset (Fin n)} {tb : A → Finset (Fin n)}
  {tw : A → ℝ} {tg : A → ℕ} {cr : κ → A → ℝ} {M M' : A → Op L} {s : Fin L}

def letterFits (Γ : ℝ) (S : Finset κ) (dv : κ → ℝ) (tw : A → ℝ) (tg : A → ℕ)
    (cr : κ → A → ℝ) (M M' : A → Op L) (a : A) : Prop :=
  let μ := |tw a| * Γ ^ tg a
  ‖M a‖ ≤ μ ∧ ‖M' a‖ ≤ μ ∧
    ‖M' a - M a‖ ≤ (∑ c ∈ S, cr c a * dv c) * μ

def shellSum (W ε r Γ θ : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ)
    (cr : κ → A → ℝ) (G : ℕ) (s : Fin L) {m : ℕ} (ws : Fin m → A) : Prop :=
  ∀ c ∈ S, ∑ i, Γ ^ G * cr c (ws i) ≤ θ * W * QPS2.flr ε r 0 (φ c s) G

private theorem mix {m : ℕ} (b : ℝ) (g : Fin m → κ → ℝ) (f : κ → ℝ) (N : ℝ) :
    b * ((∑ c ∈ S, f c * dv c) + (∑ i, ∑ c ∈ S, g i c * dv c) * N) =
      ∑ c ∈ S, (b * (f c + (∑ i, g i c) * N)) * dv c := by
  rw [Finset.sum_comm (s := Finset.univ) (t := S),Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_mul]
  ring

theorem word_move (h : WordRates W W' ε r Γ θ) (hd : ∀ c, 0 ≤ dv c)
    (hc : ∀ c a, 0 ≤ cr c a)
    (v : I1QWord.WordT B A K tb) (sw : B → ℝ) (sg : B → ℕ) {α : ℝ} {F F' : Op L}
    (hα : |α| ≤ 1 / (v.1.factorial : ℝ))
    (hs : seedFits W ε r Γ S φ dv (sw v.2.1.1) (sg v.2.1.1) s F F')
    (hl : ∀ i, letterFits Γ S dv tw tg cr M M' (v.2.1.2 i))
    (hsum : shellSum W ε r Γ θ S φ cr (I1QWord.WordT.grade sg tg v) s v.2.1.2) :
    ‖(α : ℂ) • QUNearAlg.nestF (fun i => M' (v.2.1.2 i)) F' -
      (α : ℂ) • QUNearAlg.nestF (fun i => M (v.2.1.2 i)) F‖ ≤
      pay W' ε r S φ dv (I1QWord.WordT.weight sw tw v) (I1QWord.WordT.grade sg tg v) s := by
  let μ := fun a => |tw a| * Γ ^ tg a
  let N := |sw v.2.1.1| * Γ ^ sg v.2.1.1
  let f := fun c => QPS2.env W ε r (sw v.2.1.1) (sg v.2.1.1) 0 (φ c s)
  let b := (2 : ℝ) ^ v.1 * ∏ i, μ (v.2.1.2 i)
  have hμ : ∀ a, 0 ≤ μ a := fun _ => mul_nonneg (abs_nonneg _) (pow_nonneg h.mag _)
  have hb : 0 ≤ b := mul_nonneg (pow_nonneg zero_le_two _) (Finset.prod_nonneg fun _ _ => hμ _)
  have hm := QUNv.norm_nestF_sub_le2 (m := v.1) (fun i => M' (v.2.1.2 i)) (fun i => M (v.2.1.2 i))
    F' F (fun i => μ (v.2.1.2 i)) (fun i => ∑ c ∈ S, cr c (v.2.1.2 i) * dv c) N
    (fun i => (hl i).2.1) (fun i => (hl i).1)
    (fun i => (norm_sub_rev _ _).trans_le (hl i).2.2) hs.2
  rw [norm_sub_rev,norm_sub_rev F F'] at hm
  refine (QUNv.smul_near α _ _ hm).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add hs.1 le_rfl) hb) (abs_nonneg α)).trans ?_
  rw [← mul_assoc]
  erw [mix (S := S) (dv := dv) (|α| * b) (fun i c => cr c (v.2.1.2 i)) f N]
  refine Finset.sum_le_sum fun c hmem => mul_le_mul_of_nonneg_right ?_ (hd c)
  rw [mul_assoc]
  exact QFEcMod.wordT_env v sw sg tw tg μ (cr c) h.pos h.eps h.rate h.mag h.mag_le h.price
    h.margin h.next (abs_nonneg α) hα hμ (fun _ => le_rfl)
    (QPS2.env_nonneg h.price h.pos.le _ _ _ _) le_rfl ((norm_nonneg _).trans hs.2) le_rfl
    (hc c) (hsum c hmem)

end QAGauge
