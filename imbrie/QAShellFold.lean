import imbrie.QAShellCharges

/-! # A product estimate retaining the connector powers

When a diagonal multiplier moves, the spare power comes from the seed.
When the numerator moves, each undifferentiated multiplier contributes
its own power. The argument also covers a repeated multiplier.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace QAShell
variable {ι : Type} {z : Charge} {a : ι → Charge} {u E b : ℝ}
   {w r : ι → ℝ}

def Charge.Good (c : Charge) : Prop := 0 ≤ c.size ∧ 0 ≤ c.move

structure Letter (a : Charge) (w r E : ℝ) : Prop where
  good : a.Good
  weight : 0 ≤ w
  pos : 0 ≤ r
  one : r ≤ 1
  size : a.size ≤ 2*w*r
  move : a.move ≤ w*E

structure Bundle (z : Charge) (C u b d E : ℝ) : Prop where
  good : z.Good
  weight : 0 ≤ u
  pos : 0 ≤ d
  size : z.size ≤ C*u*b
  move : z.move ≤ C*u*E*(d+b)

theorem Bundle.act {x : Charge} {C v s d : ℝ} (hz : Bundle z C u b d E)
    (hx : Letter x v s E) (hc : 0 ≤ C) (hb : 0 ≤ b) (he : 0 ≤ E) :
    Bundle (x.act z) (32*C) (v*u) b (s*d) E := by
  have hv := hx.weight
  have hu := hz.weight
  have hd := hz.pos
  have hs := hx.pos
  have h0 := hx.good.1
  have h1 := hx.good.2
  have h2 := hz.good.1
  have h3 := hz.good.2
  have hl : x.size ≤ 2*v := hx.size.trans (mul_le_of_le_one_right (by positivity) hx.one)
  refine ⟨⟨?_,?_⟩,by positivity,by positivity,?_,?_⟩
  · unfold Charge.act; dsimp; positivity
  · unfold Charge.act; dsimp; positivity
  · calc
      8*x.size*z.size ≤ 8*(2*v)*(C*u*b) := by gcongr; exact hz.size
      _ ≤ 32*C*(v*u)*b := by nlinarith only [show 0 ≤ C*v*u*b by positivity]
  · have h₁ : 8*x.size*z.move ≤ 8*(2*v*s)*(C*u*E*(d+b)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hx.size (by norm_num)) hz.move h3 (by positivity)
    have h₂ : 8*x.move*z.size ≤ 8*(v*E)*(C*u*b) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hx.move (by norm_num)) hz.size h2 (by positivity)
    refine (add_le_add h₁ h₂).trans ?_
    have ht := mul_le_mul_of_nonneg_left hx.one (show 0 ≤ C*v*u*E*b by positivity)
    linarith only [ht,show 0 ≤ C*v*u*E*b by positivity,show 0 ≤ C*v*u*E*s*d by positivity]

theorem fold_bound (l : List ι) (hz : Bundle z 2 u b 1 E)
    (ha : ∀ i ∈ l, Letter (a i) (w i) (r i) E) (hb : 0 ≤ b) (he : 0 ≤ E) :
    Bundle (stack a z l) (32^l.length * 2) ((l.map w).prod * u) b (l.map r).prod E := by
  induction l with
  | nil => simpa [stack] using hz
  | cons i l ih =>
    have h := (ih (fun k hk => ha k (List.mem_cons_of_mem _ hk))).act
      (ha i (by simp)) (by positivity) hb he
    simpa only [stack,List.foldr_cons,List.map_cons,List.prod_cons,List.length_cons,
      pow_succ',mul_assoc] using h

theorem pair_bound (l : List ι) (hl : l.length ≤ 2) (hz : Bundle z 2 u b 1 E)
    (ha : ∀ i ∈ l, Letter (a i) (w i) (r i) E)
    (hb : 0 ≤ b) (he : 0 ≤ E) (hr : b ≤ (l.map r).prod) :
    let U := (l.map w).prod*u*b
    (stack a z l).Good ∧ (stack a z l).size ≤ 2048 * U ∧ (stack a z l).move ≤ 4096 * ((l.map w).prod*u*(l.map r).prod) * E := by
  have h := fold_bound l hz ha hb he
  have hw := h.weight
  have hc : (32:ℝ)^l.length * 2 ≤ 2048 := by
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 32) hl)
      (by norm_num : (0:ℝ) ≤ 2))
    norm_num
  refine ⟨h.good,h.size.trans ?_,h.move.trans ?_⟩
  · rw [← mul_assoc 2048]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hw) hb
  · have hd := hb.trans hr
    have hu : (l.map r).prod + b ≤ 2 * (l.map r).prod := by linarith
    have hm := mul_le_mul_of_nonneg_left hu
      (show 0 ≤ (32:ℝ)^l.length * 2 * ((l.map w).prod*u)*E by positivity)
    linarith only [hm,mul_le_mul_of_nonneg_right hc
      (show 0 ≤ ((l.map w).prod*u)*E*(l.map r).prod by positivity)]

end QAShell
