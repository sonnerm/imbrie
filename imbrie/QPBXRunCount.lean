import imbrie.QUWt
import imbrie.QPRun
import imbrie.QUBxTree
import imbrie.QUBxSize

/-! # QPBXRunCount · clock-weighted counts on the actual tree (packages C10 OPS-RUN, C11 BITS-RUN)

Round QA (2026-12-08), packages **C10 OPS-RUN**, **C11 BITS-RUN**; log `QP_RUN_log.md`.

**The counting device** (the weighted form of `QUBxSize.gens_le`): a cost that pays `w(c)` per
colleague of a word of clock `c` is at most `W_b · mass`, `W_b = Σ_{ℓ < b} w(ℓ)/g(ℓ)`, on every tree
with chronology below `b`, the colleague floor `g` and the grammar's shape. Reason: a word of clock
`c` has at most `mass/g(c)` colleagues, and (chronology) its seed and colleagues only contain words
of clocks `< c`, so the bound telescopes `W_c + w(c)/g(c) = W_{c+1} ≤ W_b`. No per-stage antichain
and no tag–tree link for shells are needed: the clock of every word is in the tree.

* `psi b s t`: the OPS budget of a tree whose words consume wrapper chains of length `≤ 3c` (`c`
  the clock of the word) — per word `12 + 36 c`, per colleague `43 + 36 c`, per connector
  `16 + 36 c`, per split `12 + 36 c` (only when allowed, `s`), per leaf `12`.
* **`psi_le`**: `psi c true t ≤ 12 + 36 c + (12 + Wt g b) · mass t`, `Wt g b = Σ_{ℓ<b} (135 + 288 ℓ)/g ℓ`.
* **`Wt_F3_le`**: at `F3` (`g = a′`, `a′_ℓ ≥ 20.9 · 1.7^ℓ`), `Wt ≤ 64` uniformly in `b`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QUBxTree

namespace QPBXRun

open AT

/-! ## 1. The OPS budget of a tree -/

/-- **The OPS budget of an actual tree** at the clock `b` of the nearest word above (`s`: a split
may be charged here). -/
def psi : ℕ → Bool → AT → ℕ
  | _, _, .leaf .. => 12
  | _, _, .word c _ _ _ y g => 12 + 36 * c + psi c true y + psi c true g
  | _, _, .gnil => 0
  | b, _, .gcons _ _ _ p cs r => 43 + 36 * b + psi b true p + psi b true cs + psi b true r
  | _, _, .cnil => 0
  | b, _, .ccons y r => 16 + 36 * b + psi b true y + psi b true r
  | b, s, .split _ y => if s then 12 + 36 * b + psi b false y else 0

/-- The clock weight `Wt g b = Σ_{ℓ < b} (135 + 288 ℓ)/g ℓ`. -/
def Wt (g : ℕ → ℕ) (b : ℕ) : ℝ := ∑ ℓ ∈ Finset.range b, (135 + 288 * (ℓ : ℝ)) / (g ℓ : ℝ)

theorem Wt_nonneg (g : ℕ → ℕ) (b : ℕ) : 0 ≤ Wt g b :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem Wt_succ (g : ℕ → ℕ) (c : ℕ) : Wt g (c + 1) = Wt g c + (135 + 288 * (c : ℝ)) / (g c : ℝ) := by
  simp [Wt, Finset.sum_range_succ]

theorem Wt_mono (g : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : Wt g a ≤ Wt g b :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h) fun _ _ _ => by positivity

theorem top_pos_of_sh {t : AT} (hs : Sh .gens t) (hne : t ≠ .gnil) : 1 ≤ t.top := by
  cases t with
  | gcons d iv x p cs r => simp [AT.top]
  | gnil => exact absurd rfl hne
  | _ => exact hs.elim

/-- **The OPS budget is linear in the mass** (coefficients, colleague lists, connector lists). -/
theorem psi_le {g : ℕ → ℕ} (hg : ∀ ℓ, 1 ≤ g ℓ) (t : AT) :
    (∀ b c, Chron b t → Fl g c t → Sh .coef t →
      (psi c true t : ℝ) ≤ 12 + 36 * c + (12 + Wt g b) * t.mass ∧
      (psi c false t : ℝ) ≤ (12 + Wt g b) * t.mass) ∧
    (∀ c, Chron c t → Fl g c t → Sh .gens t →
      (psi c true t : ℝ) ≤ t.top * (111 + 216 * (c : ℝ)) + (12 + Wt g c) * t.mass) ∧
    (∀ k b c, Chron b t → Fl g c t → Sh (.conns k) t →
      (psi c true t : ℝ) ≤ k * (28 + 72 * (c : ℝ)) + (12 + Wt g b) * t.mass) := by
  induction t with
  | leaf k m c iv =>
    refine ⟨fun b c hb hf hs => ?_, fun _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast (hs : 1 ≤ m)
    have hW := Wt_nonneg g b
    simp only [psi, AT.mass]
    push_cast
    constructor <;> nlinarith
  | word c' sk iv x s gs ihs ihg =>
    refine ⟨fun b c hb hf hs => ?_, fun _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩
    obtain ⟨hcb, hcs, hcg⟩ := hb
    obtain ⟨hfs, hfg⟩ := hf
    obtain ⟨hss, hsg, hne⟩ := hs
    have h1 := (ihs.1 c' c' hcs hfs hss).1
    have h2 := ihg.2.1 c' hcg hfg hsg
    have h3 := ((QUBxSize.gens_le hg gs).2.1 c' hcg hfg hsg).2
    have htop : (1 : ℝ) ≤ gs.top := by exact_mod_cast top_pos_of_sh hsg hne
    have hgpos : (0 : ℝ) < g c' := by exact_mod_cast hg c'
    have hT : Wt g (c' + 1) ≤ Wt g b := Wt_mono g hcb
    rw [Wt_succ] at hT
    have hms : (0 : ℝ) ≤ s.mass := Nat.cast_nonneg _
    have hmg : (0 : ℝ) ≤ gs.mass := Nat.cast_nonneg _
    have hW := Wt_nonneg g c'
    have hc0 : (0 : ℝ) ≤ c' := Nat.cast_nonneg _
    have hc1 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    -- the colleagues pay the word: `top ≤ mass/g c'`
    have hq : (gs.top : ℝ) * (135 + 288 * (c' : ℝ)) ≤
        (135 + 288 * (c' : ℝ)) / (g c' : ℝ) * gs.mass := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hgpos]
      nlinarith
    have hmain : (psi c true (.word c' sk iv x s gs) : ℝ) ≤ (12 + Wt g b) * (s.mass + gs.mass) := by
      simp only [psi]
      push_cast
      have hw : (0 : ℝ) ≤ (135 + 288 * (c' : ℝ)) / (g c' : ℝ) := by positivity
      calc (12 : ℝ) + 36 * c' + (psi c' true s : ℝ) + (psi c' true gs : ℝ)
          ≤ 12 + 36 * c' + (12 + 36 * c' + (12 + Wt g c') * s.mass) +
              (gs.top * (111 + 216 * (c' : ℝ)) + (12 + Wt g c') * gs.mass) := by linarith
        _ ≤ gs.top * (135 + 288 * (c' : ℝ)) + (12 + Wt g c') * (s.mass + gs.mass) := by nlinarith
        _ ≤ (135 + 288 * (c' : ℝ)) / (g c' : ℝ) * gs.mass + (12 + Wt g c') * (s.mass + gs.mass) := by
            linarith
        _ ≤ (12 + (Wt g c' + (135 + 288 * (c' : ℝ)) / (g c' : ℝ))) * (s.mass + gs.mass) := by
            nlinarith
        _ ≤ (12 + Wt g b) * (s.mass + gs.mass) := by nlinarith
    have hfalse : psi c false (.word c' sk iv x s gs) = psi c true (.word c' sk iv x s gs) := rfl
    simp only [AT.mass, Nat.cast_add]
    rw [hfalse]
    exact ⟨by linarith, hmain⟩
  | gnil =>
    refine ⟨fun _ _ _ _ h => h.elim, fun c _ _ _ => ?_, fun _ _ _ _ _ h => h.elim⟩
    simp [psi, AT.mass, AT.top]
  | gcons d iv x p cs r ihp ihc ihr =>
    refine ⟨fun _ _ _ _ h => h.elim, fun c hc hf hs => ?_, fun _ _ _ _ _ h => ?_⟩
    · obtain ⟨hcp, hcc, hcr⟩ := hc
      obtain ⟨-, hfp, hfc, hfr⟩ := hf
      obtain ⟨hsp, hsc, hsr⟩ := hs
      have h1 := (ihp.1 c c hcp hfp hsp).1
      have h2 := ihc.2.2 2 c c hcc hfc hsc
      have h3 := ihr.2.1 c hcr hfr hsr
      simp only [psi, AT.mass, AT.top, Nat.cast_add, Nat.cast_one]
      push_cast at h2 ⊢
      nlinarith
    · cases h
  | cnil =>
    refine ⟨fun _ _ _ _ h => h.elim, fun _ _ _ h => h.elim, fun k b c _ _ _ => ?_⟩
    have hW := Wt_nonneg g b
    have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    simp only [psi, AT.mass, Nat.cast_zero, mul_zero, add_zero]
    positivity
  | ccons y r ihy ihr =>
    refine ⟨fun _ _ _ _ h => h.elim, fun _ _ _ h => h.elim, fun k b c hb hf hs => ?_⟩
    cases k with
    | zero => exact hs.elim
    | succ k =>
      obtain ⟨hby, hbr⟩ := hb
      obtain ⟨hfy, hfr⟩ := hf
      obtain ⟨hsy, hsr⟩ := hs
      have h1 := (ihy.1 b c hby hfy hsy).1
      have h2 := ihr.2.2 k b c hbr hfr hsr
      simp only [psi, AT.mass, Nat.cast_add, Nat.cast_succ]
      push_cast
      nlinarith
  | split bb y ihy =>
    refine ⟨fun b c hb hf hs => ?_, fun _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩
    have h1 := (ihy.1 b c hb hf hs).2
    have hW := Wt_nonneg g b
    have hm : (0 : ℝ) ≤ y.mass := Nat.cast_nonneg _
    simp only [psi, AT.mass, ite_true, Bool.false_eq_true, ite_false]
    push_cast
    constructor
    · linarith
    · positivity

/-! ## 2. The clock weight at `F3` -/

/-- `Σ_{ℓ < b} ℓ x^ℓ + x^b (7b + 10)/17 · 289/49 = 170/49` at `x = 10/17`. -/
theorem sum_mul_geom (b : ℕ) :
    ∑ ℓ ∈ Finset.range b, (ℓ : ℝ) * (10 / 17 : ℝ) ^ ℓ +
      (10 / 17 : ℝ) ^ b * ((7 * (b : ℝ) + 10) / 17) * (289 / 49) = 170 / 49 := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    rw [Finset.sum_range_succ, ← ih, pow_succ]
    push_cast
    ring

theorem sum_mul_geom_le (b : ℕ) :
    ∑ ℓ ∈ Finset.range b, (ℓ : ℝ) * (10 / 17 : ℝ) ^ ℓ ≤ 170 / 49 := by
  have h := sum_mul_geom b
  have : 0 ≤ (10 / 17 : ℝ) ^ b * ((7 * (b : ℝ) + 10) / 17) * (289 / 49) := by positivity
  linarith

theorem sum_geom_le (b : ℕ) : ∑ ℓ ∈ Finset.range b, (10 / 17 : ℝ) ^ ℓ ≤ 17 / 7 := by
  have hg : ∑ ℓ ∈ Finset.range b, (10 / 17 : ℝ) ^ ℓ ≤ (10 / 17 : ℝ) ^ 0 / (1 - 10 / 17) := by
    rw [Finset.range_eq_Ico]
    exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
  norm_num at hg ⊢
  linarith

/-- **`Wt a′ b ≤ 64` at `F3`, uniformly in `b`, `γ`, `ω`.** -/
theorem Wt_F3_le (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) (ω : Disorder) (b : ℕ) :
    Wt ((QXFinal3.F3 P q).Pr γ ω).ashell b ≤ 64 := by
  unfold Wt
  have hterm : ∀ ℓ ∈ Finset.range b, (135 + 288 * (ℓ : ℝ)) /
      ((((QXFinal3.F3 P q).Pr γ ω).ashell ℓ : ℕ) : ℝ) ≤
      20 / (19 * 22) * (135 * (10 / 17 : ℝ) ^ ℓ + 288 * ((ℓ : ℝ) * (10 / 17 : ℝ) ^ ℓ)) := by
    intro ℓ _
    rw [QUWt.F3_ashell]
    have h := QUWt.inv_ashT_le ℓ
    have hn : (0 : ℝ) ≤ 135 + 288 * (ℓ : ℝ) := by positivity
    calc (135 + 288 * (ℓ : ℝ)) / (QPConstEx.ashT ℓ : ℝ)
        = (135 + 288 * (ℓ : ℝ)) * (1 / (QPConstEx.ashT ℓ : ℝ)) := by ring
      _ ≤ (135 + 288 * (ℓ : ℝ)) * (20 / (19 * 22) * (10 / 17 : ℝ) ^ ℓ) :=
          mul_le_mul_of_nonneg_left h hn
      _ = _ := by ring
  have h1 := sum_mul_geom_le b
  have h2 := sum_geom_le b
  calc ∑ ℓ ∈ Finset.range b, (135 + 288 * (ℓ : ℝ)) /
        ((((QXFinal3.F3 P q).Pr γ ω).ashell ℓ : ℕ) : ℝ)
      ≤ ∑ ℓ ∈ Finset.range b,
          20 / (19 * 22) * (135 * (10 / 17 : ℝ) ^ ℓ + 288 * ((ℓ : ℝ) * (10 / 17 : ℝ) ^ ℓ)) :=
        Finset.sum_le_sum hterm
    _ = 20 / (19 * 22) * (135 * ∑ ℓ ∈ Finset.range b, (10 / 17 : ℝ) ^ ℓ +
          288 * ∑ ℓ ∈ Finset.range b, (ℓ : ℝ) * (10 / 17 : ℝ) ^ ℓ) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 20 / (19 * 22) * (135 * (17 / 7) + 288 * (170 / 49)) := by
        gcongr
    _ ≤ 64 := by norm_num

end QPBXRun

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPBXRun
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
theorem Wt_F3_leg (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) (ω : Disorder) (b : ℕ) :
    Wt ((QXFinal3.F3g Crec P q).Pr γ ω).ashell b ≤ 64 := by
  unfold Wt
  have hterm : ∀ ℓ ∈ Finset.range b, (135 + 288 * (ℓ : ℝ)) /
      ((((QXFinal3.F3g Crec P q).Pr γ ω).ashell ℓ : ℕ) : ℝ) ≤
      20 / (19 * 22) * (135 * (10 / 17 : ℝ) ^ ℓ + 288 * ((ℓ : ℝ) * (10 / 17 : ℝ) ^ ℓ)) := by
    intro ℓ _
    rw [(QUWt.F3_ashellg (Crec := Crec))]
    have h := QUWt.inv_ashT_le ℓ
    have hn : (0 : ℝ) ≤ 135 + 288 * (ℓ : ℝ) := by positivity
    calc (135 + 288 * (ℓ : ℝ)) / (QPConstEx.ashT ℓ : ℝ)
        = (135 + 288 * (ℓ : ℝ)) * (1 / (QPConstEx.ashT ℓ : ℝ)) := by ring
      _ ≤ (135 + 288 * (ℓ : ℝ)) * (20 / (19 * 22) * (10 / 17 : ℝ) ^ ℓ) :=
          mul_le_mul_of_nonneg_left h hn
      _ = _ := by ring
  have h1 := sum_mul_geom_le b
  have h2 := sum_geom_le b
  calc ∑ ℓ ∈ Finset.range b, (135 + 288 * (ℓ : ℝ)) /
        ((((QXFinal3.F3g Crec P q).Pr γ ω).ashell ℓ : ℕ) : ℝ)
      ≤ ∑ ℓ ∈ Finset.range b,
          20 / (19 * 22) * (135 * (10 / 17 : ℝ) ^ ℓ + 288 * ((ℓ : ℝ) * (10 / 17 : ℝ) ^ ℓ)) :=
        Finset.sum_le_sum hterm
    _ = 20 / (19 * 22) * (135 * ∑ ℓ ∈ Finset.range b, (10 / 17 : ℝ) ^ ℓ +
          288 * ∑ ℓ ∈ Finset.range b, (ℓ : ℝ) * (10 / 17 : ℝ) ^ ℓ) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 20 / (19 * 22) * (135 * (17 / 7) + 288 * (170 / 49)) := by
        gcongr
    _ ≤ 64 := by norm_num

end QPBXRun
