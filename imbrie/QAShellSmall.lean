import imbrie.QAShellTiny

/-! # One fixed smallness choice for all volumes and clocks -/
set_option autoImplicit false
noncomputable section
open ImbrieModel

namespace QAShell
variable {ε : ℝ} {n : ℕ}

def moments := PZ.Ksh Birth.Stage.Cutoff.witness + PZ.c3 Birth.Stage.Cutoff.witness

theorem moments_pos : 0 ≤ moments :=
  add_nonneg (PZ.Ksh_nonneg _) (PZ.c3_nonneg _)

def ceiling : ℝ := min QPConstEx.δT (1 / (10^12 * (1 + moments)))

theorem ceiling_pos : 0 < ceiling :=
  lt_min QPConstEx.δT_pos (by have := moments_pos; positivity)

structure Tiny (ε : ℝ) : Prop where
  pos : 0 < ε
  one : ε ≤ 1
  aux : ε ^ QPConstEx.κT ≤ QPConstEx.δT
  half : ε ^ QPConstEx.κT ≤ 1/2
  absorb : 10^12 * (1 + moments) * ε ^ QPConstEx.κT ≤ 1

theorem tiny {C : QRPC.ConstRec} [QRPC.Adm C] {P : DisorderLaw} {γ : ℝ}
    (ht : QPConstEx.τT P.densityBound ≤ ceiling) (hγ : (QXFinal3.F3g C P QUConst.qStar).InRange γ) :
    Tiny (QPConstEx.epsOf γ) := by
  have h := (root_tau hγ).trans ht
  have hδ := h.trans (min_le_left _ _)
  have he := QPConstEx.epsOf_pos hγ.1
  have h2 := hδ.trans (QPConstEx.δT_le_θT.trans (QPConstEx.θT_le_small.trans
    (by norm_num : (1:ℝ)/10^12 ≤ 1/2)))
  have hu : QPConstEx.epsOf γ ≤ 1 := by
    by_contra! hx
    linarith [Real.one_le_rpow hx.le (show 0 ≤ QPConstEx.κT by unfold QPConstEx.κT; positivity)]
  have hk := moments_pos
  refine ⟨he,hu,hδ,h2,?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < 10^12 * (1+moments))).mp (h.trans (min_le_right _ _))

theorem Tiny.const (h : Tiny ε) {C d : ℝ} (hc : C ≤ 10^12 * (1 + moments))
    (hd : QPConstEx.κT ≤ d) : C ≤ ε ^ (-d) := by
  have he := h.pos
  rw [Real.rpow_neg he.le,← one_div,le_div_iff₀ (by positivity)]
  have := moments_pos
  exact (mul_le_mul hc (Real.rpow_le_rpow_of_exponent_ge he h.one hd)
    (by positivity) (by positivity)).trans h.absorb

theorem Tiny.power (h : Tiny ε) {x y : ℝ} (hxy : y ≤ x) : ε ^ x ≤ ε ^ y :=
  Real.rpow_le_rpow_of_exponent_ge h.pos h.one hxy

theorem Tiny.aux_power (h : Tiny ε) {q : ℕ} (hn : 1 ≤ n) :
    ε ^ ((n:ℝ)/100) ≤ QPConstEx.δT ^ (n-q) := by
  have hm : ((n-q:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n q
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ha := pow_le_pow_left₀ (Real.rpow_nonneg h.pos.le _) h.aux (n-q)
  rw [← Real.rpow_mul_natCast h.pos.le] at ha
  exact (h.power (by unfold QPConstEx.κT; linarith)).trans ha

end QAShell
