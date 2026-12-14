import imbrie.CDBudget
import imbrie.CDEntropy
import imbrie.CDPlacement
import imbrie.PRCodeAnalysis

/-! # Constants of the count (paper D)

`Params.Cc` is the constant of the decoration ranges `bounds Cc α` (`CDEntropy`), `Ecode` the
exponent of the code count (`PR.codes_exp_bound`), `Ecount` the exponent of the witness count
(`PR.CountRun.Ecert`). The range estimates for leaves, placements and births of a witness. -/

noncomputable section
namespace ImbrieModel.CD
open Real ReserveFunction

/-- The constant of the decoration ranges. -/
def Params.Cc (M : Params) : ℝ :=
  log 676 + 8 * log M.κ + 8 + log 25 + 4 * M.Cs + log (5 + 2 * M.Ag + M.G) + M.p * M.Cs +
    M.Cs / log M.qm + 1

/-- The decoration ranges of the code. -/
def Params.β (M : Params) : PR.Bounds := bounds M.Cc (alpha M.p)

/-- The exponent of the code count (`PR.codes_exp_bound` with `ρ = 2α`). -/
def Params.Ecode (M : Params) : ℝ :=
  3 * ((M.Cc + 3) ^ 2 + M.Cc + 3) + ((M.Cc + 3) ^ 2 + M.Cc + 3) / (2 - (2 : ℝ) ^ (2 * alpha M.p))
    + 2 + log 128

/-- The exponent of the witness count. -/
def Params.Ecount (M : Params) : ℝ :=
  PR.CountRun.Ecert M.Ecode M.Cs ⌈M.Bc⌉₊ ⌈M.H⌉₊ ⌈M.d⌉₊

namespace Params
variable (M : Params)

theorem log_qm_pos : 0 < log M.qm := log_pos M.hqm

theorem Cs_nonneg : 0 ≤ M.Cs := geometry_Cs_nonneg M.toGeometry

theorem one_le_Cc : 1 ≤ M.Cc := by
  unfold Cc
  have h1 : 0 ≤ log (676 : ℝ) := log_nonneg (by norm_num)
  have h2 : 0 ≤ log M.κ := log_nonneg M.hκ
  have h3 : 0 ≤ log (25 : ℝ) := log_nonneg (by norm_num)
  have h4 : 0 ≤ log (5 + 2 * M.Ag + M.G) := log_nonneg (by linarith [M.hAg, M.hG])
  have h5 := M.Cs_nonneg
  have h6 : 0 ≤ M.p * M.Cs := mul_nonneg (by linarith [M.hp]) h5
  have h7 : 0 ≤ M.Cs / log M.qm := div_nonneg h5 M.log_qm_pos.le
  linarith

theorem Ecode_nonneg (hα : alpha M.p < 1 / 2) : 0 ≤ M.Ecode := by
  have hden : 0 < 2 - (2 : ℝ) ^ (2 * alpha M.p) := by
    linarith [ReserveFunction.two_rpow_lt_two (show 2 * alpha M.p < 1 by linarith)]
  have := M.one_le_Cc
  have : 0 ≤ log (128 : ℝ) := log_nonneg (by norm_num)
  unfold Ecode
  positivity

/-- The code count with the explicit exponent `Ecode` (as `CDEntropy.codes_exp_bound`). -/
theorem codes_le (hα : alpha M.p < 1 / 2) :
    ∀ W s, ((PR.codes M.β W s).card : ℝ) ≤ exp (M.Ecode * W) := by
  have hC := M.one_le_Cc
  have hα0 := alpha_pos M.hp
  set C := M.Cc
  set α := alpha M.p
  let A : ℝ := (C + 3)^2 + C + 3
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hρ0 : 0 < 2 * α := by linarith
  have hρ1 : 2 * α < 1 := by linarith
  have hE : M.Ecode = 3 * A + A / (2 - (2 : ℝ) ^ (2 * α)) + 2 + log 128 := rfl
  rw [hE]
  apply PR.codes_exp_bound (bounds C α) hρ0 hρ1 hA
    (bounds_Ks_mono (by linarith) hα0.le) (bounds_Bb_mono (by linarith) hα0.le)
  · intro W hW
    have hw : (1 : ℝ) ≤ W := by exact_mod_cast hW
    have hc := ceil_exp_bound (x := C * W) (by positivity)
    have hl : ((bounds C α).Lb W : ℝ) ≤ exp (C * W + 3) := by
      change ((⌈exp (C * W)⌉₊ + 1 : ℕ) : ℝ) ≤ _
      have hh : (0 : ℝ) ≤ ((⌈exp (C * W)⌉₊ + 1 : ℕ) : ℝ) := by positivity
      linarith
    calc _ ≤ exp (C * W + 3) := hl
      _ ≤ _ := by
        apply exp_le_exp.mpr
        dsimp [A]
        have hs : 0 ≤ (C + 3)^2 * W := mul_nonneg (sq_nonneg _) (by linarith)
        have h3W : (3 : ℝ) ≤ 3 * W := by linarith
        linarith
  · intro a b ha hb
    exact node_price hC hα0.le ha hb
  · intro W hW
    have hw : (1 : ℝ) ≤ W := by exact_mod_cast hW
    have hr : (W : ℝ) ^ (2 * α) ≤ W := by
      simpa using Real.rpow_le_rpow_of_exponent_le hw hρ1.le
    calc _ ≤ exp ((C + 3)^2 * ((W : ℝ) ^ α)^2) := birth_price hC hα0.le hW
      _ ≤ exp (A * W) := by
        apply exp_le_exp.mpr
        rw [rpow_sq hW]
        have hh := mul_le_mul_of_nonneg_left hr (sq_nonneg (C + 3))
        have hh' : 0 ≤ (C + 3) * (W : ℝ) := by positivity
        dsimp [A]
        linarith

/-- Scales grow at least geometrically: `q₋^k ≤ a k`. -/
theorem qm_pow_le (k : ℕ) : M.qm ^ k ≤ (M.a k : ℝ) := by
  induction k with
  | zero => simpa using (show (1 : ℝ) ≤ M.a 0 by exact_mod_cast M.a0)
  | succ k ih =>
    rw [pow_succ]
    have hq : 0 ≤ M.qm := by linarith [M.hqm]
    calc M.qm ^ k * M.qm ≤ M.a k * M.qm := mul_le_mul_of_nonneg_right ih hq
      _ = M.qm * M.a k := by ring
      _ ≤ M.a (k + 1) := M.lo_ratio k

end Params

/-! ## Nested pairs -/

theorem pair_le_sq {u v : ℕ} {X : ℝ} (hu : (u : ℝ) ≤ X) (hv : (v : ℝ) ≤ X) :
    (Nat.pair u v : ℝ) ≤ (X + 1) ^ 2 := by
  have h := Nat.pair_lt_max_add_one_sq u v
  have h' : (Nat.pair u v : ℝ) ≤ ((max u v + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast h.le
  have hm : ((max u v : ℕ) : ℝ) ≤ X := by
    rcases le_total u v with h | h
    · rw [max_eq_right h]; exact hv
    · rw [max_eq_left h]; exact hu
  have h0 : (0 : ℝ) ≤ ((max u v : ℕ) : ℝ) + 1 := by positivity
  calc _ ≤ ((max u v : ℕ) + 1 : ℝ) ^ 2 := by push_cast at h' ⊢; exact h'
    _ ≤ (X + 1) ^ 2 := by gcongr

theorem pair3_le {u v r : ℕ} {X : ℝ} (hX : 1 ≤ X) (hu : (u : ℝ) ≤ X) (hv : (v : ℝ) ≤ X)
    (hr : (r : ℝ) ≤ X) : (Nat.pair u (Nat.pair v r) : ℝ) ≤ 25 * X ^ 4 := by
  have h1 := pair_le_sq hv hr
  have hX1 : X + 1 ≤ 2 * X := by linarith
  have h1' : (Nat.pair v r : ℝ) ≤ 4 * X ^ 2 := by
    calc (Nat.pair v r : ℝ) ≤ (X + 1) ^ 2 := h1
      _ ≤ (2 * X) ^ 2 := by gcongr
      _ = 4 * X ^ 2 := by ring
  have hXX : X ≤ X ^ 2 := by
    simpa [sq] using mul_le_mul_of_nonneg_left hX (by linarith : (0 : ℝ) ≤ X)
  have hu' : (u : ℝ) ≤ 4 * X ^ 2 := by linarith
  have h2 := pair_le_sq hu' h1'
  have hX2 : 1 ≤ X ^ 2 := one_le_pow₀ hX
  calc _ ≤ (4 * X ^ 2 + 1) ^ 2 := h2
    _ ≤ (5 * X ^ 2) ^ 2 := by gcongr; linarith
    _ ≤ 25 * X ^ 4 := by ring_nf; rfl

theorem pair4_le {b u v r : ℕ} {X : ℝ} (hX : 1 ≤ X) (hb : (b : ℝ) ≤ X) (hu : (u : ℝ) ≤ X)
    (hv : (v : ℝ) ≤ X) (hr : (r : ℝ) ≤ X) :
    (Nat.pair b (Nat.pair u (Nat.pair v r)) : ℝ) ≤ 676 * X ^ 8 := by
  have h1 := pair3_le hX hu hv hr
  have hX4' : X ≤ X ^ 4 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 4 := pow_le_pow_right₀ hX (by norm_num)
  have hb' : (b : ℝ) ≤ 25 * X ^ 4 := by linarith
  have h2 := pair_le_sq hb' h1
  have hX4 : 1 ≤ X ^ 4 := one_le_pow₀ hX
  calc _ ≤ (25 * X ^ 4 + 1) ^ 2 := h2
    _ ≤ (26 * X ^ 4) ^ 2 := by gcongr; linarith
    _ = 676 * X ^ 8 := by ring

/-! ## Ranges of the decorations of a witness -/

/-- Leaf decorations: type bit, length, requirement and an offset inside the leaf. -/
theorem leaf_range {M : Params} {tp : Tip ID} (v : (Tree.tip tp).Valid M.toGeometry) {A : ℤ}
    (hA1 : tp.obj.lo ≤ A) (hA2 : A ≤ tp.obj.hi) {b : ℕ} (hb : b ≤ 1) :
    (Nat.pair b (Nat.pair tp.obj.len (Nat.pair tp.obj.req (A - tp.obj.lo).toNat)) : ℝ) ≤
      exp (M.Cc * tp.weight) := by
  have hpos : 1 ≤ tp.weight := by cases v with | tip _ pos _ => exact pos
  have hsize : (tp.obj.mass : ℝ) ≤ M.κ * tp.weight := by
    cases v with
    | tip _ _ size =>
      split_ifs at size with h
      · exact size
      · rw [size]; exact le_mul_of_one_le_left (by positivity) M.hκ
  have hw : (1 : ℝ) ≤ tp.weight := by exact_mod_cast hpos
  have hk := M.hκ
  set w : ℝ := (tp.weight : ℝ) with hwdef
  set X : ℝ := M.κ * w with hX
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le hk hw
  have hlen : (tp.obj.len : ℝ) ≤ X := by
    have : tp.obj.len ≤ tp.obj.mass := le_max_left ..
    exact (by exact_mod_cast this : (tp.obj.len : ℝ) ≤ tp.obj.mass).trans hsize
  have hreq : (tp.obj.req : ℝ) ≤ X := by
    have : tp.obj.req ≤ tp.obj.mass := le_max_right ..
    exact (by exact_mod_cast this : (tp.obj.req : ℝ) ≤ tp.obj.mass).trans hsize
  have hoff : (((A - tp.obj.lo).toNat : ℕ) : ℝ) ≤ X := by
    have h1 := object_length tp.obj
    have h2 : (A - tp.obj.lo).toNat ≤ tp.obj.len := by
      have := tp.obj.ordered; omega
    exact (by exact_mod_cast h2 : (((A - tp.obj.lo).toNat : ℕ) : ℝ) ≤ tp.obj.len).trans hlen
  have hb' : (b : ℝ) ≤ X := by
    have : (b : ℝ) ≤ 1 := by exact_mod_cast hb
    linarith
  have h := pair4_le hX1 hb' hlen hreq hoff
  refine h.trans ?_
  have hκpos : 0 < M.κ := by linarith
  have hwpos : 0 < w := by linarith
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hX, Real.log_mul hκpos.ne' hwpos.ne']
  have h1 : 0 ≤ log (676 : ℝ) := log_nonneg (by norm_num)
  have h2 : 0 ≤ log M.κ := log_nonneg hk
  have h3 : 0 ≤ log (25 : ℝ) := log_nonneg (by norm_num)
  have h4 : 0 ≤ log (5 + 2 * M.Ag + M.G) := log_nonneg (by linarith [M.hAg, M.hG])
  have h5 := M.Cs_nonneg
  have h6 : 0 ≤ M.p * M.Cs := mul_nonneg (by linarith [M.hp]) h5
  have h7 : 0 ≤ M.Cs / log M.qm := div_nonneg h5 M.log_qm_pos.le
  have hC : log 676 + 8 * log M.κ + 8 ≤ M.Cc := by unfold Params.Cc; linarith
  have hlw : log w ≤ w - 1 := Real.log_le_sub_one_of_pos hwpos
  have := mul_le_mul_of_nonneg_right hC (by linarith : (0:ℝ) ≤ w)
  push_cast
  have hle : log 676 + 8 * log M.κ ≤ (log 676 + 8 * log M.κ) * w :=
    le_mul_of_one_le_right (by linarith) hw
  linarith

/-- Retained placements at a binary node: at most `exp (Cc min(u,v)^α)`. -/
theorem node_range {M : Params} {a b : Tree ID} (va : a.Valid M.toGeometry)
    (vb : b.Valid M.toGeometry) :
    ((placements a.obj.len b.obj.len (gapCut M.toGeometry a.weight b.weight)
      (containCut M.toGeometry a.weight b.weight)).card : ℝ) ≤
      exp (M.Cc * ((min a.weight b.weight : ℕ) : ℝ) ^ alpha M.p) := by
  have hwa := va.weight_pos
  have hwb := vb.weight_pos
  have hmin : 1 ≤ min a.weight b.weight := le_min hwa hwb
  set t : ℝ := ((min a.weight b.weight : ℕ) : ℝ) ^ alpha M.p with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow (by exact_mod_cast hmin) (alpha_pos M.hp).le
  have hC := placements_card (l₁ := a.obj.len) (l₂ := b.obj.len)
    (g := gapCut M.toGeometry a.weight b.weight) (c := containCut M.toGeometry a.weight b.weight)
    (by exact_mod_cast a.obj.len_pos) (by exact_mod_cast b.obj.len_pos)
    (gapCut_nonneg _ _ _) (containCut_nonneg _ _ _)
  have hC' : ((placements a.obj.len b.obj.len (gapCut M.toGeometry a.weight b.weight)
      (containCut M.toGeometry a.weight b.weight)).card : ℝ) ≤
      2 * min (a.obj.len : ℝ) b.obj.len + 2 * (gapCut M.toGeometry a.weight b.weight : ℝ) +
        (containCut M.toGeometry a.weight b.weight : ℝ) := by exact_mod_cast hC
  have hlen : min (a.obj.len : ℝ) b.obj.len ≤ min (a.obj.mass : ℝ) b.obj.mass := by
    apply min_le_min
    · exact_mod_cast (le_max_left a.obj.len a.obj.req)
    · exact_mod_cast (le_max_left b.obj.len b.obj.req)
  have hm := min_mass_le_exp va vb
  have hpC : (0 : ℝ) ≤ M.p * M.Cs := mul_nonneg (by linarith [M.hp]) M.Cs_nonneg
  have hE1 : exp (M.Cs * t) ≤ exp (M.p * M.Cs * t) := by
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left M.Cs_nonneg M.hp.le) (by linarith)
  have hE0 : 1 ≤ exp (M.p * M.Cs * t) := Real.one_le_exp (by positivity)
  have hg : (gapCut M.toGeometry a.weight b.weight : ℝ) ≤ M.Ag * exp (M.p * M.Cs * t) + 1 := by
    unfold gapCut
    have := Nat.ceil_lt_add_one (a := M.Ag * exp (M.p * M.Cs * t)) (by have := M.hAg; positivity)
    simp only [Int.cast_natCast]
    rw [ht]; rw [ht] at this
    exact this.le
  have hc : (containCut M.toGeometry a.weight b.weight : ℝ) ≤ M.G * exp (M.Cs * t) + 1 := by
    unfold containCut
    have := Nat.ceil_lt_add_one (a := M.G * exp (M.Cs * t)) (by have := M.hG; positivity)
    simp only [Int.cast_natCast]
    exact this.le
  have hG : 0 ≤ M.G := by linarith [M.hG]
  have hAg := M.hAg
  have hL : 0 < 5 + 2 * M.Ag + M.G := by linarith
  have hlog : 0 ≤ log (5 + 2 * M.Ag + M.G) := log_nonneg (by linarith)
  set E := exp (M.p * M.Cs * t) with hEdef
  have hGc : M.G * exp (M.Cs * t) ≤ M.G * E := mul_le_mul_of_nonneg_left hE1 hG
  have hmain : ((placements a.obj.len b.obj.len (gapCut M.toGeometry a.weight b.weight)
      (containCut M.toGeometry a.weight b.weight)).card : ℝ) ≤ (5 + 2 * M.Ag + M.G) * E := by
    linarith [hlen.trans hm, hE1, hE0]
  refine hmain.trans ?_
  have : (5 + 2 * M.Ag + M.G) * E = exp (log (5 + 2 * M.Ag + M.G) + M.p * M.Cs * t) := by
    rw [exp_add, exp_log hL]
  rw [this]
  apply exp_le_exp.mpr
  have hC : log (5 + 2 * M.Ag + M.G) + M.p * M.Cs ≤ M.Cc := by
    have h1 : 0 ≤ log (676 : ℝ) := log_nonneg (by norm_num)
    have h2 : 0 ≤ log M.κ := log_nonneg M.hκ
    have h3 : 0 ≤ log (25 : ℝ) := log_nonneg (by norm_num)
    have h5 := M.Cs_nonneg
    have h7 : 0 ≤ M.Cs / log M.qm := div_nonneg h5 M.log_qm_pos.le
    unfold Params.Cc; linarith
  have := mul_le_mul_of_nonneg_right hC (by linarith : (0:ℝ) ≤ t)
  have hlogt : log (5 + 2 * M.Ag + M.G) ≤ log (5 + 2 * M.Ag + M.G) * t :=
    le_mul_of_one_le_right hlog ht1
  linarith

/-- Birth decorations: the two extensions and the tag. -/
theorem birth_range {M : Params} {out : Object} {t : Tree ID}
    (v : (Tree.birth out t).Valid M.toGeometry) :
    (Nat.pair (t.obj.lo - out.lo).toNat (Nat.pair (out.hi - t.obj.hi).toNat out.req) : ℝ) ≤
      exp (M.Cc * (t.weight : ℝ) ^ alpha M.p) := by
  have hm := tree_mass_le_exp (g := M.toGeometry) v
  cases v with
  | birth base w proc lo hi el gr =>
    have hwpos := base.weight_pos
    have hτ : (1 : ℝ) ≤ (t.weight : ℝ) ^ alpha M.p :=
      Real.one_le_rpow (by exact_mod_cast hwpos) (alpha_pos M.hp).le
    have hX1 : (1 : ℝ) ≤ out.mass := by exact_mod_cast out.mass_pos
    have hl := object_length out
    have hlm : out.len ≤ out.mass := le_max_left ..
    have ho1 := t.obj.ordered
    have hu : (t.obj.lo - out.lo).toNat ≤ out.mass := by omega
    have hv : (out.hi - t.obj.hi).toNat ≤ out.mass := by omega
    have hr : out.req ≤ out.mass := le_max_right ..
    have h := pair3_le hX1 (by exact_mod_cast hu) (by exact_mod_cast hv) (by exact_mod_cast hr)
    refine h.trans ?_
    set τ : ℝ := (t.weight : ℝ) ^ alpha M.p with hτdef
    have hm' : (out.mass : ℝ) ≤ exp (M.Cs * τ) := hm
    have h4 : 25 * (out.mass : ℝ) ^ 4 ≤ 25 * exp (M.Cs * τ) ^ 4 := by gcongr
    refine h4.trans ?_
    have : 25 * exp (M.Cs * τ) ^ 4 = exp (log 25 + 4 * (M.Cs * τ)) := by
      rw [exp_add, exp_log (by norm_num), ← Real.exp_nat_mul]; norm_num
    rw [this]
    apply exp_le_exp.mpr
    have h1 : 0 ≤ log (676 : ℝ) := log_nonneg (by norm_num)
    have h2 : 0 ≤ log M.κ := log_nonneg M.hκ
    have h4' : 0 ≤ log (5 + 2 * M.Ag + M.G) := log_nonneg (by linarith [M.hAg, M.hG])
    have h5 := M.Cs_nonneg
    have h6 : 0 ≤ M.p * M.Cs := mul_nonneg (by linarith [M.hp]) h5
    have h7 : 0 ≤ M.Cs / log M.qm := div_nonneg h5 M.log_qm_pos.le
    have hC : log 25 + 4 * M.Cs ≤ M.Cc := by unfold Params.Cc; linarith
    have := mul_le_mul_of_nonneg_right hC (by linarith : (0:ℝ) ≤ τ)
    have hlog25 : log (25 : ℝ) ≤ log (25 : ℝ) * τ :=
      le_mul_of_one_le_right (log_nonneg (by norm_num)) hτ
    linarith

/-- The stage index of a birth tag: `k ≤ Cc w^α`. -/
theorem stage_range {M : Params} {out : Object} {t : Tree ID}
    (v : (Tree.birth out t).Valid M.toGeometry) {k : ℕ} (hk : M.a k = out.req) :
    (k : ℝ) ≤ M.Cc * (t.weight : ℝ) ^ alpha M.p := by
  have hm := tree_mass_le_exp (g := M.toGeometry) v
  have hwpos : 1 ≤ t.weight := by cases v with | birth base _ _ _ _ _ _ => exact base.weight_pos
  have hτ : (1 : ℝ) ≤ (t.weight : ℝ) ^ alpha M.p :=
    Real.one_le_rpow (by exact_mod_cast hwpos) (alpha_pos M.hp).le
  set τ : ℝ := (t.weight : ℝ) ^ alpha M.p with hτdef
  have hm' : (out.mass : ℝ) ≤ exp (M.Cs * τ) := hm
  have hr : (out.req : ℝ) ≤ out.mass := by exact_mod_cast (le_max_right out.len out.req)
  have hq := M.qm_pow_le k
  rw [hk] at hq
  have hq0 : 0 < M.qm ^ k := pow_pos (by linarith [M.hqm]) k
  have hlog : (k : ℝ) * log M.qm ≤ M.Cs * τ := by
    rw [← Real.log_pow]
    exact (Real.log_le_iff_le_exp hq0).mpr (hq.trans (hr.trans hm'))
  have hL := M.log_qm_pos
  have h5 := M.Cs_nonneg
  have hk' : (k : ℝ) ≤ M.Cs / log M.qm * τ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]; linarith
  have h1 : 0 ≤ log (676 : ℝ) := log_nonneg (by norm_num)
  have h2 : 0 ≤ log M.κ := log_nonneg M.hκ
  have h3 : 0 ≤ log (25 : ℝ) := log_nonneg (by norm_num)
  have h4 : 0 ≤ log (5 + 2 * M.Ag + M.G) := log_nonneg (by linarith [M.hAg, M.hG])
  have h6 : 0 ≤ M.p * M.Cs := mul_nonneg (by linarith [M.hp]) h5
  have hC : M.Cs / log M.qm ≤ M.Cc := by unfold Params.Cc; linarith
  exact hk'.trans (mul_le_mul_of_nonneg_right hC (by linarith))

end ImbrieModel.CD
