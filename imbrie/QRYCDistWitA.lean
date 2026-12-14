import imbrie.QRYCDistS0
import imbrie.PPDefs
import imbrie.QPT2CatCode
import imbrie.QPBXTCCert
import imbrie.QPBXTCCls
import imbrie.QPGeoFzDef
import imbrie.QPPiv9bSafe

/-! # QRYCDistWitA · Y1 leaf L5, piece (a): the common facts (pure)

Log: `QR_YC_log.md` §L5. New file. Sided arithmetic (`sgnB s`), the far point `far s b n` of a birth,
the guard-inside-assignment-guard bound, the side of a component relative to the endpoint, and the
location of the affected set `S0` (a changed site, or a guard that meets a changed site, lies in the
component of that site).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRYCDist

open PP PX.FH QPT2Cat QPBXTCCert QPBXTCCls QPGeoFz QPPiv9b

/-! ## 1. Sided arithmetic -/

/-- The far point of a birth on side `s`, at distance `n` beyond its quantum interval. -/
def far (s : Bool) (b : PX.FH.BirthRec) (n : ℤ) : ℤ := if s then b.B.hi + n else b.B.lo - n

theorem sgnB_true : sgnB true = 1 := by simp [sgnB]
theorem sgnB_false : sgnB false = -1 := by simp [sgnB]

/-- Interval facts of a birth of a register with `GeoHyp`. -/
def BirthOK (b : PX.FH.BirthRec) (A : ℕ) : Prop :=
  b.S.lo ≤ b.B.lo ∧ b.B.hi ≤ b.S.hi ∧ b.S.hi - b.S.lo + 1 ≤ 216 * (A : ℤ)

theorem far_ge (s : Bool) {b : PX.FH.BirthRec} {y : ℤ} (n : ℤ) (hq : InQ b y) :
    (n : ℝ) ≤ sgnB s * ((far s b n - y : ℤ) : ℝ) := by
  obtain ⟨h1, h2⟩ := hq
  have h1' : (b.B.lo : ℝ) ≤ y := by exact_mod_cast h1
  have h2' : (y : ℝ) ≤ b.B.hi := by exact_mod_cast h2
  cases s <;> simp only [sgnB, far, ite_true, ite_false, Bool.false_eq_true] <;> push_cast <;> linarith

theorem far_ge_g (s : Bool) {b : PX.FH.BirthRec} {A : ℕ} (hb : BirthOK b A) {z : ℤ} (n : ℤ) (hz : z ∈ gS b) :
    (n : ℝ) - 216 * A + 1 ≤ sgnB s * ((far s b n - z : ℤ) : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := hb
  have hle := b.B.le
  obtain ⟨hz1, hz2⟩ := Finset.mem_Icc.mp hz
  have : ((n : ℤ) - 216 * A + 1 : ℤ) ≤ (if s then 1 else -1) * (far s b n - z) := by
    cases s <;> simp only [far, ite_true, ite_false, Bool.false_eq_true] <;> omega
  have h' : (((n : ℤ) - 216 * A + 1 : ℤ) : ℝ) ≤ (((if s then 1 else -1) * (far s b n - z) : ℤ) : ℝ) :=
    Int.cast_le.mpr this
  have e : sgnB s = (if s then (1 : ℝ) else -1) := rfl
  rw [e]
  cases s <;> simp at h' ⊢ <;> linarith

theorem gS_within (s : Bool) {b : PX.FH.BirthRec} {A : ℕ} (hb : BirthOK b A) {y z : ℤ} (hy : y ∈ gS b)
    (hz : z ∈ gS b) : sgnB s * ((z - y : ℤ) : ℝ) ≤ 216 * A - 1 := by
  obtain ⟨h1, h2, h3⟩ := hb
  obtain ⟨hz1, hz2⟩ := Finset.mem_Icc.mp hz
  obtain ⟨hy1, hy2⟩ := Finset.mem_Icc.mp hy
  have : (if s then 1 else -1) * (z - y) ≤ 216 * (A : ℤ) - 1 := by
    cases s <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> omega
  have h' : (((if s then 1 else -1) * (z - y) : ℤ) : ℝ) ≤ ((216 * (A : ℤ) - 1 : ℤ) : ℝ) := Int.cast_le.mpr this
  have e : sgnB s = (if s then (1 : ℝ) else -1) := rfl
  rw [e]
  cases s <;> simp at h' ⊢ <;> linarith

theorem far_gd {KA : ℝ} {tg : PX.FH.BirthRec → ℕ} (s : Bool) (b : PX.FH.BirthRec) {n : ℤ} (h0 : 0 ≤ n)
    (h1 : (n : ℝ) ≤ KA * (tg b : ℝ)) : Gd KA tg b (far s b n) := by
  have hle : (b.B.lo : ℝ) ≤ b.B.hi := by exact_mod_cast b.B.le
  have h0' : (0 : ℝ) ≤ n := by exact_mod_cast h0
  unfold Gd
  cases s <;> simp only [far, ite_true, ite_false, Bool.false_eq_true] <;> push_cast <;> constructor <;> linarith

theorem gS_gd {KA : ℝ} {tg : PX.FH.BirthRec → ℕ} {b : PX.FH.BirthRec} {A : ℕ} (hb : BirthOK b A)
    (hA : tg b = A) (hKA : 216 ≤ KA) {z : ℤ} (hz : z ∈ gS b) : Gd KA tg b z := by
  obtain ⟨h1, h2, h3⟩ := hb
  have hle := b.B.le
  obtain ⟨hz1, hz2⟩ := Finset.mem_Icc.mp hz
  have hA0 : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg _
  have e1 : ((b.S.lo : ℤ) : ℝ) ≤ z := by exact_mod_cast hz1
  have e2 : (z : ℝ) ≤ ((b.S.hi : ℤ)) := by exact_mod_cast hz2
  have e3 : ((b.S.lo : ℤ) : ℝ) ≤ b.B.lo := by exact_mod_cast h1
  have e4 : ((b.B.hi : ℤ) : ℝ) ≤ b.S.hi := by exact_mod_cast h2
  have e5 : ((b.S.hi - b.S.lo + 1 : ℤ) : ℝ) ≤ ((216 * (A : ℤ) : ℤ) : ℝ) := by exact_mod_cast h3
  have e6 : ((b.B.lo : ℤ) : ℝ) ≤ b.B.hi := by exact_mod_cast hle
  push_cast at e5
  unfold Gd
  rw [hA]
  have : 216 * (A : ℝ) ≤ KA * A := mul_le_mul_of_nonneg_right hKA hA0
  constructor <;> linarith

/-! ## 2. Sides of components -/

section Sides
variable {cs : List PX.FH.BirthRec} {KA : ℝ} {tg : PX.FH.BirthRec → ℕ}

theorem reg_side (s : Bool) (hKA : 0 ≤ KA) {y e z : ℤ} (hy : sgnB s * ((y - e : ℤ) : ℝ) ≤ 0)
    (hne : Reg cs KA tg y ≠ Reg cs KA tg e) (hz : z ∈ Reg cs KA tg y) :
    sgnB s * ((z - e : ℤ) : ℝ) < 0 := by
  have hye : y ≠ e := fun h => hne (by rw [h])
  have he := mem_reg_self (cs := cs) (KA := KA) (tg := tg) e
  cases s
  · simp only [sgnB_false] at hy ⊢
    have h1 : e < y := by
      have : ((e : ℝ)) < y := by
        have : (y : ℝ) ≠ e := by exact_mod_cast hye
        push_cast at hy
        rcases lt_or_gt_of_ne this with h | h
        · linarith
        · exact h
      exact_mod_cast this
    have := regOrd cs KA tg hKA e y h1 hne.symm e he z hz
    have h2 : ((e : ℤ) : ℝ) < z := by exact_mod_cast this
    push_cast
    linarith
  · simp only [sgnB_true] at hy ⊢
    have h1 : y < e := by
      have : ((y : ℝ)) < e := by
        have : (y : ℝ) ≠ e := by exact_mod_cast hye
        push_cast at hy
        rcases lt_or_gt_of_ne this with h | h
        · exact h
        · linarith
      exact_mod_cast this
    have := regOrd cs KA tg hKA y e h1 hne z hz e he
    have h2 : (z : ℝ) < e := by exact_mod_cast this
    push_cast
    linarith

theorem endS_side (s : Bool) {h : KRow} (hn : (act h).Nonempty) {y : ℤ} (hy : y ∈ act h) :
    sgnB s * ((y - endS h s : ℤ) : ℝ) ≤ 0 := by
  unfold endS
  simp only [hn, ↓reduceDIte]
  cases s
  · simp only [sgnB_false, Bool.false_eq_true, ite_false]
    have := Finset.min'_le (act h) y hy
    have h' : (((act h).min' hn : ℤ) : ℝ) ≤ y := by exact_mod_cast this
    push_cast; linarith
  · simp only [sgnB_true, ite_true]
    have := Finset.le_max' (act h) y hy
    have h' : (y : ℝ) ≤ (((act h).max' hn : ℤ) : ℝ) := by exact_mod_cast this
    push_cast; linarith

end Sides

/-! ## 3. Location of the affected set -/

section Loc
variable {c : T2Class} {cs : List PX.FH.BirthRec} {KA : ℝ}
  {tg : PX.FH.BirthRec → ℕ} {a sep : ℕ → ℕ} {h : KRow}

/-- **(c) Location of `S0`**: every affected site `z` of `h` lies in the component of a changed site `y`,
and is either `y` itself or in the guard of a core of `cs` (a birth before the clock) containing `y`. -/
theorem s0_loc (hG : GeoHyp c.hist h.t a sep) (htg : ∀ b, tg b = a b.k) (hKA : 216 ≤ KA)
    (hLam : ∀ Q ∈ c.hist, ∀ Q' ∈ c.hist, ¬ Disjoint (gS Q) (gS Q') → gS Q ⊆ gS Q' ∨ gS Q' ⊆ gS Q)
    (hcs : ∀ Q ∈ c.hist, Q.k < h.t → ¬ Disjoint (gS Q) (act h) → Q ∈ cs)
    {z : ℤ} (hz : z ∈ S0 c h) :
    ∃ y ∈ act h, z ∈ Reg cs KA tg y ∧
      (z = y ∨ ∃ Q ∈ c.hist, Q ∈ cs ∧ Q.k < h.t ∧ y ∈ gS Q ∧ z ∈ gS Q) := by
  have hQS : ∀ Q ∈ c.hist, qS Q ⊆ gS Q := by
    intro Q hQ x hx
    have h1 := hG.BS Q hQ
    simp only [qS, gS, Finset.mem_Icc] at hx ⊢
    exact ⟨h1.1.trans hx.1, hx.2.trans h1.2⟩
  have hKA0 : 0 ≤ KA := by linarith
  rcases s0Guard c h hLam hQS z hz with hza | ⟨Q, hQ, hQk, hzQ, hdis⟩
  · exact ⟨z, hza, mem_reg_self z, Or.inl rfl⟩
  · obtain ⟨y, hyQ, hya⟩ := Finset.not_disjoint_iff.mp hdis
    have hQcs := hcs Q hQ hQk hdis
    have hS : BirthOK Q (a Q.k) := by
      have h1 := hG.BS Q hQ
      have h2 := hG.gl Q hQ
      have h3 := len_eq Q.S
      refine ⟨h1.1, h1.2, ?_⟩
      have : ((Q.S.len : ℕ) : ℤ) ≤ ((216 * a Q.k : ℕ) : ℤ) := by exact_mod_cast h2
      push_cast at this
      omega
    have gy := gS_gd (tg := tg) (KA := KA) hS (htg Q) hKA hyQ
    have gz := gS_gd (tg := tg) (KA := KA) hS (htg Q) hKA hzQ
    exact ⟨y, hya, gd_sub_reg hQcs (mem_reg_self y) gy gz, Or.inr ⟨Q, hQ, hQcs, hQk, hyQ, hzQ⟩⟩

end Loc

end QRYCDist
