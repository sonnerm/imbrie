import imbrie.QPS2Shell

/-! # Numerators with zero, one or two diagonal multipliers -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL PX QPS2

namespace QAShell

def reindex {ι κ : Type} (f : ι → κ) : ShellIx ι → ShellIx κ
  | .base => .base
  | .oneL l j => .oneL l (f j)
  | .oneR r j => .oneR r (f j)
  | .mixD l r j => .mixD l r (f j)
  | .mixBC l r j k => .mixBC l r (f j) (f k)
  | .mixBE l r j k => .mixBE l r (f j) (f k)

structure Charge where
  size : ℝ
  move : ℝ

def Charge.act (a z : Charge) : Charge :=
  ⟨8 * a.size * z.size,8 * a.size * z.move + 8 * a.move * z.size⟩

def stack {ι : Type} (A : ι → Charge) (z : Charge) (l : List ι) :=
  l.foldr (fun j x => (A j).act x) z

variable {L : ℕ} {a z : Charge}

structure Num (z : Charge) (Y Y' : Op L) : Prop where
  size : ‖Y‖ ≤ z.size
  move : ‖Y'-Y‖ ≤ z.move

structure Diag (a : Charge) (g h : Config L → ℝ) : Prop where
  pos : 0 ≤ a.size
  inc : 0 ≤ a.move
  left : ∀ x, |g x| ≤ 4 * a.size
  right : ∀ x, |h x| ≤ 4 * a.size
  move : ∀ x, |h x - g x| ≤ 4 * a.move

theorem Num.act {g h : Config L → ℝ} {Y Y' : Op L} (hd : Diag a g h) (hy : Num z Y Y') :
    Num (a.act z) (dMul g Y) (dMul h Y') := by
  have ha := hd.pos
  have hm := hd.inc
  have hsplit : dMul h Y' - dMul g Y = dMul h (Y'-Y) + dMul (fun u => h u-g u) Y := by
    ext x y
    simp only [dMul,Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply]
    push_cast
    ring
  constructor
  · exact (norm_dMul_le g (by positivity) hd.left Y).trans
      ((mul_le_mul_of_nonneg_left hy.size (by positivity)).trans_eq (by simp only [Charge.act]; ring))
  · rw [hsplit]
    change _ ≤ 8 * a.size * z.move + 8 * a.move * z.size
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_dMul_le h (by positivity) hd.right _).trans
        ((mul_le_mul_of_nonneg_left hy.move (by positivity)).trans_eq (by ring))
    · exact (norm_dMul_le _ (by positivity) hd.move _).trans
        ((mul_le_mul_of_nonneg_left hy.size (by positivity)).trans_eq (by ring))

end QAShell
