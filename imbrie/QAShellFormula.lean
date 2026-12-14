import imbrie.PZT2g
import imbrie.QAShellCorners
import imbrie.QPS2Shell

/-! # A choice of reference energies on the nonzero entries of a shell -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel.Birth.Stage PX PZ QPS2
namespace QAShell

variable {L : ℕ}

abbrev Ref (L : ℕ) := ℕ → ℕ → Config L → ℝ

def Reads (X : PX.State L) (i : X.ord.idx) (G : Ref L) : Prop :=
  ∀ l r u v, Weak.goff X i u v ≠ 0 →
    gVal X i l r u - gVal X i l r v = G l r u - G l r v

def formula (χ : Cutoff) (δ : ℝ) (X : PX.State L) (i : X.ord.idx) (G : Ref L) :
    ShellIx X.aIdx → Op L
  | .base => s0 (χ.fδ δ) (G 0 0)
      (Weak.goff X i)
  | .oneL l j => s1 (χ.fδ δ) (G (l+1) 0) (G l 0)
      (dMul (deVal X i j l 0) (Weak.goff X i))
  | .oneR r j => s1 (χ.fδ δ) (G 0 (r+1)) (G 0 r)
      (dMul (dbVal X i j 0 r) (Weak.goff X i))
  | .mixD l r j => s1 (χ.fδ δ) (G (l+1) (r+1)) (G (l+1) r)
      (dMul (ddVal X i j l r) (Weak.goff X i))
  | .mixBC l r j k => s2 (χ.fδ δ) (G (l+1) (r+1)) (G l r) (G l (r+1))
      (dMul (dbVal X i j l r) (dMul (dcVal X i k l r) (Weak.goff X i)))
  | .mixBE l r j k => s2 (χ.fδ δ) (G (l+1) r) (G (l+1) (r+1)) (G l r)
      (dMul (dbVal X i j l r) (dMul (deVal X i k l r) (Weak.goff X i)))

theorem Reads.eq (χ : Cutoff) (δ : ℝ) (X : PX.State L) (i : X.ord.idx) {G : Ref L}
    (h : Reads X i G) (t : ShellIx X.aIdx) :
    Ad χ δ X i t = antisym (formula χ δ X i G t) := by
  cases t <;> simp only [ad_base,ad_oneL,ad_oneR,ad_mixD,ad_mixBC,ad_mixBE,formula]
  all_goals
    congr 1
    ext u v
    by_cases h0 : Weak.goff X i u v = 0
    · simp [s0,s1,s2,dMul,h0]
    · simp only [s0,s1,s2,Matrix.of_apply,fun l r => h l r u v h0]

end QAShell
