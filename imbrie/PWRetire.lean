import imbrie.PWWeak

/-! # PW · zero-atom weak-pass lemmas

When all atoms have zero operator, every shell, nested bracket, word, and `QWord` vanishes, and
the residual `Weak.R` equals the entry operator when its diagonal part vanishes. -/

noncomputable section
open scoped Classical

namespace PX.PW.NVRetire

open MBL ImbrieModel

section Zero
variable {L : ℕ} (P : Params) (X : State L)

/-- With all atoms of zero operator, every PV atom value is zero and so is every shell. -/
theorem A_zero (h : ∀ j, (X.atom j).op = 0) (i : X.ord.idx) (t : ShellIx X.aIdx) :
    Weak.A P X i t = 0 := by
  have hΔ : ∀ (l r : ℕ) (j : X.aIdx) (u v : _), (Weak.frame X i).Δ j l r u v = 0 := by
    intro l r j u v
    simp [PV.Frame.Δ, Weak.frame, State.pvFrame, Transfer.atomOf, h]
  have hgap : ∀ (l r : ℕ) (u v : _), (Weak.frame X i).gap l r u v = 0 := by
    intro l r u v
    simp [PV.Frame.gap, hΔ]
  have hf : Weak.fd P X i 0 = 0 := Weak.fd_zero P X i
  have hz : ShellIx.pv (Weak.frame X i) (Weak.fd P X i)
      (Transfer.lift X.part (Weak.goff X i)) t = 0 := by
    cases t <;>
    · ext u v
      simp [ShellIx.pv, PV.Frame.base, PV.Frame.phi, PV.Frame.oneL, PV.Frame.oneR, PV.Frame.mixD,
        PV.Frame.mixBC, PV.Frame.mixBE, PV.ofScalar, PV.Frame.bI, PV.Frame.eI, PV.Frame.cI,
        PV.Frame.dI, hΔ, hgap, hf]
  unfold Weak.A
  rw [hz]
  ext u v
  simp [antisym, Transfer.pull]

theorem Ahat_zero (h : ∀ j, (X.atom j).op = 0) (i : X.ord.idx) (t : ShellIx X.aIdx) :
    Weak.Ahat P X i t = 0 := by
  simp [Weak.Ahat, A_zero P X h]

theorem Aghat_zero (h : ∀ j, (X.atom j).op = 0) (i : X.ord.idx) : Weak.Aghat P X i = 0 := by
  simp [Weak.Aghat, Ahat_zero P X h]

theorem nest_zero (h : ∀ j, (X.atom j).op = 0) {m : ℕ} (hm : 1 ≤ m) (F₀ : Op L)
    (w : Fin m → Weak.AccIx P X) : Weak.nest P X F₀ w = 0 := by
  have key : ∀ (l : List (Weak.AccIx P X)) (Y : Op L), l ≠ [] →
      l.foldl (fun Y t => comm (Weak.Ahat P X t.1.1 t.1.2) Y) Y = 0 := by
    intro l
    induction l with
    | nil => intro Y h; exact absurd rfl h
    | cons a l ih =>
      intro Y _
      simp only [List.foldl_cons]
      by_cases hl : l = []
      · subst hl; simp [comm, Ahat_zero P X h]
      · apply ih _ hl
  unfold Weak.nest
  apply key
  intro hn
  have := congrArg List.length hn
  simp at this
  omega

theorem wOp_zero (h : ∀ j, (X.atom j).op = 0) (w : Weak.Word P X) : Weak.wOp P X w = 0 := by
  unfold Weak.wOp
  rw [nest_zero P X h w.2.2.1, smul_zero]

theorem QWord_op_zero (h : ∀ j, (X.atom j).op = 0) (w : QWord P X) : w.op = 0 := by
  unfold QWord.op
  rw [nest_zero P X h w.2.2.1, smul_zero]

theorem R_eq (h : ∀ j, (X.atom j).op = 0) (i : X.ord.idx)
    (hp : pinch (X.ord.entry i).op = 0) : Weak.R P X i = (X.ord.entry i).op := by
  unfold Weak.R
  split_ifs
  · rfl
  · simp [Weak.goff, Weak.gd, hp, Aghat_zero P X h, comm]

end Zero

theorem pinch_zero {L : ℕ} : pinch (0 : Op L) = 0 := by
  ext s t; simp [pinch]

end PX.PW.NVRetire
