import imbrie.QAShellConnect
import imbrie.QAShellFormula

/-! # Operator price for a single shell, with both numerator and cutoff moving -/

set_option autoImplicit false
noncomputable section
open scoped Matrix.Norms.L2Operator
open MBL ImbrieModel.Birth.Stage PX

namespace QAShell
variable {L : ℕ} {X X' : PX.State L} {i : X.ord.idx} {i' : X'.ord.idx}
  {G G' : Ref L} {δ δ' R D M U : ℝ} {a : Charge}

def price (χ : Cutoff) (R D M U : ℝ) (a : Charge) :=
  budget (PZ.Ksh χ) (PZ.Ksh χ + PZ.c3 χ) R D M U a.size a.move

theorem Num.price {Y Y' : Op L} (h : Num a Y Y') (χ : Cutoff)
    (w : Width δ δ' R D) (hM : 0 ≤ M) (hU : 0 ≤ U)
    {C K : ℝ} (hc : C ≤ PZ.Ksh χ) (hk : K ≤ PZ.Ksh χ + PZ.c3 χ) :
    budget C K R D M U ‖Y‖ ‖Y'-Y‖ ≤ QAShell.price χ R D M U a := by
  have hR := zero_le_one.trans w.one
  have hD := (abs_nonneg _).trans w.move
  have hx := (norm_nonneg _).trans h.size
  have hz := PZ.Ksh_nonneg χ
  have hz' := PZ.c3_nonneg χ
  unfold QAShell.price budget
  have hs := h.size
  have hm := h.move
  gcongr

theorem coins (χ : Cutoff) :
    PZ.c0 χ ≤ PZ.Ksh χ ∧ PZ.c1 χ ≤ PZ.Ksh χ ∧ PZ.c2 χ / 2 ≤ PZ.Ksh χ ∧
    2 * PZ.c1 χ ≤ PZ.Ksh χ + PZ.c3 χ ∧ 2 * PZ.c2 χ ≤ PZ.Ksh χ + PZ.c3 χ ∧ PZ.c3 χ ≤ PZ.Ksh χ + PZ.c3 χ := by
  have h1 : 8 * PZ.c1 χ ≤ PZ.Ksh χ := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : 8 * PZ.c2 χ ≤ PZ.Ksh χ := (le_max_right _ _).trans (le_max_right _ _)
  have h3 := PZ.c3_nonneg χ
  have h4 := PZ.c1_nonneg χ
  have h5 := PZ.c2_nonneg χ
  exact ⟨le_max_left _ _, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem operator (χ : Cutoff) (w : Width δ δ' R D)
    (hM : 0 ≤ M) (hU : 0 ≤ U)
    (h : Reads X i G) (h' : Reads X' i' G')
    (he : ∀ l r, Energy (G l r) (G' l r) M U)
    (f : X.aIdx → X'.aIdx) (t : ShellIx X.aIdx) (A : X.aIdx → Charge)
    (ha : ∀ j ∈ t.conns, Connector X i j X' i' (f j) (A j))
    (hz : Num a (Weak.goff X i) (Weak.goff X' i')) :
    ‖PZ.Ad χ δ' X' i' (reindex f t) - PZ.Ad χ δ X i t‖ ≤
      price χ R D M U (stack A a t.conns) := by
  rw [h.eq χ δ _ _,h'.eq χ δ' _ _]
  refine (QPS2.norm_antisym_sub_le _ _).trans ?_
  obtain ⟨hc0,hc1,hc2,hk0,hk1,hk2⟩ := coins χ
  cases t with
  | base =>
    have hy := hz
    exact (w.s0_motion χ hM hU _ _ _ _ (he 0 0)).trans
      (hy.price χ w hM hU hc0 hk0)
  | oneL l j =>
    have hy := (Num.act ((ha j (by simp [ShellIx.conns])).e l 0) hz)
    exact (w.s1_motion χ hM hU _ _ _ _ _ _ (he (l+1) 0) (he l 0)).trans
      (hy.price χ w hM hU hc1 hk1)
  | oneR r j =>
    have hy := (Num.act ((ha j (by simp [ShellIx.conns])).b 0 r) hz)
    exact (w.s1_motion χ hM hU _ _ _ _ _ _ (he 0 (r+1)) (he 0 r)).trans
      (hy.price χ w hM hU hc1 hk1)
  | mixD l r j =>
    have hy := (Num.act ((ha j (by simp [ShellIx.conns])).d l r) hz)
    exact (w.s1_motion χ hM hU _ _ _ _ _ _ (he (l+1) (r+1)) (he (l+1) r)).trans
      (hy.price χ w hM hU hc1 hk1)
  | mixBC l r j k =>
    have hy := (Num.act ((ha j (by simp [ShellIx.conns])).b l r) (Num.act ((ha k (by simp [ShellIx.conns])).e l (r+1)) hz))
    exact (w.s2_motion χ hM hU _ _ _ _ _ _ _ _ (he (l+1) (r+1)) (he l r) (he l (r+1))).trans
      (hy.price χ w hM hU hc2 hk2)
  | mixBE l r j k =>
    have hy := (Num.act ((ha j (by simp [ShellIx.conns])).b l r) (Num.act ((ha k (by simp [ShellIx.conns])).e l r) hz))
    exact (w.s2_motion χ hM hU _ _ _ _ _ _ _ _ (he (l+1) r) (he (l+1) (r+1)) (he l r)).trans
      (hy.price χ w hM hU hc2 hk2)

end QAShell
