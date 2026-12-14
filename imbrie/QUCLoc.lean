import imbrie.QPT2CatDef

/-! # QUCLoc · the Type II local sample keeps the left boundary bond (package QUC)

Log: `QP_QUC_log.md`. Maintainer's decision 2026-12-08: the Type II class reads its run at
`ext (QuC e) ω` (`QPT2Cat.QuC`), not at `ext (Qu e) ω`. This file checks the point of the change
(`QU_T2RL_log.md` §1): at a key clipped at the left end of the volume (`lo e = −1`), the local sample
agrees with `ω` on every coordinate of every site in `[−1, hi e]`, in particular on the boundary bond
`J_{−1}`; hence every bare bond atom of the start (`PX.bareTerm ω 0`) whose site index satisfies
`k − 1 ≤ hi e` is the same at both samples, among them the boundary atom `inr 0` = `J_{−1} Z_0` of the
`r0` counterexample. With the old sample `ext (Qu e) ω` that atom is `0` (`bareTerm_Qu_boundary`). -/

set_option autoImplicit false

noncomputable section
open ImbrieModel PX

namespace QUCLoc
open QPT2Cat

/-- At a left-clipped key, `[−1, hi e] ⊆ QuC e`. -/
theorem mem_QuC_of_clip {e : CD.Key} (h : CD.lo e = -1) {x : ℤ} (h1 : -1 ≤ x)
    (h2 : x ≤ CD.hi e) : x ∈ QuC e := by
  simp only [QuC, h, ↓reduceIte, CD.box, Finset.mem_Icc]
  omega

/-- **The local sample agrees with `ω` on `[−1, hi e]`** at a left-clipped key (all three
coordinates `h, Γ, J`). -/
theorem ext_QuC_agree {e : CD.Key} (h : CD.lo e = -1) (ω : Disorder) {x : ℤ} (h1 : -1 ≤ x)
    (h2 : x ≤ CD.hi e) :
    field (ext (QuC e) ω) x = field ω x ∧ transverse (ext (QuC e) ω) x = transverse ω x ∧
      bond (ext (QuC e) ω) x = bond ω x := by
  obtain ⟨e1, e2, e3⟩ := blockEq_ext (QuC e) ω x (mem_QuC_of_clip h h1 h2)
  exact ⟨e1.symm, e2.symm, e3.symm⟩

/-- **The boundary bond is kept**: `J_{−1}` of the local sample is `J_{−1}(ω)` (left-clipped key,
`hi e ≥ −1`). -/
theorem bond_boundary {e : CD.Key} (h : CD.lo e = -1) (hle : -1 ≤ CD.hi e) (ω : Disorder) :
    bond (ext (QuC e) ω) (-1) = bond ω (-1) :=
  (ext_QuC_agree h ω le_rfl hle).2.2

/-- **The start's bare bond atoms `J_{k−1}` with `k − 1 ≤ hi e` agree** (origin `0`), including the
boundary atom `k = 0`, `J_{−1} Z_0`. -/
theorem bareTerm_bond_eq {L : ℕ} {e : CD.Key} (h : CD.lo e = -1) (ω : Disorder) (k : Fin (L + 1))
    (hk : (k.val : ℤ) - 1 ≤ CD.hi e) :
    bareTerm (ext (QuC e) ω) 0 (.inr k) = bareTerm ω 0 (.inr k) := by
  simp only [bareTerm, zero_add]
  rw [(ext_QuC_agree h ω (by omega) hk).2.2]

/-- **The `r0` counterexample is gone**: at a left-clipped key the boundary atom `inr 0`
(`diag(J_{−1} σ(s_0))`) of the start is the same at the local sample and at `ω`. -/
theorem bareTerm_boundary_eq {L : ℕ} {e : CD.Key} (h : CD.lo e = -1) (hle : -1 ≤ CD.hi e)
    (ω : Disorder) :
    bareTerm (L := L) (ext (QuC e) ω) 0 (.inr 0) = bareTerm ω 0 (.inr 0) :=
  bareTerm_bond_eq h ω 0 (by simpa using hle)

/-- **Before QUC**: the old sample `ext (Qu e) ω` drops the boundary atom at a left-clipped key
(`J_{−1} = 0`), whatever `ω` is. -/
theorem bareTerm_Qu_boundary {L : ℕ} {e : CD.Key} (h : CD.lo e = -1) (ω : Disorder) :
    bareTerm (L := L) (ext (Qu e) ω) 0 (.inr 0) = 0 := by
  have hn : (-1 : ℤ) ∉ Qu e := by simp [Qu, h]
  have hb : bond (ext (Qu e) ω) (-1) = 0 := by
    rw [ext_apply]; simp [bond, hn]
  simp only [bareTerm, zero_add, Fin.val_zero, Nat.cast_zero, zero_sub, hb, zero_mul,
    Complex.ofReal_zero]
  exact Matrix.diagonal_zero

end QUCLoc
