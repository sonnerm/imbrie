import imbrie.QPBXWO2
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBX

/-! # QPBXYFiber · per-term fiber quantities and the strong prefix statement

Defines the per-term fiber quantities (`symW`, `connN`, `nodeN`, `wN`, `rowsAll`, `eFac`), their
basic positivity/nonnegativity lemmas, `norm_list_sum_le`, and the strong prefix bound statement
`PrefixStrongStmt`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel QPRun QPT2Cover QPBXT

namespace QPBXY

/-! ## Per-term quantities -/

section Defs
variable {L : ℕ}

/-- **The symmetry weight** `Π_{words} 1/m!` of a labeled term. -/
def symW : LEx L → ℝ
  | .opq _ => 1
  | .un _ _ _ _ a => symW a
  | .word _ _ _ _ a0 m _ _ _ as => ((m.factorial : ℕ) : ℝ)⁻¹ * symW a0 * ∏ k : Fin m, symW (as k)

theorem symW_pos : ∀ τ : LEx L, 0 < symW τ
  | .opq _ => by simp [symW]
  | .un _ _ _ _ a => by simpa [symW] using symW_pos a
  | .word _ _ _ _ a0 m _ _ _ as => by
      simp only [symW]
      have h1 : (0 : ℝ) < ((m.factorial : ℕ) : ℝ)⁻¹ := by
        have := Nat.factorial_pos m
        positivity
      have h2 := symW_pos a0
      have h3 : 0 < ∏ k : Fin m, symW (as k) := Finset.prod_pos fun k _ => symW_pos (as k)
      positivity

/-- The norms of the connectors of a shell node (weak opaque factors of the kernel numerators). -/
def connN {n : ℕ} (cs : Fin n → TEx L) : ℝ := ∏ k : Fin n, ‖TEx.teval (cs k)‖

/-- The node factor of the row-free structural weight: `|c| K Π‖conn‖` at a shell (its rows are
in `rowsAll`), `kB` at the other unary kinds. -/
def nodeN (K : ℝ) : UKind L → Config L → Config L → ℝ
  | .shell _ c _ _ cs, _, _ => |c| * K * connN cs
  | k, z, z' => QPBXW2.kB k z z'

/-- **The row-free structural weight** (`QPBXW2.wB` with every shell scalar replaced by
`|c| K Π‖conn‖`; the rows of the shell go to `rowsAll`). -/
def wN (K : ℝ) : LEx L → ℝ
  | .opq e => ‖TEx.teval e‖
  | .un k _ z z' a => nodeN K k z z' * wN K a
  | .word c _ _ _ a0 m _ _ _ as => |c| * 2 ^ m * wN K a0 * ∏ k : Fin m, wN K (as k)

theorem nodeN_nonneg {K : ℝ} (hK : 0 ≤ K) : ∀ (k : UKind L) (z z' : Config L), 0 ≤ nodeN K k z z'
  | .shell _ c _ _ cs, _, _ => by
      have : 0 ≤ connN cs := Finset.prod_nonneg fun _ _ => norm_nonneg _
      simp only [nodeN]; positivity
  | .pinch, _, _ => by simp [nodeN, QPBXW2.kB]
  | .offd, _, _ => by simp [nodeN, QPBXW2.kB]
  | .conj T, _, _ => by simp only [nodeN, QPBXW2.kB]; positivity
  | .note _, _, _ => by simp [nodeN, QPBXW2.kB]

theorem wN_nonneg {K : ℝ} (hK : 0 ≤ K) : ∀ τ : LEx L, 0 ≤ wN K τ
  | .opq _ => norm_nonneg _
  | .un k _ z z' a => mul_nonneg (nodeN_nonneg hK k z z') (wN_nonneg hK a)
  | .word c _ _ _ a0 m _ _ _ as => by
      simp only [wN]
      have h0 := wN_nonneg hK a0
      have h1 : 0 ≤ ∏ k : Fin m, wN K (as k) := Finset.prod_nonneg fun k _ => wN_nonneg hK (as k)
      positivity

/-- **All rows of a labeled term**: `Π_{kernel nodes} Π_{h ∈ mtrans} rowF δ_σ (F_h)`. -/
def rowsAll (plusAt : ℕ → Config L) (val : QPT2Cat.KRow → ℝ) (τ : LEx L) : ℝ :=
  ((shellRows plusAt val τ).map fun p => (p.2.map fun h => QPBXW.rowF p.1.δ (val h)).prod).prod

end Defs

/-- The erased factor `Π_{erased h} τ₀⁻¹ ε^{−κ n_h}` (as in `QPBX.termBound`). -/
def eFac (F : RuleFam) (γ : ℝ) (ers : List ℕ) : ℝ :=
  (ers.map fun h : ℕ => ((F.n γ).τ0)⁻¹ * (F.P γ).ε ^ (-((F.P γ).κ * (h : ℝ)))).prod

theorem eFac_nonneg {F : RuleFam} {γ : ℝ} (hε : 0 < (F.P γ).ε) (hτ : 0 < (F.n γ).τ0)
    (ers : List ℕ) : 0 ≤ eFac F γ ers := by
  unfold eFac
  refine List.prod_nonneg fun y hy => ?_
  obtain ⟨h, -, rfl⟩ := List.mem_map.mp hy
  exact mul_nonneg (inv_pos.mpr hτ).le (Real.rpow_pos_of_pos hε _).le

theorem keptFac_nonneg (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (T : QPT2Code.Term) : 0 ≤ QPBX.keptFac F γ L ω j i T :=
  Finset.prod_nonneg fun _ _ => le_trans zero_le_one (le_max_left _ _)

/-! ## List norm bound -/

theorem norm_list_sum_le {E : Type*} [SeminormedAddCommGroup E] :
    ∀ l : List E, ‖l.sum‖ ≤ (l.map norm).sum
  | [] => by simp
  | a :: l => by
      simp only [List.sum_cons, List.map_cons]
      exact (norm_add_le _ _).trans (add_le_add_right (norm_list_sum_le l) _)

/-! ## The strong prefix bound (FIBER input (b), CP2-B §4) -/

/-- **PREFIX-S**: the records of the start (`St F γ ω L 0`, the prefix outputs) obey the strong bound
`α γ^p e^{C p} δ_*^{−(p−1)}` (`γ^p = Γ^p ε^p`, `δ_* = τ₀ ε^{κ_pre}`, `u ≤ p − 1` prefix units).
Route: `Prefix.Inventory.run_inventory` at the canonical mask (the bank `inv d i ≤ δ_* B^d` with
`B = growth^k |γ|/δ_*`, `k ≤ 39` stages) transported to `startY`'s records as in
`QSBridge.normInv_startY` (which gives only the weak `q_*^p`). Not the jet/collar work of DER. -/
def PrefixStrongStmt (F : RuleFam) (γ Cpre : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder), AJGood.UnitBox ω →
    ∀ x : (St F γ ω L 0).ord.idx,
      ‖((St F γ ω L 0).ord.entry x).op‖ ≤ ((St F γ ω L 0).ord.entry x).weight *
        ((F.P γ).Γ * (F.P γ).ε) ^ ((St F γ ω L 0).ord.entry x).grade *
        Real.exp (Cpre * ((St F γ ω L 0).ord.entry x).grade) *
        (((F.n γ).τ0 * (F.n γ).ε ^ (F.n γ).κpre)⁻¹) ^ (((St F γ ω L 0).ord.entry x).grade - 1)

end QPBXY
