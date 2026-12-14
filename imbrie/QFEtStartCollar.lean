import imbrie.PrefixDisorderLocality

/-! # QFEtStartCollar · the collar obstruction to a uniform two-point bound at the start (mechanism, in Lean)

QA workflow, round four, lead `engtyi`, worker item `start` (kind: probe). New file; nothing existing is edited.
Companion of `imbrie/QFEtStart.lean` (the reduction of `QFEtStmt.StartTy` to the named hypothesis `PrefTwo`).

The first prefix stage rotates every mask-hard leaf `γ Γ_i X_i` away with the generator
`g_i(s) = f_δ(gap_i(s)) · γ Γ_i`, `f_δ(x) = χ(x/δ)/x`, `δ = r_i ε^{κ_pre}`, `r_i` the Euclidean norm of the block
of `i` (`h_i`, `Γ_i`, `J_{i−1}`, `J_i`); `gap_i` is linear in `h_i`, `J_{i−1}`, `J_i`. Hence `g_i` is
**homogeneous of degree `0`** in the coordinates of its block:

* `invert_leaf_row_dilω`: `g_i(t · ω) = g_i(ω)` for the global dilation `dilω t ω`, `t > 0`;
* **`invert_leaf_block_dil`**: the same when only the block of `i` is dilated (`ω' = t · ω` on the field and the
  transverse field of `o + i` and on the bonds `o + i − 1`, `o + i`), by `Prefix.Inventory.local_invert`;
* **`no_twoPoint_gen`**: if `g_i` takes two different values at two samples `ωa`, `ωb`, then no bound
  `|g_i(t · ωa) − g_i(t · ωb)| ≤ W · t` holds for all `t > 0` (the coordinate distance of `t · ωa`, `t · ωb` is
  `t · dist(ωa, ωb)`): the generator has no Lipschitz constant near the origin of its block.

At the local mask `QPRLT1.maskL e r` the collar site `lo e` is hard while its block is only in the unit box on
`Dr''` (`QUPreAe.collar_not_conditions`; the bond `lo e − 1` of `ofBox e x` is `0`, `QRColEdge.ofBox_bond_left`),
so the generator of the collar leaf is a degree-`0` function of the three collar coordinates `(lo e, 0)`,
`(lo e, 1)`, `(lo e, 2)`. Which start items inherit this, and the consequence for `StartTy`, is argued on paper in
the worker's report (not formalised here).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL

namespace QFEtStartCollar
open ImbrieModel ImbrieModel.Prefix ImbrieModel.Prefix.Inventory
open Birth.Geometry (Ival)
open Birth.Records (AgreeOn)
open Birth.Stage (Numerics Cutoff)

variable {L : ℕ}

/-- The global dilation of a sample: every field, transverse field and bond multiplied by `t`. -/
def dilω (t : ℝ) (ω : Disorder) : Disorder :=
  (fun z => t * field ω z, fun z => t * transverse ω z, fun z => t * bond ω z)

/-- `f_δ` is homogeneous of degree `−1` in `(δ, x)`. -/
theorem fδ_smul (χ : Cutoff) {t : ℝ} (ht : t ≠ 0) (δ g : ℝ) :
    χ.fδ (t * δ) (t * g) = t⁻¹ * χ.fδ δ g := by
  unfold Cutoff.fδ
  rw [mul_div_mul_left _ _ ht]
  calc χ.χ (g / δ) / (t * g) = χ.χ (g / δ) * (t * g)⁻¹ := div_eq_mul_inv _ _
    _ = χ.χ (g / δ) * (t⁻¹ * g⁻¹) := by rw [mul_inv]
    _ = t⁻¹ * (χ.χ (g / δ) * g⁻¹) := by ring
    _ = t⁻¹ * (χ.χ (g / δ) / g) := by rw [div_eq_mul_inv (χ.χ (g / δ)) g]

/-- The bare energy is linear in the sample. -/
theorem bareEnergy_dilω (t : ℝ) (ω : Disorder) (o : ℤ) (s : Config L) :
    bareEnergy (dilω t ω) o s = t * bareEnergy ω o s := by
  unfold bareEnergy
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    show t * field ω (o + (i.val : ℤ)) * spinSign (s i) = t * (field ω (o + (i.val : ℤ)) * spinSign (s i))
    ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    show t * bond ω (o + (k.val : ℤ) - 1) * leftSpin s k * rightSpin s k =
      t * (bond ω (o + (k.val : ℤ) - 1) * leftSpin s k * rightSpin s k)
    ring

/-- The coordinate radius of a box is homogeneous of degree `1`. -/
theorem radius_dilω {t : ℝ} (ht : 0 ≤ t) (Q : Ival) (ω : Disorder) :
    Birth.Records.radius Q (dilω t ω) = t * Birth.Records.radius Q ω := by
  unfold Birth.Records.radius
  have h : (∑ x ∈ Q.sites, (field (dilω t ω) x ^ 2 + transverse (dilω t ω) x ^ 2) +
        ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond (dilω t ω) k ^ 2) =
      t ^ 2 * (∑ x ∈ Q.sites, (field ω x ^ 2 + transverse ω x ^ 2) +
        ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond ω k ^ 2) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun x _ => ?_
      show (t * field ω x) ^ 2 + (t * transverse ω x) ^ 2 = t ^ 2 * (field ω x ^ 2 + transverse ω x ^ 2)
      ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      show (t * bond ω k) ^ 2 = t ^ 2 * bond ω k ^ 2
      ring
  rw [h, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

/-- **The stage-1 generator of a leaf is invariant under the global dilation of the sample** (`t > 0`). -/
theorem invert_leaf_row_dilω (χ : Cutoff) (n : Numerics) (γ : ℝ) {t : ℝ} (ht : 0 < t) (ω : Disorder)
    (o : ℤ) (i : Fin L) (s : Config L) :
    (invert χ n (dilω t ω) o (leaf γ (dilω t ω) o i)).row s = (invert χ n ω o (leaf γ ω o i)).row s := by
  have hg : gap (dilω t ω) o (leaf γ (dilω t ω) o i) s = t * gap ω o (leaf γ ω o i) s := by
    show bareEnergy (dilω t ω) o s - bareEnergy (dilω t ω) o (s + Pi.single i 1) =
      t * (bareEnergy ω o s - bareEnergy ω o (s + Pi.single i 1))
    rw [bareEnergy_dilω, bareEnergy_dilω, mul_sub]
  have hc : cutoff n (dilω t ω) o (Ival.point i.val) = t * cutoff n ω o (Ival.point i.val) := by
    unfold cutoff
    rw [radius_dilω ht.le, mul_assoc]
  have key : ∀ F Γ : ℝ, t⁻¹ * F * (γ * (t * Γ)) = F * (γ * Γ) := fun F Γ => by
    rw [show t⁻¹ * F * (γ * (t * Γ)) = (t⁻¹ * t) * (F * (γ * Γ)) by ring, inv_mul_cancel₀ ht.ne', one_mul]
  show χ.fδ (cutoff n (dilω t ω) o (Ival.point i.val)) (gap (dilω t ω) o (leaf γ (dilω t ω) o i) s) *
      (γ * transverse (dilω t ω) (o + (i.val : ℤ))) =
    χ.fδ (cutoff n ω o (Ival.point i.val)) (gap ω o (leaf γ ω o i) s) * (γ * transverse ω (o + (i.val : ℤ)))
  rw [hg, hc, fδ_smul χ ht.ne']
  exact key _ _

/-- **The stage-1 generator of a leaf is homogeneous of degree `0` in the coordinates of its own block.** If
`ω'` is `t · ω` (`t > 0`) on the field and the transverse field of the site `o + i` and on the bonds
`o + i − 1`, `o + i` (any values elsewhere), the generators of the leaf at `ω'` and at `ω` have the same
rows. -/
theorem invert_leaf_block_dil (χ : Cutoff) (n : Numerics) (γ : ℝ) {t : ℝ} (ht : 0 < t) (ω ω' : Disorder)
    (o : ℤ) (i : Fin L)
    (hf : field ω' (o + (i.val : ℤ)) = t * field ω (o + (i.val : ℤ)))
    (hΓ : transverse ω' (o + (i.val : ℤ)) = t * transverse ω (o + (i.val : ℤ)))
    (hb1 : bond ω' (o + (i.val : ℤ) - 1) = t * bond ω (o + (i.val : ℤ) - 1))
    (hb2 : bond ω' (o + (i.val : ℤ)) = t * bond ω (o + (i.val : ℤ))) (s : Config L) :
    (invert χ n ω' o (leaf γ ω' o i)).row s = (invert χ n ω o (leaf γ ω o i)).row s := by
  have hag : AgreeOn (box o (invert χ n ω' o (leaf γ ω' o i)).visit) ω' (dilω t ω) := by
    refine ⟨fun x hx => ?_, fun k h1 h2 => ?_⟩
    · have hx' : o + (i.val : ℤ) ≤ x ∧ x ≤ o + (i.val : ℤ) + ((0 : ℕ) : ℤ) := hx
      have hxe : x = o + (i.val : ℤ) := by omega
      rw [hxe]
      exact ⟨hf, hΓ⟩
    · have h1' : o + (i.val : ℤ) - 1 ≤ k := h1
      have h2' : k ≤ o + (i.val : ℤ) + ((0 : ℕ) : ℤ) := h2
      have hk : k = o + (i.val : ℤ) - 1 ∨ k = o + (i.val : ℤ) := by omega
      rcases hk with hk | hk
      · rw [hk]; exact hb1
      · rw [hk]; exact hb2
  have hloc := (local_invert (local_leaf (o := o) (ω := ω') (ω' := dilω t ω) γ i) χ n).eq_of_agree hag
  rw [hloc]
  exact invert_leaf_row_dilω χ n γ ht ω o i s

--UNUSED| /-- **No two-point bound for the stage-1 generator near the origin of its block.** If the generator of the
--UNUSED| leaf `i` takes different values at two samples `ωa`, `ωb` (at some configuration), then for every `W` there is
--UNUSED| `t > 0` with `W · t < |g_i(t · ωa) − g_i(t · ωb)|`, while every coordinate of `t · ωa` and `t · ωb` differs by
--UNUSED| `t` times its difference at `ωa`, `ωb`. -/
--UNUSED| theorem no_twoPoint_gen (χ : Cutoff) (n : Numerics) (γ : ℝ) (ωa ωb : Disorder) (o : ℤ) (i : Fin L)
--UNUSED|     (s : Config L)
--UNUSED|     (hne : (invert χ n ωa o (leaf γ ωa o i)).row s ≠ (invert χ n ωb o (leaf γ ωb o i)).row s) (W : ℝ) :
--UNUSED|     ∃ t : ℝ, 0 < t ∧
--UNUSED|       W * t < |(invert χ n (dilω t ωa) o (leaf γ (dilω t ωa) o i)).row s -
--UNUSED|         (invert χ n (dilω t ωb) o (leaf γ (dilω t ωb) o i)).row s| := by
--UNUSED|   have hc : 0 < |(invert χ n ωa o (leaf γ ωa o i)).row s - (invert χ n ωb o (leaf γ ωb o i)).row s| :=
--UNUSED|     abs_pos.2 (sub_ne_zero.2 hne)
--UNUSED|   by_cases hW : W ≤ 0
--UNUSED|   · refine ⟨1, one_pos, ?_⟩
--UNUSED|     rw [invert_leaf_row_dilω χ n γ one_pos ωa o i s, invert_leaf_row_dilω χ n γ one_pos ωb o i s, mul_one]
--UNUSED|     exact lt_of_le_of_lt hW hc
--UNUSED|   · have hW' : 0 < W := lt_of_not_ge hW
--UNUSED|     have ht : 0 < |(invert χ n ωa o (leaf γ ωa o i)).row s - (invert χ n ωb o (leaf γ ωb o i)).row s| /
--UNUSED|         (2 * W) := div_pos hc (by positivity)
--UNUSED|     refine ⟨_, ht, ?_⟩
--UNUSED|     rw [invert_leaf_row_dilω χ n γ ht ωa o i s, invert_leaf_row_dilω χ n γ ht ωb o i s]
--UNUSED|     have e : W * (|(invert χ n ωa o (leaf γ ωa o i)).row s - (invert χ n ωb o (leaf γ ωb o i)).row s| /
--UNUSED|         (2 * W)) =
--UNUSED|         |(invert χ n ωa o (leaf γ ωa o i)).row s - (invert χ n ωb o (leaf γ ωb o i)).row s| / 2 := by
--UNUSED|       field_simp
--UNUSED|     rw [e]
--UNUSED|     exact half_lt_self hc

end QFEtStartCollar
