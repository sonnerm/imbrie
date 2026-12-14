import imbrie.I1RLDefs
import imbrie.QFEtStmt
import imbrie.QPRLKey
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QRD8Route
import imbrie.QRS4CInv
import imbrie.QUO2aRun

/-! # QFEtHp · round four, Type I end: W3 arithmetic (`HpSecStmt`) and its consumer check

Worker task `hpsec` of the lead `engtyi`. New file.

* `geom_tail_le` [Lean]: `Σ_{p ∈ G} q^p ≤ q^m / (1 − q)` for `0 ≤ q < 1`, `G ⊆ {p | m ≤ p}`.
* `fiber_bound` [Lean]: the grouping of a finite sum by a grade.
* **`hpSec`** [Lean]: `QFEtStmt.HpSecStmt`.
* **`sampHP_of_eng_inv`** [Lean]: `SampHP` from the frozen engine at a Type I row and the inventory.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun

namespace QFEtHp
open QPT1Price QPRLT1 QUO2aRun I1RLDefs QRD8 QRS4C QPRLK

/-- **Geometric tail on a finite set of grades.** -/
theorem geom_tail_le (G : Finset ℕ) (m : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hG : ∀ p ∈ G, m ≤ p) : ∑ p ∈ G, q ^ p ≤ q ^ m / (1 - q) := by
  have hsub : G ⊆ Finset.Ico m (G.sup id + 1) := by
    intro p hp
    rw [Finset.mem_Ico]
    exact ⟨hG p hp, Nat.lt_succ_of_le (Finset.le_sup (f := id) hp)⟩
  calc ∑ p ∈ G, q ^ p ≤ ∑ p ∈ Finset.Ico m (G.sup id + 1), q ^ p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => pow_nonneg hq0 p)
    _ ≤ q ^ m / (1 - q) := geom_sum_Ico_le_of_lt_one hq0 hq1

/-- **Grouping by the grade.** If the weights of each grade-fibre of `f` sum to at most `A C^p` and every
grade of `f` is `≥ m`, then `Σ_f 2 W w ε'^{grade} ≤ 2 W A (C ε')^m / (1 − C ε')`. -/
theorem fiber_bound {ι : Type} (f : Finset ι) (gr : ι → ℕ) (w : ι → ℝ) (m : ℕ)
    {W A C ε' : ℝ} (hW : 0 ≤ W) (hA : 0 ≤ A) (hC : 0 ≤ C) (hε' : 0 ≤ ε') (hq : C * ε' < 1)
    (hgr : ∀ j ∈ f, m ≤ gr j)
    (hinv : ∀ p : ℕ, ∑ j ∈ f.filter (fun j => gr j = p), w j ≤ A * C ^ p) :
    ∑ j ∈ f, 2 * W * w j * ε' ^ gr j ≤ 2 * W * A * (C * ε') ^ m / (1 - C * ε') := by
  classical
  set G : Finset ℕ := f.image gr with hG
  have h1 : ∑ j ∈ f, 2 * W * w j * ε' ^ gr j =
      ∑ p ∈ G, ∑ j ∈ f.filter (fun j => gr j = p), 2 * W * w j * ε' ^ gr j :=
    (Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem gr hj) _).symm
  have h2 : ∀ p ∈ G, ∑ j ∈ f.filter (fun j => gr j = p), 2 * W * w j * ε' ^ gr j ≤
      2 * W * A * (C * ε') ^ p := by
    intro p _
    have e : ∑ j ∈ f.filter (fun j => gr j = p), 2 * W * w j * ε' ^ gr j =
        2 * W * ε' ^ p * ∑ j ∈ f.filter (fun j => gr j = p), w j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [(Finset.mem_filter.1 hj).2]
      ring
    rw [e]
    have h3 : 0 ≤ 2 * W * ε' ^ p := by positivity
    calc 2 * W * ε' ^ p * ∑ j ∈ f.filter (fun j => gr j = p), w j
        ≤ 2 * W * ε' ^ p * (A * C ^ p) := mul_le_mul_of_nonneg_left (hinv p) h3
      _ = 2 * W * A * (C * ε') ^ p := by rw [mul_pow]; ring
  have hq0 : 0 ≤ C * ε' := mul_nonneg hC hε'
  have hG' : ∀ p ∈ G, m ≤ p := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
    exact hgr j hj
  rw [h1]
  calc ∑ p ∈ G, ∑ j ∈ f.filter (fun j => gr j = p), 2 * W * w j * ε' ^ gr j
      ≤ ∑ p ∈ G, 2 * W * A * (C * ε') ^ p := Finset.sum_le_sum h2
    _ = 2 * W * A * ∑ p ∈ G, (C * ε') ^ p := by rw [Finset.mul_sum]
    _ ≤ 2 * W * A * ((C * ε') ^ m / (1 - C * ε')) :=
        mul_le_mul_of_nonneg_left (geom_tail_le G m hq0 hq hG') (by positivity)
    _ = 2 * W * A * (C * ε') ^ m / (1 - C * ε') := by rw [mul_div_assoc]

/-- **Envelope step.** For `0 ≤ ε ≤ 1`, `0 ≤ us`: `ε^{us · max(max g 0, f)} ≤ (ε^us)^g`. -/
theorem env_le_pow {ε us : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us) (g : ℕ) (fl : ℝ) :
    ε ^ (us * max (max (g : ℝ) ((0 : ℕ) : ℝ)) fl) ≤ (ε ^ us) ^ g := by
  have hz : 0 ≤ us * (g : ℝ) := mul_nonneg hus (Nat.cast_nonneg g)
  have hle : us * (g : ℝ) ≤ us * max (max (g : ℝ) ((0 : ℕ) : ℝ)) fl :=
    mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_left _ _)) hus
  calc ε ^ (us * max (max (g : ℝ) ((0 : ℕ) : ℝ)) fl) ≤ ε ^ (us * (g : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge' hε hε1 hz hle
    _ = (ε ^ us) ^ g := by rw [Real.rpow_mul hε, Real.rpow_natCast]

/-- **The one-column core of W3.** [Lean] -/
theorem hp_core {L : ℕ} (X : State L) (m : ℕ) (bl : X.aIdx → Prop) (ua fl : X.aIdx → ℝ)
    (Ct : ℝ) {W ε us A C β : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hq : C * ε ^ us < 1)
    (hbd : ∀ j, ua j ≤ QPS2.env W ε us (tW Ct (X.atom j)) (X.atom j).grade 0 (fl j))
    (hinv : ∀ p : ℕ, ∑ j ∈ Finset.univ.filter (fun j => (QUCore.HighPos X m j ∧ ¬ bl j) ∧
        (X.atom j).grade = p), |(X.atom j).weight| ≤ A * C ^ p)
    (har : 2 * W * A * (C * ε ^ us) ^ m / (1 - C * ε ^ us) ≤ β) :
    ∑ j ∈ Finset.univ.filter (fun j => QUCore.HighPos X m j ∧ ¬ bl j), 2 * ua j ≤ β := by
  set f : Finset X.aIdx := Finset.univ.filter (fun j => QUCore.HighPos X m j ∧ ¬ bl j) with hf
  have hε' : 0 ≤ ε ^ us := Real.rpow_nonneg hε us
  have hterm : ∀ j ∈ f, 2 * ua j ≤ 2 * W * |(X.atom j).weight| * (ε ^ us) ^ (X.atom j).grade := by
    intro j hj
    have hjh := (Finset.mem_filter.1 hj).2.1
    have h1 := hbd j
    rw [QFEtNeed.tW_highPos Ct hjh] at h1
    unfold QPS2.env at h1
    have h2 := env_le_pow hε hε1 hus (X.atom j).grade (fl j)
    have h3 : 0 ≤ W * |(X.atom j).weight| := mul_nonneg hW (abs_nonneg _)
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    calc 2 * ua j ≤ 2 * (W * |(X.atom j).weight| * (ε ^ us) ^ (X.atom j).grade) := by linarith
      _ = _ := by ring
  have hgr : ∀ j ∈ f, m ≤ (X.atom j).grade := by
    intro j hj
    obtain ⟨p, y, α, I0, hk, hp⟩ := (Finset.mem_filter.1 hj).2.1
    have : (X.atom j).grade = p := by simp [Atom.grade, hk]
    rw [this]; exact hp
  have hinv' : ∀ p : ℕ, ∑ j ∈ f.filter (fun j => (X.atom j).grade = p), |(X.atom j).weight|
      ≤ A * C ^ p := by
    intro p
    rw [hf, Finset.filter_filter]
    exact hinv p
  have hb := fiber_bound f (fun j => (X.atom j).grade) (fun j => |(X.atom j).weight|) m hW hA hC hε'
    hq hgr hinv'
  exact le_trans (Finset.sum_le_sum hterm) (le_trans hb har)

/-- **STATEMENT PROVED: W3 arithmetic.** [Lean] -/
theorem hpSec : QFEtStmt.HpSecStmt := by
  intro F par' γ L e r T D S Rx cn m W ε us Ct A C φ βF hW hε hε1 hus hA hC hq hinv har x hx u hu hux E ua hua
    hbd c hc
  exact hp_core _ m (fun j => Blind2 E (labL r.2.2.1) (labL r.2.2.2) j) (ua c)
    (fun j => sFloor (φ c) (aSupp
      (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x (jOf F.par e)).Y j))
    Ct hW hε hε1 hus hA hC hq (hbd c hc) (hinv x hx u hu hux E) (har c hc)

/-- **Consumer check (Type I).** [Lean] -/
theorem sampHP_of_eng_inv {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} (n : ℕ)
    (r : RowKey'') (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m : ℕ) (βF : coords e → ℝ)
    {W ε us A C : ℝ} {φ : coords e → Fin L → ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hus : 0 ≤ us) (hA : 0 ≤ A) (hC : 0 ≤ C) (hq : C * ε ^ us < 1)
    (heng : QFEtEng.EngTy F par' γ L e n r T D S Rx cn W ε us φ)
    (hinv : QFEtStmt.HPInv F par' γ L e r.1 T D S Rx cn m A C)
    (har : ∀ c ∈ S, 2 * W * A * (C * ε ^ us) ^ m / (1 - C * ε ^ us) ≤ βF c) :
    QRS4C.SampHP F par' γ L e r.1 T D S Rx cn m βF :=
  QFEcFrzChk.sampHP_of_eng n r T D S Rx cn m βF hW hε heng
    (hpSec F par' γ L e r.1 T D S Rx cn m W ε us 0 A C φ βF hW hε hε1 hus hA hC hq hinv har)

end QFEtHp
