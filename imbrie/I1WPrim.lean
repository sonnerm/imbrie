import imbrie.I1WPass

/-!
# I1WPrim: the completed split and the shells of Definition S, in the working frame

Source: `imbrie/formal_run.md` (FR) 5.2 ("The split at clock `k`": `𝒯_k = T_{B_r} ∘ ⋯ ∘ T_{B_1} ∘ 𝒵`,
`T_B = χ_BΨ_B + (1 − χ_B)τ_B`; "Plus evaluations": the completed states); `i1_structure.md` 4.4
(`𝒯_k(W) = Σ_z Tr(ρ_zW)P_z`, BR 03 (c)); `i1_bounds.md` 2.1 (Lemma JR (iii): the weights
`w_u(a) = 1_{a=+}` on a free site, `w_C(a) = χ_C1_{a=+} + (1−χ_C)/d_C` on a core) and 2.2
(Definition S: `A_t = antisym Σ_y w(y) 𝔰_t[y]`, `𝔰_t[y]` the rule's shell with the exterior labels
at `y`; (S0): at gates one it is the Lean shell `Weak.A`). Log: `I1W_log.md`.

The completed run is carried in the working frame of the rule (the frame `S` that the rotations
`T_B = D(slices)` of the births build, FR 5.2 "No operator is changed by the birth"; its labels are a
resolution of Lemma JR when the history is admissible). In that frame `P_z = |z⟩⟨z|` and
`ρ_z = ⊗_u ρ_u^{z_u}` is diagonal with weights `wt cs z ℓ`; so
* the completed split of a record `F` (W3, `g^d = 𝒯_k(Φ_g)`) is `smear cs F = diag(z ↦ Σ_ℓ ρ_z(ℓ) F_{ℓℓ})`,
* the shell of Definition S is `shellS = Σ_y w(y) • Weak.A P {X with plus := y}` (the rule's
  shell at the plus labels `y`, `w = ρ_{plus}`).
Here `cs` lists the current cores (`coreUnits`: their sites in `Λ` and their gates `χ`).

* **`cpassZ_allOne`** (Lemma G for the weak pass): if every current core has `χ = 1`, the completed
  pass is the rule's pass `gpassZ` (`smear_allOne`: the split is the pinching; `shellS_allOne`: the
  shells are `Weak.A`).

Not proved here: that `smear` is `𝒯_k` conjugated by the frame (BR 03 (c) for the Lean frame), and
that `Weak.A` reads the plus label only on the exterior cells of `Σ_g` (so that the sum over all
`y ∈ Config L` with product weights is Definition S's sum over the exterior contexts); see the log.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace I1WPrim

open MBL Matrix PX PX.PW PX.RP PX.RS I1WPass

variable {L : ℕ}

/-- The cores of the working frame: for each current core its sites in `Λ` and its gate `χ`. -/
abbrev Units (L : ℕ) := List (Finset (Fin L) × ℝ)

/-- The cores of a formal register with the gates stored for them (by quantum interval). -/
def coreUnits (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ) : Units L :=
  F.cores.map fun c => (clip L c.iv, (gt c.iv).1)

/-- The free sites: in no core. -/
def freeOf (cs : Units L) : Finset (Fin L) := univ.filter fun i => ∀ c ∈ cs, i ∉ c.1

/-- `1` if `ℓ` and `z` agree on `n`, else `0`. -/
def agree (n : Finset (Fin L)) (z ℓ : Config L) : ℝ := if ∀ i ∈ n, ℓ i = z i then 1 else 0

/-- **The completed state at the label `z`, as weights on the labels `ℓ`** (`ρ_z(ℓ)`): on a free
site the pure label, on a core `c` with gate `χ` the mixture `χ 1_{ℓ_c = z_c} + (1 − χ)/2^{|c|}`. -/
def wt (cs : Units L) (z ℓ : Config L) : ℝ :=
  (cs.map fun c => c.2 * agree c.1 z ℓ + (1 - c.2) / 2 ^ c.1.card).prod * agree (freeOf cs) z ℓ

/-- **The completed split in the working frame**: `diag(z ↦ Σ_ℓ ρ_z(ℓ) F_{ℓℓ})`. -/
def smear (cs : Units L) (F : Op L) : Op L :=
  diagonal fun z => ∑ ℓ, ((wt cs z ℓ : ℝ) : ℂ) * F ℓ ℓ

/-- **The shells of Definition S in the working frame**: the rule's shell at the plus labels `y`,
averaged with the weights of the completed state at the plus label. -/
def shellS (P : Params) (cs : Units L) (X : State L) (i : X.ord.idx) (t : ShellIx X.aIdx) :
    Op L :=
  ∑ y, ((wt cs X.plus y : ℝ) : ℂ) • Weak.A P { X with plus := y } i t

theorem shellS_skew (P : Params) (cs : Units L) (X : State L) (i : X.ord.idx)
    (t : ShellIx X.aIdx) : star (shellS P cs X i t) = - shellS P cs X i t :=
  sum_skew _ _ fun _ _ => real_smul_skew _ (antisym_skew _)

/-- The completed primitives. -/
def compPrim (P : Params) (cs : Units L) (X : State L) : Prim X :=
  ⟨fun i => smear cs (X.ord.entry i).op, shellS P cs X, shellS_skew P cs X⟩

/-- Every core has gate one. -/
def AllOne (cs : Units L) : Prop := ∀ c ∈ cs, c.2 = 1

theorem agree_self (n : Finset (Fin L)) (z : Config L) : agree n z z = 1 := by
  simp [agree]

theorem wt_allOne {cs : Units L} (h : AllOne cs) (z ℓ : Config L) :
    wt cs z ℓ = if ℓ = z then 1 else 0 := by
  unfold wt
  split_ifs with hz
  · subst hz
    rw [agree_self, mul_one]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    rw [h c hc, agree_self]
    norm_num
  · obtain ⟨i, hi⟩ : ∃ i, ℓ i ≠ z i := by
      by_contra hne
      push Not at hne
      exact hz (funext hne)
    by_cases hcore : ∃ c ∈ cs, i ∈ c.1
    · obtain ⟨c, hc, hic⟩ := hcore
      have h0 : (0 : ℝ) ∈ cs.map fun c => c.2 * agree c.1 z ℓ + (1 - c.2) / 2 ^ c.1.card := by
        refine List.mem_map.mpr ⟨c, hc, ?_⟩
        have ha : agree c.1 z ℓ = 0 := by
          unfold agree
          split_ifs with hall
          · exact absurd (hall i hic) hi
          · rfl
        rw [h c hc, ha]
        norm_num
      rw [List.prod_eq_zero h0, zero_mul]
    · have hfree : i ∈ freeOf cs := by
        simp only [freeOf, Finset.mem_filter, Finset.mem_univ, true_and]
        intro c hc hic
        exact hcore ⟨c, hc, hic⟩
      have ha : agree (freeOf cs) z ℓ = 0 := by
        unfold agree
        split_ifs with hall
        · exact absurd (hall i hfree) hi
        · rfl
      rw [ha, mul_zero]

/-- At gates one the completed split is the pinching. -/
theorem smear_allOne {cs : Units L} (h : AllOne cs) (F : Op L) : smear cs F = PX.pinch F := by
  unfold smear PX.pinch
  congr 1
  funext z
  simp only [wt_allOne h]
  rw [Finset.sum_eq_single z]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hz
    exact absurd (Finset.mem_univ z) hz

/-- At gates one the shells of Definition S are the rule's shells. -/
theorem shellS_allOne (P : Params) {cs : Units L} (h : AllOne cs) (X : State L) (i : X.ord.idx)
    (t : ShellIx X.aIdx) : shellS P cs X i t = Weak.A P X i t := by
  unfold shellS
  simp only [wt_allOne h]
  rw [Finset.sum_eq_single X.plus]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hz
    exact absurd (Finset.mem_univ _) hz

theorem prim_ext {X : State L} {π π' : Prim X} (h1 : π.gd = π'.gd) (h2 : π.A = π'.A) : π = π' := by
  cases π
  cases π'
  cases h1
  cases h2
  rfl

/-- At gates one the completed primitives are the rule's. -/
theorem compPrim_allOne (P : Params) {cs : Units L} (h : AllOne cs) (X : State L) :
    compPrim P cs X = rulePrim P X :=
  prim_ext (funext fun _ => smear_allOne h _)
    (funext fun i => funext fun t => shellS_allOne P h X i t)

/-- **Lemma G for the weak pass**: at gates one the completed pass is the rule's (ZN) pass. -/
theorem cpassZ_allOne (P : Params) {cs : Units L} (h : AllOne cs) (Y : GState L) :
    cpassZ P Y (compPrim P cs Y.st) = gpassZ P Y := by
  rw [compPrim_allOne P h Y.st, cpassZ_rule]

end I1WPrim
