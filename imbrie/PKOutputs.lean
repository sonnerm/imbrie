import imbrie.BHComponents
import imbrie.IntervalAverage

/-! # PK: the three outputs of `prop:outputs` and the extraction bound of the text

Manuscript `pointwise_exponential_lioms.tex`, Proposition `prop:outputs` (lines 251–270) and
Section "Exponential localization at each site" (lines 345–400, eq. `direct-bound`, eq.
`Mformula`, the interval prefactor, and "The inverse map").

* `Outputs Kw μ H`: the three outputs for one finite volume (`Fin L`) and one sample, i.e. one
  Hamiltonian `H : Op L`: an exact factorization with a strong part made of gates on pairwise
  disjoint intervals covering the volume, and the interval weak locality (eq. `weak-locality`)
  of both weak maps with the text's constant `K_w |I|`.
* `Outputs.forward_interval`, `Outputs.forward_site` (eq. `direct-bound`),
  `Outputs.forward_site_all` (eq. `Mformula`), `Outputs.tail_le` (Pauli form):
  the forward map.
* `Outputs.forward_interval_text`: the text's interval prefactor `2K_w(|I|+2R_I)e^{μR_I}`.
* `trivialOutputs` (diagonal `H`) and `wholeOutputs` (any Hermitian `H`, one whole-volume
  component): `Outputs` is inhabited; without the component tail it carries no information.
* `Outputs.inverse_interval`, `Outputs.inverse_site`: the inverse map with rate
  `μ/(1+θ)` and prefactor `2 K_w e^{μ} e^{μ Q/(1+θ)}`.

Every theorem that takes an `Outputs` is CONDITIONAL on the outputs of `prop:outputs`; the
component-diameter tail (eq. `component-tail`) is not part of `Outputs` (it is a law over
samples) and is used in `PKMaster`.

## Conventions

Lean's frame `V` acts as `inEigenbasis V H = V H V*` (rows are eigenbras) and the dressed
observable is `lbit V i a = V* σ V`. The text's `W` with `W* H W` diagonal is `V*`. With
`V = G U`, where `G = gates parts` is the product of the component gates and `U` the weak
unitary, the text's maps are

* forward  `α(O) = W O W* = V* O V = U* (G* O G) U`: strong `O ↦ G* O G`, then weak
  `ω⁺(X) = U* X U` (the text's `Ad(U*)`);
* inverse  `β(O) = W* O W = V O V* = G (U O U*) G*`: weak `ω⁻(X) = U X U*` (the text's
  `Ad(U)`), then the strong inverse `X ↦ G X G*`.

So the gate of a component is the text's `S_C*`; this changes nothing since `S_C*` is
supported on `C` iff `S_C` is. The text's `C_Λ(i)` is the unique part containing `i`; its
radius from `i`, the text's `R_i = max_{x∈C(i)} |x−i|`, is `BHComponents.radius parts i`.
-/

noncomputable section
open MBL MBL.Imbrie Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.PKOutputs
open IntervalAverage BHComponents

variable {L : ℕ}

/-- A set of sites is an interval (possibly empty). -/
def IsInterval (S : Finset (Fin L)) : Prop :=
  ∀ x y z : Fin L, x ∈ S → y ∈ S → x ≤ z → z ≤ y → z ∈ S

/-- The text's `I^{(s)} = {x : dist(x,I) ≤ s}`. -/
def thicken (I : Finset (Fin L)) (s : ℕ) : Finset (Fin L) := I.biUnion fun x => ball x s

theorem mem_ball_iff {i j : Fin L} {r : ℕ} : j ∈ ball i r ↔ Nat.dist i j ≤ r := by
  simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and, Nat.dist]
  omega

theorem mem_thicken {I : Finset (Fin L)} {s : ℕ} {z : Fin L} :
    z ∈ thicken I s ↔ ∃ x ∈ I, Nat.dist x z ≤ s := by
  simp only [thicken, Finset.mem_biUnion, mem_ball_iff]

theorem thicken_mono (I : Finset (Fin L)) {s t : ℕ} (h : s ≤ t) : thicken I s ⊆ thicken I t := by
  intro z hz
  obtain ⟨x, hx, d⟩ := mem_thicken.1 hz
  exact mem_thicken.2 ⟨x, hx, d.trans h⟩

theorem thicken_thicken (I : Finset (Fin L)) (s t : ℕ) :
    thicken (thicken I s) t ⊆ thicken I (s + t) := by
  intro z hz
  obtain ⟨y, hy, d⟩ := mem_thicken.1 hz
  obtain ⟨x, hx, d'⟩ := mem_thicken.1 hy
  refine mem_thicken.2 ⟨x, hx, ?_⟩
  unfold Nat.dist at *
  omega

@[simp] theorem thicken_singleton (i : Fin L) (s : ℕ) : thicken {i} s = ball i s := by
  simp [thicken]

theorem isInterval_singleton (i : Fin L) : IsInterval ({i} : Finset (Fin L)) := by
  intro x y z hx hy h1 h2
  simp only [Finset.mem_singleton] at *
  subst hx hy
  exact le_antisymm h2 h1

theorem isInterval_thicken {I : Finset (Fin L)} (hI : IsInterval I) (s : ℕ) :
    IsInterval (thicken I s) := by
  intro x y z hx hy h1 h2
  obtain ⟨a, ha, da⟩ := mem_thicken.1 hx
  obtain ⟨b, hb, db⟩ := mem_thicken.1 hy
  rw [mem_thicken]
  by_cases hab : a ≤ b
  · by_cases hza : z < a
    · exact ⟨a, ha, by
        have := Fin.lt_def.1 hza; have := Fin.le_def.1 h1; unfold Nat.dist at *; omega⟩
    · by_cases hzb : b < z
      · exact ⟨b, hb, by
          have := Fin.lt_def.1 hzb; have := Fin.le_def.1 h2; unfold Nat.dist at *; omega⟩
      · exact ⟨z, hI a b z ha hb (not_lt.1 hza) (not_lt.1 hzb), by simp [Nat.dist]⟩
  · have hba : b ≤ a := (lt_of_not_ge hab).le
    by_cases hzb : z < b
    · exact ⟨b, hb, by
        have := Fin.lt_def.1 hzb; have := Fin.le_def.1 h1; have := Fin.le_def.1 hba
        unfold Nat.dist at *; omega⟩
    · by_cases hza : a < z
      · exact ⟨a, ha, by
          have := Fin.lt_def.1 hza; have := Fin.le_def.1 h2; have := Fin.le_def.1 hba
          unfold Nat.dist at *; omega⟩
      · exact ⟨z, hI b a z hb ha (not_lt.1 hzb) (not_lt.1 hza), by simp [Nat.dist]⟩

/-- The three outputs of `prop:outputs` for one finite volume `Fin L` and one sample
(Hamiltonian `H`), with the deterministic weak-locality constants `Kw, μ` as parameters so that a
family over volumes and samples shares them.

* `U` is the text's weak unitary `U_Λ`; `parts` lists the final components `C` with their gates
  (the text's `S_C*`); `frame = gates parts * U` is Lean's frame (text: `W_Λ*`).
* `exact`: `W* H W` is diagonal (text: `S* H_∞ S` diagonal with `H_∞ = U H U*`).
* `two_le_Kw`, `μ_pos`: the text's `K_w ≥ 2`, `μ_w > 0`.
* `weak_fwd`, `weak_inv`: eq. `weak-locality` for `ω⁺ = Ad(U*)` and `ω⁻ = Ad(U)`, for every
  interval `I` (possibly empty), every `O ∈ A_I` and every radius `s`.

The component-diameter tail is a law over samples and is stated separately. -/
structure Outputs (Kw μ : ℝ) (H : Op L) where
  two_le_Kw : 2 ≤ Kw
  μ_pos : 0 < μ
  U : unitaryGroup (Config L) ℂ
  parts : List (Component L)
  supported : Supported parts
  interval : ∀ x ∈ parts, IsInterval x.1
  pairwise : parts.Pairwise fun x y => Disjoint x.1 y.1
  cover : ∀ i : Fin L, ∃ x ∈ parts, i ∈ x.1
  exact : (inEigenbasis (gates parts * U) H).IsDiag
  weak_fwd : ∀ I : Finset (Fin L), IsInterval I → ∀ O : Op L, MFI.SupportedOn I O → ∀ s : ℕ,
    opNorm (star (U : Op L) * O * (U : Op L) - localize (thicken I s) (star (U : Op L) * O * (U : Op L))) ≤
      Kw * I.card * opNorm O * Real.exp (-μ * s)
  weak_inv : ∀ I : Finset (Fin L), IsInterval I → ∀ O : Op L, MFI.SupportedOn I O → ∀ s : ℕ,
    opNorm ((U : Op L) * O * star (U : Op L) - localize (thicken I s) ((U : Op L) * O * star (U : Op L))) ≤
      Kw * I.card * opNorm O * Real.exp (-μ * s)

namespace Outputs

variable {Kw μ : ℝ} {H : Op L} (o : Outputs Kw μ H)

/-- Lean's frame `V = G U` (text: `W_Λ*`). -/
def frame : unitaryGroup (Config L) ℂ := gates o.parts * o.U

/-- The text's `R_i`: the radius, measured from `i`, of the component containing `i`. -/
def radius (i : Fin L) : ℕ := BHComponents.radius o.parts i

/-- Two parts sharing a site are equal. -/
theorem part_unique {x y : Component L} (hx : x ∈ o.parts) (hy : y ∈ o.parts) {z : Fin L}
    (hzx : z ∈ x.1) (hzy : z ∈ y.1) : x = y := by
  by_contra hne
  have : Std.Symm (fun x y : Component L => Disjoint x.1 y.1) := ⟨fun a b h => h.symm⟩
  have hd := o.pairwise.forall hx hy hne
  exact Finset.disjoint_left.1 hd hzx hzy

/-- The union of `T0` and of all parts meeting `T0`. -/
def hull (T0 : Finset (Fin L)) : Finset (Fin L) :=
  Finset.univ.filter fun z => z ∈ T0 ∨ ∃ x ∈ o.parts, z ∈ x.1 ∧ ¬ Disjoint x.1 T0

theorem subset_hull (T0 : Finset (Fin L)) : T0 ⊆ o.hull T0 :=
  fun z hz => Finset.mem_filter.2 ⟨Finset.mem_univ z, Or.inl hz⟩

theorem hull_dichotomy (T0 : Finset (Fin L)) (x : Component L) (hx : x ∈ o.parts) :
    Disjoint x.1 (o.hull T0) ∨ x.1 ⊆ o.hull T0 := by
  by_cases h : Disjoint x.1 T0
  · left
    rw [Finset.disjoint_left]
    intro z hzx hz
    simp only [hull, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rcases hz with hz | ⟨y, hy, hzy, hyT⟩
    · exact Finset.disjoint_left.1 h hzx hz
    · rw [o.part_unique hx hy hzx hzy] at h
      exact hyT h
  · right
    intro z hz
    simp only [hull, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr ⟨x, hx, hz, h⟩

/-- Points of the hull are within the component radius of a point of `T0`. -/
theorem mem_hull_near (T0 : Finset (Fin L)) {z : Fin L} (hz : z ∈ o.hull T0) :
    ∃ y ∈ T0, Nat.dist y z ≤ o.radius y := by
  simp only [hull, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  rcases hz with hz | ⟨x, hx, hzx, hxT⟩
  · exact ⟨z, hz, by simp [Nat.dist]⟩
  · obtain ⟨y, hyx, hyT⟩ := Finset.not_disjoint_iff.1 hxT
    refine ⟨y, hyT, ?_⟩
    have h1 : Nat.dist y z ≤ AJBlockTail.blockRadius x.1 y :=
      Finset.le_sup (f := fun j : Fin L => Nat.dist (y : ℕ) (j : ℕ)) hzx
    exact h1.trans (BHComponents.radius_ge o.parts y x hx hyx)

end Outputs

/-! ### Conjugation by the strong product -/

theorem conj_gates_supported (xs : List (Component L)) (T : Finset (Fin L)) (hs : Supported xs)
    (hT : ∀ x ∈ xs, Disjoint x.1 T ∨ x.1 ⊆ T) {X : Op L} (hX : MFI.SupportedOn T X) :
    MFI.SupportedOn T (star ((gates xs : unitaryGroup (Config L) ℂ) : Op L) * X * (gates xs : Op L)) ∧
    MFI.SupportedOn T ((gates xs : Op L) * X * star ((gates xs : unitaryGroup (Config L) ℂ) : Op L)) := by
  induction xs generalizing X with
  | nil =>
    have h1 : ((gates ([] : List (Component L)) : unitaryGroup (Config L) ℂ) : Op L) = 1 := rfl
    rw [h1, star_one, Matrix.one_mul, Matrix.mul_one]
    exact ⟨hX, hX⟩
  | cons x xs ih =>
    have hs' : Supported xs := fun y hy => hs y (List.mem_cons_of_mem _ hy)
    have hT' : ∀ y ∈ xs, Disjoint y.1 T ∨ y.1 ⊆ T := fun y hy => hT y (List.mem_cons_of_mem _ hy)
    have hx : MFI.SupportedOn x.1 x.2.val := hs x List.mem_cons_self
    have eq : (gates (x :: xs) : Op L) = x.2.val * (gates xs : Op L) := by
      simp only [gates, List.map_cons, List.prod_cons, Submonoid.coe_mul]
    have conj_one : ∀ {Y : Op L}, MFI.SupportedOn T Y →
        MFI.SupportedOn T (star x.2.val * Y * x.2.val) ∧
        MFI.SupportedOn T (x.2.val * Y * star x.2.val) := by
      intro Y hY
      rcases hT x List.mem_cons_self with hd | hsub
      · have c : Commute x.2.val Y := BoundedMBL.commute_supported_disjoint hx hY hd
        have u1 : star x.2.val * x.2.val = 1 := Unitary.coe_star_mul_self x.2
        have u2 : x.2.val * star x.2.val = 1 := Unitary.coe_mul_star_self x.2
        refine ⟨?_, ?_⟩
        · rw [Matrix.mul_assoc, ← c.eq, ← Matrix.mul_assoc, u1, Matrix.one_mul]
          exact hY
        · rw [c.eq, Matrix.mul_assoc, u2, Matrix.mul_one]
          exact hY
      · have h' := hx.mono hsub
        exact ⟨SupportedOn.mul' (SupportedOn.mul' (SupportedOn.star' h') hY) h',
          SupportedOn.mul' (SupportedOn.mul' h' hY) (SupportedOn.star' h')⟩
    rw [eq, star_mul]
    constructor
    · have h1 := (ih hs' hT' (conj_one hX).1).1
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc] at h1
      rw [Matrix.mul_assoc, Matrix.mul_assoc]
      exact h1
    · have h2 := (conj_one (ih hs' hT' hX).2).2
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc] at h2
      rw [Matrix.mul_assoc, Matrix.mul_assoc]
      exact h2

/-- Conjugation by a unitary preserves the operator norm. -/
theorem opNorm_conj (G : unitaryGroup (Config L) ℂ) (X : Op L) :
    opNorm (star (G : Op L) * X * (G : Op L)) = opNorm X ∧ opNorm ((G : Op L) * X * star (G : Op L)) = opNorm X := by
  simp only [MFI.opNorm_eq]
  constructor
  · rw [CStarRing.norm_mul_coe_unitary, ← Unitary.coe_star, CStarRing.norm_coe_unitary_mul]
  · rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

namespace Outputs

variable {Kw μ : ℝ} {H : Op L} (o : Outputs Kw μ H)

/-- The largest component radius over the input set, the text's `R_I`. -/
def radiusOn (I : Finset (Fin L)) : ℕ := I.sup o.radius

theorem hull_subset_thicken (I : Finset (Fin L)) : o.hull I ⊆ thicken I (o.radiusOn I) := by
  intro z hz
  obtain ⟨y, hy, d⟩ := o.mem_hull_near I hz
  exact mem_thicken.2 ⟨y, hy, d.trans (Finset.le_sup (f := o.radius) hy)⟩

/-- CONDITIONAL (on the outputs of `prop:outputs`). Forward map, finite input interval: for
`O ∈ A_I` and `r ≥ R_I`,
`‖α(O) − E_{I^{(r)}} α(O)‖ ≤ 2 K_w |I^{(R_I)}| e^{−μ (r − R_I)} ‖O‖`.
With `card_thicken_le` the factor `|I^{(R_I)}|` is at most `|I| + 2 R_I`, the text's constant. -/
theorem forward_interval {I : Finset (Fin L)} (hI : IsInterval I) {O : Op L}
    (hO : MFI.SupportedOn I O) {r : ℕ} (hr : o.radiusOn I ≤ r) :
    opNorm (star (o.frame : Op L) * O * (o.frame : Op L) - localize (thicken I r) (star (o.frame : Op L) * O * (o.frame : Op L))) ≤
      2 * Kw * (thicken I (o.radiusOn I)).card * Real.exp (-μ * ((r - o.radiusOn I : ℕ) : ℝ)) * opNorm O := by
  set R := o.radiusOn I
  set J := thicken I R
  set G : unitaryGroup (Config L) ℂ := gates o.parts
  set X := star (G : Op L) * O * (G : Op L)
  have hX : MFI.SupportedOn J X := by
    have h := (conj_gates_supported o.parts (o.hull I) o.supported (o.hull_dichotomy I)
      (hO.mono (o.subset_hull I))).1
    exact h.mono (o.hull_subset_thicken I)
  have hXn : opNorm X = opNorm O := (opNorm_conj G O).1
  have eqα : star (o.frame : Op L) * O * (o.frame : Op L) = star (o.U : Op L) * X * (o.U : Op L) := by
    simp only [frame, X, Submonoid.coe_mul, star_mul, Matrix.mul_assoc, G]
  have weak := o.weak_fwd J (isInterval_thicken hI R) X hX (r - R)
  set Y := star (o.U : Op L) * X * (o.U : Op L)
  set Z := localize (thicken J (r - R)) Y
  have hZ : MFI.SupportedOn (thicken I r) Z :=
    (MFI.supportedOn_localize _ _).mono
      ((thicken_thicken I R (r - R)).trans (thicken_mono I (Nat.add_sub_of_le hr).le))
  have two := norm_sub_localize_le_two hZ Y
  rw [eqα]
  rw [← MFI.opNorm_eq, ← MFI.opNorm_eq] at two
  rw [hXn] at weak
  refine (two.trans (mul_le_mul_of_nonneg_left weak zero_le_two)).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_right_comm (2 * Kw * (J.card : ℝ)) (opNorm O)]

/-- CONDITIONAL (on the outputs of `prop:outputs`). The text's eq. `direct-bound`: for a one-site
observable `O ∈ A_{i}` and `r ≥ R_i`,
`‖α(O) − E_{B_r(i)} α(O)‖ ≤ 2 K_w (2 R_i + 1) e^{−μ (r − R_i)} ‖O‖`. -/
theorem forward_site (i : Fin L) {O : Op L} (hO : MFI.SupportedOn {i} O) {r : ℕ}
    (hr : o.radius i ≤ r) :
    opNorm (star (o.frame : Op L) * O * (o.frame : Op L) - localize (ball i r) (star (o.frame : Op L) * O * (o.frame : Op L))) ≤
      2 * Kw * (2 * (o.radius i : ℝ) + 1) * Real.exp (-μ * ((r : ℝ) - o.radius i)) * opNorm O := by
  have hR : o.radiusOn {i} = o.radius i := Finset.sup_singleton
  have h := o.forward_interval (isInterval_singleton i) hO (r := r) (hR.symm ▸ hr)
  rw [hR, thicken_singleton, thicken_singleton, Nat.cast_sub hr] at h
  refine h.trans ?_
  have hKw : (0 : ℝ) ≤ 2 * Kw := mul_nonneg zero_le_two (zero_le_two.trans o.two_le_Kw)
  have card : ((ball i (o.radius i)).card : ℝ) ≤ 2 * (o.radius i : ℝ) + 1 := by
    exact_mod_cast MFI.card_ball_le i (o.radius i)
  have h1 := mul_le_mul_of_nonneg_left card hKw
  have hO0 : 0 ≤ opNorm O := by rw [MFI.opNorm_eq]; exact norm_nonneg O
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) hO0

/-- The text's one-site prefactor (eq. `Mformula`) at component radius `R`:
`M = 2 K_w (2R+1) e^{μ R}`. -/
def capOf (Kw μ : ℝ) (R : ℕ) : ℝ := 2 * Kw * (2 * (R : ℝ) + 1) * Real.exp (μ * R)

/-- CONDITIONAL (on the outputs of `prop:outputs`). The text's eq. `Mformula`: one prefactor
`M_{Λ,i} = 2 K_w (2R_i+1) e^{μ R_i}` valid at every radius for the one-site unit ball. -/
theorem forward_site_all (i : Fin L) {O : Op L} (hO : MFI.SupportedOn {i} O) (r : ℕ) :
    opNorm (star (o.frame : Op L) * O * (o.frame : Op L) - localize (ball i r) (star (o.frame : Op L) * O * (o.frame : Op L))) ≤
      capOf Kw μ (o.radius i) * Real.exp (-μ * r) * opNorm O := by
  have split : capOf Kw μ (o.radius i) * Real.exp (-μ * r) =
      2 * Kw * (2 * (o.radius i : ℝ) + 1) * Real.exp (-μ * ((r : ℝ) - o.radius i)) := by
    unfold capOf
    rw [mul_assoc, ← Real.exp_add, show μ * (o.radius i : ℝ) + -μ * (r : ℝ) = -μ * ((r : ℝ) - o.radius i) by ring]
  rw [split]
  by_cases hr : o.radius i ≤ r
  · exact o.forward_site i hO hr
  · have hlt : r < o.radius i := Nat.lt_of_not_le hr
    have h2 := WeakLink.norm_sub_localize_le (ball i r) (star (o.frame : Op L) * O * (o.frame : Op L))
    rw [← MFI.opNorm_eq, ← MFI.opNorm_eq, (opNorm_conj o.frame O).1] at h2
    have hsub : (0 : ℝ) ≤ -μ * ((r : ℝ) - o.radius i) :=
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 o.μ_pos.le) (sub_nonpos.2 (Nat.cast_lt.2 hlt).le)
    have e1 : 1 ≤ Real.exp (-μ * ((r : ℝ) - o.radius i)) := Real.one_le_exp hsub
    have h1 : (1 : ℝ) ≤ 2 * (o.radius i : ℝ) + 1 :=
      le_add_of_nonneg_left (mul_nonneg zero_le_two (Nat.cast_nonneg _))
    have h2Kw : (2 : ℝ) ≤ 2 * Kw := le_mul_of_one_le_right zero_le_two (one_le_two.trans o.two_le_Kw)
    have hcoef1 : (2 : ℝ) ≤ 2 * Kw * (2 * (o.radius i : ℝ) + 1) :=
      h2Kw.trans (le_mul_of_one_le_right (zero_le_two.trans h2Kw) h1)
    have hcoef : (2 : ℝ) ≤ 2 * Kw * (2 * (o.radius i : ℝ) + 1) * Real.exp (-μ * ((r : ℝ) - o.radius i)) :=
      hcoef1.trans (le_mul_of_one_le_right (zero_le_two.trans hcoef1) e1)
    have hO0 : 0 ≤ opNorm O := by rw [MFI.opNorm_eq]; exact norm_nonneg O
    exact h2.trans (mul_le_mul_of_nonneg_right hcoef hO0)

/-- CONDITIONAL (on the outputs of `prop:outputs`). Pauli form of eq. `Mformula` for the forward
dressed Pauli operators `τ^a_i = V* σ^a_i V` (the text's `α_Λ(σ^a_i)`). -/
theorem tail_le (i : Fin L) (a : Fin 3) (r : ℕ) :
    tail o.frame i a r ≤ capOf Kw μ (o.radius i) * Real.exp (-μ * r) := by
  have h := o.forward_site_all i (IntervalAverage.supportedOn_siteOp (Finset.mem_singleton_self i) (pauli a)) r
  have hn : opNorm (siteOp i (pauli a)) ≤ 1 := Anderson.norm_siteOp_pauli_le i a
  have hc : 0 ≤ capOf Kw μ (o.radius i) * Real.exp (-μ * r) := by
    unfold capOf
    have := o.two_le_Kw
    positivity
  calc tail o.frame i a r = _ := rfl
    _ ≤ _ := h
    _ ≤ capOf Kw μ (o.radius i) * Real.exp (-μ * r) * 1 := mul_le_mul_of_nonneg_left hn hc
    _ = _ := mul_one _

end Outputs

end ImbrieModel.PKOutputs
