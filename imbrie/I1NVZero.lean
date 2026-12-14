import imbrie.SBDefs

/-!
# I1NVZero · the prefix on a flat sample, and the start of the rule's run on one hard flat site
(worker T10, round `i1c`; log `imbrie/I1NV_log.md`)

The first of four files that exhibit **a birth of the rule's own run** (`I1NV.lean`). This file is about
the prefix (`Prefix.run`, `SB.prun`) and the start state (`SB.start`), no register, no pass.

* **Zero propagation** (`Zr`: a sector with zero row): brackets with a zero side, scales, inverses,
  residuals of zero sectors, layers of zero generators (depth `≥ 1`) or of zero seeds, corrections,
  finite words, the word families `SFam.rotate`, `SFam.integral`, `tailFam`.
* **`run_ZS_flat`**: on a flat sample (`field = bond = 0` everywhere: `Flat`) every prefix inverse is at
  gap `0`, `f_δ(0) = 0`, so after every stage `≥ 1` every regular record, diagonal record and tail word
  of `Prefix.run` is zero (any volume, offset, mask, cutoff, numbers, coupling, horizon).
* **`prun_struct`**: on one hard flat site (`L = 1`, `o = 0`, `mask 0 = true`) the first pending origin
  after every stage `≥ 1` is the stage-1 residual `Rres = (1 − χ(0))·γΓ_0X_0` of the letter, and its
  family has exactly one member with nonzero value, `Rres` itself (`OneKept`); every other origin has a
  zero record and a zero family.
* The start (`SB.start`) on one hard flat site, for any `P` with `K P ≥ 1`: **no ordinary record**
  (`ordIdx_empty`), **no positive atom** (`posIdx_empty`), **exactly one pending record** (`pend_sub`,
  `pend_nonempty` when `γΓ_0 ≠ 0`), and it is `Rres` (`pendTerm_eq`).

Paper counterpart: `rule_spec.md` 1.3 (the prefix) on a resonant hard site; `i1z_legal_run.md` §2.4
(Proposition Z: with zero bonds every nonzero record is single-site) and its samples Z, M1. These are
instance computations, not cores of a paper statement; no hypothesis carries a hard part.
-/

set_option autoImplicit false

noncomputable section
open ImbrieModel ImbrieModel.Prefix PX PX.SB

namespace I1NVZero
variable {L : ℕ}

/-- A sector with zero row (hence zero value). -/
def Zr {b : Bool} (x : Prefix.Term L b) : Prop := ∀ s, x.row s = 0

theorem value_zero {b : Bool} {x : Prefix.Term L b} (h : Zr x) : x.value = 0 := by
  ext s t; simp [Term.value, GraphRotation.op, h s]

theorem Zr_bracket_l {g : Generator L} (x : Regular L) (h : Zr g) : Zr (bracket g x) := by
  intro s; simp [bracket, h s, h (s + x.flip)]

theorem Zr_bracket_r (g : Generator L) {x : Regular L} (h : Zr x) : Zr (bracket g x) := by
  intro s; simp [bracket, h s, h (s + g.flip)]

theorem Zr_scale (c : ℝ) {x : Regular L} (h : Zr x) : Zr (scale c x) := by
  intro s; simp [scale, h s]

theorem Zr_invert (χ : Birth.Stage.Cutoff) (n : Birth.Stage.Numerics) (ω : Disorder) (o : ℤ)
    {x : Regular L} (h : Zr x) : Zr (invert χ n ω o x) := by
  intro s; simp [invert, h s]

theorem Zr_residual (χ : Birth.Stage.Cutoff) (n : Birth.Stage.Numerics) (ω : Disorder) (o : ℤ)
    {x : Regular L} (h : Zr x) : Zr (Prefix.residual χ n ω o x) := by
  intro s; simp [Prefix.residual, invert, h s]

theorem Zr_offPart {x : Regular L} (h : Zr x) : Zr (offPart x) := Zr_scale _ h
theorem Zr_diagonalPart {x : Regular L} (h : Zr x) : Zr (diagonalPart x) := Zr_scale _ h

theorem Zr_diagonalPart_of_flip {x : Regular L} (h : x.flip ≠ 0) : Zr (diagonalPart x) := by
  intro s; simp [diagonalPart, scale, h]

theorem scale_one (x : Regular L) : scale 1 x = x := by
  cases x; simp only [scale, one_mul]

theorem Zr_children {g : Generator L} {xs : List (Regular L)} (h : Zr g ∨ ∀ x ∈ xs, Zr x) :
    ∀ y ∈ children g xs, Zr y := by
  intro y hy
  obtain ⟨x, hx, hy⟩ := List.mem_flatMap.mp hy
  split at hy
  · obtain rfl := List.mem_singleton.mp hy
    rcases h with h | h
    · exact Zr_bracket_l x h
    · exact Zr_bracket_r g (h x hx)
  · simp at hy

/-- Every word of positive depth of zero generators is zero. -/
theorem layer_Zr_gs {gs : List (Generator L)} (hg : ∀ g ∈ gs, Zr g) (xs : List (Regular L)) (m : ℕ) :
    ∀ y ∈ layer gs xs (m + 1), Zr y := by
  intro y hy
  obtain ⟨g, hg', hy⟩ := List.mem_flatMap.mp hy
  exact Zr_children (Or.inl (hg g hg')) y hy

/-- Every word on zero seeds is zero. -/
theorem layer_Zr_xs (gs : List (Generator L)) {xs : List (Regular L)} (hx : ∀ x ∈ xs, Zr x) :
    ∀ m, ∀ y ∈ layer gs xs m, Zr y := by
  intro m
  induction m with
  | zero => exact hx
  | succ m ih =>
    intro y hy
    obtain ⟨g, _, hy⟩ := List.mem_flatMap.mp hy
    exact Zr_children (Or.inr ih) y hy

theorem correction_Zr {gs : List (Generator L)} (hg : ∀ g ∈ gs, Zr g) (off ord : List (Regular L))
    (k : ℕ) : ∀ y ∈ correction gs off ord k, Zr y := by
  intro y hy
  rcases List.mem_append.mp hy with h | h
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
    exact Zr_scale _ (layer_Zr_gs hg off k z hz)
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
    exact Zr_scale _ (layer_Zr_gs hg ord k z hz)

theorem finiteWords_Zr {N : ℕ} {f : ℕ → List (Regular L)} (hf : ∀ k, ∀ y ∈ f k, Zr y) :
    ∀ y ∈ finiteWords N f, Zr y := by
  intro y hy
  obtain ⟨k, _, hy⟩ := List.mem_flatMap.mp hy
  exact hf k y hy


/-! ## Families of sectors and tails -/

/-- Every word of a family is zero. -/
def ZF (F : SFam L) : Prop := ∀ i, Zr (F.term i)

theorem ZF_rotate (gs : List (Generator L)) {F : SFam L} (h : ZF F) : ZF (F.rotate gs) := by
  intro x
  exact Zr_scale _ (layer_Zr_xs gs (fun y hy => by rw [List.mem_singleton] at hy; subst hy; exact h x.1)
    x.2.1 _ (List.get_mem _ _))

theorem ZF_integral (gs : List (Generator L)) {x : Regular L} (h : Zr x) : ZF (SFam.integral gs x) := by
  intro y
  exact Zr_scale _ (layer_Zr_xs gs (fun z hz => by rw [List.mem_singleton] at hz; subst hz; exact h)
    y.1 _ (List.get_mem _ _))

theorem ZF_add {F G : SFam L} (hF : ZF F) (hG : ZF G) : ZF (F.add G) := by
  rintro (i | i)
  · exact hF i
  · exact hG i

theorem ZF_series {w : ℕ → List (Regular L)} (h : ∀ k, ∀ y ∈ w k, Zr y) : ZF (SFam.series w) := by
  intro x
  exact h x.1 _ (List.get_mem _ _)

theorem ZF_ofList {xs : List (Regular L)} (h : ∀ y ∈ xs, Zr y) : ZF (SFam.ofList xs) := by
  intro i
  exact h _ (List.get_mem _ _)

/-- The tail after a stage whose generators are zero, from a zero tail. -/
theorem ZF_tail_step {N : ℕ} (gs : List (Generator L)) (hg : ∀ g ∈ gs, Zr g) (off ord : List (Regular L))
    {t : Tail L N} (ht : ZF (tailFam t)) :
    ZF (tailFam (Tail.add (Tail.rotate gs t) (wordTail N gs off ord))) := by
  show ZF ((tailFam t).rotate gs |>.add (SFam.series fun k => correction gs off ord (k + N)))
  exact ZF_add (ZF_rotate gs ht) (ZF_series fun k => correction_Zr hg off ord (k + N))

/-! ## The prefix run with zero generators -/

/-- The prefix state is zero: every regular record, diagonal record and tail word. -/
structure ZS {N : ℕ} (s : Prefix.State L N) : Prop where
  reg : ∀ x ∈ s.regular, Zr x
  diag : ∀ x ∈ s.diagonal, Zr x
  tail : ZF (tailFam s.tail)

/-- **One stage of the prefix keeps the state zero** once the stage's generators, the carried
records, the diagonal records and the diagonal parts of the chosen records are zero. -/
theorem advance_ZS (χ : Birth.Stage.Cutoff) (n : Birth.Stage.Numerics) (ω : Disorder) (o : ℤ) (j : ℕ)
    {N : ℕ} (s : Prefix.State L N) (hg : ∀ g ∈ generators χ n ω o j s, Zr g)
    (hc : ∀ x ∈ s.regular, select j x = false → Zr x) (hd : ∀ x ∈ s.diagonal, Zr x)
    (hdp : ∀ x ∈ s.regular, select j x = true → Zr (diagonalPart x)) (ht : ZF (tailFam s.tail)) :
    ZS (advance χ n ω o j s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨hm, hn⟩ := List.mem_filter.mp h
      exact hc x hm (by simpa using hn)
    · exact finiteWords_Zr (fun k => correction_Zr hg _ _ k) x h
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hd x h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      obtain ⟨hm, hn⟩ := List.mem_filter.mp hy
      exact hdp y hm hn
  · exact ZF_tail_step _ hg _ _ ht

/-- From a zero state every later stage is zero (the generators are inverses of zero records). -/
theorem advance_ZS_of_ZS (χ : Birth.Stage.Cutoff) (n : Birth.Stage.Numerics) (ω : Disorder) (o : ℤ) (j : ℕ)
    {N : ℕ} {s : Prefix.State L N} (h : ZS s) : ZS (advance χ n ω o j s) := by
  refine advance_ZS χ n ω o j s ?_ (fun x hx _ => h.reg x hx) h.diag
    (fun x hx _ => Zr_diagonalPart (h.reg x hx)) h.tail
  intro g hg
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hg
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  exact Zr_invert χ n ω o (Zr_offPart (h.reg z (List.mem_filter.mp hz).1))


/-! ## Flat samples: no field, no bond -/

/-- A flat sample: every field and every bond vanishes. -/
structure Flat (ω : Disorder) : Prop where
  field : ∀ x, field ω x = 0
  bond : ∀ x, bond ω x = 0

theorem gap_flat {ω : Disorder} (hω : Flat ω) (o : ℤ) (x : Regular L) (s : MBL.Config L) :
    gap ω o x s = 0 := by
  simp [Prefix.gap, bareEnergy, hω.field, hω.bond]

theorem Zr_invert_flat (χ : Birth.Stage.Cutoff) (n : Birth.Stage.Numerics) {ω : Disorder} (hω : Flat ω)
    (o : ℤ) (x : Regular L) : Zr (invert χ n ω o x) := by
  intro s
  simp [invert, gap_flat hω, Birth.Stage.Cutoff.fδ]

theorem mem_leaves {γ : ℝ} {ω : Disorder} {o : ℤ} {x : Regular L} (h : x ∈ leaves γ ω o L) :
    ∃ i : Fin L, x = leaf γ ω o i := by
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
  exact ⟨i, hi.symm⟩

theorem leaf_flip_ne (γ : ℝ) (ω : Disorder) (o : ℤ) (i : Fin L) : (leaf γ ω o i).flip ≠ 0 := by
  intro h
  have := congrFun h i
  simp [leaf] at this

/-- **On a flat sample the prefix state is zero after every stage `≥ 1`** (any volume, offset, mask,
cutoff, numbers, coupling and horizon): the stage-1 generators are inverses at gap `0`, so zero; every
later record is a word containing a generator, every later generator inverts a zero record. -/
theorem run_ZS_flat (χ : Birth.Stage.Cutoff) (n : Birth.Stage.Numerics) (N : ℕ) (mask : ℤ → Bool)
    (γ : ℝ) {ω : Disorder} (hω : Flat ω) (o : ℤ) (L : ℕ) :
    ∀ k, ZS (Prefix.run χ n N mask γ ω o L (k + 1)) := by
  intro k
  induction k with
  | zero =>
    refine advance_ZS χ n ω o 1 _ ?_ ?_ ?_ ?_ ?_
    · intro g hg
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hg
      exact Zr_invert_flat χ n hω o y
    · intro x hx hs
      obtain ⟨i, rfl⟩ := mem_leaves (List.mem_filter.mp hx).1
      simp [select, leaf] at hs
    · intro x hx
      simp [Prefix.run, initial] at hx
    · intro x hx _
      obtain ⟨i, rfl⟩ := mem_leaves (List.mem_filter.mp hx).1
      exact Zr_diagonalPart_of_flip (leaf_flip_ne γ ω o i)
    · intro i
      exact i.elim
  | succ k ih => exact advance_ZS_of_ZS χ n ω o (k + 2) ih


/-! ## The pending families: exactly one kept member -/

/-- `F` has exactly one member with nonzero value, and that member is `x`. -/
def OneKept (F : SFam L) (x : Regular L) : Prop :=
  ∃ i0, F.term i0 = x ∧ ∀ i, (F.term i).value ≠ 0 → i = i0

theorem OneKept_integral {gs : List (Generator L)} (hg : ∀ g ∈ gs, Zr g) (x : Regular L) :
    OneKept (SFam.integral gs x) x := by
  refine ⟨⟨0, ⟨0, by simp [layer]⟩⟩, ?_, ?_⟩
  · show scale (((0 + 1).factorial : ℝ)⁻¹) ((layer gs [x] 0).get ⟨0, _⟩) = x
    have e : (((0 + 1).factorial : ℕ) : ℝ)⁻¹ = 1 := by simp
    rw [e]
    exact scale_one x
  · rintro ⟨m, j⟩ hv
    rcases m with _ | m
    · have hj : j = ⟨0, by simp [layer]⟩ := Fin.ext (by have := j.2; simp [layer] at this; omega)
      subst hj; rfl
    · exact absurd (value_zero (Zr_scale _ (layer_Zr_gs hg [x] m _ (List.get_mem _ _)))) hv

theorem OneKept_rotate {gs : List (Generator L)} (hg : ∀ g ∈ gs, Zr g) {F : SFam L} {x : Regular L}
    (h : OneKept F x) : OneKept (F.rotate gs) x := by
  obtain ⟨i0, hi0, hu⟩ := h
  refine ⟨⟨i0, 0, ⟨0, by simp [layer]⟩⟩, ?_, ?_⟩
  · show scale ((Nat.factorial 0 : ℝ)⁻¹) ((layer gs [F.term i0] 0).get ⟨0, _⟩) = x
    simp only [Nat.factorial, Nat.cast_one, inv_one]
    rw [scale_one]; exact hi0
  · rintro ⟨i, m, j⟩ hv
    rcases m with _ | m
    · have hv' : (F.term i).value ≠ 0 := by
        have hj : j = ⟨0, by simp [layer]⟩ := Fin.ext (by have := j.2; simp [layer] at this; omega)
        subst hj
        have e : (F.rotate gs).term ⟨i, 0, ⟨0, by simp [layer]⟩⟩ = F.term i := by
          show scale ((Nat.factorial 0 : ℝ)⁻¹) ((layer gs [F.term i] 0).get ⟨0, _⟩) = _
          simp only [Nat.factorial, Nat.cast_one, inv_one]
          exact scale_one _
        rwa [e] at hv
      have hi := hu i hv'
      subst hi
      have hj : j = ⟨0, by simp [layer]⟩ := Fin.ext (by have := j.2; simp [layer] at this; omega)
      subst hj; rfl
    · exact absurd (value_zero (Zr_scale _ (layer_Zr_gs hg [F.term i] m _ (List.get_mem _ _)))) hv


/-! ## The prefix on one hard flat site -/

/-- The stage-1 residual of the letter of site `0`. -/
abbrev Rres (χ : Birth.Stage.Cutoff) (n : Birth.Stage.Numerics) (γ : ℝ) (ω : Disorder) : Regular 1 :=
  Prefix.residual χ n ω 0 (offPart (leaf γ ω 0 (0 : Fin 1)))

theorem Rres_row (χ : Birth.Stage.Cutoff) (n : Birth.Stage.Numerics) (γ : ℝ) {ω : Disorder}
    (hω : Flat ω) (s : MBL.Config 1) : (Rres χ n γ ω).row s = γ * transverse ω 0 := by
  rw [Prefix.residual_filter, gap_flat hω, zero_div, χ.zero 0 (by norm_num), sub_zero, one_mul]
  simp [offPart, scale, leaf]

theorem Rres_degree (χ : Birth.Stage.Cutoff) (n : Birth.Stage.Numerics) (γ : ℝ) (ω : Disorder) :
    (Rres χ n γ ω).degree = 1 := rfl

theorem gens_flat (χ : Birth.Stage.Cutoff) (n : Birth.Stage.Numerics) {ω : Disorder} (hω : Flat ω)
    (o : ℤ) (j : ℕ) {N : ℕ} (s : Prefix.State L N) : ∀ g ∈ generators χ n ω o j s, Zr g := by
  intro g hg
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hg
  exact Zr_invert_flat χ n hω o y

/-- **The pending origins of the prefix on one hard flat site**: after every stage `≥ 1` the first
origin is the stage-1 residual of the letter, whose family has exactly one member with nonzero value
(the residual itself); every other origin has a zero record and a zero family. -/
theorem prun_struct (χ : Birth.Stage.Cutoff) (n : Birth.Stage.Numerics) (N : ℕ) (mask : ℤ → Bool)
    (γ : ℝ) {ω : Disorder} (hω : Flat ω) (hm : mask 0 = true) :
    ∀ k, ∃ p rest, prun χ n N mask γ ω 0 1 (k + 1) = p :: rest ∧ p.seed = Rres χ n γ ω ∧
      OneKept p.fam (Rres χ n γ ω) ∧ ∀ q ∈ rest, Zr q.seed ∧ ZF q.fam := by
  have h0 : (Prefix.leaves γ ω 0 1).filter (fun x => mask (0 + x.visit.lo)) = [Prefix.leaf γ ω 0 0] := by
    simp [Prefix.leaves, Prefix.leaf, Birth.Geometry.Ival.point, hm, List.ofFn_succ]
  have h1 : (Prefix.leaves γ ω 0 1).filter (fun x => !mask (0 + x.visit.lo)) = [] := by
    simp [Prefix.leaves, Prefix.leaf, Birth.Geometry.Ival.point, hm, List.ofFn_succ]
  intro k
  induction k with
  | zero =>
    refine ⟨⟨1, Rres χ n γ ω, SFam.integral (generators χ n ω 0 1 (Prefix.run χ n N mask γ ω 0 1 0))
      (Rres χ n γ ω)⟩, [], ?_, rfl, OneKept_integral (gens_flat χ n hω 0 1 _) _, by simp⟩
    rw [show prun χ n N mask γ ω 0 1 (0 + 1) = pstep χ n ω 0 1 (Prefix.run χ n N mask γ ω 0 1 0)
      (prun χ n N mask γ ω 0 1 0) from rfl]
    unfold pstep
    rw [show prun χ n N mask γ ω 0 1 0 = pinit mask γ ω 0 1 from rfl]
    unfold pinit
    rw [h1]
    rw [show (Prefix.run χ n N mask γ ω 0 1 0).regular =
      (Prefix.leaves γ ω 0 1).filter (fun x => mask (0 + x.visit.lo)) from rfl, h0]
    rfl
  | succ k ih =>
    obtain ⟨p, rest, hpr, hs, hO, hr⟩ := ih
    set gs := generators χ n ω 0 (k + 2) (Prefix.run χ n N mask γ ω 0 1 (k + 1)) with hgs
    have hg := gens_flat χ n hω 0 (k + 2) (Prefix.run χ n N mask γ ω 0 1 (k + 1))
    have hZ := run_ZS_flat χ n N mask γ hω 0 1 k
    refine ⟨{ p with fam := p.fam.rotate gs }, rest.map (fun q => { q with fam := q.fam.rotate gs }) ++
      ((((Prefix.run χ n N mask γ ω 0 1 (k + 1)).regular.filter (Prefix.select (k + 2))).map offPart).map
        fun x => (⟨k + 2, Prefix.residual χ n ω 0 x, SFam.integral gs (Prefix.residual χ n ω 0 x)⟩ :
          POrig 1)), ?_, hs, OneKept_rotate hg hO, ?_⟩
    · show pstep χ n ω 0 (k + 2) (Prefix.run χ n N mask γ ω 0 1 (k + 1))
        (prun χ n N mask γ ω 0 1 (k + 1)) = _
      rw [hpr]
      rfl
    · intro q hq
      rcases List.mem_append.mp hq with h | h
      · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp h
        exact ⟨(hr q' hq').1, ZF_rotate gs (hr q' hq').2⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have hy0 : Zr (offPart y) := Zr_offPart (hZ.reg y (List.mem_filter.mp hy).1)
        exact ⟨Zr_residual χ n ω 0 hy0, ZF_integral gs (Zr_residual χ n ω 0 hy0)⟩


/-! ## The start state on one hard flat site -/

theorem get_zero_eq {α : Type*} {l : List α} {p : α} {rest : List α} (h : l = p :: rest)
    (r : Fin l.length) (hr : r.val = 0) : l.get r = p := by
  subst h
  obtain ⟨r, hr'⟩ := r
  simp only at hr
  subst hr
  rfl

theorem get_mem_rest {α : Type*} {l : List α} {p : α} {rest : List α} (h : l = p :: rest)
    (r : Fin l.length) (hr : r.val ≠ 0) : l.get r ∈ rest := by
  subst h
  obtain ⟨r, hr'⟩ := r
  cases r with
  | zero => exact absurd rfl hr
  | succ r => exact List.get_mem rest ⟨r, by simpa using hr'⟩

section Start
variable (P : Params) (n : Birth.Stage.Numerics) {ω : Disorder}

theorem out_ZS (hK : 1 ≤ K P) (hω : Flat ω) : ZS (out P n ω 0 1) := by
  have h := run_ZS_flat P.χ n (K P) (mask n ω) P.γ hω 0 1 (K P - 1)
  rwa [Nat.sub_add_cancel hK] at h

theorem origs_struct (hK : 1 ≤ K P) (hω : Flat ω) (hm : mask n ω 0 = true) :
    ∃ p rest, origs P n ω 0 1 = p :: rest ∧ p.seed = Rres P.χ n P.γ ω ∧
      OneKept p.fam (Rres P.χ n P.γ ω) ∧ ∀ q ∈ rest, Zr q.seed ∧ ZF q.fam := by
  have h := prun_struct P.χ n (K P) (mask n ω) P.γ hω hm (K P - 1)
  rwa [Nat.sub_add_cancel hK] at h

/-- **No ordinary record** at the start on one hard flat site. -/
theorem ordIdx_empty (hK : 1 ≤ K P) (hω : Flat ω) : IsEmpty (OrdIdx P n ω 0 1) := by
  have hZ := out_ZS P n hK hω
  have hF : ZF (ordFam P n ω 0 1) := ZF_add (ZF_ofList hZ.reg) hZ.tail
  exact ⟨fun i => i.2.1 (value_zero (hF i.1))⟩

/-- **No positive atom** at the start on one hard flat site. -/
theorem posIdx_empty (hK : 1 ≤ K P) (hω : Flat ω) : IsEmpty (PosIdx P n ω 0 1) := by
  have hZ := out_ZS P n hK hω
  exact ⟨fun i => i.2.1 (value_zero (hZ.diag _ (List.get_mem _ _)))⟩

theorem pend_first (hK : 1 ≤ K P) (hω : Flat ω) (hm : mask n ω 0 = true) (q : PendIdx P n ω 0 1) :
    q.1.val = 0 := by
  obtain ⟨p, rest, hor, -, -, hr⟩ := origs_struct P n hK hω hm
  by_contra h
  exact q.2.2.1 (value_zero ((hr _ (get_mem_rest hor q.1 h)).2 q.2.1))

/-- The pending ledger of the start has at most one record. -/
theorem pend_sub (hK : 1 ≤ K P) (hω : Flat ω) (hm : mask n ω 0 = true) (q q' : PendIdx P n ω 0 1) :
    q = q' := by
  obtain ⟨p, rest, hor, -, hO, -⟩ := origs_struct P n hK hω hm
  have hr := pend_first P n hK hω hm q
  have hr' := pend_first P n hK hω hm q'
  obtain ⟨r, i, hk⟩ := q
  obtain ⟨r', i', hk'⟩ := q'
  simp only at hr hr'
  obtain rfl : r = r' := Fin.ext (hr.trans hr'.symm)
  have hO' : OneKept ((origs P n ω 0 1).get r).fam (Rres P.χ n P.γ ω) := by
    rw [get_zero_eq hor r hr]; exact hO
  obtain ⟨i0, -, hu⟩ := hO'
  obtain rfl : i = i' := (hu i hk.1).trans (hu i' hk'.1).symm
  rfl

/-- Every pending record of the start is the stage-1 residual of the letter. -/
theorem pendTerm_eq (hK : 1 ≤ K P) (hω : Flat ω) (hm : mask n ω 0 = true) (q : PendIdx P n ω 0 1) :
    pendTerm P n ω 0 1 q = Rres P.χ n P.γ ω := by
  obtain ⟨p, rest, hor, -, hO, -⟩ := origs_struct P n hK hω hm
  have hr := pend_first P n hK hω hm q
  obtain ⟨r, i, hk⟩ := q
  simp only at hr
  have hO' : OneKept ((origs P n ω 0 1).get r).fam (Rres P.χ n P.γ ω) := by
    rw [get_zero_eq hor r hr]; exact hO
  obtain ⟨i0, h0, hu⟩ := hO'
  have := hu i hk.1
  subst this
  exact h0

theorem Rres_value_ne (χ : Birth.Stage.Cutoff) (n : Birth.Stage.Numerics) {γ : ℝ} (hω : Flat ω)
    (hγ : γ * transverse ω 0 ≠ 0) : (Rres χ n γ ω).value ≠ 0 := by
  intro h
  have := congrFun (congrFun h (0 : MBL.Config 1)) ((0 : MBL.Config 1) + (Rres χ n γ ω).flip)
  simp only [Term.value, GraphRotation.op, ↓reduceIte, Matrix.zero_apply] at this
  rw [Rres_row χ n γ hω] at this
  exact hγ (by exact_mod_cast this)

/-- The pending ledger of the start has a record (the residual of the letter is nonzero). -/
theorem pend_nonempty (hK : 1 ≤ K P) (hω : Flat ω) (hm : mask n ω 0 = true)
    (hγ : P.γ * transverse ω 0 ≠ 0) : Nonempty (PendIdx P n ω 0 1) := by
  obtain ⟨p, rest, hor, hs, hO, -⟩ := origs_struct P n hK hω hm
  have hlen : 0 < (origs P n ω 0 1).length := by rw [hor]; simp
  let r0 : Fin (origs P n ω 0 1).length := ⟨0, hlen⟩
  have hg : (origs P n ω 0 1).get r0 = p := get_zero_eq hor r0 rfl
  have hO' : OneKept ((origs P n ω 0 1).get r0).fam (Rres P.χ n P.γ ω) := by rw [hg]; exact hO
  obtain ⟨i0, h0, -⟩ := hO'
  refine ⟨⟨r0, i0, ?_, ⟨0, ?_⟩⟩⟩
  · rw [h0]; exact Rres_value_ne P.χ n hω hγ
  · rw [hg, hs]; rfl

end Start

end I1NVZero
