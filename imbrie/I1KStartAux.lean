import imbrie.I1FTens
import imbrie.I1FRun
import imbrie.I1UStart
import imbrie.I1VModel

/-!
# I1KStartAux: every name of the prefix is producible by the interface (task K-2, the obligations)

Worker T6, round I1c; log `imbrie/I1K_log.md` §3. The obligations (i)–(v) of `I1U_log.md` §4 for the start
`I1OpStart.fstart` (= `SB.start` with a free mask, prefix `Prefix.run` with `K P = P.a 1 − 1` stages, ANY
`K`), against the interface `I1FRun.Run`. The base run `s0` is `init` of the bare terms (its reference is
`E_0 = bareDiagonal`, `D_s0`); a value is producible (`I1VModel.Prod`) if every extension of `s0` that is
a run extends to a run containing it as a record.

* letters (`ps_leaf`: `Run.letter`); brackets and scaled brackets (`ps_bracket`, `ps_scale_bracket`:
  `Run.word` with `κ = 1`, resp. `κ = c`; the generator `f_δ(ad E_0)c` is skew, hence a `Run.shell`);
  the words of a layer `ad_{gs}^p xs` with the coefficients `1/m!`, `1/(m+1)!`, `(k+1)/(k+2)!`
  (`ps_layer`, `ps_layer_scale`, `ps_correction`): obligation (ii);
* the diagonal and off-diagonal parts (`ps_diag`, `ps_off`: `Run.split` on `s0`, whose split is the
  full `Z`-pinching, `Tmap_s0`): obligation (v), first half;
* the residual `x + [f_δ(ad E_0)x, E_0]` (`ps_residual`: `Run.resid` on `s0`): obligation (iii);
* stage by stage: `runPS_run` (every regular record, every diagonal record as the diagonal part of a
  producible sector, every word of the tail), `prunPS` (every word of every pending family);
* the frame: `rotU` (`U = e^{A_K}⋯e^{A_1}` as `Run.rot`): obligation (iv).

Obligation (i) (the prefix inverse as the interface's `inverse` `adFun E_0 (fdel par δ)`) is not needed
for a cover (the interface's `shell` makes every skew operator a generator); it is proved separately in
`I1KStart.invert_eq_adFun`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1KStartAux

open Matrix MBL ImbrieModel PX PX.SB I1FTens I1FRun I1VModel I1UStart
open Birth.Stage (Numerics Cutoff)

variable {L : ℕ}

/-! ## The base run: the bare terms -/

/-- The interface run made of the bare terms only (`init`). -/
def s0 (ω : Disorder) (o : ℤ) (L : ℕ) : St L :=
  ⟨(bareList ω o L).map (fun x => .atom ⟨bareVal x.1 x.2, x.2, true, 0⟩), ∅, ∅, 1⟩

theorem run_s0 (par : I1FRun.Params) (ω : Disorder) (o : ℤ) : Run par (s0 ω o L) := Run.init _

theorem atoms_s0 (ω : Disorder) (o : ℤ) :
    atoms (s0 ω o L) = (bareList ω o L).map (fun x => (⟨bareVal x.1 x.2, x.2, true, 0⟩ : I1FRun.Atom L)) := by
  unfold atoms s0
  simp only [List.filterMap_map]
  induction (bareList ω o L) with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons, List.map_cons]
    simp only [Function.comp_apply, Item.atom?]
    rw [ih]

theorem cores_s0 (ω : Disorder) (o : ℤ) : cores (s0 ω o L) = [] := by
  unfold cores s0
  simp only [List.filterMap_map]
  induction (bareList ω o L) with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons]
    simp only [Function.comp_apply, Item.core?]
    exact ih

theorem sum_bareList (ω : Disorder) (o : ℤ) :
    ((bareList ω o L).map fun x => bareVal x.1 x.2).sum = bareDiagonal ω o L := by
  rw [← PX.sum_bareTerm ω o L]
  unfold bareList
  rw [List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
  rw [← Equiv.sum_comp finSumFinEquiv.symm (fun b => bareTerm ω o b)]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact bareTerm_eq ω o _

/-- The reference of the base run is the bare diagonal `E_0`. -/
theorem D_s0 (ω : Disorder) (o : ℤ) : I1FRun.D (s0 ω o L) = bareDiagonal ω o L := by
  unfold I1FRun.D
  rw [atoms_s0, cores_s0, List.map_nil, List.sum_nil, add_zero, List.map_map]
  exact sum_bareList ω o


theorem free_s0 (ω : Disorder) (o : ℤ) : free (s0 ω o L) = Finset.univ := by
  unfold free
  rw [cores_s0]
  simp

/-- The interface's split on the base run is the full `Z`-pinching. -/
theorem Tmap_s0 (par : I1FRun.Params) (ω : Disorder) (o : ℤ) (W : Op L) :
    Tmap par (s0 ω o L) W = pinch Finset.univ W := by
  unfold Tmap
  rw [cores_s0, free_s0]
  rfl

theorem pinch_univ_eq_diag (A : Op L) : pinch Finset.univ A = diagonal fun s => A s s := by
  ext s t
  rw [pinch_apply, diagonal_apply]
  by_cases h : s = t
  · subst h
    simp
  · rw [ite_eq_right (fun h' => h (funext fun j => h' j (Finset.mem_univ j))), ite_eq_right h]

/-! ## Producible sectors -/

/-- A prefix sector is **producible**: its value is a record of an extension of every extension of
the base run that is a run (`I1VModel.Prod`). -/
abbrev PS (par : I1FRun.Params) (ω : Disorder) (o : ℤ) (x : Prefix.Regular L) : Prop :=
  Prod par (s0 ω o L) x.value

theorem prod_letter (par : I1FRun.Params) {s : St L} (k : Fin L) (c : ℝ) :
    Prod par s ((c : ℂ) • Xs k) :=
  fun _ h1 _ => ⟨_, Run.letter h1 k c, ⟨rfl, Set.subset_insert _ _, subset_rfl, rfl⟩,
    Set.mem_insert _ _⟩

/-- **A letter `γΓ_kX_k`** is the interface's `letter`. -/
theorem ps_leaf (par : I1FRun.Params) (ω : Disorder) (o : ℤ) (γ : ℝ) (ω' : Disorder) (o' : ℤ)
    (i : Fin L) : PS par ω o (Prefix.leaf γ ω' o' i) := by
  show Prod par (s0 ω o L) (Prefix.leaf γ ω' o' i).value
  rw [Prefix.leaf_value]
  exact prod_letter par i (γ * transverse ω' (o' + (i.val : ℤ)))

/-- **A bracket `[g, x]`** with a generator of the prefix is the interface's `word` (`κ = 1`). -/
theorem ps_bracket (par : I1FRun.Params) {ω : Disorder} {o : ℤ} (g : Prefix.Generator L)
    {x : Prefix.Regular L} (hx : PS par ω o x) : PS par ω o (Prefix.bracket g x) := by
  show Prod par (s0 ω o L) (Prefix.bracket g x).value
  rw [Prefix.bracket_value, BoundedMBL.Interaction.ad_apply]
  have h := prod_word hx (Prefix.generator_skew g) 1
  rwa [Complex.ofReal_one, one_smul] at h

/-- **A scaled bracket `c[g, x]`** is the interface's `word` with `κ = c`. -/
theorem ps_scale_bracket (par : I1FRun.Params) {ω : Disorder} {o : ℤ} (c : ℝ)
    (g : Prefix.Generator L) {x : Prefix.Regular L} (hx : PS par ω o x) :
    PS par ω o (Prefix.scale c (Prefix.bracket g x)) := by
  show Prod par (s0 ω o L) (Prefix.scale c (Prefix.bracket g x)).value
  rw [Prefix.scale_value, Prefix.bracket_value, BoundedMBL.Interaction.ad_apply]
  exact prod_word hx (Prefix.generator_skew g) c

theorem mem_layer_succ {gs : List (Prefix.Generator L)} {xs : List (Prefix.Regular L)} {p : ℕ}
    {y : Prefix.Regular L} (hy : y ∈ Prefix.layer gs xs (p + 1)) :
    ∃ g ∈ gs, ∃ z ∈ Prefix.layer gs xs p, y = Prefix.bracket g z := by
  obtain ⟨g, hg, hy⟩ := List.mem_flatMap.mp hy
  unfold Prefix.children at hy
  obtain ⟨z, hz, hy⟩ := List.mem_flatMap.mp hy
  split_ifs at hy with hj
  · exact ⟨g, hg, z, hz, List.mem_singleton.mp hy⟩
  · exact absurd hy List.not_mem_nil

/-- **The words of a layer** (`ad_{gs}^p xs`, the BCH/tail/integral words) are iterated `word`s. -/
theorem ps_layer (par : I1FRun.Params) {ω : Disorder} {o : ℤ} (gs : List (Prefix.Generator L))
    (xs : List (Prefix.Regular L)) (hxs : ∀ x ∈ xs, PS par ω o x) :
    ∀ (p : ℕ), ∀ y ∈ Prefix.layer gs xs p, PS par ω o y
  | 0, y, hy => hxs y hy
  | p + 1, y, hy => by
    obtain ⟨g, -, z, hz, rfl⟩ := mem_layer_succ hy
    exact ps_bracket par g (ps_layer par gs xs hxs p z hz)

theorem ps_layer_scale (par : I1FRun.Params) {ω : Disorder} {o : ℤ} (gs : List (Prefix.Generator L))
    (xs : List (Prefix.Regular L)) (hxs : ∀ x ∈ xs, PS par ω o x) :
    ∀ (p : ℕ) (c : ℝ), (p = 0 → c = 1) → ∀ y ∈ Prefix.layer gs xs p, PS par ω o (Prefix.scale c y)
  | 0, c, hc, y, hy => by
    rw [hc rfl]
    show Prod par (s0 ω o L) (Prefix.scale 1 y).value
    rw [Prefix.scale_value, Complex.ofReal_one, one_smul]
    exact hxs y hy
  | p + 1, c, _, y, hy => by
    obtain ⟨g, -, z, hz, rfl⟩ := mem_layer_succ hy
    exact ps_scale_bracket par c g (ps_layer par gs xs hxs p z hz)

/-- **The diagonal part** of a producible sector is the interface's `split` (first part). -/
theorem ps_diag (par : I1FRun.Params) {ω : Disorder} {o : ℤ} {x : Prefix.Regular L}
    (hx : PS par ω o x) : PS par ω o (Prefix.diagonalPart x) := by
  show Prod par (s0 ω o L) (Prefix.diagonalPart x).value
  rw [Prefix.pinch_value, ← pinch_univ_eq_diag, ← Tmap_s0 par ω o]
  exact (prod_split hx).1

/-- **The off-diagonal part** is the interface's `split` (second part). -/
theorem ps_off (par : I1FRun.Params) {ω : Disorder} {o : ℤ} {x : Prefix.Regular L}
    (hx : PS par ω o x) : PS par ω o (Prefix.offPart x) := by
  show Prod par (s0 ω o L) (Prefix.offPart x).value
  have h : (Prefix.offPart x).value = x.value - (Prefix.diagonalPart x).value := by
    rw [← Prefix.split_value x]
    abel
  rw [h, Prefix.pinch_value, ← pinch_univ_eq_diag, ← Tmap_s0 par ω o]
  exact (prod_split hx).2

/-- **The residual of the prefix** `x + [f_δ(ad E_0)x, E_0]` is the interface's `resid` on the base
run (whose reference is `E_0`). -/
theorem ps_residual (par : I1FRun.Params) {ω : Disorder} {o : ℤ} (χ : Cutoff) (n : Numerics)
    {x : Prefix.Regular L} (hx : PS par ω o x) : PS par ω o (Prefix.residual χ n ω o x) := by
  show Prod par (s0 ω o L) (Prefix.residual χ n ω o x).value
  rw [Prefix.residual_value, BoundedMBL.Interaction.ad_apply, ← D_s0 ω o (L := L), add_comm]
  exact prod_resid hx (Prefix.generator_skew _)

theorem ps_correction (par : I1FRun.Params) {ω : Disorder} {o : ℤ} (gs : List (Prefix.Generator L))
    (off ordinary : List (Prefix.Regular L)) (hoff : ∀ x ∈ off, PS par ω o x)
    (hord : ∀ x ∈ ordinary, PS par ω o x) (k : ℕ) :
    ∀ y ∈ Prefix.correction gs off ordinary k, PS par ω o y := by
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact ps_layer_scale par gs off hoff (k + 1) _ (fun h => absurd h (Nat.succ_ne_zero k)) z hz
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact ps_layer_scale par gs ordinary hord (k + 1) _ (fun h => absurd h (Nat.succ_ne_zero k)) z hz

/-! ## Families of sectors -/

/-- Every word of a family is producible. -/
def FamPS (par : I1FRun.Params) (ω : Disorder) (o : ℤ) (F : SFam L) : Prop :=
  ∀ i, PS par ω o (F.term i)

theorem famPS_rotate (par : I1FRun.Params) {ω : Disorder} {o : ℤ} (gs : List (Prefix.Generator L))
    {F : SFam L} (hF : FamPS par ω o F) : FamPS par ω o (F.rotate gs) := by
  rintro ⟨i, m, k⟩
  refine ps_layer_scale par gs [F.term i] (fun x hx => by
    rw [List.mem_singleton] at hx
    rw [hx]
    exact hF i) m _ (fun h => by subst h; simp) _ (List.get_mem _ _)

theorem famPS_integral (par : I1FRun.Params) {ω : Disorder} {o : ℤ}
    (gs : List (Prefix.Generator L)) {x : Prefix.Regular L} (hx : PS par ω o x) :
    FamPS par ω o (SFam.integral gs x) := by
  rintro ⟨m, k⟩
  refine ps_layer_scale par gs [x] (fun y hy => by
    rw [List.mem_singleton] at hy
    rw [hy]
    exact hx) m _ (fun h => by subst h; simp) _ (List.get_mem _ _)

theorem famPS_add (par : I1FRun.Params) {ω : Disorder} {o : ℤ} {F G : SFam L}
    (hF : FamPS par ω o F) (hG : FamPS par ω o G) : FamPS par ω o (F.add G) := by
  rintro (i | i)
  · exact hF i
  · exact hG i

theorem famPS_series (par : I1FRun.Params) {ω : Disorder} {o : ℤ} (w : ℕ → List (Prefix.Regular L))
    (hw : ∀ k, ∀ y ∈ w k, PS par ω o y) : FamPS par ω o (SFam.series w) := by
  rintro ⟨k, j⟩
  exact hw k _ (List.get_mem _ _)

theorem famPS_ofList (par : I1FRun.Params) {ω : Disorder} {o : ℤ} (xs : List (Prefix.Regular L))
    (h : ∀ x ∈ xs, PS par ω o x) : FamPS par ω o (SFam.ofList xs) := by
  intro i
  exact h _ (List.get_mem _ _)

/-! ## The prefix, stage by stage -/

/-- **What the cover needs of a prefix state**: every regular record producible, every diagonal
record the diagonal part of a producible sector, every word of the tail producible. -/
structure RunPS (par : I1FRun.Params) (ω : Disorder) (o : ℤ) {N : ℕ} (s : Prefix.State L N) :
    Prop where
  reg : ∀ x ∈ s.regular, PS par ω o x
  diag : ∀ x ∈ s.diagonal, ∃ y, PS par ω o y ∧ x = Prefix.diagonalPart y
  tail : FamPS par ω o (tailFam s.tail)

theorem runPS_initial (par : I1FRun.Params) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ) (ω : Disorder)
    (o : ℤ) : RunPS par ω o (Prefix.initial N mask γ ω o L) where
  reg := fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_filter hx)
    exact ps_leaf par ω o γ ω o i
  diag := fun x hx => absurd hx List.not_mem_nil
  tail := fun i => (show Empty from i).elim

theorem runPS_advance (par : I1FRun.Params) (χ : Cutoff) (n : Numerics) {ω : Disorder} {o : ℤ}
    {N : ℕ} (j : ℕ) {s : Prefix.State L N} (h : RunPS par ω o s) :
    RunPS par ω o (Prefix.advance χ n ω o j s) := by
  have hchosen : ∀ x ∈ s.regular.filter (Prefix.select j), PS par ω o x :=
    fun x hx => h.reg x (List.mem_of_mem_filter hx)
  have hcarry : ∀ x ∈ s.regular.filter (fun x => !Prefix.select j x), PS par ω o x :=
    fun x hx => h.reg x (List.mem_of_mem_filter hx)
  have hoff : ∀ x ∈ (s.regular.filter (Prefix.select j)).map Prefix.offPart, PS par ω o x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact ps_off par (hchosen y hy)
  have hds : ∀ x ∈ s.diagonal ++ (s.regular.filter (Prefix.select j)).map Prefix.diagonalPart,
      ∃ y, PS par ω o y ∧ x = Prefix.diagonalPart y := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.diag x hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact ⟨y, hchosen y hy, rfl⟩
  have hord : ∀ x ∈ (s.diagonal ++ (s.regular.filter (Prefix.select j)).map Prefix.diagonalPart) ++
      s.regular.filter (fun x => !Prefix.select j x), PS par ω o x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := hds x hx
      exact ps_diag par hy
    · exact hcarry x hx
  refine ⟨fun x hx => ?_, hds, ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hcarry x hx
    · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hx
      exact ps_correction par _ _ _ hoff hord k x hk
  · exact famPS_add par (famPS_rotate par _ h.tail)
      (famPS_series par _ fun k => ps_correction par _ _ _ hoff hord (k + N))

theorem runPS_run (par : I1FRun.Params) (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool)
    (γ : ℝ) (ω : Disorder) (o : ℤ) (L : ℕ) :
    ∀ k, RunPS par ω o (Prefix.run χ n N mask γ ω o L k)
  | 0 => runPS_initial par N mask γ ω o
  | k + 1 => runPS_advance par χ n (k + 1) (runPS_run par χ n N mask γ ω o L k)

/-- **The pending families of the prefix** (soft letters and the integral transports of the
residuals, rotated stage by stage) are producible word by word. -/
theorem prunPS (par : I1FRun.Params) (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool)
    (γ : ℝ) (ω : Disorder) (o : ℤ) (L : ℕ) :
    ∀ k, ∀ p ∈ prun χ n N mask γ ω o L k, FamPS par ω o p.fam
  | 0, p, hp => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_filter hx)
    exact famPS_ofList par _ fun y hy => by
      rw [List.mem_singleton] at hy
      rw [hy]
      exact ps_leaf par ω o γ ω o i
  | k + 1, p, hp => by
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
      exact famPS_rotate par _ (prunPS par χ n N mask γ ω o L k p0 hp0)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact famPS_integral par _ (ps_residual par χ n (ps_off par
        ((runPS_run par χ n N mask γ ω o L k).reg c (List.mem_of_mem_filter hc))))

/-- **The frame of the prefix** `U = e^{A_K} ⋯ e^{A_1}` is a sequence of the interface's `rot`
(`A_j = Σ gs_j`, skew: a `shell`), on any run with `U = 1`, keeping its reference and records. -/
theorem rotU (par : I1FRun.Params) (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool)
    (γ : ℝ) (ω : Disorder) (o : ℤ) (L : ℕ) :
    ∀ k (s1 : St L), Run par s1 → s1.U = 1 → ∃ s2, Run par s2 ∧ s2.ref = s1.ref ∧
      s1.recs ⊆ s2.recs ∧ s2.U = ((Prefix.run χ n N mask γ ω o L k).U : Op L)
  | 0, s1, h1, hU => ⟨s1, h1, rfl, subset_rfl, by rw [hU]; rfl⟩
  | k + 1, s1, h1, hU => by
    obtain ⟨s2, h2, hr2, hc2, hU2⟩ := rotU par χ n N mask γ ω o L k s1 h1 hU
    obtain ⟨s3, h3, hr3, hc3, hU3⟩ := rot_skew h2
      (Prefix.gen_total_skew (Prefix.generators χ n ω o (k + 1) (Prefix.run χ n N mask γ ω o L k)))
    refine ⟨s3, h3, hr3.trans hr2, hc2.trans hc3, ?_⟩
    rw [hU3, hU2]
    rfl

end I1KStartAux
