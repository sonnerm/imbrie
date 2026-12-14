import imbrie.I1ZRoster

/-! # I1YRoster · the paper's roster of the prefix (stage Y-1)

Round `i1c`, worker Z2. Log `I1Y_log.md`. Sources: `rule_spec.md` 1.3.1–1.3.2 (the paper's prefix:
inverses `a(c)` only of **off-diagonal** `c ∈ 𝒪_j`, origins `o_c` only for `c ∈ 𝒪_j`, diagonal records
`𝒟_j` go to the accumulator and stay seeds), `prefix_written_out.md` 3.2 ("D/O classification: a
record is diagonal iff `S_g = ∅` … syntactic and independent of values"), `I1Z_log.md` D1 and §8 (the
proposal this file carries out).

`Prefix.advance` splits every selected record `c` into `diagonalPart c = scale (flip = 0 ? 1 : 0) c`
and `offPart c = scale (flip = 0 ? 0 : 1) c`, and keeps **both** sides: the unused side is the zero
sector. `I1ZRoster.rRun` mirrors this with the weight of `c` on both sides, so its names include the
zero unused sides and every word built on them (`I1Z_log.md` D1). The paper's roster has neither.

**The flag.** `yRun`, `yPrun` are `rRun`, `rPrun` with the split's scalar on the roster too:
`yDiag x := rScale (flip = 0 ? 1 : 0) x`, `yOff x := rScale (flip = 0 ? 0 : 1) x`. Every weight
rule of `I1ZRoster` multiplies weights (brackets `2 α_a α_x`, coefficients `κ`), so a term built on an
unused side has **syntactic weight `0`**, and every other term has the weight of `rRun` (BT §3.3,
`c_0 = c_1 = 1`), which is positive. The flag "live" is `wt ≠ 0`: a function of the flips of the
records in the word's tree, read from the roster alone, never from a value.

Proved here: the shape of `yRun`, `yPrun` is that of `rRun`, `rPrun` (only weights differ);
`yRun_congr`, `yPrun_congr` (the roster reads the mask on `Λ` only); every weight is `≥ 0`
(`yRun_nonneg`, `yPrun_nonneg`); an origin with a dead seed has a dead family (`yPrun_dead`). -/

set_option autoImplicit false

namespace I1YRoster

open ImbrieModel I1ZRoster

variable {L : ℕ}

/-! ## The split, on the roster -/

/-- The scalar of `Prefix.diagonalPart`: `1` on a diagonal record, `0` on an off-diagonal one. -/
def dFlag (x : RT L) : ℚ := if x.flip = 0 then 1 else 0

/-- The scalar of `Prefix.offPart`: `0` on a diagonal record, `1` on an off-diagonal one. -/
def oFlag (x : RT L) : ℚ := if x.flip = 0 then 0 else 1

/-- **The diagonal part of a roster term**: weight kept iff the term is diagonal. -/
def yDiag (x : RT L) : RT L := rScale (dFlag x) x

/-- **The off-diagonal part of a roster term**: weight kept iff the term is off-diagonal. -/
def yOff (x : RT L) : RT L := rScale (oFlag x) x

/-- The generators of stage `j`: the off parts of the selected records (`Prefix.generators`). -/
def yGens (j : ℕ) (s : RState L) : List (RT L) := (s.regular.filter (rSelect j)).map yOff

/-- `Prefix.advance` on the paper's roster. -/
def yAdvance (N j : ℕ) (s : RState L) : RState L :=
  ⟨s.diagonal ++ (s.regular.filter (rSelect j)).map yDiag,
    s.regular.filter (fun x => !rSelect j x) ++
      rFiniteWords N (rCorrection (yGens j s) ((s.regular.filter (rSelect j)).map yOff)
        ((s.diagonal ++ (s.regular.filter (rSelect j)).map yDiag) ++
          s.regular.filter (fun x => !rSelect j x))),
    .add (.rotate (yGens j s) s.tail)
      (rWordTail N (yGens j s) ((s.regular.filter (rSelect j)).map yOff)
        ((s.diagonal ++ (s.regular.filter (rSelect j)).map yDiag) ++
          s.regular.filter (fun x => !rSelect j x)))⟩

/-- **The paper's roster of `Prefix.run`.** -/
def yRun (N : ℕ) (mask : ℤ → Bool) (o : ℤ) (L : ℕ) : ℕ → RState L
  | 0 => rInitial mask o L
  | k + 1 => yAdvance N (k + 1) (yRun N mask o L k)

/-- `SB.pstep` on the paper's roster: the origin record of a new origin is the off part. -/
def yPstep (j : ℕ) (s : RState L) (ps : List (ROrig L)) : List (ROrig L) :=
  ps.map (fun p => { p with fam := p.fam.rotate (yGens j s) }) ++
    ((s.regular.filter (rSelect j)).map yOff).map fun x => ⟨j, x, RFam.integral (yGens j s) x⟩

/-- **The paper's roster of `SB.prun`.** -/
def yPrun (N : ℕ) (mask : ℤ → Bool) (o : ℤ) (L : ℕ) : ℕ → List (ROrig L)
  | 0 => rPinit mask o L
  | k + 1 => yPstep (k + 1) (yRun N mask o L k) (yPrun N mask o L k)

/-! ## The roster reads the mask on `Λ` only -/

theorem yRun_congr (N : ℕ) {mask mask' : ℤ → Bool} {o : ℤ}
    (h : ∀ i : Fin L, mask (o + i) = mask' (o + i)) (k : ℕ) :
    yRun N mask o L k = yRun N mask' o L k := by
  induction k with
  | zero => exact rInitial_congr h
  | succ k ih => simp only [yRun, ih]

theorem yPrun_congr (N : ℕ) {mask mask' : ℤ → Bool} {o : ℤ}
    (h : ∀ i : Fin L, mask (o + i) = mask' (o + i)) (k : ℕ) :
    yPrun N mask o L k = yPrun N mask' o L k := by
  induction k with
  | zero => exact rPinit_congr h
  | succ k ih => simp only [yPrun, ih, yRun_congr N h k]

/-! ## Every weight is nonnegative -/

/-- Every entry of the list has nonnegative weight. -/
def WNN (xs : List (RT L)) : Prop := ∀ x ∈ xs, 0 ≤ x.wt

theorem wnn_append {xs ys : List (RT L)} (hx : WNN xs) (hy : WNN ys) : WNN (xs ++ ys) := by
  intro z hz
  rcases List.mem_append.mp hz with h | h
  · exact hx z h
  · exact hy z h

theorem wnn_filter {xs : List (RT L)} (p : RT L → Bool) (hx : WNN xs) : WNN (xs.filter p) :=
  fun z hz => hx z (List.mem_filter.mp hz).1

theorem wnn_scale {xs : List (RT L)} {c : ℚ} (hc : 0 ≤ c) (hx : WNN xs) :
    WNN (xs.map (rScale c)) := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  exact mul_nonneg hc (hx y hy)

theorem dFlag_nonneg (x : RT L) : 0 ≤ dFlag x := by unfold dFlag; split_ifs <;> norm_num

theorem oFlag_nonneg (x : RT L) : 0 ≤ oFlag x := by unfold oFlag; split_ifs <;> norm_num

theorem wnn_diag {xs : List (RT L)} (hx : WNN xs) : WNN (xs.map yDiag) := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  exact mul_nonneg (dFlag_nonneg y) (hx y hy)

theorem wnn_off {xs : List (RT L)} (hx : WNN xs) : WNN (xs.map yOff) := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  exact mul_nonneg (oFlag_nonneg y) (hx y hy)

theorem wnn_children {g : RT L} {xs : List (RT L)} (hg : 0 ≤ g.wt) (hx : WNN xs) :
    WNN (rChildren g xs) := by
  intro z hz
  obtain ⟨y, hy, hz⟩ := List.mem_flatMap.mp hz
  split at hz
  · obtain rfl := List.mem_singleton.mp hz
    exact mul_nonneg (mul_nonneg zero_le_two hg) (hx y hy)
  · simp at hz

theorem wnn_layer {gs xs : List (RT L)} (hg : WNN gs) (hx : WNN xs) (p : ℕ) :
    WNN (rLayer gs xs p) := by
  induction p with
  | zero => exact hx
  | succ p ih =>
    intro z hz
    obtain ⟨g, hgm, hz⟩ := List.mem_flatMap.mp hz
    exact wnn_children (hg g hgm) ih z hz

theorem wnn_correction {gs off ord : List (RT L)} (hg : WNN gs) (ho : WNN off)
    (hr : WNN ord) (k : ℕ) : WNN (rCorrection gs off ord k) :=
  wnn_append (wnn_scale (by positivity) (wnn_layer hg ho _))
    (wnn_scale (by positivity) (wnn_layer hg hr _))

/-- Every word of a roster tail has nonnegative weight. -/
def TNN : RTail L → Prop
  | .zero => True
  | .series w => ∀ k, WNN (w k)
  | .rotate gs t => WNN gs ∧ TNN t
  | .add t u => TNN t ∧ TNN u

/-- The lists and the tail of a roster state have nonnegative weights. -/
def SNN (s : RState L) : Prop := WNN s.diagonal ∧ WNN s.regular ∧ TNN s.tail

theorem yRun_nonneg (N : ℕ) (mask : ℤ → Bool) (o : ℤ) (k : ℕ) : SNN (yRun N mask o L k) := by
  induction k with
  | zero =>
    refine ⟨fun x hx => by simp [yRun, rInitial] at hx, ?_, trivial⟩
    intro x hx
    rw [rLeaves_wt x (List.mem_filter.mp hx).1]
    norm_num
  | succ k ih =>
    obtain ⟨hd, hr, ht⟩ := ih
    have hc := wnn_filter (rSelect (k + 1)) hr
    have hn := wnn_filter (fun x => !rSelect (k + 1) x) hr
    have hds := wnn_append hd (wnn_diag hc)
    have hord := wnn_append hds hn
    have hg : WNN (yGens (k + 1) (yRun N mask o L k)) := wnn_off hc
    refine ⟨hds, wnn_append hn ?_, ⟨hg, ht⟩, fun m => wnn_correction hg (wnn_off hc) hord _⟩
    intro z hz
    obtain ⟨m, -, hz⟩ := List.mem_flatMap.mp hz
    exact wnn_correction hg (wnn_off hc) hord m z hz

/-- Every term of the family has nonnegative weight. -/
def FNN (F : RFam L) : Prop := ∀ i, 0 ≤ (F.term i).wt

theorem wnn_single {x : RT L} (hx : 0 ≤ x.wt) : WNN [x] := by
  intro z hz
  rw [List.mem_singleton] at hz
  rw [hz]; exact hx

theorem fnn_rotate {gs : List (RT L)} {F : RFam L} (hg : WNN gs) (hF : FNN F) :
    FNN (F.rotate gs) := by
  rintro ⟨i, m, j⟩
  have h := wnn_layer hg (wnn_single (hF i)) m _ (List.get_mem _ j)
  show 0 ≤ ((m.factorial : ℚ)⁻¹ * _)
  exact mul_nonneg (by positivity) h

theorem fnn_integral {gs : List (RT L)} {x : RT L} (hg : WNN gs) (hx : 0 ≤ x.wt) :
    FNN (RFam.integral gs x) := by
  rintro ⟨m, j⟩
  have h := wnn_layer hg (wnn_single hx) m _ (List.get_mem _ j)
  show 0 ≤ ((((m + 1).factorial : ℕ) : ℚ)⁻¹ * _)
  exact mul_nonneg (by positivity) h

theorem rTailFam_nonneg {t : RTail L} (ht : TNN t) : FNN (rTailFam t) := by
  induction t with
  | zero => exact fun e => e.elim
  | series w => exact fun x => ht x.1 _ (List.get_mem _ _)
  | rotate gs t ih => exact fnn_rotate ht.1 (ih ht.2)
  | add t u iht ihu =>
    rintro (i | i)
    · exact iht ht.1 i
    · exact ihu ht.2 i

theorem yPrun_nonneg (N : ℕ) (mask : ℤ → Bool) (o : ℤ) (k : ℕ) :
    ∀ p ∈ yPrun N mask o L k, 0 ≤ p.seed.wt ∧ FNN p.fam := by
  induction k with
  | zero =>
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    have h1 : 0 ≤ x.wt := by rw [rLeaves_wt x (List.mem_filter.mp hx).1]; norm_num
    refine ⟨h1, ?_⟩
    rintro ⟨i, hi⟩
    have : i = 0 := by simpa [RFam.ofList] using hi
    subst this
    exact h1
  | succ k ih =>
    intro p hp
    have hr := (yRun_nonneg N mask o k (L := L)).2.1
    have hg : WNN (yGens (k + 1) (yRun N mask o L k)) := wnn_off (wnn_filter _ hr)
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp h
      exact ⟨(ih p0 hp0).1, fnn_rotate hg (ih p0 hp0).2⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      have h1 := wnn_off (wnn_filter _ hr) x hx
      exact ⟨h1, fnn_integral hg h1⟩

/-! ## A dead origin has a dead family -/

/-- Every term of the family has weight zero. -/
def FDead (F : RFam L) : Prop := ∀ i, (F.term i).wt = 0

theorem layer_dead {gs : List (RT L)} {x : RT L} (hx : x.wt = 0) (m : ℕ) :
    ∀ z ∈ rLayer gs [x] m, z.wt = 0 := by
  induction m with
  | zero =>
    intro z hz
    rw [show rLayer gs [x] 0 = [x] from rfl, List.mem_singleton] at hz
    rw [hz]; exact hx
  | succ m ih =>
    intro z hz
    obtain ⟨g, -, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨y, hy, hz⟩ := List.mem_flatMap.mp hz
    split at hz
    · obtain rfl := List.mem_singleton.mp hz
      show 2 * g.wt * y.wt = 0
      rw [ih y hy, mul_zero]
    · simp at hz

theorem fdead_rotate {gs : List (RT L)} {F : RFam L} (hF : FDead F) : FDead (F.rotate gs) := by
  rintro ⟨i, m, j⟩
  show (m.factorial : ℚ)⁻¹ * _ = 0
  rw [layer_dead (hF i) m _ (List.get_mem _ j), mul_zero]

theorem fdead_integral {gs : List (RT L)} {x : RT L} (hx : x.wt = 0) :
    FDead (RFam.integral gs x) := by
  rintro ⟨m, j⟩
  show (((m + 1).factorial : ℕ) : ℚ)⁻¹ * _ = 0
  rw [layer_dead hx m _ (List.get_mem _ j), mul_zero]

/-- **An origin whose record is dead (weight `0`) has only dead descendants.** -/
theorem yPrun_dead (N : ℕ) (mask : ℤ → Bool) (o : ℤ) (k : ℕ) :
    ∀ p ∈ yPrun N mask o L k, p.seed.wt = 0 → FDead p.fam := by
  induction k with
  | zero =>
    intro p hp hz
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    rintro ⟨i, hi⟩
    have : i = 0 := by simpa [RFam.ofList] using hi
    subst this
    exact hz
  | succ k ih =>
    intro p hp hz
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp h
      exact fdead_rotate (ih p0 hp0 hz)
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
      exact fdead_integral hz

end I1YRoster
