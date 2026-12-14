import imbrie.SHDefs

/-! # SH · the start: `HardInv` at `SB.start` (every regular prefix record carries a hard site)

`Prefix.Term` records no generator list, but it records its **visit**, and the visit of a bracket
is the hull of the visits of its two factors (`Prefix.bracket`). Every other constructor of the
prefix keeps the visit. So "carries a hard site" (`HardT`: the visit contains a site `y` of `Λ`
with `mask (o + y)`) passes from the innermost seed, and from every generator, to the word.

* `runHard`: along `Prefix.run`, every regular record, every diagonal record and every word of
  the tail carries a hard site (`Prefix.initial` keeps only the hard leaves as regular records).
* `prun_famHard`: in every pending family of the prefix, every member of degree `≥ 2` carries a
  hard site (a soft letter's family: the letter itself has degree 1, every other member has a
  bracket with a generator; a residual's family: the residual is regular).
* `hardInv_start`: `HardInv n.τ0 ω o (SB.start P n ω o L par plus)`, no hypothesis. -/

noncomputable section
open scoped Classical

namespace PX.SH

open MBL ImbrieModel
open ImbrieModel.Prefix (Term Regular Generator)
open Birth.Geometry (Ival)

variable {mask : ℤ → Bool} {o : ℤ} {L : ℕ}

/-! ## Constructors and visits -/

theorem HardT.of_le {b b' : Bool} {x : Term L b} {y : Term L b'} (h : HardT mask o x)
    (hle : x.visit ≤ y.visit) : HardT mask o y := by
  obtain ⟨z, ⟨h1, h2⟩, hm⟩ := h
  rw [Ival.le_def] at hle
  exact ⟨z, ⟨hle.1.trans h1, h2.trans hle.2⟩, hm⟩

theorem hardT_scale {c : ℝ} {x : Regular L} : HardT mask o (Prefix.scale c x) ↔ HardT mask o x :=
  Iff.rfl

theorem hardT_offPart {x : Regular L} : HardT mask o (Prefix.offPart x) ↔ HardT mask o x := Iff.rfl

theorem hardT_residual {χ : Birth.Stage.Cutoff} {n : Birth.Stage.Numerics} {ω : Disorder}
    {o' : ℤ} {x : Regular L} : HardT mask o (Prefix.residual χ n ω o' x) ↔ HardT mask o x := Iff.rfl

theorem HardT.bracket_left {g : Generator L} {x : Regular L} (h : HardT mask o g) :
    HardT mask o (Prefix.bracket g x) := h.of_le (Ival.left_le_hull _ _)

theorem HardT.bracket_right {g : Generator L} {x : Regular L} (h : HardT mask o x) :
    HardT mask o (Prefix.bracket g x) := h.of_le (Ival.right_le_hull _ _)

/-! ## Words -/

theorem mem_children {g : Generator L} {xs : List (Regular L)} {y : Regular L}
    (h : y ∈ Prefix.children g xs) : ∃ x ∈ xs, y = Prefix.bracket g x := by
  obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 h
  split at hy
  · exact ⟨x, hx, List.mem_singleton.1 hy⟩
  · simp at hy

theorem mem_layer_succ {gs : List (Generator L)} {xs : List (Regular L)} {p : ℕ}
    {y : Regular L} (h : y ∈ Prefix.layer gs xs (p + 1)) :
    ∃ g ∈ gs, ∃ z ∈ Prefix.layer gs xs p, y = Prefix.bracket g z := by
  obtain ⟨g, hg, hy⟩ := List.mem_flatMap.1 h
  obtain ⟨z, hz, rfl⟩ := mem_children hy
  exact ⟨g, hg, z, hz, rfl⟩

/-- A word of a seed with a hard site carries it (the seed is innermost). -/
theorem layer_hard {gs : List (Generator L)} {xs : List (Regular L)}
    (hx : ∀ x ∈ xs, HardT mask o x) : ∀ p, ∀ y ∈ Prefix.layer gs xs p, HardT mask o y := by
  intro p
  induction p with
  | zero => exact hx
  | succ p ih =>
    intro y hy
    obtain ⟨g, -, z, hz, rfl⟩ := mem_layer_succ hy
    exact (ih z hz).bracket_right

/-- A word of length `≥ 1` with hard generators carries a hard site (the outermost generator). -/
theorem layer_hard_gen {gs : List (Generator L)} {xs : List (Regular L)}
    (hg : ∀ g ∈ gs, HardT mask o g) (p : ℕ) :
    ∀ y ∈ Prefix.layer gs xs (p + 1), HardT mask o y := by
  intro y hy
  obtain ⟨g, hgm, z, -, rfl⟩ := mem_layer_succ hy
  exact (hg g hgm).bracket_left

theorem correction_hard {gs : List (Generator L)} {off ord : List (Regular L)}
    (hoff : ∀ x ∈ off, HardT mask o x) (hord : ∀ x ∈ ord, HardT mask o x) (k : ℕ) :
    ∀ y ∈ Prefix.correction gs off ord k, HardT mask o y := by
  intro y hy
  rcases List.mem_append.1 hy with h | h
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
    exact layer_hard hoff _ z hz
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
    exact layer_hard hord _ z hz

/-! ## The prefix run -/

section Run
variable (χ : Birth.Stage.Cutoff) (n : Birth.Stage.Numerics) (ω : Disorder) {N : ℕ}

theorem generators_hard {j : ℕ} {s : Prefix.State L N} (hs : RunHard mask o s) :
    ∀ g ∈ Prefix.generators χ n ω o j s, HardT mask o g := by
  intro g hg
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hg
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
  exact hs.regular z (List.mem_filter.1 hz).1

theorem runHard_initial (γ : ℝ) :
    RunHard mask o (Prefix.initial N mask γ ω o L) := by
  refine ⟨?_, by simp [Prefix.initial], trivial⟩
  intro x hx
  obtain ⟨hl, hm⟩ := List.mem_filter.1 hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
  refine ⟨i, ⟨le_rfl, ?_⟩, hm⟩
  simp [Prefix.leaf, Ival.point, Ival.hi]

theorem runHard_advance (j : ℕ) {s : Prefix.State L N} (hs : RunHard mask o s) :
    RunHard mask o (Prefix.advance χ n ω o j s) := by
  have hchosen : ∀ x ∈ s.regular.filter (Prefix.select j), HardT mask o x :=
    fun x hx => hs.regular x (List.mem_filter.1 hx).1
  have hcarry : ∀ x ∈ s.regular.filter (fun x => !Prefix.select j x), HardT mask o x :=
    fun x hx => hs.regular x (List.mem_filter.1 hx).1
  have hoff : ∀ x ∈ (s.regular.filter (Prefix.select j)).map Prefix.offPart, HardT mask o x := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    exact hchosen z hz
  have hds : ∀ x ∈ s.diagonal ++ (s.regular.filter (Prefix.select j)).map Prefix.diagonalPart,
      HardT mask o x := by
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact hs.diagonal x h
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
      exact hchosen z hz
  have hord : ∀ x ∈ (s.diagonal ++ (s.regular.filter (Prefix.select j)).map Prefix.diagonalPart) ++
      s.regular.filter (fun x => !Prefix.select j x), HardT mask o x := by
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact hds x h
    · exact hcarry x h
  refine ⟨?_, hds, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact hcarry x h
    · obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 h
      exact correction_hard hoff hord k x hk
  · exact hs.tail
  · intro k x hx
    exact correction_hard hoff hord _ x hx

theorem runHard_run (γ : ℝ) (k : ℕ) :
    RunHard mask o (Prefix.run χ n N mask γ ω o L k) := by
  induction k with
  | zero => exact runHard_initial ω γ
  | succ k ih => exact runHard_advance χ n ω (k + 1) ih

end Run

/-! ## Families of sectors -/

theorem tailFam_hard {N : ℕ} :
    ∀ (t : Prefix.Tail L N), TailHard mask o t → ∀ i, HardT mask o ((SB.tailFam t).term i)
  | .zero, _, i => i.elim
  | .series words _ _, h, ⟨k, i⟩ => h k _ (List.get_mem _ _)
  | .rotate gs t, h, ⟨i, m, k⟩ =>
      hardT_scale.2 (layer_hard (fun x hx => by
        rw [List.mem_singleton.1 hx]; exact tailFam_hard t h i) m _ (List.get_mem _ _))
  | .add t u, h, .inl i => tailFam_hard t h.1 i
  | .add t u, h, .inr i => tailFam_hard u h.2 i

theorem ordFam_hard (P : Params) (n : Birth.Stage.Numerics) (ω : Disorder) (o : ℤ) (L : ℕ)
    (i : (SB.ordFam P n ω o L).idx) :
    HardT (SB.mask n ω) o ((SB.ordFam P n ω o L).term i) := by
  have hr := runHard_run (mask := SB.mask n ω) (o := o) (L := L) (N := SB.K P) P.χ n ω P.γ (SB.K P)
  rcases i with i | i
  · exact hr.regular _ (List.get_mem _ _)
  · exact tailFam_hard _ hr.tail i

/-! ## The pending families -/

section Pend
variable (χ : Birth.Stage.Cutoff) (n : Birth.Stage.Numerics) (ω : Disorder) {N : ℕ}

theorem famHard_rotate {gs : List (Generator L)} (hg : ∀ g ∈ gs, HardT mask o g)
    {p : SB.POrig L} (hp : FamHard mask o p) :
    FamHard mask o { p with fam := p.fam.rotate gs } := by
  rintro ⟨i, m, k⟩ hd
  rcases m with _ | m
  · -- `m = 0`: the member itself
    obtain ⟨k, hk⟩ := k
    have hk0 : k = 0 := by simpa [Prefix.layer] using hk
    subst hk0
    exact hardT_scale.2 (hp i hd)
  · exact hardT_scale.2 (layer_hard_gen hg m _ (List.get_mem _ _))

theorem famHard_integral {gs : List (Generator L)} {x : Regular L} (hx : HardT mask o x) (j : ℕ) :
    FamHard mask o ⟨j, x, SB.SFam.integral gs x⟩ := by
  rintro ⟨m, k⟩ -
  exact hardT_scale.2
    (layer_hard (fun y hy => by rw [List.mem_singleton.1 hy]; exact hx) m _ (List.get_mem _ _))

theorem famHard_pinit (γ : ℝ) : ∀ p ∈ SB.pinit mask γ ω o L, FamHard mask o p := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_filter.1 hx).1
  intro k hd
  exfalso
  have e : (SB.SFam.ofList [Prefix.leaf γ ω o i]).term k = Prefix.leaf γ ω o i := by
    rcases k with ⟨k, hk⟩
    have : k = 0 := by simpa using hk
    subst this; rfl
  rw [e] at hd
  simp [Prefix.leaf] at hd

theorem famHard_pstep (j : ℕ) {s : Prefix.State L N} (hs : RunHard mask o s)
    {ps : List (SB.POrig L)} (hps : ∀ p ∈ ps, FamHard mask o p) :
    ∀ p ∈ SB.pstep χ n ω o j s ps, FamHard mask o p := by
  intro p hp
  rcases List.mem_append.1 hp with h | h
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
    exact famHard_rotate (generators_hard χ n ω hs) (hps q hq)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact famHard_integral (hardT_residual.2 (hardT_offPart.2 (hs.regular y (List.mem_filter.1 hy).1))) j

theorem prun_famHard (γ : ℝ) (k : ℕ) :
    ∀ p ∈ SB.prun χ n N mask γ ω o L k, FamHard mask o p := by
  induction k with
  | zero => exact famHard_pinit ω γ
  | succ k ih => exact famHard_pstep χ n ω (k + 1) (runHard_run χ n ω γ k) ih

end Pend

/-! ## The start state -/

/-- A site of the visit of a term lies in its booking `I^{±1} ∩ Λ`. -/
theorem mem_buf_of_mem {I : Ival} {y : Fin L} (h : I.Mem (y.val : ℤ)) : y ∈ SB.buf (L := L) I := by
  unfold SB.buf Prefix.InBuffer
  obtain ⟨h1, h2⟩ := h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> omega

theorem hardIn_buf {τ0 : ℝ} {ω : Disorder} {o : ℤ} {b : Bool} {x : Term L b}
    (h : HardT (Birth.Stage.hardMask τ0 ω) o x) :
    HardIn τ0 ω o ((Partition.single L).phys (SB.buf x.visit)) := by
  obtain ⟨y, hy, hm⟩ := h
  rw [phys_single]
  exact ⟨y, mem_buf_of_mem hy,
    (by simpa [Birth.Stage.hardMask] using hm : τ0 ≤ |transverse ω (o + (y.val : ℤ))|)⟩

/-- **`HardInv` at the start of the rule's run** (the prefix's output, `SB.start`): no hypothesis
(no `SB.Hyp`, no unit box). -/
theorem hardInv_start (P : Params) (n : Birth.Stage.Numerics) (ω : Disorder) (o : ℤ) (L : ℕ)
    (par : PP.RegParams) (plus : Config L) :
    HardInv n.τ0 ω o (SB.start P n ω o L par plus) := by
  refine ⟨?_, ?_⟩
  · intro i
    exact hardIn_buf (ordFam_hard P n ω o L i.1)
  · intro q hq
    have hf := prun_famHard (mask := SB.mask n ω) (o := o) (L := L) (N := SB.K P) P.χ n ω P.γ
      (SB.K P) _ (List.get_mem _ q.1)
    exact hardIn_buf (hf q.2.1 hq)

end PX.SH
