import imbrie.I1UBirth
import imbrie.I1UGate
import imbrie.I1FTens

/-!
# I1H5Core: the frame as an ordered product of rotations, and T4's (H5) from it (worker T9)

Source: `imbrie/I1U_log.md` §2.3 (the paper argument for (H5): "the Lean frame is `T_{B_k} ⋯ T_{B_1}`,
each `T` controlled by all of `B_iᶜ`; at a birth of an ADMISSIBLE history every earlier core is inside
`B` (type 1), inside `S ∖ B` (type 2) or off `S` (type 3) ((b3), (b4)); a type-2 rotation that touches
the controls of a type-1 rotation is OLDER than it, so the product reorders as `W₁ W₂ W₃`"), T4's
`I1UGate.CtxSplit`, T5's register clauses `I1TStep.ClockH` ((A0) `B ⊆ S`, (G1) disjoint guards of one
clock, (G2) `absorb`, (A2′)+(G1) `gsub`, (K3)), IS (G2)–(G3) (`i1_structure.md` 4.1). Log:
`imbrie/I1H5_log.md`.

Everything here is on operators (`Op L`) and registers (`PP.Reg`); the Lean state enters in
`I1H5Frame` through `FrameInv X R := FrameInvOp X.S R`.

* `prod_map_filter` (a stable partition of a product: factors with a property move to the left past
  every earlier factor without it that they commute with).
* **`ctxSplit_of_classes`** (H-2, abstract): a product of unitaries `U_f`, each on a set `S_f`,
  commuting with `Z_i` on `S_f ∖ B_f` (`B_f ≠ ∅`, `B_f ⊆ S_f`), ordered so that of two factors with
  meeting `S`'s the left one's `S` contains the right one's, splits as `W₁ W₂ W₃` (`CtxSplit`) at every
  `(B, S)` such that each factor is of type 1 (`S_f ⊆ S`, `B_f ⊆ B`), type 2 (`S_f ⊆ S ∖ B`) or type 3
  (`S_f ∩ S = ∅`).
* `Fac` (a factor with the core `B` and the guard `S` of its birth), `FacOK`, `Placed` (inside a current
  core, or a single site), `Ordered`, **`FrameInvOp V R`** (H-1, the invariant, operator form).
* **`ctxSplit_of_frameInvOp`** (H-2): `FrameInvOp V R` and the register clauses (A0), (G2), (A2′)+(G1)
  of a birth `(B, S)` give `CtxSplit V (B ∩ Λ) (S ∩ Λ)`.
* `cov_commitOne`, **`cov_commitBs`**: the commits of one clock keep "inside a current core" and put
  each new `(B, S)` inside a current core (under (A0), (G1), (A2′)+(G1), (K3)).
* `ListOK R l` (placed and ordered), **`listOK_step`** and **`frameInvOp_step`** (H-1, the step,
  operator form): `FrameInvOp V F` and new factors, one per birth of the clock (with that birth's `B`,
  `S`, pairwise disjoint guards), give `FrameInvOp ((new factors).prod * V) (commitBs c F bs)`;
  `frameInvOp_one` (the start without gate).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1H5Core

open MBL I1FTens I1UGate PX.RS

variable {L : ℕ}

/-! ## A stable partition of a product -/

/-- **Stable partition of a product**: if every factor without `p` commutes with every later factor
with `p`, the product is (the factors with `p`, in order) times (the others, in order). -/
theorem prod_map_filter {α M : Type*} [Monoid M] (U : α → M) (p : α → Bool) :
    ∀ l : List α, l.Pairwise (fun a b => p a = false → p b = true → Commute (U a) (U b)) →
      (l.map U).prod = ((l.filter p).map U).prod * ((l.filter (fun a => !p a)).map U).prod
  | [], _ => by simp
  | a :: t, h => by
    rw [List.pairwise_cons] at h
    have ih := prod_map_filter U p t h.2
    by_cases hp : p a = true
    · have e1 : (a :: t).filter p = a :: t.filter p := List.filter_cons_of_pos hp
      have e2 : (a :: t).filter (fun a => !p a) = t.filter (fun a => !p a) :=
        List.filter_cons_of_neg (by simp [hp])
      rw [e1, e2, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih, mul_assoc]
    · have hp' : p a = false := by simpa using hp
      have hc : Commute (U a) ((t.filter p).map U).prod := by
        refine Commute.list_prod_right _ _ fun x hx => ?_
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        have hb' := List.mem_filter.1 hb
        exact h.1 b hb'.1 hp' hb'.2
      have e1 : (a :: t).filter p = t.filter p := List.filter_cons_of_neg hp
      have e2 : (a :: t).filter (fun a => !p a) = a :: t.filter (fun a => !p a) :=
        List.filter_cons_of_pos (by simp [hp'])
      rw [e1, e2, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih]
      calc U a * (((t.filter p).map U).prod * ((t.filter (fun a => !p a)).map U).prod)
          = (U a * ((t.filter p).map U).prod) * ((t.filter (fun a => !p a)).map U).prod :=
            (mul_assoc _ _ _).symm
        _ = (((t.filter p).map U).prod * U a) * ((t.filter (fun a => !p a)).map U).prod := by
            rw [hc.eq]
        _ = ((t.filter p).map U).prod * (U a * ((t.filter (fun a => !p a)).map U).prod) :=
            mul_assoc _ _ _

/-! ## Unitaries and supports of products -/

theorem isU_mul {A B : Op L} (hA : IsU A) (hB : IsU B) : IsU (A * B) := by
  refine ⟨?_, ?_⟩
  · calc star (A * B) * (A * B) = star B * (star A * A) * B := by
          rw [star_mul]; simp only [mul_assoc]
      _ = 1 := by rw [hA.1, mul_one, hB.1]
  · calc A * B * star (A * B) = A * (B * star B) * star A := by
          rw [star_mul]; simp only [mul_assoc]
      _ = 1 := by rw [hB.2, mul_one, hA.2]

theorem isU_list_prod : ∀ l : List (Op L), (∀ A ∈ l, IsU A) → IsU l.prod
  | [], _ => isU_one
  | A :: l, h => by
    rw [List.prod_cons]
    exact isU_mul (h A List.mem_cons_self)
      (isU_list_prod l fun B hB => h B (List.mem_cons_of_mem _ hB))

theorem loc_list_prod {X : Finset (Fin L)} : ∀ l : List (Op L), (∀ A ∈ l, Loc X A) → Loc X l.prod
  | [], _ => loc_one X
  | A :: l, h => by
    rw [List.prod_cons]
    exact (h A List.mem_cons_self).mul
      (loc_list_prod l fun B hB => h B (List.mem_cons_of_mem _ hB))

/-- An operator supported on `X` commutes with `Z_i` off `X`. -/
theorem commute_Zs_of_loc {X : Finset (Fin L)} {A : Op L} (h : Loc X A) {i : Fin L} (hi : i ∉ X) :
    Commute A (Zs i) := (h i hi (pauli 2)).symm

/-! ## (H5) for an ordered product of typed factors (H-2, abstract) -/

/-- The factor lies in `S` (types 1 and 2). -/
def inS {α : Type*} (sS : α → Finset (Fin L)) (S : Finset (Fin L)) (f : α) : Bool := decide (sS f ⊆ S)

/-- The factor's core lies in `B` (type 1, among the factors in `S`). -/
def inB {α : Type*} (sB : α → Finset (Fin L)) (B : Finset (Fin L)) (f : α) : Bool := decide (sB f ⊆ B)

/-- **(H5) for an ordered product of typed factors.** Each factor `U f` is unitary, supported on
`sS f`, commutes with `Z_i` for `i ∈ sS f ∖ sB f`, has `∅ ≠ sB f ⊆ sS f`; of two factors whose `sS`
meet, the left one's `sS` contains the right one's. If every factor is of type 1 (`sS f ⊆ S`,
`sB f ⊆ B`), 2 (`sS f ⊆ S ∖ B`) or 3 (`sS f` off `S`), the product splits as `CtxSplit` requires:
`W₁` = the type-1 factors, `W₂` = the type-2 factors, `W₃` = the type-3 factors, each in order. -/
theorem ctxSplit_of_classes {α : Type*} (U : α → Op L) (sB sS : α → Finset (Fin L)) (l : List α)
    (hU : ∀ f ∈ l, IsU (U f)) (hL : ∀ f ∈ l, Loc (sS f) (U f))
    (hZ : ∀ f ∈ l, ∀ i ∈ sS f \ sB f, Commute (U f) (Zs i))
    (hne : ∀ f ∈ l, (sB f).Nonempty) (hBS : ∀ f ∈ l, sB f ⊆ sS f)
    (hord : l.Pairwise (fun f g => ¬ Disjoint (sS f) (sS g) → sS g ⊆ sS f))
    {B S : Finset (Fin L)}
    (hcl : ∀ f ∈ l, (sS f ⊆ S ∧ sB f ⊆ B) ∨ sS f ⊆ S \ B ∨ Disjoint (sS f) S) :
    CtxSplit ((l.map U).prod) B S := by
  -- the type-3 factors are off `S`
  have hout : ∀ f ∈ l, inS sS S f = false → Disjoint (sS f) S := by
    intro f hf hpf
    have hn : ¬ sS f ⊆ S := of_decide_eq_false hpf
    rcases hcl f hf with h | h | h
    · exact absurd h.1 hn
    · exact absurd (h.trans Finset.sdiff_subset) hn
    · exact h
  -- a factor in `S` whose core is not in `B` is of type 2
  have hmid : ∀ f ∈ l, inS sS S f = true → inB sB B f = false → sS f ⊆ S \ B := by
    intro f hf hpf hqf
    have hS' : sS f ⊆ S := of_decide_eq_true hpf
    have hn : ¬ sB f ⊆ B := of_decide_eq_false hqf
    rcases hcl f hf with h | h | h
    · exact absurd h.2 hn
    · exact h
    · exfalso
      obtain ⟨x, hx⟩ := hne f hf
      exact Finset.disjoint_left.1 h (hBS f hf hx) (hS' (hBS f hf hx))
  -- step A: the factors off `S` to the right
  have eA := prod_map_filter U (inS sS S) l (hord.imp_of_mem fun {a b} ha hb _ hpa hpb =>
    (hL a ha).commute (hL b hb) (Disjoint.mono_right (of_decide_eq_true hpb) (hout a ha hpa)))
  have hmem' : ∀ f ∈ l.filter (inS sS S), f ∈ l ∧ inS sS S f = true := fun f hf => List.mem_filter.1 hf
  have hord' : (l.filter (inS sS S)).Pairwise (fun f g => ¬ Disjoint (sS f) (sS g) → sS g ⊆ sS f) :=
    hord.sublist List.filter_sublist
  -- step B: among the factors in `S`, those with core in `B` to the left
  have eB := prod_map_filter U (inB sB B) (l.filter (inS sS S)) (hord'.imp_of_mem
    fun {a b} ha hb hab hqa hqb => by
      obtain ⟨ha1, hpa⟩ := hmem' a ha
      obtain ⟨hb1, -⟩ := hmem' b hb
      by_cases hd : Disjoint (sS a) (sS b)
      · exact (hL a ha1).commute (hL b hb1) hd
      · exfalso
        have h2 := hmid a ha1 hpa hqa
        have hBb : sB b ⊆ B := of_decide_eq_true hqb
        obtain ⟨x, hx⟩ := hne b hb1
        have hxS := h2 (hab hd (hBS b hb1 hx))
        exact (Finset.mem_sdiff.1 hxS).2 (hBb hx))
  refine ⟨(((l.filter (inS sS S)).filter (inB sB B)).map U).prod,
    (((l.filter (inS sS S)).filter (fun a => !inB sB B a)).map U).prod,
    ((l.filter (fun a => !inS sS S a)).map U).prod, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eA, eB]
  · refine isU_list_prod _ fun A hA => ?_
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hA
    exact hU f (hmem' f (List.mem_filter.1 hf).1).1
  · refine loc_list_prod _ fun A hA => ?_
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hA
    obtain ⟨h1, h2⟩ := hmem' f (List.mem_filter.1 hf).1
    exact (hL f h1).mono (of_decide_eq_true h2)
  · intro i hi
    refine Commute.list_prod_left _ _ fun A hA => ?_
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hA
    obtain ⟨hf1, hqf⟩ := List.mem_filter.1 hf
    obtain ⟨h1, -⟩ := hmem' f hf1
    have hBf : sB f ⊆ B := of_decide_eq_true hqf
    by_cases his : i ∈ sS f
    · exact hZ f h1 i (Finset.mem_sdiff.2 ⟨his, fun hib => (Finset.mem_sdiff.1 hi).2 (hBf hib)⟩)
    · exact commute_Zs_of_loc (hL f h1) his
  · refine isU_list_prod _ fun A hA => ?_
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hA
    exact hU f (hmem' f (List.mem_filter.1 hf).1).1
  · refine loc_list_prod _ fun A hA => ?_
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hA
    obtain ⟨hf1, hqf⟩ := List.mem_filter.1 hf
    obtain ⟨h1, h2⟩ := hmem' f hf1
    exact (hL f h1).mono (hmid f h1 h2 (by simpa using hqf))
  · refine isU_list_prod _ fun A hA => ?_
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hA
    exact hU f (List.mem_filter.1 hf).1
  · refine loc_list_prod _ fun A hA => ?_
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hA
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hf
    have hd := hout f h1 (by simpa using h2)
    exact (hL f h1).mono fun x hx => Finset.mem_compl.2 (Finset.disjoint_left.1 hd hx)

/-! ## Factors, the invariant (H-1, operator form) -/

/-- A factor of the frame: an operator with the core `B` and the guard `S` of the birth that made it
(integer intervals; their sites in `Λ` are `clip`). -/
structure Fac (L : ℕ) where
  U : Op L
  B : PP.Iv
  S : PP.Iv

/-- **What a rotation of a birth is** (T3's (F-a) at the birth, the block form of `T_B`): unitary,
supported on the guard, commuting with `Z_i` on `S ∖ B` (controlled off `B`), with a core meeting `Λ`
inside the guard. -/
structure FacOK (f : Fac L) : Prop where
  U : IsU f.U
  loc : Loc (clip L f.S) f.U
  ctl : ∀ i ∈ clip L f.S \ clip L f.B, Commute f.U (Zs i)
  ne : (clip L f.B).Nonempty
  BS : f.B.Sub f.S

/-- `(B, S)` lies in a current core of `R`: `B` in its quantum interval, `S` in its frozen guard. -/
def Cov (R : PP.Reg) (B S : PP.Iv) : Prop := ∃ P ∈ R.cores, B.Sub P.iv ∧ S.Sub P.guard

/-- **Where a factor sits**: inside a current core (the rotation of that core's birth or of a birth it
absorbed), or on a single site (a gate of the start, whose cells are single sites). -/
def Placed (R : PP.Reg) (f : Fac L) : Prop := Cov R f.B f.S ∨ (f.B = f.S ∧ f.S.lo = f.S.hi)

/-- **The order of the factors** (the nesting of the guards): of two factors whose guards meet in
`Λ`, the left (younger) one's guard contains the right (older) one's. -/
def Ordered (l : List (Fac L)) : Prop :=
  l.Pairwise (fun f g => ¬ Disjoint (clip L f.S) (clip L g.S) → clip L g.S ⊆ clip L f.S)

/-- **The invariant (H-1), operator form**: `V` is an ordered product of rotations, each a unitary on
its birth's guard, controlled off its birth's core, sitting inside a current core of `R` (or on a single
site of the start), in an order compatible with the nesting of the guards. -/
def FrameInvOp (V : Op L) (R : PP.Reg) : Prop :=
  ∃ l : List (Fac L), V = (l.map Fac.U).prod ∧ (∀ f ∈ l, FacOK f ∧ Placed R f) ∧ Ordered l

/-- The start without gate. -/
theorem frameInvOp_one (R : PP.Reg) : FrameInvOp (1 : Op L) R :=
  ⟨[], by simp, fun _ hf => absurd hf List.not_mem_nil, List.Pairwise.nil⟩

/-! ## Intervals -/

theorem sub_refl (I : PP.Iv) : I.Sub I := ⟨le_rfl, le_rfl⟩

theorem sub_trans {I J K : PP.Iv} (h1 : I.Sub J) (h2 : J.Sub K) : I.Sub K :=
  ⟨le_trans h2.1 h1.1, le_trans h1.2 h2.2⟩

theorem meets_symm {I J : PP.Iv} (h : I.Meets J) : J.Meets I := ⟨h.2, h.1⟩

/-- Two intervals containing a common interval meet. -/
theorem meets_of_sub_sub {I J K : PP.Iv} (h1 : I.Sub J) (h2 : I.Sub K) : J.Meets K := by
  obtain ⟨a, b⟩ := h1
  obtain ⟨c, d⟩ := h2
  have := I.le
  exact ⟨by omega, by omega⟩

/-- An interval with one point has at most one site in `Λ`. -/
theorem clip_pt_eq {I : PP.Iv} (h : I.lo = I.hi) {x y : Fin L} (hx : x ∈ clip L I)
    (hy : y ∈ clip L I) : x = y := by
  rw [mem_clip] at hx hy
  apply Fin.ext
  have : (x.val : ℤ) = y.val := by omega
  exact_mod_cast this

/-! ## (H5) from the invariant (H-2) -/

/-- **The three types of a factor at a birth `(B, S)`**: from (A0), (G2) and (A2′)+(G1) of the birth,
a factor inside a current core whose guard meets `B` is of type 1 (that core is absorbed: `K ⊆ B`,
its guard in `S`); one whose core's guard meets `S` but not `B` is of type 2 (that guard lies in
`S ∖ B`: a nested core); the others are off `S`. A single-site factor is typed by its site. -/
theorem classify {R : PP.Reg} {f : Fac L} (hf : FacOK f) (hp : Placed R f) {B S : PP.Iv}
    (hBS : B.Sub S) (habs : ∀ P ∈ R.cores, P.guard.Meets B → P.iv.Sub B)
    (hgs : ∀ P ∈ R.cores, P.guard.Meets S → P.guard.Sub S) :
    (clip L f.S ⊆ clip L S ∧ clip L f.B ⊆ clip L B) ∨ clip L f.S ⊆ clip L S \ clip L B ∨
      Disjoint (clip L f.S) (clip L S) := by
  rcases hp with ⟨P, hP, hB, hS⟩ | ⟨hBS', hpt⟩
  · by_cases hmB : P.guard.Meets B
    · have hmS : P.guard.Meets S := I1UBirth.meets_mono hmB hBS
      exact Or.inl ⟨clip_mono (sub_trans hS (hgs P hP hmS)), clip_mono (sub_trans hB (habs P hP hmB))⟩
    · by_cases hmS : P.guard.Meets S
      · refine Or.inr (Or.inl fun x hx => Finset.mem_sdiff.2
          ⟨clip_mono (sub_trans hS (hgs P hP hmS)) hx, fun hxB => ?_⟩)
        exact Finset.disjoint_left.1 (I1UBirth.disjoint_clip (L := L) hmB) (clip_mono hS hx) hxB
      · exact Or.inr (Or.inr (Finset.disjoint_of_subset_left (clip_mono hS)
          (I1UBirth.disjoint_clip hmS)))
  · obtain ⟨x, hx⟩ := hf.ne
    have hxS : x ∈ clip L f.S := by rw [← hBS']; exact hx
    have huniq : ∀ y ∈ clip L f.S, y = x := fun y hy => clip_pt_eq hpt hy hxS
    by_cases hxB : x ∈ clip L B
    · refine Or.inl ⟨fun y hy => ?_, fun y hy => ?_⟩
      · rw [huniq y hy]
        exact clip_mono hBS hxB
      · rw [huniq y (by rw [← hBS']; exact hy)]
        exact hxB
    · by_cases hxS' : x ∈ clip L S
      · exact Or.inr (Or.inl fun y hy => by rw [huniq y hy]; exact Finset.mem_sdiff.2 ⟨hxS', hxB⟩)
      · exact Or.inr (Or.inr (Finset.disjoint_left.2 fun y hy hyS => hxS' (huniq y hy ▸ hyS)))

/-- **(H5) from the invariant (H-2, operator form).** If `V` is an ordered product of rotations
(`FrameInvOp V R`) and the birth `(B, S)` satisfies (A0) `B ⊆ S`, (G2) (a current core whose guard
meets `B` lies in `B`) and (A2′)+(G1) (a current guard meeting `S` lies in `S`) with respect to the
register `R`, then `V` splits as `W₁ W₂ W₃` at `(B ∩ Λ, S ∩ Λ)`. -/
theorem ctxSplit_of_frameInvOp {V : Op L} {R : PP.Reg} (h : FrameInvOp V R) {B S : PP.Iv}
    (hBS : B.Sub S) (habs : ∀ P ∈ R.cores, P.guard.Meets B → P.iv.Sub B)
    (hgs : ∀ P ∈ R.cores, P.guard.Meets S → P.guard.Sub S) :
    CtxSplit V (clip L B) (clip L S) := by
  obtain ⟨l, rfl, hl, hord⟩ := h
  exact ctxSplit_of_classes Fac.U (fun f => clip L f.B) (fun f => clip L f.S) l
    (fun f hf => (hl f hf).1.U) (fun f hf => (hl f hf).1.loc) (fun f hf => (hl f hf).1.ctl)
    (fun f hf => (hl f hf).1.ne) (fun f hf => clip_mono (hl f hf).1.BS) hord
    (fun f hf => classify (hl f hf).1 (hl f hf).2 hBS habs hgs)

/-! ## The register through the commits of a clock -/

theorem mem_commitOne {c : PP.StepCfg} {R : PP.Reg} {C B S : PP.Iv} {P : PP.Core}
    (h : P ∈ (R.commitOne c C B S).cores) :
    (P ∈ R.cores ∧ ¬ P.iv.Sub B) ∨ P = ⟨B, c.a, S⟩ := by
  have h' : P ∈ R.cores.filter (fun P : PP.Core => !decide (P.iv.Sub B)) ++
      [(⟨B, c.a, S⟩ : PP.Core)] := h
  rcases List.mem_append.1 h' with h1 | h1
  · obtain ⟨h2, h3⟩ := List.mem_filter.1 h1
    exact Or.inl ⟨h2, by simpa using h3⟩
  · exact Or.inr (List.mem_singleton.1 h1)

theorem cov_commitOne_new (c : PP.StepCfg) (R : PP.Reg) (C B S : PP.Iv) :
    Cov (R.commitOne c C B S) B S := by
  refine ⟨⟨B, c.a, S⟩, ?_, sub_refl B, sub_refl S⟩
  show _ ∈ R.cores.filter (fun P : PP.Core => !decide (P.iv.Sub B)) ++ [(⟨B, c.a, S⟩ : PP.Core)]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- **One commit keeps "inside a current core"**: a core that survives keeps its place; one absorbed
by the new core `(B, S)` has its quantum interval in `B` and (since `K ⊆` its guard and `B ⊆ S`) its
guard meets `S`, hence lies in `S` ((A2′)+(G1)). -/
theorem cov_commitOne (c : PP.StepCfg) (R : PP.Reg) (C B S : PP.Iv)
    (hgs : ∀ P ∈ R.cores, P.guard.Meets S → P.guard.Sub S)
    (hK3 : ∀ P ∈ R.cores, P.iv.Sub P.guard) (hBS : B.Sub S) {B0 S0 : PP.Iv} (h : Cov R B0 S0) :
    Cov (R.commitOne c C B S) B0 S0 := by
  obtain ⟨P, hP, hB, hS⟩ := h
  by_cases hPB : P.iv.Sub B
  · refine ⟨⟨B, c.a, S⟩, ?_, sub_trans hB hPB,
      sub_trans hS (hgs P hP (meets_of_sub_sub (hK3 P hP) (sub_trans hPB hBS)))⟩
    show _ ∈ R.cores.filter (fun P : PP.Core => !decide (P.iv.Sub B)) ++ [(⟨B, c.a, S⟩ : PP.Core)]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  · refine ⟨P, ?_, hB, hS⟩
    show P ∈ R.cores.filter (fun P : PP.Core => !decide (P.iv.Sub B)) ++ [(⟨B, c.a, S⟩ : PP.Core)]
    exact List.mem_append_left _ (List.mem_filter.2 ⟨hP, by simpa using hPB⟩)

/-- **The commits of one clock** (in list order) keep "inside a current core", and put every committed
`(B, S)` inside a current core, under (A2′)+(G1) `gsub`, (K3), (G1) (disjoint guards of one clock) and
(A0). -/
theorem cov_commitBs (c : PP.StepCfg) : ∀ (bs : List (PP.Iv × PP.Iv × PP.Iv)) (R : PP.Reg),
    (∀ q ∈ bs, ∀ P ∈ R.cores, P.guard.Meets q.2.2 → P.guard.Sub q.2.2) →
    (∀ P ∈ R.cores, P.iv.Sub P.guard) →
    bs.Pairwise (fun q q' => ¬ q.2.2.Meets q'.2.2) → (∀ q ∈ bs, q.2.1.Sub q.2.2) →
    (∀ B0 S0, Cov R B0 S0 → Cov (I1OpStep.commitBs c R bs) B0 S0) ∧
      (∀ q ∈ bs, Cov (I1OpStep.commitBs c R bs) q.2.1 q.2.2)
  | [], _, _, _, _, _ => ⟨fun _ _ h => h, fun _ hq => absurd hq List.not_mem_nil⟩
  | q :: bs, R, hg, hk, hp, hBS => by
    rw [List.pairwise_cons] at hp
    have hg' : ∀ q' ∈ bs, ∀ P ∈ (R.commitOne c q.1 q.2.1 q.2.2).cores,
        P.guard.Meets q'.2.2 → P.guard.Sub q'.2.2 := by
      intro q' hq' P hP hm
      rcases mem_commitOne hP with ⟨h1, -⟩ | rfl
      · exact hg q' (List.mem_cons_of_mem _ hq') P h1 hm
      · exact absurd hm (hp.1 q' hq')
    have hk' : ∀ P ∈ (R.commitOne c q.1 q.2.1 q.2.2).cores, P.iv.Sub P.guard := by
      intro P hP
      rcases mem_commitOne hP with ⟨h1, -⟩ | rfl
      · exact hk P h1
      · exact hBS q List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := cov_commitBs c bs _ hg' hk' hp.2
      (fun q' hq' => hBS q' (List.mem_cons_of_mem _ hq'))
    show (∀ B0 S0, Cov R B0 S0 → Cov (I1OpStep.commitBs c (R.commitOne c q.1 q.2.1 q.2.2) bs) B0 S0) ∧
      (∀ q' ∈ q :: bs, Cov (I1OpStep.commitBs c (R.commitOne c q.1 q.2.1 q.2.2) bs) q'.2.1 q'.2.2)
    refine ⟨fun B0 S0 h => ih1 B0 S0 (cov_commitOne c R _ _ _ (hg q List.mem_cons_self) hk
      (hBS q List.mem_cons_self) h), fun q' hq' => ?_⟩
    rcases List.mem_cons.1 hq' with rfl | hq'
    · exact ih1 _ _ (cov_commitOne_new c R _ _ _)
    · exact ih2 q' hq'

/-! ## The invariant through the commits of a clock (H-1, the step, operator form) -/

/-- The list part of the invariant: every factor is a placed rotation, and the list is ordered. -/
def ListOK (R : PP.Reg) (l : List (Fac L)) : Prop := (∀ f ∈ l, FacOK f ∧ Placed R f) ∧ Ordered l

/-- **The step, list form.** New rotations `nl`, one per birth of the clock (each with that birth's `B`
and `S`, pairwise disjoint guards in `Λ`), put in front of a list of placed ordered factors for the
register `F` before the commits, give a list of placed ordered factors for the register after the
commits, under (A2′)+(G1) `gsub`, (K3), (G1), (A0). -/
theorem listOK_step (c : PP.StepCfg) (F : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv))
    (hg : ∀ q ∈ bs, ∀ P ∈ F.cores, P.guard.Meets q.2.2 → P.guard.Sub q.2.2)
    (hk : ∀ P ∈ F.cores, P.iv.Sub P.guard)
    (hp : bs.Pairwise (fun q q' => ¬ q.2.2.Meets q'.2.2)) (hBS : ∀ q ∈ bs, q.2.1.Sub q.2.2)
    {l : List (Fac L)} (hL : ListOK F l) (nl : List (Fac L))
    (hn : ∀ f ∈ nl, FacOK f ∧ ∃ q ∈ bs, f.B = q.2.1 ∧ f.S = q.2.2)
    (hnd : nl.Pairwise (fun f g => Disjoint (clip L f.S) (clip L g.S))) :
    ListOK (I1OpStep.commitBs c F bs) (nl ++ l) := by
  obtain ⟨hl, hord⟩ := hL
  obtain ⟨hc1, hc2⟩ := cov_commitBs c bs F hg hk hp hBS
  refine ⟨fun f hf => ?_, ?_⟩
  · rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨hok, q, hq, hB, hS⟩ := hn f hf
      refine ⟨hok, Or.inl ?_⟩
      rw [hB, hS]
      exact hc2 q hq
    · obtain ⟨hok, hpl⟩ := hl f hf
      refine ⟨hok, ?_⟩
      rcases hpl with h | h
      · exact Or.inl (hc1 _ _ h)
      · exact Or.inr h
  · unfold Ordered
    rw [List.pairwise_append]
    refine ⟨hnd.imp fun h h' => absurd h h', hord, fun f hf g hg' hm => ?_⟩
    obtain ⟨-, q, hq, -, hS⟩ := hn f hf
    rcases (hl g hg').2 with ⟨P, hP, -, hgS⟩ | ⟨-, hpt⟩
    · have hm' : P.guard.Meets q.2.2 := by
        apply meets_symm
        apply I1UBirth.meets_of_clip (L := L)
        intro hd
        apply hm
        rw [hS]
        exact Finset.disjoint_of_subset_right (clip_mono hgS) hd
      rw [hS]
      exact clip_mono (sub_trans hgS (hg q hq P hP hm'))
    · intro y hy
      obtain ⟨x, hxf, hxg⟩ := Finset.not_disjoint_iff.1 hm
      rw [clip_pt_eq hpt hy hxg]
      exact hxf

/-- **The step (H-1, operator form).** Let `V` be an ordered product of rotations for the register `F`
before the commits of a clock, and let the new rotations `nl` be one per birth of the clock (each with
that birth's `B` and `S`, pairwise disjoint guards in `Λ`). Under the register clauses of the clock
((A2′)+(G1) `gsub`, (K3), (G1), (A0)), the new frame `(∏ nl) · V` is an ordered product of rotations for
the register after the commits. The new rotations are younger than every old factor: an old factor
whose guard meets a new guard sits in a core whose guard meets it, hence lies in it. -/
theorem frameInvOp_step (c : PP.StepCfg) (F : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv))
    (hg : ∀ q ∈ bs, ∀ P ∈ F.cores, P.guard.Meets q.2.2 → P.guard.Sub q.2.2)
    (hk : ∀ P ∈ F.cores, P.iv.Sub P.guard)
    (hp : bs.Pairwise (fun q q' => ¬ q.2.2.Meets q'.2.2)) (hBS : ∀ q ∈ bs, q.2.1.Sub q.2.2)
    {V : Op L} (hV : FrameInvOp V F) (nl : List (Fac L))
    (hn : ∀ f ∈ nl, FacOK f ∧ ∃ q ∈ bs, f.B = q.2.1 ∧ f.S = q.2.2)
    (hnd : nl.Pairwise (fun f g => Disjoint (clip L f.S) (clip L g.S))) :
    FrameInvOp ((nl.map Fac.U).prod * V) (I1OpStep.commitBs c F bs) := by
  obtain ⟨l, rfl, hl, hord⟩ := hV
  obtain ⟨h1, h2⟩ := listOK_step c F bs hg hk hp hBS ⟨hl, hord⟩ nl hn hnd
  exact ⟨nl ++ l, by rw [List.map_append, List.prod_append], h1, h2⟩

end I1H5Core
