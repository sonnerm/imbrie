import imbrie.QUGSepHist

/-! # QULdBox · Λ-relative inner boxes and the box families of `T1Loc`/`T2Loc` (worker QULd)

Round of 2026-12-07 19:00, Item 3 (root locality), row `QULd`. Log: `QU_LD_log.md`.

The box families `K k ⊇ Km k ⊇ K (k+1)` of `QPLR.T1Loc`/`QPLR.T2Loc` must satisfy, per clock `k`, the
pass margin of RLV (`QPRLV2.rl_values2`, `hbox`: every site within `p_k = s.c·a` of `Km k` lies in `K k`)
and the guard margin of `QUGSepHist.boxOK_of_margin` (every site within `2 g_k` of `K (k+1)` lies in
`Km k`, `g_k = ⌊G a_k⌋`), and at the end contain the principal and its near atoms, and the guards of
the births whose box lies in `Q`.

* §1 `inner L Q d`: the sites `x` of `Λ = Fin L` such that every site of `Λ` within distance `d` of `x`
  lies in `Q`. It shrinks only away from the sites of `Λ` outside `Q`, never from an end of `Λ`
  (LR's `innerP` shrinks from `Q.lo` even when `Q` is clipped at site `0`).
* §2 the depth schedule `dK`, `dKm` and the families `famK`, `famKm`: nesting (`famKm_sub`,
  `famK_succ_sub`), the guard margin (`margin_fam`, exactly `QUGSep.Margin`, for every `g`), the pass
  margin (`pass_fam`, exactly the form of `rl_values2`'s `hbox`), containment in `clip L I`.
* §3 the geometry of the row's box: a site at depth `≥ d` inside the context `ctxG` padded by the
  reach lies in `inner L Q d` (`ctx_inner`); the booking of the principal is `12 a` deeper
  (`book_inner`, from `preimage_lo_le_sub`); the guard of a birth whose box `Q_β` lies in `Q` lies in
  `inner L Q (pad)` (`clip_inner_of_boxS`).
* §4 the shrink lemma (`shrink`): any families with the two margins and `Km 0 ⊆ Q` shrink at least
  as fast as `famK` (a necessary condition, used for the non-existence statement). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULd

open PX PX.RS PX.RP

variable {L : ℕ}

/-! ## 1. Λ-relative inner boxes -/

/-- **The Λ-relative inner box of depth `d` of `Q ⊆ ℤ`**: the sites `x` of `Λ` such that every site of
`Λ` within distance `d` of `x` lies in `Q`. No margin at the ends of `Λ`. -/
def inner (L : ℕ) (Q : Finset ℤ) (d : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun x : Fin L =>
    ∀ y : Fin L, (y.val : ℤ) ≤ x.val + d → (x.val : ℤ) ≤ y.val + d → (y.val : ℤ) ∈ Q

theorem mem_inner {Q : Finset ℤ} {d : ℕ} {x : Fin L} :
    x ∈ inner L Q d ↔
      ∀ y : Fin L, (y.val : ℤ) ≤ x.val + d → (x.val : ℤ) ≤ y.val + d → (y.val : ℤ) ∈ Q := by
  simp only [inner, Finset.mem_filter, Finset.mem_univ, true_and]

theorem inner_mem {Q : Finset ℤ} {d : ℕ} {x : Fin L} (h : x ∈ inner L Q d) : (x.val : ℤ) ∈ Q :=
  mem_inner.1 h x (by omega) (by omega)

theorem inner_anti {Q : Finset ℤ} {d d' : ℕ} (h : d ≤ d') : inner L Q d' ⊆ inner L Q d := by
  intro x hx
  rw [mem_inner] at hx ⊢
  intro y h1 h2
  exact hx y (by omega) (by omega)

/-- **The `m`-neighbourhood (in `Λ`) of the inner box of depth `d + m` lies in the inner box of depth
`d`.** -/
theorem inner_nbhd {Q : Finset ℤ} {d m : ℕ} {x : Fin L} (hx : x ∈ inner L Q (d + m)) {y : Fin L}
    (h1 : (y.val : ℤ) ≤ x.val + m) (h2 : (x.val : ℤ) ≤ y.val + m) : y ∈ inner L Q d := by
  rw [mem_inner] at hx ⊢
  intro z hz1 hz2
  exact hx z (by push_cast; omega) (by push_cast; omega)

/-- **The guard margin** (`QUGSep.Margin`, the hypothesis of `QUGSep.boxOK_of_margin`) between the
inner boxes of depths `d + 2g` and `d`. -/
theorem margin_inner (Q : Finset ℤ) (d g : ℕ) :
    QUGSep.Margin (inner L Q (d + 2 * g)) (inner L Q d) g := by
  intro x hx y h1 h2
  exact inner_nbhd hx (by push_cast; omega) (by push_cast; omega)

/-- **The pass margin** in the form of `QPRLV2.rl_values2`'s `hbox` (and `I1RPRun.posClos_of_diam`,
`QLPass.allClos_of_diam`) between the inner boxes of depths `d + m` and `d`. -/
theorem pass_inner (Q : Finset ℤ) (d m : ℕ) :
    ∀ x ∈ inner L Q (d + m), ∀ y : Fin L, y.val ≤ x.val + m → x.val ≤ y.val + m →
      y ∈ inner L Q d := by
  intro x hx y h1 h2
  exact inner_nbhd hx (by exact_mod_cast h1) (by exact_mod_cast h2)

/-- An inner box of `Q` lies in `clip L I` when `Q` lies in the interval `I`. -/
theorem inner_sub_clip {Q : Finset ℤ} {I : PP.Iv} (hQ : ∀ z ∈ Q, I.lo ≤ z ∧ z ≤ I.hi) (d : ℕ) :
    inner L Q d ⊆ clip L I := by
  intro x hx
  rw [mem_clip]
  exact hQ _ (inner_mem hx)

/-! ## 2. The depth schedule and the families -/

/-- **The depth of `K k`**: `r0` at clock `0` (the start margin), then per clock the pass increment
`p k` and twice the guard bound `g k`. -/
def dK (r0 : ℕ) (p g : ℕ → ℕ) : ℕ → ℕ
  | 0 => r0
  | k + 1 => dK r0 p g k + p k + 2 * g k

/-- **The depth of `Km k`**: the depth of `K k` plus the pass increment. -/
def dKm (r0 : ℕ) (p g : ℕ → ℕ) (k : ℕ) : ℕ := dK r0 p g k + p k

theorem dK_succ (r0 : ℕ) (p g : ℕ → ℕ) (k : ℕ) : dK r0 p g (k + 1) = dKm r0 p g k + 2 * g k := rfl

theorem dK_le_dKm (r0 : ℕ) (p g : ℕ → ℕ) (k : ℕ) : dK r0 p g k ≤ dKm r0 p g k :=
  Nat.le_add_right _ _

theorem dKm_le_dK_succ (r0 : ℕ) (p g : ℕ → ℕ) (k : ℕ) : dKm r0 p g k ≤ dK r0 p g (k + 1) := by
  rw [dK_succ]
  exact Nat.le_add_right _ _

theorem dK_mono (r0 : ℕ) (p g : ℕ → ℕ) {k k' : ℕ} (h : k ≤ k') : dK r0 p g k ≤ dK r0 p g k' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans ((dK_le_dKm r0 p g _).trans (dKm_le_dK_succ r0 p g _))

/-- The closed form `dK k = r0 + Σ_{i<k} (p i + 2 g i)`. -/
theorem dK_eq (r0 : ℕ) (p g : ℕ → ℕ) :
    ∀ k, dK r0 p g k = r0 + ∑ i ∈ Finset.range k, (p i + 2 * g i)
  | 0 => by simp [dK]
  | k + 1 => by
    rw [Finset.sum_range_succ, ← add_assoc, ← dK_eq r0 p g k, dK_succ, dKm]
    ring

/-- **The family `K`**: the inner box of `Q` of depth `dK k`. -/
def famK (L : ℕ) (Q : Finset ℤ) (r0 : ℕ) (p g : ℕ → ℕ) (k : ℕ) : Finset (Fin L) :=
  inner L Q (dK r0 p g k)

/-- **The family `Km`**: the inner box of `Q` of depth `dKm k`. -/
def famKm (L : ℕ) (Q : Finset ℤ) (r0 : ℕ) (p g : ℕ → ℕ) (k : ℕ) : Finset (Fin L) :=
  inner L Q (dKm r0 p g k)

section Fam
variable (Q : Finset ℤ) (r0 : ℕ) (p g : ℕ → ℕ)

/-- `Km k ⊆ K k` (`QPLR.CRun.mK`). -/
theorem famKm_sub (k : ℕ) : famKm L Q r0 p g k ⊆ famK L Q r0 p g k :=
  inner_anti (dK_le_dKm r0 p g k)

/-- `K (k+1) ⊆ Km k` (`QPLR.CRun.Km1`). -/
theorem famK_succ_sub (k : ℕ) : famK L Q r0 p g (k + 1) ⊆ famKm L Q r0 p g k :=
  inner_anti (dKm_le_dK_succ r0 p g k)

/-- **The guard margin of the families**, for every `g`: exactly `QUGSep.Margin (K (k+1)) (Km k) (g k)`,
the field `margin` of `QUGSep.T1RunsG`/`T1RunsW`/`T2RunsG` at `g = QUGSep.gk F.par`. -/
theorem margin_fam (k : ℕ) : QUGSep.Margin (famK L Q r0 p g (k + 1)) (famKm L Q r0 p g k) (g k) := by
  unfold famK famKm
  rw [dK_succ]
  exact margin_inner Q _ _

/-- **The pass margin of the families**: every site of `Λ` within `p k` of `Km k` lies in `K k` (the
form of `QPRLV2.rl_values2`'s `hbox` with `s.c * s.a k = p k`). -/
theorem pass_fam (k : ℕ) :
    ∀ x ∈ famKm L Q r0 p g k, ∀ y : Fin L, y.val ≤ x.val + p k → x.val ≤ y.val + p k →
      y ∈ famK L Q r0 p g k :=
  pass_inner Q (dK r0 p g k) (p k)

theorem famK_mem {k : ℕ} {x : Fin L} (h : x ∈ famK L Q r0 p g k) : (x.val : ℤ) ∈ Q := inner_mem h

end Fam

/-! ## 3. The geometry of the row's box -/

theorem iterL_le_sub (cells : List PP.Iv) : ∀ (d : ℕ) (l : ℤ), PP.iterL cells d l ≤ l - d
  | 0, l => by simp [PP.iterL]
  | d + 1, l => by
    have h1 := iterL_le_sub cells d (PP.stepL cells l)
    have h2 := PP.stepL_lt cells l
    show PP.iterL cells d (PP.stepL cells l) ≤ l - ((d + 1 : ℕ) : ℤ)
    push_cast
    omega

theorem le_iterR_add (cells : List PP.Iv) : ∀ (d : ℕ) (h : ℤ), h + d ≤ PP.iterR cells d h
  | 0, h => by simp [PP.iterR]
  | d + 1, h => by
    have h1 := le_iterR_add cells d (PP.stepR cells h)
    have h2 := PP.stepR_gt cells h
    show h + ((d + 1 : ℕ) : ℤ) ≤ PP.iterR cells d (PP.stepR cells h)
    push_cast
    omega

/-- **The quotient collar is at least `d` sites wide on the left.** -/
theorem preimage_lo_le_sub (cells : List PP.Iv) (I : PP.Iv) (d : ℕ) :
    (PP.preimage cells I d).lo ≤ I.lo - d := by
  have h1 := iterL_le_sub cells d (PP.snap cells I).lo
  have h2 := QPKeys.snap_lo_le cells I
  show PP.iterL cells d (PP.snap cells I).lo ≤ I.lo - d
  omega

/-- **The quotient collar is at least `d` sites wide on the right.** -/
theorem le_preimage_hi_add (cells : List PP.Iv) (I : PP.Iv) (d : ℕ) :
    I.hi + d ≤ (PP.preimage cells I d).hi := by
  have h1 := le_iterR_add cells d (PP.snap cells I).hi
  have h2 := QPKeys.le_snap_hi cells I
  show I.hi + d ≤ PP.iterR cells d (PP.snap cells I).hi
  omega

/-- **A site at depth `reach + 1 + s` inside the context lies in every inner box of depth `≤` that.**
If `Q` contains the box `Q_g = boxG` (the context `ctxG` padded by `reach_{X.k} + 1`, cut to `Λ`), a
site `y` of `Λ` with `ctxG.lo + s ≤ y ≤ ctxG.hi − s` lies in `inner L Q d` as soon as
`d ≤ reach + 1 + s` (`s` may be negative). -/
theorem ctx_inner {bp : BoxPar} {P : Params} {R : PP.Reg} {X : State L} {i : X.ord.idx}
    {Q : Finset ℤ} (hQ : Finset.Icc (boxG bp P 0 R X i).lo (boxG bp P 0 R X i).hi ⊆ Q)
    {d : ℕ} {s : ℤ} (hd : (d : ℤ) ≤ (reach bp P X.k : ℤ) + 1 + s) {y : Fin L}
    (h1 : (ctxG P R X i).lo + s ≤ y.val) (h2 : (y.val : ℤ) + s ≤ (ctxG P R X i).hi) :
    y ∈ inner L Q d := by
  rw [mem_inner]
  intro z hz1 hz2
  apply hQ
  rw [Finset.mem_Icc]
  have e : boxG bp P 0 R X i = boxOf 0 L (ctxG P R X i) (reach bp P X.k + 1) := rfl
  rw [e, QPKeys.boxOf_lo, QPKeys.boxOf_hi]
  have hzL : (z.val : ℤ) ≤ (L : ℤ) - 1 := by have := z.2; omega
  push_cast
  constructor <;> omega

/-- **The booking of a record lies `12 a` deeper than its context**: a site `y` within `m` of the
interval spanned by the booking lies in `inner L Q d` as soon as `d + m ≤ reach + 1 + 12 a`. -/
theorem book_inner {bp : BoxPar} {P : Params} {R : PP.Reg} {X : State L} {i : X.ord.idx}
    {Q : Finset ℤ} (hQ : Finset.Icc (boxG bp P 0 R X i).lo (boxG bp P 0 R X i).hi ⊆ Q)
    {d m : ℕ} (hd : d + m ≤ reach bp P X.k + 1 + 12 * P.a X.k) {y : Fin L}
    (h1 : (ivOf (X.part.phys (X.ord.entry i).book)).lo ≤ (y.val : ℤ) + m)
    (h2 : (y.val : ℤ) ≤ (ivOf (X.part.phys (X.ord.entry i).book)).hi + m) :
    y ∈ inner L Q d := by
  have hl := preimage_lo_le_sub R.cells (ivOf (X.part.phys (X.ord.entry i).book)) (12 * P.a X.k)
  have hh := le_preimage_hi_add R.cells (ivOf (X.part.phys (X.ord.entry i).book)) (12 * P.a X.k)
  have ec : ctxG P R X i =
      PP.preimage R.cells (ivOf (X.part.phys (X.ord.entry i).book)) (12 * P.a X.k) := rfl
  refine ctx_inner (s := ((12 * P.a X.k : ℕ) : ℤ) - m) hQ ?_ ?_ ?_
  · push_cast
    omega
  · rw [ec]
    push_cast at hl ⊢
    omega
  · rw [ec]
    push_cast at hh ⊢
    omega

/-- **The guard of a birth whose box `Q_β` lies in `Q`** lies in the inner box of `Q` of the box's
padding `K_cmp a_k + reach_k + C_inv a_k + 3` (PX clock `k`). -/
theorem clip_inner_of_boxS {bp : BoxPar} {P : Params} {k : ℕ} {S : PP.Iv} {Q : Finset ℤ}
    (h : (I1WRun.boxS bp P 0 L k S).sites ⊆ Q) :
    clip L S ⊆ inner L Q (bp.Kcmp * P.a k + (reach bp P k + bp.Cinv * P.a k + 3)) := by
  set r := bp.Kcmp * P.a k + (reach bp P k + bp.Cinv * P.a k + 3) with hr
  intro x hx
  rw [mem_clip] at hx
  rw [mem_inner]
  intro z hz1 hz2
  apply h
  have e : I1WRun.boxS bp P 0 L k S = boxOf 0 L S r := rfl
  rw [e, ImbrieModel.Birth.Geometry.Ival.sites, Finset.mem_Icc, QPKeys.boxOf_lo, QPKeys.boxOf_hi]
  have hzL : (z.val : ℤ) ≤ (L : ℤ) - 1 := by have := z.2; omega
  clear_value r
  constructor <;> omega

/-! ## 4. The shrink lemma (necessity) -/

/-- **One hop**: if every site of `Λ` within `m` of `B` lies in `A`, and `A` lies in the inner box of
depth `a`, then `B` lies in the inner box of depth `a + m`. -/
theorem hop {Q : Finset ℤ} {A B : Finset (Fin L)} {a m : ℕ}
    (hAB : ∀ x ∈ B, ∀ y : Fin L, (y.val : ℤ) ≤ x.val + m → (x.val : ℤ) ≤ y.val + m → y ∈ A)
    (hA : A ⊆ inner L Q a) : B ⊆ inner L Q (a + m) := by
  intro x hx
  rw [mem_inner]
  intro z hz1 hz2
  push_cast at hz1 hz2
  by_cases hc : (z.val : ℤ) ≤ x.val + m ∧ (x.val : ℤ) ≤ z.val + m
  · exact inner_mem (hA (hAB x hx z hc.1 hc.2))
  · rcases (show (x.val : ℤ) + m < z.val ∨ (z.val : ℤ) + m < x.val by omega) with hlt | hlt
    · have hw : x.val + m < L := by have := z.2; omega
      have hwA := hA (hAB x hx ⟨x.val + m, hw⟩ (by show ((x.val + m : ℕ) : ℤ) ≤ _; push_cast; omega)
        (by show _ ≤ ((x.val + m : ℕ) : ℤ) + _; push_cast; omega))
      exact mem_inner.1 hwA z (by show _ ≤ ((x.val + m : ℕ) : ℤ) + _; push_cast; omega)
        (by show ((x.val + m : ℕ) : ℤ) ≤ _; push_cast; omega)
    · have hw : m ≤ x.val := by omega
      have hxL := x.2
      have hwA := hA (hAB x hx ⟨x.val - m, by omega⟩
        (by show ((x.val - m : ℕ) : ℤ) ≤ _; rw [Nat.cast_sub hw]; omega)
        (by show _ ≤ ((x.val - m : ℕ) : ℤ) + _; rw [Nat.cast_sub hw]; omega))
      exact mem_inner.1 hwA z (by show _ ≤ ((x.val - m : ℕ) : ℤ) + _; rw [Nat.cast_sub hw]; omega)
        (by show ((x.val - m : ℕ) : ℤ) ≤ _; rw [Nat.cast_sub hw]; omega)

theorem p0_le_dKm (p g : ℕ → ℕ) : ∀ k, p 0 ≤ dKm 0 p g k
  | 0 => by simp [dKm, dK]
  | k + 1 => (p0_le_dKm p g k).trans ((dKm_le_dK_succ 0 p g k).trans (dK_le_dKm 0 p g _))

/-- **Any families with the two margins shrink at least as fast as `famK` (from `r0 = 0`, less the
first pass).** If `Km 0` lies in `Q` (RLV's `hKQ`), every site within `p k` of `Km k` lies in `K k` (the
pass margin `hbox`) and every site within `2 g k` of `K (k+1)` lies in `Km k` (`QUGSep.Margin`), then
`Km k` lies in the inner box of depth `dKm 0 p g k − p 0` and `K (k+1)` in that of depth
`dK 0 p g (k+1) − p 0`. -/
theorem shrink {Q : Finset ℤ} {p g : ℕ → ℕ} {K Km : ℕ → Finset (Fin L)}
    (h0 : ∀ x ∈ Km 0, (x.val : ℤ) ∈ Q)
    (hpass : ∀ k, ∀ x ∈ Km k, ∀ y : Fin L, y.val ≤ x.val + p k → x.val ≤ y.val + p k → y ∈ K k)
    (hmarg : ∀ k, QUGSep.Margin (K (k + 1)) (Km k) (g k)) :
    ∀ k, Km k ⊆ inner L Q (dKm 0 p g k - p 0) ∧ K (k + 1) ⊆ inner L Q (dK 0 p g (k + 1) - p 0) := by
  have hstepK : ∀ k, Km k ⊆ inner L Q (dKm 0 p g k - p 0) →
      K (k + 1) ⊆ inner L Q (dK 0 p g (k + 1) - p 0) := by
    intro k hk
    have e : dK 0 p g (k + 1) - p 0 = (dKm 0 p g k - p 0) + 2 * g k := by
      rw [dK_succ]
      have := p0_le_dKm p g k
      omega
    rw [e]
    exact hop (fun x hx y h1 h2 => hmarg k x hx y (by push_cast at h1; omega)
      (by push_cast at h2; omega)) hk
  intro k
  induction k with
  | zero =>
    refine ⟨?_, hstepK 0 ?_⟩ <;>
    · intro x hx
      have e : dKm 0 p g 0 - p 0 = 0 := by simp [dKm, dK]
      rw [e, mem_inner]
      intro z hz1 hz2
      have : z = x := Fin.ext (by omega)
      rw [this]
      exact h0 x hx
  | succ k ih =>
    have hKm : Km (k + 1) ⊆ inner L Q (dKm 0 p g (k + 1) - p 0) := by
      have e : dKm 0 p g (k + 1) - p 0 = (dK 0 p g (k + 1) - p 0) + p (k + 1) := by
        have h1 := p0_le_dKm p g k
        have h2 := dKm_le_dK_succ 0 p g k
        unfold dKm
        omega
      rw [e]
      exact hop (fun x hx y h1 h2 => hpass (k + 1) x hx y (by omega) (by omega)) ih.2
    exact ⟨hKm, hstepK (k + 1) hKm⟩

end QULd
