import imbrie.I1BRun
import imbrie.I1BW4
import imbrie.I1Step
import imbrie.I1G1

/-!
# I1BStep: W8 on a run — (66′), (67″), (70′) from `I1Step` with `Change` supplied by the run

Round of 2026-12-07, worker B1. Source: `i1_bounds.md` (IB) 6.2 (raw atoms, SP′, Lemma P, the table
lemma for atoms), 6.3 ((66′) (a), (b), (67″) (c2), (c3)), 6.4 ((68) with the halo, (70′)); the
counting core `I1Step` (`Change`, `ChangeAt`, `step09`, `step17`) and the consumer form `I1G1`.

**`Ref R`** is the reference at one phase `t`, along the coordinate line of the run `R`, for two labels
`z, z′` of the resolution of Lemma JR: its raw items (each a name of the run: a bare atom or a pointed
name), the partition of the raw items into `𝔅_0` (`own = none`) and the `ℛ_1(C)` of the current cores
`C` (`own = some C`), the tables `t_β(z)`, `t_β(z′)` of the items of `𝔅_0` and the core terms
`λ_{z_C}(K̃_C^{(η(z))})`, `λ_{z′_C}(K̃_C^{(η(z′))})` along the line, and `F = 𝔈_t(z) − 𝔈_t(z′)`.
Its clauses are exactly what IB 6.3 step 2 uses:
* `decomp` — SP′ and the head of 6.3: `F = Σ_{β ∈ 𝔅_0}(t_β(z) − t_β(z′)) + Σ_C(λ_C(z) − λ_C(z′))`;
* `table_atom`, `table_core` — the table lemmas of IB 5.2 and 6.2 in finite-difference form
  (`I1SP.table_sub_le` for an atom with a Lipschitz eigenvector; Weyl and the compression of
  `iso2.md` §5 Step 3 for a core term): `|Δt| ≤ ‖Δβ‖ + c|Δx|²`, `|Δλ_C| ≤ ‖ΔK̃_C‖ + c|Δx|²`;
* `dep` — Lemma P with the definition of `S⁰` ((c1)): the two tables of `β ∈ 𝔅_0` differ only if `Y_β`
  meets `S⁰`, or (step 17) `β` reads the pivot core (`alt`; Lemma F′ then gives `p_β > m`);
* `core_same`, `core_chg` — a core term cancels unless the label or context of `C` changed, and then
  every `β ∈ ℛ_1(C)` meets `S⁰` (SP′ (iii) with `K_C ⊂ S⁰`);
* the kinds, supports and boxes of the raw items (W10 as `I1Step.Roster` reads it; `box_cover` is
  Lemma Loc (L2) of `i1z_steps_g1.md`).
From these, `toRoster` and `toChange`/`toChangeAt` are **constructed**, and:
* `w8_66b` — (66′) (b): `|∂_xF| ≤ 2 + 2π_x ≤ 3`;
* `w8_67` — (67″) (c3): outside `S^* = halo S⁰`, `|∂_xF| ≤ 2Σ_{p ≥ max(1,d/C_♯)}Π_x(p) ≤ 3b̃^{d/C_♯}`;
* `w8_70` — (70′) under (68) with the halo: `|∂_xG_B| ≤ 2Σ_{p ≥ τm}Π_x(p) ≤ 3b̃^{τm}`.
-/

set_option autoImplicit false

noncomputable section

namespace I1BStep

open scoped Matrix.Norms.L2Operator
open I1BRun

variable {n : Type} [Fintype n] [DecidableEq n] {C : Consts} {N Bi Cl : Type}

/-- The reference at a phase, for two labels `z, z′`, along the coordinate line of `R`. -/
structure Ref (R : Run n C N Bi Cl) where
  ι : Type
  ιfin : Fintype ι
  nm : ι → N
  kind : ι → I1Step.Kind
  Y : ι → Set ℤ
  Co : Type
  Cofin : Fintype Co
  Codec : DecidableEq Co
  own : ι → Option Co
  S0 : Set ℤ
  chg : Co → Prop
  alt : ι → Prop
  tz : ι → ℝ → ℝ
  tz' : ι → ℝ → ℝ
  dtz : ι → ℝ
  dtz' : ι → ℝ
  lz : Co → ℝ → ℝ
  lz' : Co → ℝ → ℝ
  dlz : Co → ℝ
  dlz' : Co → ℝ
  F : ℝ → ℝ
  dF : ℝ
  cq : ℝ
  nm_inj : Function.Injective nm
  hF : HasDerivAt F dF R.x₀
  htz : ∀ β, HasDerivAt (tz β) (dtz β) R.x₀
  htz' : ∀ β, HasDerivAt (tz' β) (dtz' β) R.x₀
  hlz : ∀ c, HasDerivAt (lz c) (dlz c) R.x₀
  hlz' : ∀ c, HasDerivAt (lz' c) (dlz' c) R.x₀
  decomp : ∀ x, F x = (∑ β, (own β).elim (tz β x - tz' β x) fun _ => 0) +
    ∑ c, (lz c x - lz' c x)
  table_atom : ∀ β, own β = none → ∀ᶠ x in nhds R.x₀,
    |tz β x - tz β R.x₀| ≤ ‖R.val (nm β) x - R.val (nm β) R.x₀‖ + cq * |x - R.x₀| ^ 2 ∧
    |tz' β x - tz' β R.x₀| ≤ ‖R.val (nm β) x - R.val (nm β) R.x₀‖ + cq * |x - R.x₀| ^ 2
  table_core : ∀ c, ∀ᶠ x in nhds R.x₀,
    |lz c x - lz c R.x₀| ≤
      ‖(∑ β, (own β).elim 0 fun c' => if c' = c then R.val (nm β) x else 0) -
        ∑ β, (own β).elim 0 fun c' => if c' = c then R.val (nm β) R.x₀ else 0‖ +
        cq * |x - R.x₀| ^ 2 ∧
    |lz' c x - lz' c R.x₀| ≤
      ‖(∑ β, (own β).elim 0 fun c' => if c' = c then R.val (nm β) x else 0) -
        ∑ β, (own β).elim 0 fun c' => if c' = c then R.val (nm β) R.x₀ else 0‖ +
        cq * |x - R.x₀| ^ 2
  dep : ∀ β, own β = none → tz β ≠ tz' β → (∃ y ∈ Y β, y ∈ S0) ∨ alt β
  core_same : ∀ c, ¬ chg c → lz c = lz' c
  core_chg : ∀ c, chg c → ∀ β, own β = some c → (∃ y ∈ Y β, y ∈ S0) ∨ alt β
  kind_graded : ∀ β p, kind β = .graded p → R.pt (nm β) = true ∧ R.p (nm β) = p
  kind_bare : ∀ β, (∀ p, kind β ≠ .graded p) → R.con (nm β) = .bare
  site_Y : ∀ β i, kind β = .site i → Y β ⊆ {i}
  bond_Y : ∀ β i, kind β = .bond i → Y β ⊆ {i, i + 1}
  site_dep : ∀ β i, kind β = .site i → R.der (nm β) ≠ 0 → R.xb = i
  bond_dep : ∀ β i, kind β = .bond i → R.der (nm β) ≠ 0 → R.xb = i
  box_cover : ∀ β p, kind β = .graded p → ∀ y ∈ Y β,
    (R.lo (nm β) ≤ y ∧ y ≤ R.hi (nm β)) ∨ (R.lo (nm β) ≤ y - 1 ∧ y - 1 ≤ R.hi (nm β))

namespace Ref

variable {R : Run n C N Bi Cl} (E : Ref R)

attribute [instance] Ref.ιfin Ref.Cofin Ref.Codec

/-- The roster of the raw items, at the one coordinate of the line (`X = Unit`). -/
def toRoster : I1Step.Roster E.ι Unit where
  blk _ := R.xb
  kind := E.kind
  Y := E.Y
  lo β := R.lo (E.nm β)
  hi β := R.hi (E.nm β)
  nrm β _ := ‖R.der (E.nm β)‖
  C := C.Cbox
  C_pos := C.hCbox
  nrm_nonneg β _ := norm_nonneg _
  site_Y := E.site_Y
  bond_Y := E.bond_Y
  site_dep β i _ hk hn := E.site_dep β i hk fun h => hn (by rw [h, norm_zero])
  bond_dep β i _ hk hn := E.bond_dep β i hk fun h => hn (by rw [h, norm_zero])
  grade_pos β p hk := by
    obtain ⟨hpt, hp⟩ := E.kind_graded β p hk
    rw [← hp]
    exact R.p_pos _ (R.pt_nb _ hpt)
  box_len β p hk := by
    obtain ⟨hpt, hp⟩ := E.kind_graded β p hk
    rw [← hp]
    exact R.box_len _ hpt
  box_cover := E.box_cover
  box_dep β p x _ hn := R.box_dep _ fun h => hn (by rw [h, norm_zero])

open Classical in
/-- The contribution of a raw item to `∂_xF` (IB 6.3 step 2). -/
def con (β : E.ι) (_ : Unit) : ℝ :=
  (E.own β).elim |E.dtz β - E.dtz' β| fun c => if E.chg c then 2 * ‖R.der (E.nm β)‖ else 0

/-- The table lemma for atoms, on the run: `|∂t_β| ≤ ‖∂β‖`. -/
theorem abs_dtz_le (β : E.ι) (h : E.own β = none) :
    |E.dtz β| ≤ ‖R.der (E.nm β)‖ ∧ |E.dtz' β| ≤ ‖R.der (E.nm β)‖ :=
  ⟨I1BCalc.abs_deriv_le_of_table (E.htz β) (R.hder _)
      ((E.table_atom β h).mono fun _ hx => hx.1),
    I1BCalc.abs_deriv_le_of_table (E.htz' β) (R.hder _)
      ((E.table_atom β h).mono fun _ hx => hx.2)⟩

/-- `K̃_C`: the sum of the raw items of `ℛ_1(C)`. -/
def Kc (c : E.Co) (x : ℝ) : Matrix n n ℂ :=
  ∑ β, (E.own β).elim 0 fun c' => if c' = c then R.val (E.nm β) x else 0

def dKc (c : E.Co) : Matrix n n ℂ :=
  ∑ β, (E.own β).elim 0 fun c' => if c' = c then R.der (E.nm β) else 0

theorem hasDerivAt_Kc (c : E.Co) : HasDerivAt (E.Kc c) (E.dKc c) R.x₀ := by
  unfold Kc dKc
  refine HasDerivAt.fun_sum fun β _ => ?_
  cases h : E.own β with
  | none => exact hasDerivAt_const _ _
  | some c' =>
    simp only [Option.elim]
    split_ifs
    · exact R.hder _
    · exact hasDerivAt_const _ _

/-- The table lemma for a core term, on the run: `|∂λ_C| ≤ ‖∂K̃_C‖ ≤ Σ_{β ∈ ℛ_1(C)}‖∂β‖`. -/
theorem abs_dlz_le (c : E.Co) :
    |E.dlz c| ≤ ‖E.dKc c‖ ∧ |E.dlz' c| ≤ ‖E.dKc c‖ :=
  ⟨I1BCalc.abs_deriv_le_of_table (E.hlz c) (E.hasDerivAt_Kc c)
      ((E.table_core c).mono fun _ hx => hx.1),
    I1BCalc.abs_deriv_le_of_table (E.hlz' c) (E.hasDerivAt_Kc c)
      ((E.table_core c).mono fun _ hx => hx.2)⟩

theorem norm_dKc_le (c : E.Co) :
    ‖E.dKc c‖ ≤ ∑ β, (E.own β).elim 0 fun c' => if c' = c then ‖R.der (E.nm β)‖ else 0 := by
  unfold dKc
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
  cases E.own β with
  | none => simp
  | some c' =>
    simp only [Option.elim]
    split_ifs <;> simp


open Classical in
/-- The core terms of `F` are bounded by their raw items (IB 6.3 step 2, the core bullet). -/
theorem core_bound : |∑ c, (E.dlz c - E.dlz' c)| ≤
    ∑ β, (E.own β).elim 0 fun c => if E.chg c then 2 * ‖R.der (E.nm β)‖ else 0 := by
  classical
  have hcore1 : |∑ c, (E.dlz c - E.dlz' c)| ≤
      ∑ c, (if E.chg c then 2 * ‖E.dKc c‖ else 0) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    split_ifs with hc
    · obtain ⟨h1, h2⟩ := E.abs_dlz_le c
      calc |E.dlz c - E.dlz' c| ≤ |E.dlz c| + |E.dlz' c| := abs_sub _ _
        _ ≤ 2 * ‖E.dKc c‖ := by linarith
    · have he : E.dlz c = E.dlz' c :=
        (E.hlz c).unique (E.core_same c hc ▸ E.hlz' c)
      rw [he, sub_self, abs_zero]
  refine hcore1.trans ?_
  have hc1 : ∀ c, (if E.chg c then 2 * ‖E.dKc c‖ else 0) ≤
      ∑ β, (if E.chg c then 2 * (E.own β).elim 0 (fun c' => if c' = c then ‖R.der (E.nm β)‖
        else 0) else 0) := by
    intro c
    split_ifs with hc
    · rw [← Finset.mul_sum]
      linarith [E.norm_dKc_le c]
    · simp
  refine (Finset.sum_le_sum fun c _ => hc1 c).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  cases E.own β with
  | none => simp
  | some c' =>
    simp only [Option.elim]
    rw [Finset.sum_eq_single c']
    · simp
    · intro c _ hc
      have : (if c' = c then ‖R.der (E.nm β)‖ else 0) = 0 := by
        simp [Ne.symm hc]
      rw [this]
      simp
    · intro h
      exact absurd (Finset.mem_univ c') h

/-- The derivative of the decomposition. -/
theorem dF_eq : E.dF = (∑ β, (E.own β).elim (E.dtz β - E.dtz' β) fun _ => 0) +
    ∑ c, (E.dlz c - E.dlz' c) := by
  have hfun : E.F = fun x => (∑ β, (E.own β).elim (E.tz β x - E.tz' β x) fun _ => 0) +
      ∑ c, (E.lz c x - E.lz' c x) := funext E.decomp
  have h1 : HasDerivAt (fun x => ∑ β, (E.own β).elim (E.tz β x - E.tz' β x) fun _ => 0)
      (∑ β, (E.own β).elim (E.dtz β - E.dtz' β) fun _ => 0) R.x₀ := by
    refine HasDerivAt.fun_sum fun β _ => ?_
    cases E.own β with
    | none => exact (E.htz β).sub (E.htz' β)
    | some c => exact hasDerivAt_const _ _
  have h2 : HasDerivAt (fun x => ∑ c, (E.lz c x - E.lz' c x)) (∑ c, (E.dlz c - E.dlz' c)) R.x₀ :=
    HasDerivAt.fun_sum fun c _ => (E.hlz c).sub (E.hlz' c)
  exact E.hF.unique (hfun ▸ h1.add h2)

/-- **`|∂_xF| ≤ Σ_β con_β`** (IB 6.3 step 2: each raw item once, at `z` and at `z′`). -/
theorem bound : |E.dF| ≤ ∑ β, E.con β () := by
  classical
  rw [E.dF_eq]
  have hcore := E.core_bound
  calc |(∑ β, (E.own β).elim (E.dtz β - E.dtz' β) fun _ => 0) + ∑ c, (E.dlz c - E.dlz' c)|
      ≤ |∑ β, (E.own β).elim (E.dtz β - E.dtz' β) fun _ => 0| + |∑ c, (E.dlz c - E.dlz' c)| :=
        abs_add_le _ _
    _ ≤ (∑ β, (E.own β).elim |E.dtz β - E.dtz' β| fun _ => 0) +
        ∑ β, (E.own β).elim 0 fun c => if E.chg c then 2 * ‖R.der (E.nm β)‖ else 0 := by
        refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun β _ => ?_)) hcore
        cases E.own β with
        | none => exact le_rfl
        | some c => simp
    _ = ∑ β, E.con β () := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        unfold con
        cases E.own β with
        | none => simp
        | some c => simp

theorem con_le (β : E.ι) : E.con β () ≤ 2 * ‖R.der (E.nm β)‖ := by
  classical
  unfold con
  cases h : E.own β with
  | none =>
    obtain ⟨h1, h2⟩ := E.abs_dtz_le β h
    simp only [Option.elim]
    calc |E.dtz β - E.dtz' β| ≤ |E.dtz β| + |E.dtz' β| := abs_sub _ _
      _ ≤ 2 * ‖R.der (E.nm β)‖ := by linarith
  | some c =>
    simp only [Option.elim]
    split_ifs
    · exact le_rfl
    · positivity

theorem con_supp (β : E.ι) (hc : E.con β () ≠ 0) : (∃ y ∈ E.Y β, y ∈ E.S0) ∨ E.alt β := by
  classical
  unfold con at hc
  cases h : E.own β with
  | none =>
    rw [h] at hc
    simp only [Option.elim] at hc
    refine E.dep β h fun he => hc ?_
    have : E.dtz β = E.dtz' β := (E.htz β).unique (he ▸ E.htz' β)
    rw [this, sub_self, abs_zero]
  | some c =>
    rw [h] at hc
    simp only [Option.elim] at hc
    by_cases hch : E.chg c
    · exact E.core_chg c hch β h
    · simp [hch] at hc

/-- **`Change` from the run** (step 09: no pivot core). -/
theorem toChange (halt : ∀ β, ¬ E.alt β) :
    I1Step.Change E.toRoster E.S0 E.con (fun _ => E.dF) where
  con_le β _ := E.con_le β
  con_supp β _ hc := (E.con_supp β hc).resolve_right (halt β)
  bound _ := E.bound

/-- **`ChangeAt` from the run** (step 17: an item that reads the pivot `B` has `p_β > m`, Lemma F′). -/
theorem toChangeAt (m : ℕ) (hF' : ∀ β, E.alt β → ∃ p, E.kind β = .graded p ∧ m < p) :
    I1Step.ChangeAt E.toRoster E.S0 m E.con (fun _ => E.dF) where
  con_le β _ := E.con_le β
  con_supp β _ hc := (E.con_supp β hc).elim Or.inr fun h => Or.inl (hF' β h)
  bound _ := E.bound

/-! ## The pointed sums of the roster and the consumer form -/

/-- The roster's `Π_x(p)` is at most the run's (`nm` injective into the pointed names). -/
theorem rosterPi_le [Fintype N] (p : ℕ) : E.toRoster.Pi () p ≤ R.Pi Finset.univ p := by
  classical
  unfold I1Step.Roster.Pi Data.Pi
  have h1 : ∑ β, (if E.toRoster.kind β = I1Step.Kind.graded p then E.toRoster.nrm β () else 0) =
      ∑ β ∈ Finset.univ.filter (fun β => E.kind β = I1Step.Kind.graded p), ‖R.der (E.nm β)‖ := by
    rw [Finset.sum_filter]
    rfl
  have h2 : ∑ m ∈ (Finset.univ.filter (fun β => E.kind β = I1Step.Kind.graded p)).image E.nm,
      ‖R.der m‖ = ∑ β ∈ Finset.univ.filter (fun β => E.kind β = I1Step.Kind.graded p),
        ‖R.der (E.nm β)‖ := Finset.sum_image (fun a _ b _ h => E.nm_inj h)
  rw [h1, ← h2]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun _ _ _ => norm_nonneg _
  obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hm
  rw [Finset.mem_filter] at hβ ⊢
  exact ⟨Finset.mem_univ _, E.kind_graded β p hβ.2⟩

theorem rosterPi_nonneg (p : ℕ) : 0 ≤ E.toRoster.Pi () p :=
  Finset.sum_nonneg fun β _ => by
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl

theorem rosterPi_le_bt [Fintype N] {p : ℕ} (hp : 1 ≤ p) : E.toRoster.Pi () p ≤ C.bt ^ p :=
  (E.rosterPi_le p).trans (I1BW4.w7 R hp)

/-- **(67″) (c3) on the run** (IB 6.3 l.1181–1184; BW's (67)): for a coordinate whose block is outside
`S^* = halo S⁰` at distance `≥ d` from `S⁰`, `|∂_xF| ≤ 2Σ_{p ≥ max(1, d/C_♯)}Π_x(p) ≤ 3b̃^{d/C_♯}`. -/
theorem w8_67 [Fintype N] (halt : ∀ β, ¬ E.alt β) (hx : R.xb ∉ I1Step.halo E.S0) {d : ℝ}
    (hd : ∀ s ∈ E.S0, d ≤ |((R.xb - s : ℤ) : ℝ)|) (hbt : 0 < C.bt) :
    |E.dF| ≤ 2 * ∑' k : ℕ, E.toRoster.Pi () (max 1 ⌈d / C.Cbox⌉₊ + k) ∧
      |E.dF| ≤ 3 * C.bt ^ (d / C.Cbox) := by
  have h1 := I1Step.step09_tsum E.toRoster (E.toChange halt) (x := ()) hx hd
  refine ⟨h1, h1.trans ?_⟩
  exact I1G1.two_tail_le_rpow hbt C.hbt.2 (fun p => E.rosterPi_nonneg p)
    (fun p hp => E.rosterPi_le_bt hp) (d / C.Cbox)

/-- **(70′) on the run** (IB 6.4 l.1276–1279; BW 17): under (68) with its bond halo,
`d(Q_B, halo S⁰_{≠B}) ≥ d_*m > 0`, for a coordinate in `Q_B`,
`|∂_xG_B| ≤ 2Σ_{p ≥ τm}Π_x(p) ≤ 3b̃^{τm}`, `τ = min(1, d_*/C_♯)`. -/
theorem w8_70 [Fintype N] {m : ℕ} (hF' : ∀ β, E.alt β → ∃ p, E.kind β = .graded p ∧ m < p)
    {QB : Set ℤ} {dstar : ℝ} (hpos : 0 < dstar * m)
    (h68 : ∀ q ∈ QB, ∀ s ∈ I1Step.halo E.S0, dstar * m ≤ |((q - s : ℤ) : ℝ)|)
    (hx : R.xb ∈ QB) (hbt : 0 < C.bt) :
    |E.dF| ≤ 2 * ∑' k : ℕ, E.toRoster.Pi () (max 1 ⌈min 1 (dstar / C.Cbox) * m⌉₊ + k) ∧
      |E.dF| ≤ 3 * C.bt ^ (min 1 (dstar / C.Cbox) * m) := by
  have h1 := I1Step.step17_tsum E.toRoster (E.toChangeAt m hF') (x := ()) hpos h68 hx
  refine ⟨h1, h1.trans ?_⟩
  exact I1G1.two_tail_le_rpow hbt C.hbt.2 (fun p => E.rosterPi_nonneg p)
    (fun p hp => E.rosterPi_le_bt hp) _

open Classical in
/-- The graded items' share of the bound: `Σ_{β graded} 2‖∂β‖ ≤ 2π_x ≤ 1`. -/
theorem graded_le [Fintype N] :
    ∑ β ∈ Finset.univ.filter (fun β => ∃ p, E.kind β = .graded p), 2 * ‖R.der (E.nm β)‖ ≤ 1 := by
  classical
  have h := I1BW4.w7_sum R
  have hsub : (Finset.univ.filter (fun β => ∃ p, E.kind β = .graded p)).image E.nm ⊆
      Finset.univ.filter fun m => R.pt m = true := fun m hm => by
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_filter] at hβ ⊢
    obtain ⟨p, hp⟩ := hβ.2
    exact ⟨Finset.mem_univ _, (E.kind_graded β p hp).1⟩
  have h2 : ∑ β ∈ Finset.univ.filter (fun β => ∃ p, E.kind β = .graded p), ‖R.der (E.nm β)‖ ≤
      1 / 2 := by
    have h3 : ∑ m ∈ (Finset.univ.filter (fun β => ∃ p, E.kind β = .graded p)).image E.nm,
        ‖R.der m‖ = ∑ β ∈ Finset.univ.filter (fun β => ∃ p, E.kind β = .graded p),
          ‖R.der (E.nm β)‖ := Finset.sum_image (fun a _ b _ h => E.nm_inj h)
    rw [← h3]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _).trans h
  rw [← Finset.mul_sum]
  linarith

/-- **(66′) (b) on the run** (IB 6.3 l.1169; BW 09): `|∂_xF| ≤ 2 + 2π_x ≤ 3`. -/
theorem w8_66b [Fintype N] : |E.dF| ≤ 3 := by
  classical
  refine E.bound.trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun β => ∃ p, E.kind β = .graded p)]
  have hg : ∑ β ∈ Finset.univ.filter (fun β => ∃ p, E.kind β = .graded p), E.con β () ≤ 1 :=
    (Finset.sum_le_sum fun β _ => E.con_le β).trans E.graded_le
  have hb : ∑ β ∈ Finset.univ.filter (fun β => ¬ ∃ p, E.kind β = .graded p), E.con β () ≤ 2 := by
    set sb := Finset.univ.filter (fun β => ¬ ∃ p, E.kind β = .graded p)
    have hbare : ∀ β ∈ sb, R.con (E.nm β) = .bare := fun β hβ => by
      rw [Finset.mem_filter, not_exists] at hβ
      exact E.kind_bare β hβ.2
    have hle : ∑ β ∈ sb, E.con β () ≤ ∑ β ∈ sb, 2 * ‖R.der (E.nm β)‖ :=
      Finset.sum_le_sum fun β _ => E.con_le β
    -- only bare items: their sum is at most one (one bare atom depends on `x`)
    have h1 : ∑ β ∈ sb, ‖R.der (E.nm β)‖ ≤ 1 := by
      rcases (sb.filter fun β => R.der (E.nm β) ≠ 0).eq_empty_or_nonempty with he | ⟨β₀, hβ₀⟩
      · have : ∑ β ∈ sb, ‖R.der (E.nm β)‖ = 0 := by
          refine Finset.sum_eq_zero fun β hβ => ?_
          by_contra hne
          have hd : R.der (E.nm β) ≠ 0 := fun h => hne (by rw [h, norm_zero])
          have : β ∈ sb.filter fun β => R.der (E.nm β) ≠ 0 := Finset.mem_filter.mpr ⟨hβ, hd⟩
          rw [he] at this
          exact Finset.notMem_empty β this
        rw [this]
        norm_num
      · rw [Finset.mem_filter] at hβ₀
        have : ∑ β ∈ sb, ‖R.der (E.nm β)‖ = ‖R.der (E.nm β₀)‖ := by
          refine Finset.sum_eq_single β₀ (fun β hβ hne => ?_) (fun h => absurd hβ₀.1 h)
          by_contra hb
          have hd : R.der (E.nm β) ≠ 0 := fun h => hb (by rw [h, norm_zero])
          exact hne (E.nm_inj (R.bare_one _ _ (hbare β hβ) (hbare β₀ hβ₀.1) hd hβ₀.2))
        rw [this]
        exact R.bare_der _ (hbare β₀ hβ₀.1)
    rw [← Finset.mul_sum] at hle
    linarith
  linarith

end Ref

end I1BStep
