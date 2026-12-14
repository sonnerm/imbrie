import imbrie.PVShell
import imbrie.PXWeak

/-! # PX · T2 (a), (d), the bare buffer of a shell, and (f) (work order §2, T2; decision D1)

* `T2a`: the admissible shells sum to `A_g` in `Op L`. Route: `A_g` is skew (`χ` even, `g^off`
  Hermitian), so `antisym A_g = A_g`; `A_g = pull (full f_δ (lift g^off))` (`pull_ofScalar_lift`,
  `pvFrame_E`); in PV's model the admissible indices carry all of `full` (`sum_admissible`:
  `PV.Frame.full_eq_conn` with the window to the box, the filter drops only shells that vanish
  by `Δ_left_eq`/`Δ_right_eq`). PV's hypotheses from `WellFormed`: `frame_local` ((J2)),
  `frame_bareBuffer` ((J5) for bare atoms, disjoint supports for tables (J8)), `frame_conv`.
* `T2d_supp`, `T2d_buffer`: for any real multipliers and any finite family of indices,
  `g^off + [Σ c_t A_t, D]` is the pull of a PV matrix that is `Good B₁` (`Zres_good`): the shells
  are `Good B₁` (`PV.Frame.shells_good`), adjoints of `Good` matrices are `Good`
  (`good_conjTranspose`), `comm_local`; `B₁ ⊆ B_g` (`B₁_sub_base`: one layer inside two).
* `T2b_buffer`, `T2f`: entrywise. Every shell is `antisym (pull (ofScalar s (lift g^off)))`,
  so a diagonal atom commutes with `A_t` as soon as it takes equal values at the two ends of
  every nonzero entry of `g^off` (`EC`, `EC_A`). Bare atoms not inside `I(Σ_g)`: (J5).
  Atoms supported off `I(Σ_g)` (tables in cells off `Σ_g`, positive atoms not meeting `Σ_g`):
  `g^off` flips only inside `I(Σ_g)`. Hence `T2f` holds as frozen (see `PXShellA_notes.md`).

Helpers are in `PX.ShellA` (names chosen not to collide with `PXShellB`). -/

set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open Finset

namespace PX
open MBL Matrix ImbrieModel

namespace ShellA

/-! ### Entrywise commutation with a diagonal operator -/

/-- `d` takes equal diagonal values at the two ends of every nonzero entry of `M`. -/
def EC {L : ℕ} (d M : Op L) : Prop := ∀ u v, M u v ≠ 0 → d u u = d v v

theorem commute_of_EC {L : ℕ} {d M : Op L} (hd : d.IsDiag) (h : EC d M) : Commute d M := by
  have e : d = Matrix.diagonal d.diag := (Matrix.IsDiag.diagonal_diag hd).symm
  show d * M = M * d
  rw [e]
  ext u v
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hm : M u v = 0
  · simp [hm]
  · simp only [Matrix.diag_apply]
    rw [h u v hm, mul_comm]

theorem EC_of_commute {L : ℕ} {d M : Op L} (hd : d.IsDiag) (h : Commute d M) : EC d M := by
  intro u v hm
  have e : d = Matrix.diagonal d.diag := (Matrix.IsDiag.diagonal_diag hd).symm
  have h2 := congrFun (congrFun h.eq u) v
  rw [e, Matrix.diagonal_mul, Matrix.mul_diagonal] at h2
  simp only [Matrix.diag_apply] at h2
  have : M u v * (d u u - d v v) = 0 := by linear_combination h2
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hm
  · exact sub_eq_zero.mp h0

/-- The off-diagonal part keeps the entrywise condition. -/
theorem EC_goff {L : ℕ} {d F : Op L} (h : EC d F) : EC d (F - pinch F) := by
  intro u v hm
  by_cases huv : u = v
  · rw [huv]
  · apply h u v
    intro h0
    apply hm
    simp [pinch, Matrix.diagonal_apply_ne _ huv, h0]

/-- A diagonal supported on `S` satisfies the entrywise condition for any `M` whose nonzero
entries agree on `S`. -/
theorem EC_of_agree {L : ℕ} {S : Finset (Fin L)} {d M : Op L} (hd : MFI.SupportedOn S d)
    (h : ∀ u v, M u v ≠ 0 → ∀ x ∈ S, u x = v x) : EC d M :=
  fun u v hm => CrowdedRun.diagonal_reads hd u v (h u v hm)

theorem EC_antisym {L : ℕ} {d B : Op L} (h : EC d B) : EC d (antisym B) := by
  intro u v hm
  by_cases h1 : B u v = 0
  · by_cases h2 : B v u = 0
    · exfalso; apply hm
      simp [antisym, Matrix.sub_apply, Matrix.conjTranspose_apply, h1, h2]
    · exact (h v u h2).symm
  · exact h u v h1

theorem EC_ofScalar_pull {L : ℕ} (Pt : Partition L) {d W : Op L}
    (s : Transfer.Cfg Pt → Transfer.Cfg Pt → ℝ) (h : EC d W) :
    EC d (Transfer.pull Pt (PV.ofScalar s (Transfer.lift Pt W))) := by
  intro u v hm
  apply h u v
  intro h0; apply hm
  rw [Transfer.pull_ofScalar_lift, h0, mul_zero]

/-- Every PV shell is an entrywise scalar multiple of the matrix it is built from. -/
theorem pv_ofScalar {n : ℕ} {σ : Type*} {ι : Type} [Fintype ι] (F : PV.Frame n σ ι)
    (f : ℝ → ℝ) (W : PV.Mat n σ) (t : ShellIx ι) : ∃ s, t.pv F f W = PV.ofScalar s W := by
  cases t <;> exact ⟨_, rfl⟩

theorem EC_A {L : ℕ} (P : Params) (X : State L) (i : X.ord.idx) (t : ShellIx X.aIdx) {d : Op L}
    (h : EC d (Weak.goff X i)) : EC d (Weak.A P X i t) := by
  obtain ⟨s, hs⟩ := pv_ofScalar (Weak.frame X i) (Weak.fd P X i)
    (Transfer.lift X.part (Weak.goff X i)) t
  unfold Weak.A
  rw [hs]
  exact EC_antisym (EC_ofScalar_pull _ s h)

/-! ### Supports from well-formedness -/

section WF
variable {L : ℕ} {P : Params} {ω : Disorder} {o : ℤ} {X : State L}

theorem atom_supported (hX : WellFormed P ω o X) (j : X.aIdx) :
    MFI.SupportedOn (X.part.phys (X.atom j).book) (X.atom j).op := by
  rcases hk : (X.atom j).kind with src | ⟨p, x, α, I0⟩ | ⟨K, ρ⟩
  · obtain ⟨hop, hb⟩ := hX.j0.bare j src hk
    rw [hop, hb]
    exact (bareTerm_supported ω o src).mono (X.part.subset_phys_meeting _)
  · exact (hX.j2.pos j p x α I0 hk).1
  · obtain ⟨c, hb, hs, -⟩ := hX.j8.table j K ρ hk
    rw [hb, X.part.phys_singleton]
    exact hs

theorem goff_supported (hX : WellFormed P ω o X) (i : X.ord.idx) :
    MFI.SupportedOn (X.part.phys (X.ord.entry i).book) (Weak.goff X i) := by
  have h := (hX.j2.ord i).1
  exact h.sub (CrowdedRun.diagonal_supported h)

/-- The nonzero entries of `g^off` flip only inside `I(Σ_g)`. -/
theorem goff_agree (hX : WellFormed P ω o X) (i : X.ord.idx) (u v : Config L)
    (h : Weak.goff X i u v ≠ 0) : ∀ x ∉ X.part.phys (X.ord.entry i).book, u x = v x := by
  by_contra hn
  exact h ((CrowdedRun.entries_of_support (goff_supported hX i)).zero u v hn)

theorem not_sub_of_bare (hX : WellFormed P ω o X) {j : X.aIdx} {src : Fin L ⊕ Fin (L + 1)}
    (hj : (X.atom j).kind = .bare src) {K : Finset (Fin X.part.n)}
    (h : ¬ bareSites src ⊆ X.part.phys K) : ¬ (X.atom j).book ⊆ K := by
  intro hs
  apply h
  rw [(hX.j0.bare j src hj).2] at hs
  exact (X.part.subset_phys_meeting _).trans (X.part.phys_mono hs)

/-- A diagonal operator supported off `I(Σ_g)` satisfies the entrywise condition for `g^off`. -/
theorem EC_goff_of_disjoint (hX : WellFormed P ω o X) (i : X.ord.idx) {S : Finset (Fin L)}
    {d : Op L} (hd : MFI.SupportedOn S d) (hS : Disjoint S (X.part.phys (X.ord.entry i).book)) :
    EC d (Weak.goff X i) :=
  EC_of_agree hd fun u v h x hx =>
    goff_agree hX i u v h x (Finset.disjoint_left.mp hS hx)

/-- A bare atom not inside `I(Σ_g)` satisfies the entrywise condition for `g^off` ((J5)). -/
theorem EC_goff_bare (hX : WellFormed P ω o X) (i : X.ord.idx) {j : X.aIdx}
    {src : Fin L ⊕ Fin (L + 1)} (hj : (X.atom j).kind = .bare src)
    (hout : ¬ bareSites src ⊆ X.part.phys (X.ord.entry i).book) :
    EC (X.atom j).op (Weak.goff X i) :=
  EC_goff (EC_of_commute (hX.j9.diag j) (hX.j5.ord j src i hj hout))

theorem book_sub_tBook (X : State L) (i : X.ord.idx) (t : ShellIx X.aIdx) :
    (X.ord.entry i).book ⊆ Weak.tBook X i t := Finset.subset_union_left

theorem disjoint_phys {K K' : Finset (Fin X.part.n)} (h : Disjoint K K') :
    Disjoint (X.part.phys K) (X.part.phys K') := by
  rw [Finset.disjoint_left] at h ⊢
  intro x hx hx'
  rw [Partition.mem_phys] at hx hx'
  exact h hx hx'

end WF

/-! ### PV: the admissible shells sum to the full inverse -/

section PVsum
variable {n : ℕ} {σ : Type*} {ι : Type} [Fintype ι] (F : PV.Frame n σ ι) (f : ℝ → ℝ)
  (W : PV.Mat n σ)

theorem oneL_zero {l : ℕ} {j : ι} (h : ¬ ∃ i ∈ (F.atom j).sup, i.val + l + 1 = F.p) :
    F.oneL f W l j = 0 := by
  push Not at h
  ext u v
  simp [PV.Frame.oneL, PV.ofScalar, PV.Frame.eI, F.Δ_left_eq h]

theorem oneR_zero {r : ℕ} {j : ι} (h : ¬ ∃ i ∈ (F.atom j).sup, i.val = F.q + r + 1) :
    F.oneR f W r j = 0 := by
  push Not at h
  ext u v
  simp [PV.Frame.oneR, PV.ofScalar, PV.Frame.bI, F.Δ_right_eq h]

theorem mixD_zero {l r : ℕ} {j : ι} (h : ¬ ((∃ i ∈ (F.atom j).sup, i.val + l + 1 = F.p) ∧
    ∃ i ∈ (F.atom j).sup, i.val = F.q + r + 1)) : F.mixD f W l r j = 0 := by
  rw [not_and_or] at h
  ext u v
  rcases h with h | h
  · push Not at h
    simp [PV.Frame.mixD, PV.ofScalar, PV.Frame.dI, F.Δ_left_eq h]
  · push Not at h
    simp [PV.Frame.mixD, PV.ofScalar, PV.Frame.dI, F.Δ_right_eq h]

theorem mixBC_zero {l r : ℕ} {j k : ι} (h : ¬ ((∃ i ∈ (F.atom j).sup, i.val = F.q + r + 1) ∧
    ∃ i ∈ (F.atom k).sup, i.val + l + 1 = F.p)) : F.mixBC f W l r j k = 0 := by
  rw [not_and_or] at h
  ext u v
  rcases h with h | h
  · push Not at h
    simp [PV.Frame.mixBC, PV.ofScalar, PV.Frame.bI, F.Δ_right_eq h]
  · push Not at h
    simp [PV.Frame.mixBC, PV.ofScalar, PV.Frame.cI, PV.Frame.eI, F.Δ_left_eq h]

theorem mixBE_zero {l r : ℕ} {j k : ι} (h : ¬ ((∃ i ∈ (F.atom j).sup, i.val = F.q + r + 1) ∧
    ∃ i ∈ (F.atom k).sup, i.val + l + 1 = F.p)) : F.mixBE f W l r j k = 0 := by
  rw [not_and_or] at h
  ext u v
  rcases h with h | h
  · push Not at h
    simp [PV.Frame.mixBE, PV.ofScalar, PV.Frame.bI, F.Δ_right_eq h]
  · push Not at h
    simp [PV.Frame.mixBE, PV.ofScalar, PV.Frame.eI, F.Δ_left_eq h]

/-- **The core of `T2a` in PV's model.** The admissible indices (window to the box, connectors
reading the new cell) carry the whole full inverse: the filter drops only zero shells. -/
theorem sum_admissible {pos : Set ι} (hW : PV.Local F.P W) (h07 : F.BareBuffer pos W)
    (hq : F.q < n) :
    ∑ t ∈ ShellIx.admissible F (F.conn pos), t.pv F f W = F.full f W := by
  have hfull : ∀ j ∈ F.conn pos, (F.atom j).sup ⊆ F.win F.p (n - 1 - F.q) := by
    intro j _ x _
    rw [PV.Frame.mem_win]
    have := x.isLt
    omega
  rw [F.full_eq_conn hW h07 f hfull]
  unfold ShellIx.admissible
  dsimp only
  have e1 : ∑ t ∈ ((range F.p ×ˢ F.conn pos).filter
      (fun x => ∃ i ∈ (F.atom x.2).sup, i.val + x.1 + 1 = F.p)).image
      (fun x => ShellIx.oneL x.1 x.2), t.pv F f W =
      ∑ l ∈ range F.p, ∑ j ∈ F.conn pos, F.oneL f W l j := by
    rw [sum_image (fun x _ y _ h => by simp only [ShellIx.oneL.injEq] at h; exact Prod.ext h.1 h.2)]
    rw [sum_filter_of_ne (fun x _ hx => by
      by_contra hc; exact hx (oneL_zero F f W hc)), sum_product]
    rfl
  have e2 : ∑ t ∈ ((range (n - 1 - F.q) ×ˢ F.conn pos).filter
      (fun x => ∃ i ∈ (F.atom x.2).sup, i.val = F.q + x.1 + 1)).image
      (fun x => ShellIx.oneR x.1 x.2), t.pv F f W =
      ∑ r ∈ range (n - 1 - F.q), ∑ j ∈ F.conn pos, F.oneR f W r j := by
    rw [sum_image (fun x _ y _ h => by simp only [ShellIx.oneR.injEq] at h; exact Prod.ext h.1 h.2)]
    rw [sum_filter_of_ne (fun x _ hx => by
      by_contra hc; exact hx (oneR_zero F f W hc)), sum_product]
    rfl
  have e3 : ∑ t ∈ ((range F.p ×ˢ range (n - 1 - F.q) ×ˢ F.conn pos).filter
      (fun x => (∃ i ∈ (F.atom x.2.2).sup, i.val + x.1 + 1 = F.p) ∧
        ∃ i ∈ (F.atom x.2.2).sup, i.val = F.q + x.2.1 + 1)).image
      (fun x => ShellIx.mixD x.1 x.2.1 x.2.2), t.pv F f W =
      ∑ l ∈ range F.p, ∑ r ∈ range (n - 1 - F.q), ∑ j ∈ F.conn pos, F.mixD f W l r j := by
    rw [sum_image (fun x _ y _ h => by
      simp only [ShellIx.mixD.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2))]
    rw [sum_filter_of_ne (fun x _ hx => by
      by_contra hc; exact hx (mixD_zero F f W hc)), sum_product]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_product]
    rfl
  have e4 : ∑ t ∈ ((range F.p ×ˢ range (n - 1 - F.q) ×ˢ F.conn pos ×ˢ F.conn pos).filter
      (fun x => (∃ i ∈ (F.atom x.2.2.1).sup, i.val = F.q + x.2.1 + 1) ∧
        ∃ i ∈ (F.atom x.2.2.2).sup, i.val + x.1 + 1 = F.p)).image
      (fun x => ShellIx.mixBC x.1 x.2.1 x.2.2.1 x.2.2.2), t.pv F f W =
      ∑ l ∈ range F.p, ∑ r ∈ range (n - 1 - F.q), ∑ j ∈ F.conn pos, ∑ k ∈ F.conn pos,
        F.mixBC f W l r j k := by
    rw [sum_image (fun x _ y _ h => by
      simp only [ShellIx.mixBC.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2)))]
    rw [sum_filter_of_ne (fun x _ hx => by
      by_contra hc; exact hx (mixBC_zero F f W hc)), sum_product]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_product]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_product]
    rfl
  have e5 : ∑ t ∈ ((range F.p ×ˢ range (n - 1 - F.q) ×ˢ F.conn pos ×ˢ F.conn pos).filter
      (fun x => (∃ i ∈ (F.atom x.2.2.1).sup, i.val = F.q + x.2.1 + 1) ∧
        ∃ i ∈ (F.atom x.2.2.2).sup, i.val + x.1 + 1 = F.p)).image
      (fun x => ShellIx.mixBE x.1 x.2.1 x.2.2.1 x.2.2.2), t.pv F f W =
      ∑ l ∈ range F.p, ∑ r ∈ range (n - 1 - F.q), ∑ j ∈ F.conn pos, ∑ k ∈ F.conn pos,
        F.mixBE f W l r j k := by
    rw [sum_image (fun x _ y _ h => by
      simp only [ShellIx.mixBE.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2)))]
    rw [sum_filter_of_ne (fun x _ hx => by
      by_contra hc; exact hx (mixBE_zero F f W hc)), sum_product]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_product]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_product]
    rfl
  rw [sum_union, sum_union, sum_union, sum_union, sum_union, sum_singleton, e1, e2, e3, e4, e5]
  · simp only [ShellIx.pv, sum_add_distrib]
    abel
  all_goals
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨x, -, rfl⟩ := mem_image.1 hb
    simp only [mem_union, mem_singleton, mem_image, reduceCtorEq, and_false,
      exists_false, or_self] at ha

end PVsum

/-! ### The frame of a principal: hypotheses of PV from well-formedness -/

section Frame
variable {L : ℕ} {P : Params} {ω : Disorder} {o : ℤ} {X : State L}

theorem pv_mem_shells {n : ℕ} {σ : Type*} {ι : Type} [Fintype ι] (F : PV.Frame n σ ι)
    (f : ℝ → ℝ) (W : PV.Mat n σ) (t : ShellIx ι) : t.pv F f W ∈ F.shells f W := by
  cases t with
  | base => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
  | oneL l j => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(l, j), rfl⟩))))
  | oneR r j => exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(r, j), rfl⟩)))
  | mixD l r j => exact Or.inl (Or.inl (Or.inr ⟨(l, r, j), rfl⟩))
  | mixBC l r j k => exact Or.inl (Or.inr ⟨(l, r, j, k), rfl⟩)
  | mixBE l r j k => exact Or.inr ⟨(l, r, j, k), rfl⟩

theorem meeting_sub {K : Finset (Fin X.part.n)} {S : Finset (Fin L)} (h : S ⊆ X.part.phys K) :
    X.part.meeting S ⊆ K := by
  intro c hc
  simp only [Partition.meeting, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  obtain ⟨x, hx⟩ := hc
  rw [Finset.mem_inter] at hx
  have := h hx.2
  rw [Partition.mem_phys, X.part.cellOf_eq hx.1] at this
  exact this

theorem frame_P (hX : WellFormed P ω o X) (i : X.ord.idx) :
    (Weak.frame X i).P = (X.ord.entry i).book :=
  X.pvFrame_P (hX.j2.ord i).2.2

theorem frame_q_lt (hX : WellFormed P ω o X) (i : X.ord.idx) : (Weak.frame X i).q < X.part.n := by
  have hne := (hX.j2.ord i).2.2.1
  show PX.hi (X.ord.entry i).book < X.part.n
  simp only [PX.hi, hne, ↓reduceDIte]
  exact ((X.ord.entry i).book.max' hne).isLt

theorem frame_local (hX : WellFormed P ω o X) (i : X.ord.idx) :
    PV.Local (Weak.frame X i).P (Transfer.lift X.part (Weak.goff X i)) := by
  rw [frame_P hX i]
  exact Transfer.lift_local _ (goff_supported hX i)

/-- An atom satisfying the entrywise condition for `W` commutes with `lift W` in PV's sense. -/
theorem commutes_of_EC (hX : WellFormed P ω o X) {i : X.ord.idx} {j : X.aIdx} {W : Op L}
    (h : EC (X.atom j).op W) :
    PV.Commutes ((Weak.frame X i).atom j) (Transfer.lift X.part W) :=
  Transfer.commutes_lift _ (hX.j9.diag j) (atom_supported hX j)
    (commute_of_EC (hX.j9.diag j) h)

/-- Point 07 (`PV.Frame.BareBuffer`) for the lifted `g^off`: (J5) for bare atoms, disjoint
supports for tables. -/
theorem frame_bareBuffer (hX : WellFormed P ω o X) (i : X.ord.idx) :
    (Weak.frame X i).BareBuffer X.posSet (Transfer.lift X.part (Weak.goff X i)) := by
  intro j hj hs
  rw [frame_P hX i] at hs
  change ¬ (X.atom j).book ⊆ (X.ord.entry i).book at hs
  apply commutes_of_EC hX
  rcases hk : (X.atom j).kind with src | ⟨p, x, α, I0⟩ | ⟨K, ρ⟩
  · apply EC_goff_bare hX i hk
    intro h
    apply hs
    rw [(hX.j0.bare j src hk).2]
    exact meeting_sub h
  · exact absurd ⟨p, x, α, I0, hk⟩ hj
  · apply EC_goff_of_disjoint hX i (atom_supported hX j)
    apply disjoint_phys
    obtain ⟨c, hb, -, -⟩ := hX.j8.table j K ρ hk
    rw [hb, Finset.disjoint_singleton_left]
    intro hc
    apply hs
    rw [hb]
    exact Finset.singleton_subset_iff.mpr hc

theorem frame_conv (hX : WellFormed P ω o X) (i : X.ord.idx) :
    ∀ j ∈ X.posSet, PV.IsIval ((Weak.frame X i).atom j).sup := by
  rintro j ⟨p, x, α, I0, hk⟩
  exact (hX.j2.pos j p x α I0 hk).2.2.1.2

theorem B₁_sub_base (hX : WellFormed P ω o X) (i : X.ord.idx) :
    (Weak.frame X i).B₁ X.posSet ⊆ Weak.base X i := by
  refine subset_trans ?_ Finset.subset_union_left
  intro x hx
  simp only [PV.Frame.B₁, PV.Frame.conn, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_univ, true_and] at hx
  rw [frame_P hX i] at hx
  rcases hx with hx | ⟨j, ⟨hj, y, hy, hyP⟩, hx⟩
  · exact Finset.mem_union_left _ hx
  · apply Finset.mem_union_right
    rw [Finset.mem_biUnion]
    refine ⟨j, ?_, hx⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hj, y, Finset.mem_inter.mpr ⟨hy, hyP⟩⟩

theorem atom_diag_real (hX : WellFormed P ω o X) (j : X.aIdx) (u : Config L) :
    (X.atom j).op u u = (((X.atom j).op u u).re : ℂ) := by
  have h := (hX.j0.atom_herm j).apply u u
  exact ((Complex.conj_eq_iff_re).mp h).symm

theorem D_eq (hX : WellFormed P ω o X) (i : X.ord.idx) :
    X.D = Matrix.diagonal fun u =>
      (((Weak.frame X i).E (Transfer.enc X.part u) : ℝ) : ℂ) := by
  ext u v
  by_cases huv : u = v
  · subst huv
    rw [Matrix.diagonal_apply_eq, Weak.frame, X.pvFrame_E (atom_supported hX)]
    apply Complex.ext
    · simp
    · simp only [Complex.ofReal_im, State.D, Matrix.sum_apply, Complex.im_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [atom_diag_real hX j u, Complex.ofReal_im]
  · rw [Matrix.diagonal_apply_ne _ huv, State.D, Matrix.sum_apply]
    exact Finset.sum_eq_zero fun j _ => hX.j9.diag j huv

end Frame

/-! ### Adjoints keep PV's `Good` property -/

section Good
variable {n : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ] {ι : Type} [Fintype ι]
  (F : PV.Frame n σ ι)

theorem agreeOff_symm {S : Finset (Fin n)} {u v : PV.Cfg n σ} (h : PV.AgreeOff S u v) :
    PV.AgreeOff S v u := fun i hi => (h i hi).symm

theorem local_conjTranspose {S : Finset (Fin n)} {Y : PV.Mat n σ} (h : PV.Local S Y) :
    PV.Local S Yᴴ := by
  constructor
  · intro u v huv
    rw [Matrix.conjTranspose_apply, h.zero v u (fun h' => huv (agreeOff_symm h')), star_zero]
  · intro u v huv w
    rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, h.splice v u (agreeOff_symm huv)]

theorem good_conjTranspose {B : Finset (Fin n)} {Y : PV.Mat n σ} (h : F.Good B Y) :
    F.Good B Yᴴ := by
  refine ⟨local_conjTranspose h.loc, fun j hj u v huv => ?_⟩
  rw [Matrix.conjTranspose_apply] at huv
  exact (h.comm j hj v u (fun h0 => huv (by rw [h0, star_zero]))).symm

end Good

/-! ### `T2a`: the pull of the full inverse, skewness of `A_g` -/

section Ag
variable {L : ℕ} {P : Params} {ω : Disorder} {o : ℤ} {X : State L}

theorem antisym_sum {ι : Type*} (s : Finset ι) (B : ι → Op L) :
    antisym (∑ t ∈ s, B t) = ∑ t ∈ s, antisym (B t) := by
  simp only [antisym, Matrix.conjTranspose_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]

theorem pull_full (hX : WellFormed P ω o X) (i : X.ord.idx) :
    Transfer.pull X.part ((Weak.frame X i).full (Weak.fd P X i)
      (Transfer.lift X.part (Weak.goff X i))) = Weak.Ag P X i := by
  ext u v
  rw [PV.Frame.full, Transfer.pull_ofScalar_lift, Weak.frame,
    X.pvFrame_E (atom_supported hX), X.pvFrame_E (atom_supported hX)]
  rfl

theorem goff_herm (hX : WellFormed P ω o X) (i : X.ord.idx) : (Weak.goff X i)ᴴ = Weak.goff X i := by
  have h := (hX.j0.ord i).1
  have hd : (pinch (X.ord.entry i).op)ᴴ = pinch (X.ord.entry i).op := by
    unfold pinch
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext s
    exact h.apply s s
  unfold Weak.goff Weak.gd
  rw [Matrix.conjTranspose_sub, h.eq, hd]

theorem fd_neg (i : X.ord.idx) (x : ℝ) : Weak.fd P X i (-x) = - Weak.fd P X i x := by
  unfold Weak.fd
  exact fW_neg _ _ _

theorem Ag_skew (hX : WellFormed P ω o X) (i : X.ord.idx) : (Weak.Ag P X i)ᴴ = - Weak.Ag P X i := by
  ext u v
  have hg := congrFun (congrFun (goff_herm hX i) u) v
  rw [Matrix.conjTranspose_apply] at hg
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Weak.Ag, AHMultiplier.schur, star_mul',
    hg, Complex.star_def, Complex.conj_ofReal]
  rw [show Weak.eref X v - Weak.eref X u = -(Weak.eref X u - Weak.eref X v) by ring, fd_neg]
  push_cast
  ring

theorem antisym_Ag (hX : WellFormed P ω o X) (i : X.ord.idx) :
    antisym (Weak.Ag P X i) = Weak.Ag P X i := by
  unfold antisym
  rw [Ag_skew hX i, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
  norm_num

end Ag

/-! ### `T2d`: the residual in PV's model -/

section Res
variable {L : ℕ} {P : Params} {ω : Disorder} {o : ℤ} {X : State L}

/-- The antisymmetrized combination of shells, in PV's model. -/
def Ycomb (P : Params) (X : State L) (i : X.ord.idx) (c : ShellIx X.aIdx → ℝ)
    (T : Finset (ShellIx X.aIdx)) : Transfer.Mat X.part :=
  ∑ t ∈ T, ((c t : ℝ) : ℂ) • ((1 / 2 : ℂ) •
    (t.pv (Weak.frame X i) (Weak.fd P X i) (Transfer.lift X.part (Weak.goff X i)) -
      (t.pv (Weak.frame X i) (Weak.fd P X i) (Transfer.lift X.part (Weak.goff X i)))ᴴ))

theorem pull_Ycomb (i : X.ord.idx) (c : ShellIx X.aIdx → ℝ) (T : Finset (ShellIx X.aIdx)) :
    Transfer.pull X.part (Ycomb P X i c T) = ∑ t ∈ T, ((c t : ℝ) : ℂ) • Weak.A P X i t := by
  unfold Ycomb Weak.A antisym
  rw [Transfer.pull_sum]
  rfl

theorem Ycomb_good (hX : WellFormed P ω o X) (i : X.ord.idx) (c : ShellIx X.aIdx → ℝ)
    (T : Finset (ShellIx X.aIdx)) :
    (Weak.frame X i).Good ((Weak.frame X i).B₁ X.posSet) (Ycomb P X i c T) := by
  have hs : ∀ t : ShellIx X.aIdx, t.pv (Weak.frame X i) (Weak.fd P X i)
      (Transfer.lift X.part (Weak.goff X i)) ∈ (Weak.frame X i).goodSub ((Weak.frame X i).B₁ X.posSet) :=
    fun t => (Weak.frame X i).shells_good (frame_local hX i) (frame_bareBuffer hX i)
      (frame_conv hX i) (Weak.fd P X i) (pv_mem_shells _ _ _ t)
  have hm : Ycomb P X i c T ∈ (Weak.frame X i).goodSub ((Weak.frame X i).B₁ X.posSet) := by
    apply Submodule.sum_mem
    intro t _
    apply Submodule.smul_mem
    apply Submodule.smul_mem
    exact Submodule.sub_mem _ (hs t) (good_conjTranspose _ (hs t))
  exact hm

theorem pull_comm_Dm (hX : WellFormed P ω o X) (i : X.ord.idx) (Y : Transfer.Mat X.part) :
    Transfer.pull X.part (Y * (Weak.frame X i).Dm - (Weak.frame X i).Dm * Y) =
      comm (Transfer.pull X.part Y) X.D := by
  rw [D_eq hX i]
  ext u v
  simp only [Transfer.pull, comm, PV.Frame.Dm, Matrix.sub_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul]

/-- The PV residual `lift g^off + [Y, D]`. -/
def Zres (P : Params) (X : State L) (i : X.ord.idx) (c : ShellIx X.aIdx → ℝ)
    (T : Finset (ShellIx X.aIdx)) : Transfer.Mat X.part :=
  Transfer.lift X.part (Weak.goff X i) +
    (Ycomb P X i c T * (Weak.frame X i).Dm - (Weak.frame X i).Dm * Ycomb P X i c T)

theorem pull_Zres (hX : WellFormed P ω o X) (i : X.ord.idx) (c : ShellIx X.aIdx → ℝ)
    (T : Finset (ShellIx X.aIdx)) :
    Transfer.pull X.part (Zres P X i c T) =
      Weak.goff X i + comm (∑ t ∈ T, ((c t : ℝ) : ℂ) • Weak.A P X i t) X.D := by
  unfold Zres
  rw [Transfer.pull_add, Transfer.pull_lift, pull_comm_Dm hX i, pull_Ycomb]

theorem Zres_good (hX : WellFormed P ω o X) (i : X.ord.idx) (c : ShellIx X.aIdx → ℝ)
    (T : Finset (ShellIx X.aIdx)) :
    (Weak.frame X i).Good ((Weak.frame X i).B₁ X.posSet) (Zres P X i c T) := by
  set F := Weak.frame X i
  have hY := Ycomb_good hX i c T
  have h1 : Transfer.lift X.part (Weak.goff X i) ∈ F.goodSub (F.B₁ X.posSet) :=
    ⟨(frame_local hX i).mono (F.P_sub_B₁ _),
      fun j hj => F.commutes_outside (frame_local hX i) (frame_bareBuffer hX i) hj⟩
  have h2 : (Ycomb P X i c T * F.Dm - F.Dm * Ycomb P X i c T) ∈ F.goodSub (F.B₁ X.posSet) := by
    refine ⟨F.comm_local hY, fun j hj u v h => hY.comm j hj u v ?_⟩
    intro h0
    apply h
    rw [F.comm_apply, h0, zero_mul]
  exact Submodule.add_mem _ h1 h2

end Res

end ShellA

open ShellA

variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

section T2
variable {X : State L} (hP : P.Valid) (hX : WellFormed P ω o X) {i : X.ord.idx}
  (hi : i ∈ Weak.short P X)
include hP hX hi

theorem T2a : ∑ t ∈ Weak.shells X i, Weak.A P X i t = Weak.Ag P X i := by
  have hsum := sum_admissible (Weak.frame X i) (Weak.fd P X i)
    (Transfer.lift X.part (Weak.goff X i)) (frame_local hX i) (frame_bareBuffer hX i)
    (frame_q_lt hX i)
  unfold Weak.A
  rw [← antisym_sum, ← Transfer.pull_sum]
  unfold Weak.shells Weak.conn
  rw [hsum, pull_full hX i, antisym_Ag hX i]

set_option linter.unusedVariables false in
theorem T2d_supp (c : ShellIx X.aIdx → ℝ) (T : Finset (ShellIx X.aIdx))
    (hT : T ⊆ Weak.shells X i) :
    MFI.SupportedOn (X.part.phys (Weak.base X i))
      (Weak.goff X i + comm (∑ t ∈ T, ((c t : ℝ) : ℂ) • Weak.A P X i t) X.D) := by
  rw [← pull_Zres hX i c T]
  exact (Transfer.pull_supported _ (Zres_good hX i c T).loc).mono
    (X.part.phys_mono (B₁_sub_base hX i))

set_option linter.unusedVariables false in
theorem T2d_buffer (c : ShellIx X.aIdx → ℝ) (T : Finset (ShellIx X.aIdx))
    (hT : T ⊆ Weak.shells X i) (j : X.aIdx) (src : Fin L ⊕ Fin (L + 1))
    (hj : (X.atom j).kind = .bare src) (hout : ¬ bareSites src ⊆ X.part.phys (Weak.base X i)) :
    Commute (X.atom j).op (Weak.goff X i + comm (∑ t ∈ T, ((c t : ℝ) : ℂ) • Weak.A P X i t) X.D) := by
  rw [← pull_Zres hX i c T]
  apply commute_of_EC (hX.j9.diag j)
  intro u v huv
  have hs : ¬ ((Weak.frame X i).atom j).sup ⊆ (Weak.frame X i).B₁ X.posSet :=
    fun h => not_sub_of_bare hX hj hout (h.trans (B₁_sub_base hX i))
  have e := (Zres_good hX i c T).comm j hs _ _ huv
  change (Transfer.atomOf X.part (X.atom j)).val _ = (Transfer.atomOf X.part (X.atom j)).val _ at e
  rw [Transfer.atomOf_val _ (atom_supported hX j), Transfer.atomOf_val _ (atom_supported hX j),
    Transfer.dec_enc, Transfer.dec_enc] at e
  rw [atom_diag_real hX j u, atom_diag_real hX j v, e]

set_option linter.unusedVariables false in
theorem T2b_buffer {t : ShellIx X.aIdx} (ht : t ∈ Weak.shells X i) (j : X.aIdx)
    (src : Fin L ⊕ Fin (L + 1)) (hj : (X.atom j).kind = .bare src)
    (hout : ¬ bareSites src ⊆ X.part.phys (Weak.tBook X i t)) :
    Commute (X.atom j).op (Weak.A P X i t) := by
  apply commute_of_EC (hX.j9.diag j)
  apply EC_A
  apply EC_goff_bare hX i hj
  exact fun h => hout (h.trans (X.part.phys_mono (book_sub_tBook X i t)))

/-- The relevant part of `D` for a shell (T2(f)). -/
def Drel (X : State L) (i : X.ord.idx) (t : ShellIx X.aIdx) : Op L :=
  ∑ j ∈ univ.filter (fun j =>
      (∃ src, (X.atom j).kind = .bare src ∧ bareSites src ⊆ X.part.phys (Weak.tBook X i t)) ∨
      ((X.atom j).IsTable ∧ (X.atom j).book ⊆ (X.ord.entry i).book) ∨
      ((X.atom j).IsPos ∧ ((X.atom j).book ∩ (X.ord.entry i).book).Nonempty)),
    (X.atom j).op

set_option linter.unusedVariables false in
theorem T2f {t : ShellIx X.aIdx} (ht : t ∈ Weak.shells X i) :
    comm (Weak.Ahat P X i t) X.D = comm (Weak.Ahat P X i t) (Drel X i t) := by
  have hc : ∀ j ∈ univ.filter (fun j => ¬ (
      (∃ src, (X.atom j).kind = .bare src ∧ bareSites src ⊆ X.part.phys (Weak.tBook X i t)) ∨
      ((X.atom j).IsTable ∧ (X.atom j).book ⊆ (X.ord.entry i).book) ∨
      ((X.atom j).IsPos ∧ ((X.atom j).book ∩ (X.ord.entry i).book).Nonempty))),
      Commute (X.atom j).op (Weak.Ahat P X i t) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
    obtain ⟨h1, h2, h3⟩ := hj
    apply Commute.smul_right
    apply commute_of_EC (hX.j9.diag j)
    apply EC_A
    rcases hk : (X.atom j).kind with src | ⟨p, x, α, I0⟩ | ⟨K, ρ⟩
    · apply EC_goff_bare hX i hk
      exact fun h => h1 ⟨src, hk, h.trans (X.part.phys_mono (book_sub_tBook X i t))⟩
    · apply EC_goff_of_disjoint hX i (atom_supported hX j)
      apply disjoint_phys
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne
      exact h3 ⟨⟨p, x, α, I0, hk⟩, Finset.nonempty_iff_ne_empty.mpr hne⟩
    · apply EC_goff_of_disjoint hX i (atom_supported hX j)
      apply disjoint_phys
      obtain ⟨c, hb, -, -⟩ := hX.j8.table j K ρ hk
      rw [hb, Finset.disjoint_singleton_left]
      intro hc
      exact h2 ⟨⟨K, ρ, hk⟩, by rw [hb]; exact Finset.singleton_subset_iff.mpr hc⟩
  unfold Drel State.D comm
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun j =>
      (∃ src, (X.atom j).kind = .bare src ∧ bareSites src ⊆ X.part.phys (Weak.tBook X i t)) ∨
      ((X.atom j).IsTable ∧ (X.atom j).book ⊆ (X.ord.entry i).book) ∨
      ((X.atom j).IsPos ∧ ((X.atom j).book ∩ (X.ord.entry i).book).Nonempty))]
  have h0 : Weak.Ahat P X i t * ∑ j ∈ univ.filter (fun j => ¬ (
      (∃ src, (X.atom j).kind = .bare src ∧ bareSites src ⊆ X.part.phys (Weak.tBook X i t)) ∨
      ((X.atom j).IsTable ∧ (X.atom j).book ⊆ (X.ord.entry i).book) ∨
      ((X.atom j).IsPos ∧ ((X.atom j).book ∩ (X.ord.entry i).book).Nonempty))), (X.atom j).op =
      (∑ j ∈ univ.filter (fun j => ¬ (
      (∃ src, (X.atom j).kind = .bare src ∧ bareSites src ⊆ X.part.phys (Weak.tBook X i t)) ∨
      ((X.atom j).IsTable ∧ (X.atom j).book ⊆ (X.ord.entry i).book) ∨
      ((X.atom j).IsPos ∧ ((X.atom j).book ∩ (X.ord.entry i).book).Nonempty))), (X.atom j).op) *
        Weak.Ahat P X i t := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj => (hc j hj).eq.symm
  rw [mul_add, add_mul, h0]
  abel

end T2

end PX
