import imbrie.PXNormR

/-! # PN · (H4) of `cover_lemma.md` §5.2 against the PX objects

`cover_lemma.md` §5.2, Proposition I, steps (1)–(3), takes (H4): "exact telescoping of the
triads and the factorisation of the resolution over cells". Here, for the PX state:

* the resolution is the computational basis of the working frame (`J9.diag`), the labels are
  configurations `u : Config L`, the energy is `Weak.eref X u = Re D u u`;
* `lo P X i` is the low-frequency part `(1 − χ(ad D/δ_n)) g^off` (`lo_apply`, `lo_eq`);
* telescoping for every short principal: `R_eq_lo_add`, `R_ne_zero_cases` (crowded or not),
  `R_eq_lo'` (crowded; `NormR.R_eq_lo` without `Small`/`UnitBox`);
* step (1): `step1`; step (2): `step2` (= `ShellA.goff_agree` per cell); step (3): `step3`;
  combined: `H4`.

See `PN_log.md` for the paragraph of the cover each statement formalizes. -/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace PX.PN

open MBL ImbrieModel

variable {L : ℕ} (P : Params) (X : State L)

/-! ## Definitions -/

/-- The low-frequency part `(1 − χ(ad D/δ_g)) g^off` of a record (the form of `NormR.R_eq_lo`;
decision T: `δ_g` the window, `Weak.loScale`). -/
def lo (i : X.ord.idx) : Op L :=
  AHMultiplier.schur (AHMultiplier.residualBump P.χ)
    (fun s => Weak.eref X s / Weak.loScale P X i) (Weak.goff X i)

/-- The multiplier of a shell in `Â_g`: its cap if it passed the screen, `0` otherwise. -/
def coef (i : X.ord.idx) (t : ShellIx X.aIdx) : ℝ :=
  if t ∈ Weak.acc P X i then Weak.cap P X i t else 0

/-- The near atoms of `g`: every atom whose booking meets `Σ_g`. -/
def near (i : X.ord.idx) : Finset X.aIdx :=
  univ.filter fun j => ((X.atom j).book ∩ (X.ord.entry i).book).Nonempty

/-- The near energy `Σ_{j near} Re ⟨u|d_j|u⟩`. -/
def enear (i : X.ord.idx) (u : Config L) : ℝ := ∑ j ∈ near X i, ((X.atom j).op u u).re

/-! ## Elementary facts -/

theorem goff_diag (i : X.ord.idx) (u : Config L) : Weak.goff X i u u = 0 := by
  simp [Weak.goff, Weak.gd, pinch]

theorem comm_smul_left (c : ℂ) (A B : Op L) : comm (c • A) B = c • comm A B := by
  unfold comm; rw [smul_mul_assoc, mul_smul_comm, smul_sub]

/-- **(1), the entry formula.** `lo u v = (1 − χ((e u − e v)/δ_g)) g^off u v`. -/
theorem lo_apply (i : X.ord.idx) (u v : Config L) :
    lo P X i u v = (((1 - P.χ.χ ((Weak.eref X u - Weak.eref X v) / Weak.loScale P X i)
      : ℝ)) : ℂ) * Weak.goff X i u v := by
  unfold lo AHMultiplier.schur
  simp only [AHMultiplier.residualBump, AHMultiplier.residualSymbol,
    HasCompactSupport.toSchwartzMap_toFun]
  rw [← sub_div]

theorem eref_eq_sum (u : Config L) : Weak.eref X u = ∑ j, ((X.atom j).op u u).re := by
  unfold Weak.eref State.D
  rw [Matrix.sum_apply, Complex.re_sum]

section WF
variable {P} {ω : Disorder} {o : ℤ} {X}

theorem D_isDiag (hX : WellFormed P ω o X) : X.D.IsDiag := by
  intro a b hab
  unfold State.D
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun j _ => hX.j9.diag j hab

theorem D_apply_self (hX : WellFormed P ω o X) (s : Config L) :
    X.D s s = ((Weak.eref X s : ℝ) : ℂ) := by
  have hDherm : X.D.IsHermitian := by
    unfold Matrix.IsHermitian State.D
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => hX.j0.atom_herm j
  have h := hDherm.apply s s
  unfold Weak.eref
  exact (Complex.conj_eq_iff_re.1 h).symm

/-- **The low-frequency part is `g^off + [A_g, D]`** (`(1 − χ(ad D/δ)) = 1 + ad D ∘ f_δ(ad D)`
on `g^off`). For every record of a well-formed state. -/
theorem lo_eq (hX : WellFormed P ω o X) (i : X.ord.idx) :
    Weak.goff X i + comm (Weak.Ag P X i) X.D = lo P X i := by
  ext s t
  have hDdiag := D_isDiag hX
  have hl : (comm (Weak.Ag P X i) X.D) s t =
      Weak.Ag P X i s t * (X.D t t) - X.D s s * Weak.Ag P X i s t := by
    unfold comm
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    have h1 : ∑ b, Weak.Ag P X i s b * X.D b t = Weak.Ag P X i s t * X.D t t :=
      Finset.sum_eq_single t (fun b _ hb => by rw [hDdiag hb, mul_zero]) (by simp)
    have h2 : ∑ b, X.D s b * Weak.Ag P X i b t = X.D s s * Weak.Ag P X i s t :=
      Finset.sum_eq_single s (fun b _ hb => by rw [hDdiag (Ne.symm hb), zero_mul]) (by simp)
    rw [h1, h2]
  rw [Matrix.add_apply, hl, D_apply_self hX, D_apply_self hX, lo_apply]
  have hx := Weak.mul_fd P X i s t
  unfold Weak.Ag AHMultiplier.schur
  have hx' : ((Weak.eref X s - Weak.eref X t : ℝ) : ℂ) *
      ((Weak.fd P X i (Weak.eref X s - Weak.eref X t) : ℝ) : ℂ) =
      ((P.χ.χ ((Weak.eref X s - Weak.eref X t) / Weak.loScale P X i) : ℝ) : ℂ) := by
    exact_mod_cast hx
  push_cast at hx' ⊢
  linear_combination (-(Weak.goff X i s t)) * hx'

/-! ## Telescoping for every short principal -/

theorem Aghat_eq (i : X.ord.idx) :
    Weak.Aghat P X i = ∑ t ∈ Weak.shells X i, ((coef P X i t : ℝ) : ℂ) • Weak.A P X i t := by
  unfold Weak.Aghat Weak.acc
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun t ht => ?_
  unfold coef Weak.Ahat Weak.acc
  by_cases h : Weak.Accepted P X i t
  · simp [h, ht]
  · simp [h]

/-- **Telescoping, every short principal (crowded or not).**
`R_g = lo + Σ_{t ∈ 𝒯(g)} (c_t − 1) [A_t, D]`, `c_t` the cap of an accepted shell, `0` for a
refused one. -/
theorem R_eq_lo_add (hP : P.Valid) (hX : WellFormed P ω o X) {i : X.ord.idx}
    (hi : i ∈ Weak.short P X) :
    Weak.R P X i = lo P X i +
      ∑ t ∈ Weak.shells X i, (((coef P X i t - 1 : ℝ)) : ℂ) • comm (Weak.A P X i t) X.D := by
  have hnl : ¬ Weak.IsLong P X i := (Finset.mem_filter.1 hi).2
  unfold Weak.R
  simp only [hnl, ↓reduceIte]
  rw [← lo_eq hX i, ← T2a P ω o hP hX hi, Aghat_eq, NormR.comm_sum_left, NormR.comm_sum_left]
  simp only [comm_smul_left, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul,
    Finset.sum_sub_distrib]
  abel

/-- **The dichotomy.** A short principal with a nonzero residual has a nonzero low-frequency
part, or a shell refused by the screen (W6) or capped strictly below `1` (W7) that does not
commute with `D`. -/
theorem R_ne_zero_cases (hP : P.Valid) (hX : WellFormed P ω o X) {i : X.ord.idx}
    (hi : i ∈ Weak.short P X) (hR : Weak.R P X i ≠ 0) :
    lo P X i ≠ 0 ∨ ∃ t ∈ Weak.shells X i,
      (t ∉ Weak.acc P X i ∨ Weak.cap P X i t < 1) ∧ comm (Weak.A P X i t) X.D ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨hlo, ht⟩ := hc
  apply hR
  rw [R_eq_lo_add hP hX hi, hlo, zero_add]
  refine Finset.sum_eq_zero fun t hts => ?_
  by_cases hcomm : comm (Weak.A P X i t) X.D = 0
  · rw [hcomm, smul_zero]
  · have hacc : t ∈ Weak.acc P X i := by
      by_contra h; exact hcomm (ht t hts (Or.inl h))
    have hcap : Weak.cap P X i t = 1 := by
      have h1 := (Weak.cap_mem P X i t (NormR.tM_nonneg P ω o hP hX.j0 i t)).2
      by_contra h
      exact hcomm (ht t hts (Or.inr (lt_of_le_of_ne h1 h)))
    unfold coef
    simp only [hacc, ↓reduceIte, hcap, sub_self, Complex.ofReal_zero, zero_smul]

/-- `NormR.R_eq_lo` from `Valid` and `WellFormed` only. -/
theorem R_eq_lo' (hP : P.Valid) (hX : WellFormed P ω o X) {i : X.ord.idx}
    (hi : i ∈ Weak.short P X) (hc : Weak.Crowded P X i) : Weak.R P X i = lo P X i := by
  have hadm : Weak.Admitted P X i := by
    by_contra h
    exact (Finset.mem_filter.1 hi).2 (Or.inr ⟨hc, h⟩)
  rw [R_eq_lo_add hP hX hi]
  have : ∀ t ∈ Weak.shells X i, coef P X i t = 1 := fun t ht => by
    have hacc : t ∈ Weak.acc P X i := Finset.mem_filter.2 ⟨ht, (hadm t ht).1⟩
    unfold coef Weak.cap
    simp only [hacc, hc, ↓reduceIte]
  rw [Finset.sum_eq_zero fun t ht => by rw [this t ht, sub_self, Complex.ofReal_zero, zero_smul],
    add_zero]

/-! ## Steps (1)–(3) -/

/-- **(1).** A nonzero low-frequency part has a nonzero off-diagonal entry `(u, v)` of `g^off`
whose energies differ by less than `2 δ_g` (`χ = 1` on `|t| ≥ 2`; `δ_g` the window, positive). -/
theorem step1 (i : X.ord.idx) (hδ : 0 < Weak.win P X i) (h : lo P X i ≠ 0) :
    ∃ u v, u ≠ v ∧ Weak.goff X i u v ≠ 0 ∧
      |Weak.eref X u - Weak.eref X v| < 2 * Weak.win P X i := by
  obtain ⟨u, v, huv⟩ : ∃ u v, lo P X i u v ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (Matrix.ext hc)
  rw [lo_apply, Weak.loScale_of_ne P X hδ.ne'] at huv
  have hg : Weak.goff X i u v ≠ 0 := right_ne_zero_of_mul huv
  have hχ : P.χ.χ ((Weak.eref X u - Weak.eref X v) / Weak.win P X i) ≠ 1 := by
    intro h1
    apply left_ne_zero_of_mul huv
    rw [h1]; simp
  refine ⟨u, v, ?_, hg, ?_⟩
  · rintro rfl; exact hg (goff_diag X i u)
  · by_contra hge
    push Not at hge
    apply hχ
    apply P.χ.one
    rw [abs_div, abs_of_pos hδ, le_div_iff₀ hδ]
    linarith

/-- **(2).** A nonzero entry of `g^off` flips only inside the cells of `Σ_g`. -/
theorem step2 (hX : WellFormed P ω o X) (i : X.ord.idx) {u v : Config L}
    (h : Weak.goff X i u v ≠ 0) :
    ∀ c ∉ (X.ord.entry i).book, ∀ x ∈ X.part.cell c, u x = v x := by
  intro c hc x hx
  apply ShellA.goff_agree hX i u v h
  rw [Partition.mem_phys, X.part.cellOf_eq hx]
  exact hc

/-- **(3).** Two labels that agree off the cells of `Σ_g` have the same energy difference as
their near energies: every atom whose booking misses `Σ_g` does not see the change. -/
theorem step3 (hX : WellFormed P ω o X) (i : X.ord.idx) {u v : Config L}
    (h : ∀ x ∉ X.part.phys (X.ord.entry i).book, u x = v x) :
    Weak.eref X u - Weak.eref X v = enear X i u - enear X i v := by
  rw [eref_eq_sum, eref_eq_sum, ← Finset.sum_filter_add_sum_filter_not univ
      (fun j => ((X.atom j).book ∩ (X.ord.entry i).book).Nonempty),
    ← Finset.sum_filter_add_sum_filter_not univ
      (fun j => ((X.atom j).book ∩ (X.ord.entry i).book).Nonempty)]
  have hfar : ∀ j ∈ univ.filter (fun j => ¬ ((X.atom j).book ∩ (X.ord.entry i).book).Nonempty),
      ((X.atom j).op u u).re = ((X.atom j).op v v).re := by
    intro j hj
    have hdis : Disjoint (X.atom j).book (X.ord.entry i).book := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact Finset.not_nonempty_iff_eq_empty.1 (Finset.mem_filter.1 hj).2
    have hdp := ShellA.disjoint_phys (X := X) hdis
    rw [CrowdedRun.diagonal_reads (ShellA.atom_supported hX j) u v fun x hx =>
      h x (Finset.disjoint_left.1 hdp hx)]
  rw [Finset.sum_congr rfl hfar]
  unfold enear near
  ring

/-- **(H4), the form Proposition I uses.** For every record of a well-formed state (in
particular every short principal): if the low-frequency part of `g^off` is nonzero, there are
two different labels, agreeing on every cell off `Σ_g`, with a nonzero entry of `g^off`, whose
reference energies differ by less than `2 δ_g`, and whose energy difference is the difference
of the near energies.
Decision T: `δ_g` is the window `Weak.win`, assumed positive (`hrq`; with `Valid` it is positive
iff `0 < rq`, which holds for the default `rq = 1`). -/
theorem H4 (hP : P.Valid) (hX : WellFormed P ω o X) (i : X.ord.idx)
    (hrq : 0 < P.rq L X.part (X.ord.entry i).book X.k) (h : lo P X i ≠ 0) :
    ∃ u v, u ≠ v ∧ Weak.goff X i u v ≠ 0 ∧
      (∀ c ∉ (X.ord.entry i).book, ∀ x ∈ X.part.cell c, u x = v x) ∧
      |Weak.eref X u - Weak.eref X v| < 2 * Weak.win P X i ∧
      Weak.eref X u - Weak.eref X v = enear X i u - enear X i v := by
  have hδ : 0 < Weak.win P X i := mul_pos hrq (Real.rpow_pos_of_pos hP.ε_pos _)
  obtain ⟨u, v, huv, hg, hw⟩ := step1 i hδ h
  exact ⟨u, v, huv, hg, step2 hX i hg, hw, step3 hX i (ShellA.goff_agree hX i u v hg)⟩

end WF

end PX.PN
