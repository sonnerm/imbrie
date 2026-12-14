import imbrie.PPA7
import imbrie.RPPrefix
import imbrie.PXSkelShell

/-! # RP · the length half of the admission test along the run (D13, D14)

`Weak.Admitted` (W7ᶜ) and `Weak.IsLong` (W2, W4′ᶜ) carry a length half: a shell is accepted iff
`|I(Σ_t)| ≤ C_ph p_t`, a record is physically long iff `|I(Σ_g)| > C_ph p_g`. By 3(b) of
`rule_spec.md` (Lemma N, `PP.A7_lemmaN`) neither fires along the rule's run with the rule's
`C_ph`; `PZ.example_refused_P2` shows that `WellFormed` alone does not exclude it (a 7-site
part at clock 2 with `C_ph = 3`). What is missing is the register **inside the state**: the
cells of `X` are the clipped stored cells of a register `R` satisfying `WFReg` (`RS.PCoh`).

Frozen, with the register clauses as hypotheses (so that they apply to RS's run, to the (ZN) run
from `ginit` and to the run after the prefix alike):

* N-1 `booking_length_beta` (C): Lemma N, both forms, for a booking of the state (the β′ form is
  the one the shells need; RS's I-5 `booking_length` is the `n ≥ a` form under `RInv`).
* N-2 `not_longPhys` (R from N-1): no record is physically long.
* N-3 `shells_accepted` (R from N-1): every shell passes the length screen.
* `isLong_iff_norm` (assembled): refused ⟺ crowded and some shell fails the norm half.
* `ruleRunS_isLong_iff`: run corollary along the run after the prefix (`runStW` from a start with
  `StartInv`). -/

noncomputable section
open scoped Classical Matrix.Norms.L2Operator

namespace PX.RP

open ImbrieModel PX.PW PX.RS

section Len
variable {L : ℕ} {par : PP.RegParams} {k : ℕ} {R : PP.Reg} {X : State L}

/-- **N-1 Lemma N for bookings of the state** (`PP.A7_lemmaN` through `PCoh`): the hull of the
stored cells meeting `I(Σ)` is a union of cells with `qcount = |Σ|` and length `≥ |I(Σ)|`. -/
theorem booking_length_beta (hWF : PP.WFReg par k R) (hPC : PCoh X R) (β' Cph : ℝ)
    (hβ0 : 0 < β') (hβ1 : β' ≤ 1)
    (hCph : 4 / 3 * ((PP.sCells : ℝ) + par.G / (par.qm * β')) ≤ Cph)
    (Bk : Finset (Fin X.part.n)) (hB : X.part.IsBooking Bk) (m : ℕ)
    (hm : β' * par.a (k + 1) ≤ (m : ℝ)) (hc : Bk.card ≤ PP.sCells * m) :
    ((X.part.phys Bk).card : ℝ) ≤ Cph * m := by
  have hd := regInv_cells_disjoint (par := par) (k := k + 1) (R := R) hWF
  have hS := X.part.phys_nonempty hB.1
  set S := X.part.phys Bk with hSdef
  have hU := PP.unionOfCells_snap R.cells hd (ivOf S)
  have hq : PP.qcount R.cells (PP.snap R.cells (ivOf S)) ≤ PP.sCells * m :=
    (rsI_qcount_le hPC hd hB).trans hc
  have hlen := (PP.A7_lemmaN par k R hWF β' Cph hβ0 hβ1 hCph _ hU.1).2.1 m hm hq
  refine le_trans ?_ hlen
  have hcard : S.card ≤ (PP.snap R.cells (ivOf S)).len := by
    have h1 : S ⊆ Finset.Icc (S.min' hS) (S.max' hS) := fun x hx =>
      Finset.mem_Icc.2 ⟨S.min'_le x hx, S.le_max' x hx⟩
    have h2 := Finset.card_le_card h1
    rw [Fin.card_Icc] at h2
    have h3 := hU.2
    have hlo := rsI_ivOf_lo hS
    have hhi := rsI_ivOf_hi hS
    have hle : S.min' hS ≤ S.max' hS := S.min'_le _ (S.max'_mem hS)
    have hle' : (S.min' hS).val ≤ (S.max' hS).val := hle
    unfold PP.Iv.len
    obtain ⟨h31, h32⟩ := h3
    omega
  exact_mod_cast hcard

variable {P : Params} {ω : Disorder} {o : ℤ}

/-- **N-2** no record of the state is physically long (W2 never fires). -/
theorem not_longPhys (hX : WellFormed P ω o X) (hWF : PP.WFReg par k R) (hPC : PCoh X R)
    (ha : P.a X.k = par.a (k + 1)) (hs : P.s = PP.sCells)
    (hCph : 4 / 3 * ((PP.sCells : ℝ) + par.G / par.qm) ≤ P.Cph) (i : X.ord.idx) :
    ¬ Weak.IsLongPhys P X i := by
  unfold Weak.IsLongPhys
  rw [not_lt]
  exact booking_length_beta hWF hPC 1 P.Cph one_pos le_rfl (by simpa using hCph) _
    (hX.j2.ord i).2.2 (X.ord.entry i).grade
    (by rw [one_mul, ← ha]; exact_mod_cast hX.j4.ord i)
    (by rw [← hs]; exact hX.j3.ord i)

/-- **N-3** every shell passes the length screen of W6/W7ᶜ (`Weak.Accepted`). -/
theorem shells_accepted (hP : P.Valid) (hX : WellFormed P ω o X) (hWF : PP.WFReg par k R)
    (hPC : PCoh X R) (hs : P.s = PP.sCells) (β' : ℝ) (hβ0 : 0 < β') (hβ1 : β' ≤ 1)
    (hCph : 4 / 3 * ((PP.sCells : ℝ) + par.G / (par.qm * β')) ≤ P.Cph)
    (hβa : β' * par.a (k + 1) ≤ (P.ashell X.k : ℝ)) (i : X.ord.idx) :
    ∀ t ∈ Weak.shells X i, Weak.Accepted P X i t := by
  intro t ht
  obtain ⟨hb, hc⟩ := T2c' P hX.j2 hX.j3 ht
  unfold Weak.Accepted
  refine booking_length_beta hWF hPC β' P.Cph hβ0 hβ1 hCph _ hb (Weak.tGrade P X i t) ?_
    (by rw [← hs]; exact hc)
  refine hβa.trans ?_
  exact_mod_cast (Weak.ashell_le_reset' P X hP (hX.j4.ord i)).trans
    (Weak.reset_le_tGrade P X i t)

/-- **The admission test is its norm half** (assembled from N-2, N-3): `g` is refused iff it is
crowded and some shell fails `‖A_t‖ ≤ S_t`. -/
theorem isLong_iff_norm (hP : P.Valid) (hX : WellFormed P ω o X) (hWF : PP.WFReg par k R)
    (hPC : PCoh X R) (ha : P.a X.k = par.a (k + 1)) (hs : P.s = PP.sCells) (β' : ℝ)
    (hβ0 : 0 < β') (hβ1 : β' ≤ 1)
    (hCph : 4 / 3 * ((PP.sCells : ℝ) + par.G / (par.qm * β')) ≤ P.Cph)
    (hβa : β' * par.a (k + 1) ≤ (P.ashell X.k : ℝ)) (i : X.ord.idx) :
    Weak.IsLong P X i ↔
      Weak.Crowded P X i ∧ ∃ t ∈ Weak.shells X i, ¬ ‖Weak.A P X i t‖ ≤ Weak.tS P X i t := by
  have hG : 0 < par.G := PP.A5Constants.G_pos par
  have hqm : 0 < par.qm := PP.A5Constants.qm_pos par
  have hC1 : 4 / 3 * ((PP.sCells : ℝ) + par.G / par.qm) ≤ P.Cph := by
    refine le_trans ?_ hCph
    have : par.G / par.qm ≤ par.G / (par.qm * β') :=
      div_le_div_of_nonneg_left hG.le (mul_pos hqm hβ0) (mul_le_of_le_one_right hqm.le hβ1)
    linarith
  have hNL := not_longPhys hX hWF hPC ha hs hC1 i
  have hAcc := shells_accepted hP hX hWF hPC hs β' hβ0 hβ1 hCph hβa i
  unfold Weak.IsLong Weak.Admitted
  constructor
  · rintro (h | ⟨hc, hna⟩)
    · exact absurd h hNL
    · refine ⟨hc, ?_⟩
      by_contra hall
      exact hna fun t ht => ⟨hAcc t ht, by_contra fun hn => hall ⟨t, ht, hn⟩⟩
  · rintro ⟨hc, t, ht, hn⟩
    exact Or.inr ⟨hc, fun h => hn (h t ht).2⟩

end Len

/-! ## Along the runs -/

section Runs
variable {L : ℕ} {P : Params} {par : PP.RegParams} {ω : Disorder} {o : ℤ}

/-- **Along the rule's run after the prefix** (assembled): after `j` steps (PX clock `j + 1`,
the register's `Strong_j`), the admission test is its norm half. -/
theorem ruleRunS_isLong_iff (D : Diag L) (gate : GateRule L) {Y0 : GState L}
    {R0 : PP.Reg} (θ0 : ℝ) (K : Count.Consts) (hP : P.Valid) (hSm : P.Small θ0)
    (hK : P.Compat K) (hω : AJGood.UnitBox ω) (hS : Sched P par)
    (h0 : StartInv P ω o par Y0 R0) (β' : ℝ) (hβ0 : 0 < β') (hβ1 : β' ≤ 1)
    (hCph : 4 / 3 * ((PP.sCells : ℝ) + par.G / (par.qm * β')) ≤ P.Cph)
    (hβa : ∀ j, β' * par.a (j + 1) ≤ (P.ashell (j + 1) : ℝ)) (j : ℕ)
    (i : (runStW P par D gate Y0 R0 j).1.st.ord.idx) :
    Weak.IsLong P (runStW P par D gate Y0 R0 j).1.st i ↔
      Weak.Crowded P (runStW P par D gate Y0 R0 j).1.st i ∧
      ∃ t ∈ Weak.shells (runStW P par D gate Y0 R0 j).1.st i,
        ¬ ‖Weak.A P (runStW P par D gate Y0 R0 j).1.st i t‖ ≤
          Weak.tS P (runStW P par D gate Y0 R0 j).1.st i t := by
  obtain ⟨hk, hG, hR, hreg, -, -⟩ := ruleRunS_inv D gate θ0 K hP hSm hK hω hS h0 j
  have ha : P.a (runStW P par D gate Y0 R0 j).1.st.k = par.a (j + 1) := by rw [hk, hS.a]
  have hβ : β' * par.a (j + 1) ≤ (P.ashell (runStW P par D gate Y0 R0 j).1.st.k : ℝ) := by
    rw [hk]; exact hβa j
  exact isLong_iff_norm hP hG.wf hreg hR.part ha hS.s β' hβ0 hβ1 hCph hβ i

end Runs

end PX.RP
