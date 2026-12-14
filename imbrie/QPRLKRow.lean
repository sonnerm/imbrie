import imbrie.QPRLKey
import imbrie.QPDRARow
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLVGate

/-! # QPRLKRow · package RL3: RL's and DR's rows on the new keys, and the `T1Hyp''` assembly

Round QA, package **RL3**; log `QP_RL3_log.md`.

* `RLT1Hyp''` — Lemma RL for the new rows: RL2's two fields `ex` (metadata) and `val` (values),
  **verbatim** (they mention only the old part `r.1` of the key), the gate field `tests` (from RL2's
  `GateLocT1.lam` by `QPRLVGate.tests_of`), and measurability `meas''` on the new domain. RL2's
  suspect field `agree` is **gone**: agreement among principals with the key's booking is proved
  (`QPRLK.Fr''_eq_dL`).
* `mem_window''`, `row''` — RL's `row'` on the new rows (`T1Hyp''.row` from `RLT1Hyp''` and DR's
  expansion on `Dr''`).
* `DRT1Hyp''`, `hexp''_of_DR`, `Dr''_sub` — DR2's chain on `Dr''`, `Fr''` (the `expands_congr`
  pattern).
* `t1Hyp''` / `t1Hyp''_of` — **the assembly** of `T1Hyp''`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPT1Def

namespace QPRLK
open QPT1Price QPRLT1

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-! ## RL on the new rows -/

/-- **Lemma RL values for the Type I rows on the new keys** (CP LC §7.4; CP2-P (2.2)). `ex` and
`val` are RL2's `QPRLVPrin.PrinLocT1.ex`, `.val` verbatim; RL2's `agree` is not needed. -/
structure PrinLocT1'' (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop where
  /-- **Metadata (LC §7.4 (i)–(iii)).** The witness's principal has a counterpart in the local run:
  a principal with the same physical booking. -/
  ex : ∀ (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist)
    (μ : ℤ → Bool) (j : ℕ), RowWit F par' γ L e r ω H μ j →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
    ∃ i', IsPrin F γ (ofBox e (QPT2Moment.sample (coords e) ω)) e n
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).F i' ∧
      (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.part.phys
          ((runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.ord.entry
            i').book =
        (runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book
  /-- **Values (LC §7.4 (iv)).** A local principal with the witness principal's booking has the
  witness's near-energy difference (local labels `1` exactly on `u_Q`, `v_Q`). -/
  val : ∀ (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist)
    (μ : ℤ → Bool) (j : ℕ), RowWit F par' γ L e r ω H μ j →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
    ∀ u v : Config L,
      (∀ c ∉ ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book,
        ∀ x ∈ (runT F par' γ L ω μ H j).Y.st.part.cell c, u x = v x) →
      labSet e u = r.2.2.1 → labSet e v = r.2.2.2 →
      ∀ i', IsPrin F γ (ofBox e (QPT2Moment.sample (coords e) ω)) e n
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).F i' →
      (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.part.phys
          ((runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.ord.entry
            i').book =
        (runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book →
      dL F par' γ L e r (QPT2Moment.sample (coords e) ω) i' =
        PN.enear (runT F par' γ L ω μ H j).Y.st i u - PN.enear (runT F par' γ L ω μ H j).Y.st i v

/-- **Lemma RL for the new rows** (supersedes `RLT1Hyp'`): `ex`, `val` (`PrinLocT1''`), `tests`
(`RLT1Hyp'.tests` verbatim), and measurability of the local window on the new domain. -/
structure RLT1Hyp'' (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop where
  prin : PrinLocT1'' F par' γ
  tests : ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool)
    (j : ℕ), RowWit F par' γ L e r ω H μ j →
    BirthTestsIn F par' γ L (ofBox e (QPT2Moment.sample (coords e) ω)) (maskL e r) (decH r.1) e
  /-- **Measurability of the local window** on `Dr''` (open; log §3). -/
  meas'' : ∀ (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey''),
    MeasurableSet {x | x ∈ Dr'' F par' γ L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n}

/-- **`RLT1Hyp''` assembled** from `ex`, `val`, RL2's gate field `lam` and `meas''`. -/
theorem rlT1Hyp''_of (P : PrinLocT1'' F par' γ) (G : QPRLVGate.GateLocT1 F par' γ)
    (meas'' : ∀ (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey''),
      MeasurableSet {x | x ∈ Dr'' F par' γ L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n}) :
    RLT1Hyp'' F par' γ :=
  ⟨P, QPRLVGate.tests_of G, meas''⟩

/-- **Every witness of a new row lies in the local window over `Dr''`.** -/
theorem mem_window'' (hRL : RLT1Hyp'' F par' γ) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    {ω : Disorder} (hω : ω ∈ rowBase'' F par' γ L e n r) :
    QPT2Moment.sample (coords e) ω ∈
      {x | x ∈ Dr'' F par' γ L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n} := by
  obtain ⟨hu, H, μ, hA, hμ, hB, j, hj, hk, hm, i, hi, hg, hlo, hhi, hbk, u, v, -, hoff, hlt, hu1,
    hv1⟩ := hω
  have hW : RowWit F par' γ L e r.1 ω H μ j := ⟨hu, hA, hμ, hB, hj, hk, hm⟩
  have hP : IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i :=
    ⟨hi, hg, hlo, hhi⟩
  obtain ⟨i', hi', hph⟩ := hRL.prin.ex L e n r.1 ω H μ j hW i hP
  have hval := hRL.prin.val L e n r.1 ω H μ j hW i hP u v hoff hu1 hv1 i' hi' hph
  have hi'' : IsPrin'' F γ (ofBox e (QPT2Moment.sample (coords e) ω)) e n
      (runL F par' γ L e r.1 (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st
      (runL F par' γ L e r.1 (QPT2Moment.sample (coords e) ω) (jOf F.par e)).F r.2 i' := by
    refine ⟨hi', ?_⟩
    rw [← hbk]
    unfold bookZ
    rw [hph]
  have hbe := blockEq_ofBox e ω
  have hD : QPT2Moment.sample (coords e) ω ∈ Dr'' F par' γ L e n r := by
    refine ⟨⟨fun y hy => ?_, fun y hy => ?_, hRL.tests L e r.1 ω H μ j hW⟩, ⟨i', hi''⟩⟩
    · obtain ⟨e1, e2, e3⟩ := hbe y hy
      have hU := QPCyl.unitBox_blockUnit hu y
      exact ⟨e1 ▸ hU.1, e2 ▸ hU.2.1, e3 ▸ hU.2.2⟩
    · obtain ⟨-, e2, -⟩ := hbe y (resBox_subset_box e hy)
      rw [← e2, ← hm]
      have hμ' : PX.SB.mask (F.n γ) ω = μ := hμ
      simp only [maskQ, Finset.mem_filter, hy, true_and, ← hμ', PX.SB.mask,
        Birth.Stage.hardMask, decide_eq_true_eq]
  refine ⟨hD, ?_⟩
  rw [Fr''_eq_dL hi'', hval, sub_zero]
  exact hlt.le

/-- **The field `T1Hyp''.row`** from RL (`RLT1Hyp''`) and an expansion of `Fr''` on `Dr''`. -/
theorem row'' (hRL : RLT1Hyp'' F par' γ) (K : T1Consts)
    (hexp : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty →
      ∃ S : Finset (coords e), S.Nonempty ∧
        SLRadial.Expands S (Dr'' F par' γ L e n r) (Fr'' F par' γ L e n r) (slopeI F K γ n)) :
    ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty →
      Nonempty (QPT1PriceRow.RowCert (coords e) (rowEv'' F par' γ L e n r) (tI F γ n) (slopeI F K γ n)) := by
  intro L e n r hne
  obtain ⟨S, hS, hE⟩ := hexp L e n r hne
  refine ⟨⟨S, hS, Dr'' F par' γ L e n r, Fr'' F par' γ L e n r, hE, hRL.meas'' L e n r, ?_⟩⟩
  rintro ω' ⟨ω, hω, hbe⟩
  have hw := mem_window'' hRL hω
  rw [sample_congr hbe] at hw
  exact hw

/-! ## DR on the new rows -/

/-- **DR's input for the new rows** (DR2's `QPDRA.DRT1Hyp'` with `Dr''`, `Fr''`, `rowBase''`). -/
structure DRT1Hyp'' (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (K : T1Consts) : Prop where
  η0_lt : K.η0 < 1
  split : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty →
    ∃ S : Finset (coords e), S.Nonempty ∧ ∃ (g : ℝ) (Ft : (coords e → ℝ) → ℝ),
      (∀ x ∈ Dr'' F par' γ L e n r, Fr'' F par' γ L e n r x = Ft x) ∧
      Nonempty (QPDR.DRRow S (Dr'' F par' γ L e n r) Ft g K.η0) ∧
      (F.P γ).ε ^ (F.bp.κB * n / F.par.qm) ≤ g

/-- **The expansion on the new rows** from DR's split. -/
theorem hexp''_of_DR {K : T1Consts} (h : DRT1Hyp'' F par' γ K) :
    ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty →
      ∃ S : Finset (coords e), S.Nonempty ∧
        SLRadial.Expands S (Dr'' F par' γ L e n r) (Fr'' F par' γ L e n r) (slopeI F K γ n) := by
  intro L e n r hr
  obtain ⟨S, hS, g, Ft, hFt, ⟨R⟩, hg⟩ := h.split L e n r hr
  exact ⟨S, hS, QPDRA.expands_congr hFt (QPDR.exp_slopeI F K γ n R h.η0_lt hg)⟩

theorem Dr''_sub (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ)
    (r : RowKey'') : Dr'' F par' γ L e n r ⊆ QPDR.Prod (QPDRA.Ar (F.n γ).τ0 e r.1) :=
  fun _ hx => QPDRA.Dr_sub F par' γ L e r.1 hx.1

/-! ## The assembly -/

/-- **`T1Hyp''` assembled**: `grade_ge` (RL, proved outright), `box_le` (RL, from `LegalRunHyp` and
CBOX's constant conditions), `row` from `RLT1Hyp''` and `DRT1Hyp''`; the constant fields as given. -/
theorem t1Hyp'' {P : DisorderLaw} {C θ0 β' : ℝ} {Kc : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hR1 : 4 / 3 * (3 * F.par.qp + 24 + F.par.G / F.par.qm) ≤ (F.bp.Cinv : ℝ)) {Cseed : ℕ}
    (hS : (F.bp.Cinv : ℝ) + 2 * ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (F.par.qm - 1) + 2 ≤
      Cseed)
    (K : T1Consts) (hK : K.Cseed = (Cseed : ℝ))
    (sched : ∀ m, (F.P γ).a m = F.par.a m) (hCd : 0 ≤ F.Cdim)
    (hRL : RLT1Hyp'' F par' γ) (hDR : DRT1Hyp'' F par' γ K) :
    T1Hyp'' P F par' γ K :=
  ⟨sched, h.valid.ε_pos, hCd, hDR.η0_lt, QPRLBox.grade_ge F par' γ,
    QPRLBox.box_le h hR1 hS par' K hK, row'' hRL K (hexp''_of_DR hDR)⟩

/-- **`T1Hyp''` from the named fields**: RL's `ex`, `val` (`PrinLocT1''`), RL2's gate field `lam`
(`GateLocT1`), `meas''`, and DR's `DRT1Hyp''`. -/
theorem t1Hyp''_of {P : DisorderLaw} {C θ0 β' : ℝ} {Kc : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hR1 : 4 / 3 * (3 * F.par.qp + 24 + F.par.G / F.par.qm) ≤ (F.bp.Cinv : ℝ)) {Cseed : ℕ}
    (hS : (F.bp.Cinv : ℝ) + 2 * ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (F.par.qm - 1) + 2 ≤
      Cseed)
    (K : T1Consts) (hK : K.Cseed = (Cseed : ℝ))
    (sched : ∀ m, (F.P γ).a m = F.par.a m) (hCd : 0 ≤ F.Cdim)
    (Pr : PrinLocT1'' F par' γ) (G : QPRLVGate.GateLocT1 F par' γ)
    (meas'' : ∀ (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey''),
      MeasurableSet {x | x ∈ Dr'' F par' γ L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n})
    (hDR : DRT1Hyp'' F par' γ K) :
    T1Hyp'' P F par' γ K :=
  t1Hyp'' h hR1 hS K hK sched hCd (rlT1Hyp''_of Pr G meas'') hDR

end QPRLK
