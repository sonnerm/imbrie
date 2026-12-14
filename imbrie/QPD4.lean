import imbrie.QUFinQDC
import imbrie.QPRun
import imbrie.QPRaise
import imbrie.QPLadder
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPT1PriceCount
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.I1OpRun
import imbrie.QUO2aRun
import imbrie.I1RLDefs
import imbrie.QLRun
import imbrie.QXFinal3

/-! # QPD4 · D4: `CanonLow` (R1), the canonical run against the witness's run

Roadmap item D4 (`QA_ROADMAP.md`). Log: `QP_D4_log.md`.

(R1) is the first two conjuncts of `QUDom.CanonLow`: for every row witness `(ω, H, μ, j)` and clock `k < j`,
a stage `j'` of the canonical run with the tested births of clock `k` in `births (logAt (j' + 1))` and
`passZ … j'` `LocEq` on `KmB` to the witness's completed pass state at clock `k`.

* **Generic in the family** (`F : RuleFam` under `FC.LegalRunHyp`):
  - `births_logAt`: the births of canonical stage `k + 1` are the births of clock `k` of the rule's history
    `FC.hA … N` (`k < N`); no hypothesis.
  - `tested_mem_birthsAt`: a tested birth of the row is a birth of the witness history `H` at its clock.
  - **(a) `tested_mem_log_canon`**: at a witness whose history is the rule's own (`H = FC.hA … N`), the tested
    births of clock `k` are births of canonical stage `k + 1`.
  - **(b) `locEq_canon_pass`**: at such a witness, `passZ … k` and the witness's completed pass state at
    clock `k` are `LocEq` on every set (the pass identity `QPT1Cover.wPassC_runA`, `strip_gpassZ`; `LocEq`
    does not read the waiting objects).
  - `stage_eq`: at ANY witness, a `LocEq` between `passZ … j'` and the witness's state at clock `k` forces
    `j' = k` (both PX clocks).
  - `births_logAt_sep`: two distinct births of one canonical stage have quantum intervals at positive gap
    (`GF.admC_rule`, (A4)).
  - **`not_r1_pair`**: two witnesses at the SAME `ω`, tested births `b ≠ b'` of the same clock with meeting
    quantum intervals: (R1) cannot hold at both.
* **At `F3 P qStar`**:
  - **`r1_canon`**: (R1) at every canonical witness (`CanonWit`), on the agreement box `KmB` (any set).
  - `canonWit_of`: the canonical pair is a row witness at every unit sample and every key of the right scale
    (non-vacuity of `CanonWit`; the Type I cover's witness, `QPT1Cover.mem_baseI`, is this pair).
  - **`not_canonLow_pair`**: `CanonLow r ∧ CanonLow r'` is false at two such witnesses.
  - `canon_false_of_pair`: the field `canon` of `QUFinQ.RemainingNowQC` is false as soon as two such
    witnesses exist at one coupling in range. Their existence is NOT proved here (paper, log §2).
* **Repair** (labelled, new definitions, nothing existing changed): `CanonLowC` = `CanonLow` restricted to
  canonical witnesses; `canonLowC_iff_R3`: it is exactly (R3) (`LowPendIn`) at canonical witnesses.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPRaise QPLadder QPT1Def

namespace QPD4
open QPT1Price QPT1PriceCount QPRLT1 QPRLK I1OpRun QUO2aRun I1RLDefs
  QLRun QXFinal3

/-! ## Generic: the canonical log and the rule's history -/

section Gen
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- The rule's own history of the first `N` steps at `(γ, ω, L)` (`FC.hA` at the family's data). -/
abbrev hR (F : RuleFam) (γ : ℝ) (ω : Disorder) (L N : ℕ) : I1Hist.Hist :=
  FC.hA F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) N

/-- The witness's completed pass state at clock `k` (the right-hand side of (R1)'s `LocEq`). -/
abbrev witSt (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (ω : Disorder) (μ : ℤ → Bool)
    (H : I1Hist.Hist) (k : ℕ) : GState L :=
  FC.wPassC par' (WT F par' γ ω)
    (FC.wRunC par' (WT F par' γ ω) (F.D L) ω 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) I1Geom.reg0 H k)

/-- **(R1) at one witness and clock**, on the agreement set `A`. -/
def R1At (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey'')
    (A : Finset (Fin L)) (ω : Disorder) (μ : ℤ → Bool) (H : I1Hist.Hist) (k : ℕ) : Prop :=
  ∃ j' : ℕ, (∀ b ∈ QCDom.testedAt F γ L e r k, b ∈ births (F.logAt γ ω L (j' + 1))) ∧
    LocEq A (passZ F γ ω L j') (witSt F par' γ L ω μ H k)

/-- **The births of canonical stage `k + 1` are the births of clock `k` of the rule's history.** -/
theorem births_logAt (F : RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ) {k N : ℕ} (hk : k < N) :
    births (F.logAt γ ω L (k + 1)) = birthsAt (hR F γ ω L N) k :=
  (birthsAt_runHist _ _ _ _ _ N k hk).symm

/-- **A tested birth is a birth of the witness history at its clock.** -/
theorem tested_mem_birthsAt {L : ℕ} {e : CD.Key} {r : RowKey''} {ω : Disorder} {H : I1Hist.Hist}
    {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r.1 ω H μ j) {k : ℕ} {b : Trip}
    (hb : b ∈ QCDom.testedAt F γ L e r k) : b ∈ birthsAt H k := by
  have hb1 : b ∈ birthsAt (decH r.1.1) k := (List.mem_filter.1 hb).1
  rw [decH_of_rowWit hW] at hb1
  obtain ⟨β, hβ, hk, rfl⟩ := I1TAdm.mem_birthsAt.1 hb1
  have hβH : β ∈ H := (List.mem_filter.1 (List.mem_filter.1 hβ).1).1
  exact I1TAdm.mem_birthsAt.2 ⟨β, hβH, hk, rfl⟩

/-- **(a) The tested births at a canonical witness are births of the canonical log** (stage `k + 1`). -/
theorem tested_mem_log_canon {L : ℕ} {e : CD.Key} {r : RowKey''} {ω : Disorder} {μ : ℤ → Bool}
    {j N : ℕ} (hW : RowWit F par' γ L e r.1 ω (hR F γ ω L N) μ j) {k : ℕ} (hk : k < N) :
    ∀ b ∈ QCDom.testedAt F γ L e r k, b ∈ births (F.logAt γ ω L (k + 1)) := by
  intro b hb
  rw [births_logAt F γ ω L hk]
  exact tested_mem_birthsAt hW hb

variable {C θ0 β' : ℝ} {K : Count.Consts}

/-- **(b) The pass identity along the rule's history**: `passZ … k` and the completed pass state of the
canonical witness at clock `k` are `LocEq` on every set. -/
theorem locEq_canon_pass (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (hτ : 0 < F.bp.τ0)
    (hϑ : ∀ s, s ≤ 1 / 4 → par'.ϑ s = 1) {L : ℕ} {ω : Disorder} (hu : AJGood.UnitBox ω) {k N : ℕ}
    (hk : k < N) (A : Finset (Fin L)) :
    LocEq A (passZ F γ ω L k) (witSt F par' γ L ω (SB.mask (F.n γ) ω) (hR F γ ω L N) k) := by
  have hε : 0 < (F.P γ).ε := h.valid.ε_pos
  have hY := h.hypY hu
  have hNR : ∀ i' < N, I1JPass.NoRef (RT.withRq F.bp (F.P γ) ω 0)
      (FC.xA F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) i').1.st :=
    fun i' _ k => FC.legal_not_isLongY_of h F.bp ω hu (F.plus L) (F.D L) i' k
  have e1 := FC.wRunC_eq_runA (o := 0) F.bp (F.plus L) (F.D L) θ0 K hY h.small_θ h.compat N par'.ϑ
    hϑ hτ hε par' hNR k hk.le
  have e2 := QPT1Cover.wPassC_runA (o := 0) F.bp (F.plus L) (F.D L) θ0 K hY h.small_θ h.compat N
    par'.ϑ hϑ hτ hε par' hNR k hk
  have e3 : witSt F par' γ L ω (SB.mask (F.n γ) ω) (hR F γ ω L N) k =
      I1OpStep.strip (passZ F γ ω L k) := by
    show FC.wPassC par' (I1MRule.rW F.bp (F.P γ) F.par ω 0 par'.ϑ)
      (FC.wRunC par' (I1MRule.rW F.bp (F.P γ) F.par ω 0 par'.ϑ) (F.D L) ω 0
        (FC.y0A F.bp (F.P γ) (F.n γ) ω 0 (F.plus L)) I1Geom.reg0 (hR F γ ω L N) k) = _
    rw [e1, e2, I1OpStep.strip_gpassZ]
    rfl
  rw [e3]
  exact QPLR.locEq_strip A _

/-- **The stage is pinned**: at any witness, a `LocEq` between `passZ … j'` and the witness's state at
clock `k` forces `j' = k`. -/
theorem stage_eq (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {L : ℕ} {ω : Disorder}
    (hu : AJGood.UnitBox ω) {H : I1Hist.Hist} {A : Finset (Fin L)} {j' k : ℕ}
    (hl : LocEq A (passZ F γ ω L j') (witSt F par' γ L ω (SB.mask (F.n γ) ω) H k)) : j' = k := by
  obtain ⟨e, -⟩ := hl
  have h1 := e.k_eq
  have hR := ((FC.rule_run_legalY_of h F.bp ω hu 0 (F.plus L) (F.D L)).1 j').1.1.1
  have hS : (FC.fstartY (F.Pr γ ω) (F.n γ) (SB.mask (F.n γ) ω) ω 0 L (F.plus L)).st.k = 1 :=
    (GF.startM_fstartY (FC.hypY_withRq F.bp 0 (h.hypY hu)) 0 L (F.plus L)).k
  have h2 : (witSt F par' γ L ω (SB.mask (F.n γ) ω) H k).st.k = 1 + k := by
    show (FC.wRunC par' (WT F par' γ ω) (F.D L) ω 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) (SB.mask (F.n γ) ω) ω 0 L (F.plus L)) I1Geom.reg0 H k).Y.st.k = _
    rw [QPLR.wRunC_clock, hS]
  have h3 : (passZ F γ ω L j').st.k = j' + 1 := hR
  rw [h2, h3] at h1
  omega

/-- **Two distinct births of one canonical stage have quantum intervals at positive gap** ((A4) of the
rule's own history, `GF.admC_rule`). -/
theorem births_logAt_sep (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (hτ : 0 < F.bp.τ0)
    (hϑ : ∀ s, s ≤ 1 / 4 → par'.ϑ s = 1) {L : ℕ} {ω : Disorder} (hu : AJGood.UnitBox ω) {k : ℕ}
    {b b' : Trip} (hb : b ∈ births (F.logAt γ ω L (k + 1))) (hb' : b' ∈ births (F.logAt γ ω L (k + 1)))
    (hne : b ≠ b') : ¬ b.2.1.Meets b'.2.1 := by
  intro hm
  have hε : 0 < (F.P γ).ε := h.valid.ε_pos
  have hY := h.hypY hu
  have hNR : ∀ i' < k + 1, I1JPass.NoRef (RT.withRq F.bp (F.P γ) ω 0)
      (FC.xA F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) i').1.st :=
    fun i' _ k => FC.legal_not_isLongY_of h F.bp ω hu (F.plus L) (F.D L) i' k
  have hA := GF.admC_rule (o := 0) F.bp (F.plus L) (F.D L) θ0 K hY h.small_θ h.compat (k + 1) par'.ϑ
    hϑ hτ hε par' hNR
  rw [births_logAt F γ ω L (Nat.lt_succ_self k)] at hb hb'
  obtain ⟨β, hβ, hk, rfl⟩ := I1TAdm.mem_birthsAt.1 hb
  obtain ⟨β', hβ', hk', rfl⟩ := I1TAdm.mem_birthsAt.1 hb'
  have hne' : β ≠ β' := by rintro rfl; exact hne rfl
  let S : PX.FH.BirthRec → PX.FH.BirthRec → Prop := fun r r' => r.k = r'.k → ¬ r.B.Meets r'.B
  have hP : (hR F γ ω L (k + 1)).Pairwise S :=
    hA.sep.imp fun {r r'} hrr hkk hmm => by
      have h0 := hrr hkk
      rw [PP.A2.gap_eq_zero_of_meets hmm] at h0
      exact Nat.not_lt_zero _ h0
  have : Std.Symm S := ⟨fun _ _ hrr hkk hmm => hrr hkk.symm ⟨hmm.2, hmm.1⟩⟩
  exact hP.forall hβ hβ' hne' (hk.trans hk'.symm) hm

/-- **No canonical log serves two conflicting witnesses**: two witnesses at the same `ω` whose tested
births `b ≠ b'` at clock `k` have meeting quantum intervals cannot both satisfy (R1) at `k`. -/
theorem not_r1_pair (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (hτ : 0 < F.bp.τ0)
    (hϑ : ∀ s, s ≤ 1 / 4 → par'.ϑ s = 1) {L : ℕ} {e : CD.Key} {r r' : RowKey''} {ω : Disorder}
    {H H' : I1Hist.Hist} {μ μ' : ℤ → Bool} {j j₂ : ℕ} (hW : RowWit F par' γ L e r.1 ω H μ j)
    (hW' : RowWit F par' γ L e r'.1 ω H' μ' j₂) {A A' : Finset (Fin L)} {k : ℕ} {b b' : Trip}
    (hb : b ∈ QCDom.testedAt F γ L e r k) (hb' : b' ∈ QCDom.testedAt F γ L e r' k) (hne : b ≠ b')
    (hm : b.2.1.Meets b'.2.1) (h1 : R1At F par' γ L e r A ω μ H k)
    (h2 : R1At F par' γ L e r' A' ω μ' H' k) : False := by
  have hμ : μ = SB.mask (F.n γ) ω := hW.2.2.1.symm
  have hμ' : μ' = SB.mask (F.n γ) ω := hW'.2.2.1.symm
  subst hμ hμ'
  obtain ⟨i1, hs1, hl1⟩ := h1
  obtain ⟨i2, hs2, hl2⟩ := h2
  have e1 := stage_eq h hW.1 hl1
  have e2 := stage_eq h hW.1 hl2
  subst e1 e2
  exact births_logAt_sep h hτ hϑ hW.1 (hs1 b hb) (hs2 b' hb') hne hm

/-- **The rule's own pair is a row witness** at every unit sample, every horizon `N` and every key `e` of
the scale `a_{j+1}`, with the row key read off the history (the Type I cover's witness,
`QPT1Cover.mem_baseI`, is this pair at `N = j`). -/
theorem rowWit_canon (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (hτ : 0 < F.bp.τ0)
    (hϑ : ∀ s, s ≤ 1 / 4 → par'.ϑ s = 1) {L : ℕ} {ω : Disorder} (hu : AJGood.UnitBox ω) (N : ℕ)
    {e : CD.Key} {j : ℕ} (hj : (F.P γ).a (j + 1) = CD.scale e) (uQ vQ : Finset ℤ) :
    RowWit F par' γ L e (locKey (Qiv e) (j + 1) (hR F γ ω L N), maskQ e (SB.mask (F.n γ) ω), uQ, vQ)
      ω (hR F γ ω L N) (SB.mask (F.n γ) ω) j := by
  have hε : 0 < (F.P γ).ε := h.valid.ε_pos
  have hY := h.hypY hu
  have hNR : ∀ i' < N, I1JPass.NoRef (RT.withRq F.bp (F.P γ) ω 0)
      (FC.xA F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) i').1.st :=
    fun i' _ k => FC.legal_not_isLongY_of h F.bp ω hu (F.plus L) (F.D L) i' k
  refine ⟨hu, GF.admC_rule (o := 0) F.bp (F.plus L) (F.D L) θ0 K hY h.small_θ h.compat N par'.ϑ hϑ
    hτ hε par' hNR, rfl, ?_, hj, rfl, rfl⟩
  intro j' q hq _
  exact QPT1Cover.gapOK_hA F.bp (F.plus L) (F.D L) θ0 K hY h.small_θ h.compat N par'.ϑ hϑ hτ hε par'
    hNR j' q hq

end Gen

/-! ## At `F3 P qStar` -/

section Star
variable {P : DisorderLaw} {γ : ℝ}

/-- The family of the final assembly. -/
abbrev F3s (P : DisorderLaw) : RuleFam := F3 P QUConst.qStar

/-- **A canonical witness**: a row witness whose history is the rule's own (`FC.hA … N`, `j ≤ N`). -/
def CanonWit (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder)
    (H : I1Hist.Hist) (μ : ℤ → Bool) (j : ℕ) : Prop :=
  RowWit (F3s P) QUConst.qStar.par1 γ L e r ω H μ j ∧ ∃ N, j ≤ N ∧ H = hR (F3s P) γ ω L N

theorem legal3 (hγ : (F3s P).InRange γ) :
    FC.LegalRunHyp ((F3s P).P γ) (F3s P).par ((F3s P).n γ) 1 QPConstEx.θT (19 / 20)
      QPConstEx.KT :=
  QXFinal.legal_X P.densityBound hγ

theorem tau3 (P : DisorderLaw) : 0 < (F3s P).bp.τ0 :=
  (QXFinal.consts_X _ (QUConst.cut_pos_qStar P) P le_rfl).tau_pos

/-- **(R1) at every canonical witness** (on every agreement set, in particular `KmB`): the stage is
`j' = k`. -/
theorem r1_canon (hγ : (F3s P).InRange γ) {L : ℕ} {e : CD.Key} {r : RowKey''} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hc : CanonWit P γ L e r.1 ω H μ j) {k : ℕ} (hk : k < j)
    (A : Finset (Fin L)) : R1At (F3s P) QUConst.qStar.par1 γ L e r A ω μ H k := by
  obtain ⟨hW, N, hjN, rfl⟩ := hc
  have hμ : μ = SB.mask ((F3s P).n γ) ω := hW.2.2.1.symm
  subst hμ
  exact ⟨k, tested_mem_log_canon hW (lt_of_lt_of_le hk hjN),
    locEq_canon_pass (legal3 hγ) (tau3 P) QUConst.qStar.par1.ϑ_one hW.1 (lt_of_lt_of_le hk hjN) A⟩

/-- **Non-vacuity of `CanonWit`**: the rule's pair is a canonical witness at every unit sample and every
key of the right scale. -/
theorem canonWit_of (hγ : (F3s P).InRange γ) {L : ℕ} {ω : Disorder} (hu : AJGood.UnitBox ω)
    {e : CD.Key} {j : ℕ} (hj : ((F3s P).P γ).a (j + 1) = CD.scale e) (uQ vQ : Finset ℤ) :
    CanonWit P γ L e (locKey (Qiv e) (j + 1) (hR (F3s P) γ ω L j),
      maskQ e (SB.mask ((F3s P).n γ) ω), uQ, vQ) ω (hR (F3s P) γ ω L j)
      (SB.mask ((F3s P).n γ) ω) j :=
  ⟨rowWit_canon (legal3 hγ) (tau3 P) QUConst.qStar.par1.ϑ_one hu j hj uQ vQ, j, le_rfl, rfl⟩

/-- (R1) is the first two conjuncts of `CanonLow`. -/
theorem r1At_of_canonLow {L : ℕ} {e : CD.Key} {r : RowKey''} (hc : QUDom.CanonLow P γ L e r)
    {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3s P) QUConst.qStar.par1 γ L e r.1 ω H μ j) {k : ℕ} (hk : k < j) :
    R1At (F3s P) QUConst.qStar.par1 γ L e r (QUFinP.KmB P QUConst.qStar 4000 0 L e j k) ω μ H k :=
  let ⟨j', h1, h2, _⟩ := hc ω H μ j hW k hk
  ⟨j', h1, h2⟩

/-- **A conflicting pair of witnesses** at one sample: two row witnesses of the same key `e` at the same `ω`
whose tested births `b ≠ b'` of one clock `k` (before both row clocks) have meeting quantum intervals. -/
def ConflictPair (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key) : Prop :=
  ∃ (r r' : RowKey'') (ω : Disorder) (H H' : I1Hist.Hist) (μ μ' : ℤ → Bool) (j j₂ k : ℕ) (b b' : Trip),
    RowWit (F3s P) QUConst.qStar.par1 γ L e r.1 ω H μ j ∧
    RowWit (F3s P) QUConst.qStar.par1 γ L e r'.1 ω H' μ' j₂ ∧ k < j ∧ k < j₂ ∧
    b ∈ QCDom.testedAt (F3s P) γ L e r k ∧ b' ∈ QCDom.testedAt (F3s P) γ L e r' k ∧ b ≠ b' ∧
    b.2.1.Meets b'.2.1

/-- **`CanonLow` fails at one of two conflicting witnesses.** -/
theorem not_canonLow_pair (hγ : (F3s P).InRange γ) {L : ℕ} {e : CD.Key} (hP : ConflictPair P γ L e) :
    ¬ ∀ r : RowKey'', QUDom.CanonLow P γ L e r := by
  intro hc
  obtain ⟨r, r', ω, H, H', μ, μ', j, j₂, k, b, b', hW, hW', hk, hk', hb, hb', hne, hm⟩ := hP
  exact not_r1_pair (legal3 hγ) (tau3 P) QUConst.qStar.par1.ϑ_one hW hW' hb hb' hne hm
    (r1At_of_canonLow (hc r) hW hk) (r1At_of_canonLow (hc r') hW' hk')

/-- **The field `canon` of `QUFinQ.RemainingNowQC` is false** as soon as one coupling in range, one
positive volume and one key carry a conflicting pair. -/
theorem canon_false_of_pair (hR : QUFinQ.RemainingNowQC P) (hγ : (F3s P).InRange γ) {L : ℕ}
    (hL : 0 < L) {e : CD.Key} (hP : ConflictPair P γ L e) : False := by
  apply not_canonLow_pair hγ hP
  intro r
  obtain ⟨_r, _r', _ω, _H, _H', _μ, _μ', j, _j₂, k, _b, _b', hP1⟩ := hP
  have hW := hP1.1
  have hk : k < j := hP1.2.2.1
  have hj : jOf (F3s P).par e = j := QUSur.jOf_wit (legal3 hγ) hW
  have h0 : jOf (F3s P).par e ≠ 0 := by omega
  exact hR.canon γ hγ L e r h0 hL

/-! ## The repair (labelled): `CanonLow` at canonical witnesses -/

/-- **REPAIR. `CanonLow` restricted to canonical witnesses** (same body as `QUDom.CanonLow`). -/
def CanonLowC (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey'') : Prop :=
  ∀ (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool) (j : ℕ),
    CanonWit P γ L e r.1 ω H μ j → ∀ k < j, ∃ j' : ℕ,
      (∀ b ∈ QCDom.testedAt (F3s P) γ L e r k,
        b ∈ births ((F3s P).logAt γ ω L (j' + 1))) ∧
      LocEq (QUFinP.KmB P QUConst.qStar 4000 0 L e j k) (passZ (F3s P) γ ω L j')
        (witSt (F3s P) QUConst.qStar.par1 γ L ω μ H k) ∧
      QUDom.LowPendIn ((F3s P).Pr γ (ofBox e (QPT2Moment.sample (coords e) ω)))
        (QCDom.zOwn (F3s P) QUConst.qStar.par1 γ L e r (QPT2Moment.sample (coords e) ω) k)
        (QCDom.testedAt (F3s P) γ L e r k)
        (QUFinP.KmB P QUConst.qStar 4000 0 L e j k)

/-- `CanonLow` gives the repaired statement. -/
theorem canonLowC_of_canonLow {L : ℕ} {e : CD.Key} {r : RowKey''} (hc : QUDom.CanonLow P γ L e r) :
    CanonLowC P γ L e r := fun ω H μ j hw => hc ω H μ j hw.1

/-- **The repaired statement is exactly (R3) at canonical witnesses**: (R1) is proved there
(`r1_canon`). -/
theorem canonLowC_iff_R3 (hγ : (F3s P).InRange γ) {L : ℕ} {e : CD.Key} {r : RowKey''} :
    CanonLowC P γ L e r ↔ ∀ (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool) (j : ℕ),
      CanonWit P γ L e r.1 ω H μ j → ∀ k < j,
        QUDom.LowPendIn ((F3s P).Pr γ (ofBox e (QPT2Moment.sample (coords e) ω)))
          (QCDom.zOwn (F3s P) QUConst.qStar.par1 γ L e r (QPT2Moment.sample (coords e) ω) k)
          (QCDom.testedAt (F3s P) γ L e r k)
          (QUFinP.KmB P QUConst.qStar 4000 0 L e j k) := by
  constructor
  · intro hc ω H μ j hw k hk
    obtain ⟨-, -, -, h3⟩ := hc ω H μ j hw k hk
    exact h3
  · intro h3 ω H μ j hw k hk
    obtain ⟨j', h1, h2⟩ := r1_canon hγ hw hk (QUFinP.KmB P QUConst.qStar 4000 0 L e j k)
    exact ⟨j', h1, h2, h3 ω H μ j hw k hk⟩

end Star

end QPD4
