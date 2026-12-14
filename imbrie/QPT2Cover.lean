import imbrie.QPT2RL
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPRun

/-! # QPT2Cover · the Type II cover `typeII_cover` (package T2C)

Round QA (2026-12-07), package **T2C** of `QP_workorder.md`; log `QP_T2C_log.md`.

**Headline (frozen).**
`typeII_cover h H : ∀ L e, QPObs.capObs F γ L e ⊆ ⋃ n, QPT2Cat.typeII T F γ L e (CD.scale e + n)`,
the `SeedPrices.typeII_cover` field, from `FC.LegalRunHyp` (as package RUN) and the hypothesis
structure `CoverHyp T F γ` (the paper steps not proved in Lean, one field per step, each stated for
one actual capped shell and one canonical record).

**Route** (CP2-B §10, CP2-T §§3–4, 8). Take `ω ∈ capObs`: a selected noncrowded principal `g = i` of
the actual state after `j` steps, a shell `t ∈ 𝒯(g)` refused by the length screen or capped below
`1`, regular key `e`.
1. *No screen* (proved, `shell_accepted`): every shell of every record of the run passes the length
   screen (RS Lemma N, `RP.shells_accepted` along the run, as `FC.legal_not_isLongY_of`); so `t` is
   accepted and `cap < 1`, i.e. `M_t < ‖A_t‖` (proved, `tM_lt_of_cap_lt_one`).
2. *Actual budget* (field `budget`: CP2-B Theorem CP2-ActualBudget and (10.2), whose proof uses
   CP2-T Theorem CP2-ActualActivation and §4.2): `‖A_t‖ ≤ M_t e^{Cn} ε^n max_c Z_c` over the canonical
   records `c` of the surviving terms, `Z_c` read with the actual kept-row functions.
3. *Cap `< 1` ⇒ some class above threshold* (proved, `exists_rec_above`).
4. *That class's event contains `ω`* (proved from fields): `D_c` (unit: proved; mask: field
   `mask_hard`; pivot gates: field `rl_gate`), the envelope (field `rl_row`, Lemma RL values),
   the catalogue (fields `exec`, `short` = ShortCode; `cert` = the Y filter, T2B's `Cert`), grade
   `n` = the principal grade `≥ scale e` (proved, `scale_le_grade`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical ENNReal Matrix.Norms.L2Operator
open ImbrieModel PX QPRun QPT2Cat QPT2RL
open ImbrieModel.QPT2Moment (CertClass)

namespace QPT2Cover

attribute [local irreducible] Weak.shells

variable {L : ℕ}

/-- The actual operator state after `j` steps. -/
abbrev St (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) : State L := (F.runAt γ ω L j).1.st

/-- The regular key of a record of the actual state after `j` steps. -/
abbrev key (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) (i : (St F γ ω L j).ord.idx) : CD.Key :=
  QPEvents.regKey F.bp (F.Pr γ ω) j (F.runAt γ ω L j).2 (St F γ ω L j) i

/-- The principal grade `n` of a record. -/
abbrev grade (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) (i : (St F γ ω L j).ord.idx) : ℕ :=
  ((St F γ ω L j).ord.entry i).grade

/-- **An actual capped shell**: on the hard unit sector, a selected noncrowded principal `i` of the
state after `j` steps and an accepted shell `t` of it whose cap multiplier is below `1`. -/
def CapFail (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) : Prop :=
  AJGood.UnitBox ω ∧ F.HardIn L ω ∧ i ∈ Weak.sel (F.Pr γ ω) (St F γ ω L j) ∧
    ¬ Weak.Crowded (F.Pr γ ω) (St F γ ω L j) i ∧ t ∈ Weak.acc (F.Pr γ ω) (St F γ ω L j) i ∧
    Weak.cap (F.Pr γ ω) (St F γ ω L j) i t < 1

/-- **The actual envelope of a class** `Z_c` (CP2-B (10.2) with `τ_0^{−q_c}` enlarged to
`τ_0^{−⌊Vn⌋}`, CP2-T §4.1): `ε^{−(ρ+κC_E)n} τ_0^{−⌊Vn⌋} ∏_h max{1, |F_h(ω)|⁻¹}`, the kept rows read on
the actual run (`QPT2RL.actRow`). Same constants as the class event (`kOf`). -/
def Zact (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (n : ℕ) (c : T2Class) : ℝ≥0∞ :=
  ENNReal.ofReal ((F.P γ).ε ^ (-((kOf T F γ).ρ + (kOf T F γ).κ * (kOf T F γ).CE) * n) *
      (kOf T F γ).τ0 ^ (-(⌊T.K.V * n⌋₊ : ℝ))) *
    ∏ k : Fin c.rows.length, max 1 (ENNReal.ofReal |actRow F γ L ω (c.rows.get k)|)⁻¹

/-- **The paper steps of the cover not proved in Lean.** For each actual capped shell (`CapFail`),
`recs` lists the canonical records of the surviving terms of its block expansion (CP2-T §§4–8; CP2-B
§10), each as a program of T2A's label-flow machine with its final state. Every field is stated for
one actual capped shell and (except `budget`) one of its records. -/
structure CoverHyp (T : T2Par) (F : RuleFam) (γ : ℝ) where
  /-- the canonical records of the surviving terms (data) -/
  recs : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (_i : (St F γ ω L j).ord.idx)
    (_t : ShellIx (St F γ ω L j).aIdx), List (List Op × MSt)
  /-- **ShortCode, (a)**: each record is the run of its program from the anchor `lo e + 1`
  (CP2-T §§4.1, 6–7: the label-flow reconstruction of the record) -/
  exec : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs L ω j i t,
      execOps p.1 (init (CD.lo (key F γ ω L j i) + 1)) = some p.2
  /-- **ShortCode, (b)**: its code is shorter than `ℓ(n) = ⌊E_cat n/log 2⌋`, `n` the principal
  grade (CP2-T Theorem CP2-TypedCatalogue, §§5–8; X1 row 17; T2A log "The machine") -/
  short : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs L ω j i t,
      (assemble p.1).length < budget T (grade F γ ω L j i)
  /-- **The Y filter for the actual class** (CP2-B §9 "Collecting the actual Y conclusions";
  CP2-P §6.1, §6.3; DR (8.3), KC (3.3)–(3.10)): some certificate data make it a certified T2B
  class — measurability of `D_c` and of the rows, the counts, slopes and the derivative step
  `dominance` (X1 row 5) -/
  cert : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs L ω j i t,
      filt T F γ L (key F γ ω L j i) (grade F γ ω L j i) (toClass p.2)
  /-- **The record carries the actual mask** (CP2-B §10 "the canonical class carries the actual
  history restriction"): its masked sites in `Q` are hard at the actual sample -/
  mask_hard : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs L ω j i t,
      ∀ x ∈ (toClass p.2).mask, x ∈ Qu (key F γ ω L j i) → (F.n γ).τ0 ≤ |transverse ω x|
  /-- **Lemma RL, gates** (CP LC §§4.1, 7.4; CP2-B §10 "the actual angular-domain/gap conditions
  for its pivots"): every recorded pivot birth passes its gate in the class's formal run at
  `ext Q ω` (on the actual run every gate is one, `QPT2RL.runAt_st_eq_fullRun`) -/
  rl_gate : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs L ω j i t,
      ∀ b ∈ (toClass p.2).piv,
        ((frun T F γ L (Qu (key F γ ω L j i)) (toClass p.2)
          (ext (QuC (key F γ ω L j i)) ω) (b.k + 1)).gt b.B).1 = 1
  /-- **Lemma RL, values (iv)** (CP LC §§4.1, 7.4; CP2-T §4.2 "for a different point … (4.1) is still
  the same scalar function"): each kept row of the class's formal run at `ext Q ω` has the actual
  value (`QPT2RL.actRow_eq_fullRow` reduces it to root locality of the formal run) -/
  rl_row : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs L ω j i t,
      ∀ r ∈ (toClass p.2).rows,
        rowVal T F γ L (Qu (key F γ ω L j i)) (toClass p.2) r (ext (QuC (key F γ ω L j i)) ω) =
          actRow F γ L ω r
  /-- **The actual budget** (CP2-B Theorem CP2-ActualBudget, (10.1)–(10.2); its proof uses CP2-T
  Theorem CP2-ActualActivation §3 and the syntactic label flow §4.2, and `C ≥ max(C_old, C_cover)`):
  `‖A_t‖ ≤ M_t e^{Cn} ε^n max_c Z_c` over the records of the shell, `n` the principal grade -/
  budget : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ENNReal.ofReal ‖Weak.A (F.Pr γ ω) (St F γ ω L j) i t‖ ≤
        ENNReal.ofReal (Weak.tM (F.Pr γ ω) (St F γ ω L j) i t *
            Real.exp ((kOf T F γ).C * grade F γ ω L j i) * (F.P γ).ε ^ grade F γ ω L j i) *
          ((recs L ω j i t).map fun p => Zact T F γ L ω (grade F γ ω L j i) (toClass p.2)).foldr
            max 0

variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {K : Count.Consts}

/-! ## The run: clock and the no-screen lemma -/

/-- The clock and the length screen along the run: after `j` steps the clock is `j + 1`, and every
shell of every record passes the length screen (RS Lemma N, `RP.shells_accepted`). -/
theorem run_clock_accepted (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) :
    (St F γ ω L j).k = j + 1 ∧ ∀ i, ∀ t ∈ Weak.shells (St F γ ω L j) i,
      Weak.Accepted (F.Pr γ ω) (St F γ ω L j) i t := by
  have hH := SJ.withRq_hyp F.bp (F.P γ) ω 0 (h.hypY hω).hyp
  obtain ⟨hk, hG, hR, hreg, -, -⟩ := RP.ruleRunS_inv (F.D L) (F.gate γ ω L) θ0 K hH.valid
    (SJ.withRq_small F.bp (F.P γ) ω 0 h.small_θ) (SJ.withRq_compat F.bp (F.P γ) ω 0 h.compat) hω
    hH.sched (FC.startY_inv_withRq_of h F.bp hω 0 L (F.plus L)) j
  refine ⟨hk, fun i => ?_⟩
  have hβ : β' * F.par.a (j + 1) ≤ ((F.Pr γ ω).ashell (St F γ ω L j).k : ℝ) := by
    have hk' : (St F γ ω L j).k = j + 1 := hk
    rw [hk']; exact h.beta j
  exact RP.shells_accepted hH.valid hG.wf hreg hR.part hH.sched.s β' h.β'_pos h.β'_le h.cph hβ i

/-- **The no-screen lemma** (RS Lemma N; D14): on the unit box no shell of the run is refused by
the length screen, so `capObs`'s refused branch `t ∉ acc` does not occur. -/
theorem shell_accepted (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) {L j : ℕ} (i : (St F γ ω L j).ord.idx)
    {t : ShellIx (St F γ ω L j).aIdx} (ht : t ∈ Weak.shells (St F γ ω L j) i) :
    t ∈ Weak.acc (F.Pr γ ω) (St F γ ω L j) i :=
  Finset.mem_filter.mpr ⟨ht, (run_clock_accepted h hω L j).2 i t ht⟩

/-- **The principal grade is at least the scale of the key**: `scale e = a_{j+1} ≤ n` for a
selected record of the state after `j` steps. -/
theorem scale_le_grade (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) {L j : ℕ} {i : (St F γ ω L j).ord.idx}
    (hi : i ∈ Weak.sel (F.Pr γ ω) (St F γ ω L j)) :
    CD.scale (key F γ ω L j i) ≤ grade F γ ω L j i := by
  have hk := (run_clock_accepted h hω L j).1
  have hs : i ∈ Weak.selSet (F.Pr γ ω) (St F γ ω L j) := by
    unfold Weak.sel at hi
    split_ifs at hi with hf
    · exact hf.mem_toFinset.mp hi
    · simp at hi
  have h1 := hs.1
  rw [hk] at h1
  exact h1

/-! ## Cap `< 1` ⇒ some class above threshold -/

/-- A noncrowded cap multiplier below `1`: the shell is nonzero and above its majorant. -/
theorem tM_lt_of_cap_lt_one {P : Params} {X : State L} {i : X.ord.idx} {t : ShellIx X.aIdx}
    (hc : ¬ Weak.Crowded P X i) (h : Weak.cap P X i t < 1) :
    0 < ‖Weak.A P X i t‖ ∧ Weak.tM P X i t < ‖Weak.A P X i t‖ := by
  unfold Weak.cap at h
  simp only [hc, ↓reduceIte] at h
  split_ifs at h with h0
  · exact absurd h (lt_irrefl 1)
  · have hp : 0 < ‖Weak.A P X i t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    refine ⟨hp, ?_⟩
    have h1 : Weak.tM P X i t / ‖Weak.A P X i t‖ < 1 :=
      (min_lt_iff.mp h).resolve_left (lt_irrefl 1)
    exact (div_lt_one hp).mp h1

/-- `e^{cn} ε^n · e^{−cn} ε^{−n} = 1`. -/
theorem exp_eps_cancel {c ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    Real.exp (c * n) * ε ^ n * (Real.exp (-c * n) * ε ^ (-(n : ℝ))) = 1 := by
  have h1 : Real.exp (c * n) * Real.exp (-c * n) = 1 := by
    rw [← Real.exp_add]; simp
  have h2 : ε ^ n * ε ^ (-(n : ℝ)) = 1 := by
    rw [Real.rpow_neg hε.le, Real.rpow_natCast]
    exact mul_inv_cancel₀ (pow_pos hε n).ne'
  calc Real.exp (c * n) * ε ^ n * (Real.exp (-c * n) * ε ^ (-(n : ℝ)))
      = (Real.exp (c * n) * Real.exp (-c * n)) * (ε ^ n * ε ^ (-(n : ℝ))) := by ring
    _ = 1 := by rw [h1, h2, one_mul]

/-- **The envelope above threshold**: from `M < A` (`A > 0`) and `A ≤ M e^{cn} ε^n Z`, the envelope `Z`
exceeds `e^{−cn} ε^{−n}`. -/
theorem thr_lt_of_budget {A M c ε : ℝ} {n : ℕ} {Z : ℝ≥0∞} (hε : 0 < ε) (hA : 0 < A) (hMA : M < A)
    (hb : ENNReal.ofReal A ≤ ENNReal.ofReal (M * Real.exp (c * n) * ε ^ n) * Z) :
    ENNReal.ofReal (Real.exp (-c * n) * ε ^ (-(n : ℝ))) < Z := by
  by_contra hz
  replace hz := not_lt.mp hz
  have ht : 0 ≤ Real.exp (-c * n) * ε ^ (-(n : ℝ)) :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hε.le _)
  have h2 : ENNReal.ofReal A ≤ ENNReal.ofReal M := by
    calc ENNReal.ofReal A ≤ ENNReal.ofReal (M * Real.exp (c * n) * ε ^ n) * Z := hb
      _ ≤ ENNReal.ofReal (M * Real.exp (c * n) * ε ^ n) *
          ENNReal.ofReal (Real.exp (-c * n) * ε ^ (-(n : ℝ))) := by gcongr
      _ = ENNReal.ofReal (M * Real.exp (c * n) * ε ^ n *
          (Real.exp (-c * n) * ε ^ (-(n : ℝ)))) := (ENNReal.ofReal_mul' ht).symm
      _ = ENNReal.ofReal M := by
          congr 1
          rw [show M * Real.exp (c * n) * ε ^ n * (Real.exp (-c * n) * ε ^ (-(n : ℝ))) =
              M * (Real.exp (c * n) * ε ^ n * (Real.exp (-c * n) * ε ^ (-(n : ℝ)))) by ring,
            exp_eps_cancel hε n, mul_one]
  rcases ENNReal.ofReal_le_ofReal_iff'.mp h2 with h | h
  · linarith
  · linarith

/-- A list maximum above a threshold is attained above it. -/
theorem exists_mem_lt_of_lt_foldr_max {α : Type*} {l : List α} {f : α → ℝ≥0∞} {a : ℝ≥0∞}
    (h : a < (l.map f).foldr max 0) : ∃ x ∈ l, a < f x := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    simp only [List.map_cons, List.foldr_cons] at h
    rcases lt_max_iff.mp h with h | h
    · exact ⟨x, List.mem_cons_self .., h⟩
    · obtain ⟨y, hy, hlt⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem _ hy, hlt⟩

/-- **Cap `< 1` ⇒ some class above threshold** (CP2-B §10, last paragraph): at an actual capped
shell, the budget puts some record's actual envelope above `e^{−Cn} ε^{−n}`. -/
theorem exists_rec_above (H : CoverHyp T F γ) (hε : 0 < (F.P γ).ε) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    (hf : CapFail F γ L ω j i t) :
    ∃ p ∈ H.recs L ω j i t, CertClass.threshold (kOf T F γ) (F.P γ).ε (grade F γ ω L j i) <
      Zact T F γ L ω (grade F γ ω L j i) (toClass p.2) := by
  obtain ⟨hA, hMA⟩ := tM_lt_of_cap_lt_one hf.2.2.2.1 hf.2.2.2.2.2
  exact exists_mem_lt_of_lt_foldr_max (thr_lt_of_budget hε hA hMA (H.budget L ω j i t hf))

/-! ## The class event contains the sample -/

/-- **Membership in the class event of a record** at an actual capped shell, from the fields. -/
theorem mem_classEv_of_rec (H : CoverHyp T F γ) {L : ℕ} {ω : Disorder}
    {j : ℕ} {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    (hf : CapFail F γ L ω j i t) {p : List Op × MSt} (hp : p ∈ H.recs L ω j i t)
    (hZ : CertClass.threshold (kOf T F γ) (F.P γ).ε (grade F γ ω L j i) <
      Zact T F γ L ω (grade F γ ω L j i) (toClass p.2)) :
    ω ∈ classEv T F γ L (QuC (key F γ ω L j i)) (Qu (key F γ ω L j i)) (toClass p.2)
      (grade F γ ω L j i) := by
  set Q := Qu (key F γ ω L j i)
  set S := QuC (key F γ ω L j i)
  have hQS : Q ⊆ S := Qu_subset_QuC _
  refine mem_classEv_iff.mpr ⟨⟨fun x hx => ?_, fun x hx hxQ => ?_, H.rl_gate L ω j i t hf p hp⟩, ?_⟩
  · -- unit on `Q`
    have hu := hf.1
    obtain ⟨e1, e2, e3⟩ := blockEq_ext S ω x (hQS hx)
    exact ⟨e1 ▸ hu.2.1 x, e2 ▸ hu.1 x, e3 ▸ hu.2.2 x⟩
  · -- hard on the mask in `Q`
    obtain ⟨-, e2, -⟩ := blockEq_ext S ω x (hQS hxQ)
    rw [← e2]
    exact H.mask_hard L ω j i t hf p hp x hx hxQ
  · -- the envelope, through Lemma RL
    refine lt_of_lt_of_eq hZ ?_
    unfold Zact
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [H.rl_row L ω j i t hf p hp _ (List.get_mem _ _)]

/-! ## The cover -/

/-- **`typeII_cover` in the form of `QPLadder.SeedPrices`** (CP2-B §10; CP2-T §§3–4, 8): every
actual cap seed of key `e` lies in the canonical Type II event at some grade `scale e + n`. -/
theorem typeII_cover (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (H : CoverHyp T F γ) :
    ∀ L e, QPObs.capObs F γ L e ⊆ ⋃ n : ℕ, QPT2Cat.typeII T F γ L e (CD.scale e + n) := by
  intro L e ω hω
  obtain ⟨hu, hh, j, i, hi, hnc, ⟨t, ht, htt⟩, hk⟩ := hω
  have hacc := shell_accepted h hu i ht
  have hcap : Weak.cap (F.Pr γ ω) (St F γ ω L j) i t < 1 := htt.resolve_left (not_not.mpr hacc)
  have hf : CapFail F γ L ω j i t := ⟨hu, hh, hi, hnc, hacc, hcap⟩
  subst hk
  obtain ⟨p, hp, hZ⟩ := exists_rec_above H h.valid.ε_pos hf
  have hmem := mem_typeII_of_prog (H.exec L ω j i t hf p hp) (H.short L ω j i t hf p hp)
    (H.cert L ω j i t hf p hp) (mem_classEv_of_rec H hf hp hZ)
  refine Set.mem_iUnion.mpr ⟨grade F γ ω L j i - CD.scale (key F γ ω L j i), ?_⟩
  rw [Nat.add_sub_cancel' (scale_le_grade h hu hi)]
  exact hmem

end QPT2Cover
