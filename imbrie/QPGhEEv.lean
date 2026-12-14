import imbrie.QPGateCEv
import imbrie.QPCyl
import imbrie.QPRun
import imbrie.QPObs
import imbrie.QPT2CatDef
import imbrie.QPT2RL
import imbrie.QPT2Cover
import imbrie.QPT2Code

/-! # QPGhEEv · the Type II event of an ARBITRARY class semantics: locality, count and price hold for every
choice of row function and domain; the real run enters only through the cover

Round 2 of 2026-12-08, task 1 of `QA_ROADMAP.md` §4 (option (e) of §5.1). Log: `QP_GHE_log.md`.

**What this file answers.** Option (e) replaces the class's formal run (`QPT2Cat.frun`) by a filtered copy.
Is the event still priced, and what must be re-proved? Here the Type II event is built from a **class
semantics** `σ : ClsSem` (a row function and a domain per class, in the local coordinates `crd (QuC e)`),
with every other ingredient (catalogue code, budget `ℓ(n)`, constants `kOf`, certificate data) verbatim from
`QPT2Cat` / `QPGateCEv`.

* `typeIIS σ`, `typeIIS_local`, `card_canonCatS_le`, **`typeIIS_price`**: locality and the price
  `law P (typeIIS σ L e n) ≤ r_II^n` hold for EVERY `σ`, at the same rate `QPT2Cat.rII`. The proof reads the
  law of the real disorder of the event and T2B's per-class price `CertClass.law_event_le`, which holds for any
  certified `CertClass`; no run of the rule occurs. So the class's formal run is ours to choose.
* `typeIIS_semG`: the semantics `semG` (rows `rowVal` of `frun`, domain `domRGap`) gives route C's event
  `QPGateC.typeIIG` **by `rfl`**.
* **The cover.** `CoverHypS σ` = `QPGateC.CoverHypG` with the three class-run fields replaced by ONE domain
  field `rl_dom` and the row field `rl_row` at `σ`; `typeIIS_cover`. The real run enters only through
  `rl_dom`, `rl_row` (the class run at the class sample against the actual run) and through `budget`
  (the actual envelope `Zact`, the code side, unchanged by `σ`).
* **The cover obligation** `CoverOblS σ X` (frozen): at every actual capped shell and every record of `X`,
  the class sample lies in `σ.dom` and every kept row of `σ` equals the actual row `actRow`.
  `toCoverHypS`: `CoverOblS` + the (σ-independent) code fields + `cert` at `σ` + `budget` give `CoverHypS`.
  `coverOblS_semG`: at `semG` the obligation is exactly what route C already derives from `RLT2Hyp`
  (`rl_gate`, `rl_gapOK`, `rl_row`, `mask_hard`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical ENNReal Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPCyl QPRun QPObs QPT2Cat QPT2RL QPT2Cover QPT2Code
open ImbrieModel.QPT2Moment (CertClass Consts sample)

namespace QPGhE

/-! ## 1. Class semantics and its event -/

/-- **A class semantics**: per volume, key and class, a kept-row function and a domain, both in the local
coordinates `crd (QuC e)` of the class sample. -/
structure ClsSem where
  row : (L : ℕ) → (e : CD.Key) → T2Class → KRow → (crd (QuC e) → ℝ) → ℝ
  dom : (L : ℕ) → (e : CD.Key) → T2Class → Set (crd (QuC e) → ℝ)

/-- **The class as a T2B `CertClass` under the semantics `σ`** (coordinates, `q`, certificate data as in
`QPT2Cat.toCert`). -/
def toCertS (σ : ClsSem) (T : T2Par) (L : ℕ) (e : CD.Key) (c : T2Class) (n : ℕ)
    (d : CertData (QuC e) c.rows.length) : CertClass where
  coords := crd (QuC e)
  dom := σ.dom L e c
  rows := c.rows.length
  row := fun i x => σ.row L e c (c.rows.get i) x
  q := ⌊T.K.V * n⌋₊
  groups := d.groups
  group := d.group
  pivot := d.pivot
  slope := d.slope
  tag := d.tag

/-- **The event of one class under `σ`.** -/
def classEvS (σ : ClsSem) (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) (n : ℕ) :
    Set Disorder :=
  (toCertS σ T L e c n (bareData (QuC e) _)).event (kOf T F γ) (F.P γ).ε n

theorem event_toCertS (σ : ClsSem) (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class)
    (n : ℕ) (d : CertData (QuC e) c.rows.length) :
    (toCertS σ T L e c n d).event (kOf T F γ) (F.P γ).ε n = classEvS σ T F γ L e c n := rfl

/-- **The Y filter under `σ`**: some certificate data make the class a certified T2B class. -/
def filtS (σ : ClsSem) (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) :
    Prop :=
  ∃ d : CertData (QuC e) c.rows.length, (toCertS σ T L e c n d).Cert (kOf T F γ) (F.P γ).ε n

/-- **The catalogue under `σ`.** -/
def canonCatS (σ : ClsSem) (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) :
    Finset T2Class :=
  cat (CD.lo e + 1) (budget T n) (filtS σ T F γ L e n)

/-- **The Type II event under `σ`.** -/
def typeIIS (σ : ClsSem) (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) : Set Disorder :=
  ⋃ c ∈ canonCatS σ T F γ L e n, classEvS σ T F γ L e c n

/-! ## 2. Route C is the instance `semG` -/

/-- **Route C's semantics**: rows `rowVal` of the class's formal run `frun` at `ofSample (QuC e) x`, mask
box `Qu e`; domain `domRGap` (`D_c ∩ GapClause`). -/
def semG (T : T2Par) (F : RuleFam) (γ : ℝ) : ClsSem :=
  ⟨fun L e c h x => rowVal T F γ L (Qu e) c h (ofSample (QuC e) x),
    fun L e c => QPGateL.domRGap T F γ L e c⟩

/-- **Route C's event is the event of `semG`** (definitionally). -/
theorem typeIIS_semG (T : T2Par) (F : RuleFam) (γ : ℝ) :
    typeIIS (semG T F γ) T F γ = QPGateC.typeIIG T F γ := rfl

/-! ## 3. Locality, count, price: for every semantics -/

theorem classEvS_depOn (σ : ClsSem) (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class)
    (n : ℕ) : DepOn (classEvS σ T F γ L e c n) (QuC e) :=
  CertClass.event_depOn _ _ _ _ (QuC e) fun p hp => by
    simp only [toCertS, crd, Finset.mem_product] at hp
    exact hp.1

/-- **Locality in the form of `QPLadder.SeedPrices`**, for every semantics. -/
theorem typeIIS_local (σ : ClsSem) (T : T2Par) (F : RuleFam) (γ : ℝ) :
    ∀ L e n, DepOn (typeIIS σ T F γ L e n) (CD.box e) := by
  intro L e n
  refine DepOn.mono ?_ (QuC_subset_box e)
  exact DepOn.iUnion fun c => DepOn.iUnion fun _ => classEvS_depOn σ T F γ L e c n

theorem card_canonCatS_le (σ : ClsSem) (T : T2Par) (hE : 0 ≤ Ecat T) (F : RuleFam) (γ : ℝ) (L : ℕ)
    (e : CD.Key) (n : ℕ) : ((canonCatS σ T F γ L e n).card : ℝ) ≤ Real.exp (Ecat T * n) := by
  have h := card_cat_le (CD.lo e + 1) (budget T n) (filtS σ T F γ L e n)
  calc ((canonCatS σ T F γ L e n).card : ℝ) ≤ ((2 ^ budget T n : ℕ) : ℝ) := by
        exact_mod_cast h
    _ = (2 : ℝ) ^ budget T n := by push_cast; ring
    _ ≤ _ := two_pow_budget_le T hE n

/-- **Count × class price, for every semantics** (`QPGateC.law_typeIIG_le`, same proof: T2B's
`CertClass.law_event_le` holds for every certified `CertClass`). -/
theorem law_typeIIS_le (σ : ClsSem) (P : DisorderLaw) (T : T2Par) (hE : 0 ≤ Ecat T) (F : RuleFam) (γ : ℝ)
    (hK : (kOf T F γ).Legal) (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (L : ℕ) (e : CD.Key) (n : ℕ) :
    law P (typeIIS σ T F γ L e n) ≤ ENNReal.ofReal (Real.exp (Ecat T * n) *
      (Real.exp ((kOf T F γ).Estar P * n) * (F.P γ).ε ^ ((kOf T F γ).η * n))) := by
  have hq : 0 ≤ Real.exp ((kOf T F γ).Estar P * n) * (F.P γ).ε ^ ((kOf T F γ).η * n) := by
    have := Real.rpow_nonneg hε0.le ((kOf T F γ).η * n)
    positivity
  refine (QPPrice.law_finUnion_le (P := P) _ _ fun c hc => ?_).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (card_canonCatS_le σ T hE F γ L e n) hq))
  obtain ⟨d, hd⟩ := (mem_cat.mp hc).2
  rw [← event_toCertS σ T F γ L e c n d]
  exact CertClass.law_event_le P _ hK hε0 hε1 n _ hd

/-- **The price in the form of `QPLadder.SeedPrices`, for every semantics**, at route C's rate `r_II`. -/
theorem typeIIS_price (σ : ClsSem) (P : DisorderLaw) (T : T2Par) (hE : 0 ≤ Ecat T) (F : RuleFam) (γ : ℝ)
    (hK : (kOf T F γ).Legal) (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) :
    ∀ L e n, law P (typeIIS σ T F γ L e n) ≤ ENNReal.ofReal (rII P T F γ ^ n) := by
  intro L e n
  refine (law_typeIIS_le σ P T hE F γ hK hε0 hε1 L e n).trans (le_of_eq ?_)
  congr 1
  rw [rII, mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast ((F.P γ).ε ^ _),
    ← Real.rpow_mul hε0.le, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-! ## 4. Membership -/

theorem mem_typeIIS_iff {σ : ClsSem} {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {ω : Disorder} :
    ω ∈ typeIIS σ T F γ L e n ↔ ∃ c ∈ canonCatS σ T F γ L e n, ω ∈ classEvS σ T F γ L e c n := by
  simp only [typeIIS, Set.mem_iUnion, exists_prop]

/-- **Membership in a class event under `σ`**, read at the local coordinates of the class sample. -/
theorem mem_classEvS_iff {σ : ClsSem} {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key}
    {c : T2Class} {n : ℕ} {ω : Disorder} :
    ω ∈ classEvS σ T F γ L e c n ↔ sample (crd (QuC e)) ω ∈ σ.dom L e c ∧
      CertClass.threshold (kOf T F γ) (F.P γ).ε n <
        ENNReal.ofReal ((F.P γ).ε ^ (-((kOf T F γ).ρ + (kOf T F γ).κ * (kOf T F γ).CE) * n) *
          (kOf T F γ).τ0 ^ (-(⌊T.K.V * n⌋₊ : ℝ))) *
        ∏ i : Fin c.rows.length,
          max 1 (ENNReal.ofReal |σ.row L e c (c.rows.get i) (sample (crd (QuC e)) ω)|)⁻¹ := Iff.rfl

theorem mem_typeIIS_of_prog {σ : ClsSem} {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {ω : Disorder} {os : List Op} {s : MSt}
    (hrun : execOps os (init (CD.lo e + 1)) = some s) (hlen : (assemble os).length < budget T n)
    (hY : filtS σ T F γ L e n (toClass s)) (hω : ω ∈ classEvS σ T F γ L e (toClass s) n) :
    ω ∈ typeIIS σ T F γ L e n :=
  mem_typeIIS_iff.mpr ⟨toClass s, mem_cat_of_prog hrun hlen hY, hω⟩

/-! ## 5. The cover -/

variable {L : ℕ}

/-- **The cover hypotheses under `σ`** (`QPGateC.CoverHypG` with `cert` at `σ` and the three class-run
fields `mask_hard`, `rl_gate`, `rl_gap` merged into the one domain field `rl_dom`). -/
structure CoverHypS (σ : ClsSem) (T : T2Par) (F : RuleFam) (γ : ℝ) where
  recs : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (_i : (St F γ ω L j).ord.idx)
    (_t : ShellIx (St F γ ω L j).aIdx), List (List Op × MSt)
  exec : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs L ω j i t,
      execOps p.1 (init (CD.lo (key F γ ω L j i) + 1)) = some p.2
  short : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs L ω j i t,
      (assemble p.1).length < budget T (grade F γ ω L j i)
  cert : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs L ω j i t,
      filtS σ T F γ L (key F γ ω L j i) (grade F γ ω L j i) (toClass p.2)
  /-- the class sample lies in the domain of `σ` -/
  rl_dom : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs L ω j i t,
      sample (crd (QuC (key F γ ω L j i))) ω ∈ σ.dom L (key F γ ω L j i) (toClass p.2)
  /-- the kept rows of `σ` at the class sample are the actual rows -/
  rl_row : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs L ω j i t,
      ∀ r ∈ (toClass p.2).rows,
        σ.row L (key F γ ω L j i) (toClass p.2) r (sample (crd (QuC (key F γ ω L j i))) ω) =
          actRow F γ L ω r
  budget : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ENNReal.ofReal ‖Weak.A (F.Pr γ ω) (St F γ ω L j) i t‖ ≤
        ENNReal.ofReal (Weak.tM (F.Pr γ ω) (St F γ ω L j) i t *
            Real.exp ((kOf T F γ).C * grade F γ ω L j i) * (F.P γ).ε ^ grade F γ ω L j i) *
          ((recs L ω j i t).map fun p => Zact T F γ L ω (grade F γ ω L j i) (toClass p.2)).foldr
            max 0

variable {σ : ClsSem} {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {K : Count.Consts}

theorem exists_rec_aboveS (H : CoverHypS σ T F γ) (hε : 0 < (F.P γ).ε) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    (hf : CapFail F γ L ω j i t) :
    ∃ p ∈ H.recs L ω j i t, CertClass.threshold (kOf T F γ) (F.P γ).ε (grade F γ ω L j i) <
      Zact T F γ L ω (grade F γ ω L j i) (toClass p.2) := by
  obtain ⟨hA, hMA⟩ := tM_lt_of_cap_lt_one hf.2.2.2.1 hf.2.2.2.2.2
  exact exists_mem_lt_of_lt_foldr_max (thr_lt_of_budget hε hA hMA (H.budget L ω j i t hf))

/-- **Membership in the class event under `σ`** at an actual capped shell. -/
theorem mem_classEvS_of_rec (H : CoverHypS σ T F γ) {L : ℕ} {ω : Disorder}
    {j : ℕ} {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    (hf : CapFail F γ L ω j i t) {p : List Op × MSt} (hp : p ∈ H.recs L ω j i t)
    (hZ : CertClass.threshold (kOf T F γ) (F.P γ).ε (grade F γ ω L j i) <
      Zact T F γ L ω (grade F γ ω L j i) (toClass p.2)) :
    ω ∈ classEvS σ T F γ L (key F γ ω L j i) (toClass p.2) (grade F γ ω L j i) := by
  refine mem_classEvS_iff.mpr ⟨H.rl_dom L ω j i t hf p hp, lt_of_lt_of_eq hZ ?_⟩
  unfold Zact
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [H.rl_row L ω j i t hf p hp _ (List.get_mem _ _)]

/-- **The cover under any semantics** (`QPGateC.typeIIG_cover`, same route). -/
theorem typeIIS_cover (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (H : CoverHypS σ T F γ) :
    ∀ L e, QPObs.capObs F γ L e ⊆ ⋃ n : ℕ, typeIIS σ T F γ L e (CD.scale e + n) := by
  intro L e ω hω
  obtain ⟨hu, hh, j, i, hi, hnc, ⟨t, ht, htt⟩, hk⟩ := hω
  have hacc := shell_accepted h hu i ht
  have hcap : Weak.cap (F.Pr γ ω) (St F γ ω L j) i t < 1 := htt.resolve_left (not_not.mpr hacc)
  have hf : CapFail F γ L ω j i t := ⟨hu, hh, hi, hnc, hacc, hcap⟩
  subst hk
  obtain ⟨p, hp, hZ⟩ := exists_rec_aboveS H h.valid.ε_pos hf
  have hmem := mem_typeIIS_of_prog (H.exec L ω j i t hf p hp) (H.short L ω j i t hf p hp)
    (H.cert L ω j i t hf p hp) (mem_classEvS_of_rec H hf hp hZ)
  refine Set.mem_iUnion.mpr ⟨grade F γ ω L j i - CD.scale (key F γ ω L j i), ?_⟩
  rw [Nat.add_sub_cancel' (scale_le_grade h hu hi)]
  exact hmem

/-! ## 6. The cover obligation, and route C's instance -/

/-- **THE COVER OBLIGATION of a semantics** (frozen): at every actual capped shell and every record of `X`,
the class sample lies in `σ.dom`, and every kept row of `σ` at the class sample equals the actual row. These
are the only places where the actual run meets the class's formal run. -/
def CoverOblS (σ : ClsSem) (X : ActualBX F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs X L ω j i t,
      sample (crd (QuC (key F γ ω L j i))) ω ∈ σ.dom L (key F γ ω L j i) (toClass p.2) ∧
      ∀ r ∈ (toClass p.2).rows,
        σ.row L (key F γ ω L j i) (toClass p.2) r (sample (crd (QuC (key F γ ω L j i))) ω) =
          actRow F γ L ω r

/-- **`CoverHypS` from the obligation**: the code fields (`exec`, `short`) do not depend on `σ`; `cert` (the
Y certificate at `σ`) and `budget` are the other packages' fields. -/
def toCoverHypS (T : T2Par) (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (X : ActualBX F γ) {cQ hO hB cO cB cW : ℝ} (hC : CountHyp X cQ hO hB cO cB cW)
    (hE : (Kbits cQ hO hB cO cB cW + 1) * Real.log 2 ≤ Ecat T)
    (cert : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs X L ω j i t,
        filtS σ T F γ L (key F γ ω L j i) (grade F γ ω L j i) (toClass p.2))
    (budget : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ENNReal.ofReal ‖Weak.A (F.Pr γ ω) (St F γ ω L j) i t‖ ≤
          ENNReal.ofReal (Weak.tM (F.Pr γ ω) (St F γ ω L j) i t *
              Real.exp ((kOf T F γ).C * grade F γ ω L j i) * (F.P γ).ε ^ grade F γ ω L j i) *
            ((recs X L ω j i t).map fun p => Zact T F γ L ω (grade F γ ω L j i) (toClass p.2)).foldr
              max 0)
    (hO : CoverOblS σ X) : CoverHypS σ T F γ where
  recs := recs X
  exec := exec X
  short := short T h X hC hE
  cert := cert
  rl_dom := fun L ω j i t hf p hp => (hO L ω j i t hf p hp).1
  rl_row := fun L ω j i t hf p hp => (hO L ω j i t hf p hp).2
  budget := budget

/-- **Route C's obligation is what it already proves**: at `semG`, `CoverOblS` follows from `RLT2Hyp`, `RowsOK`
and `PivOK` (`rl_gate`, `rl_gapOK`, `rl_row`, `mask_hard`; unit from the capped shell). -/
theorem coverOblS_semG (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (X : ActualBX F γ) (R : QPRLT2.RLT2Hyp T F γ)
    (hR : QPRLT2.RowsOK X) (hP : QPRLT2.PivOK T X) : CoverOblS (semG T F γ) X := by
  intro L ω j i t hf p hp
  have hQS : Qu (key F γ ω L j i) ⊆ QuC (key F γ ω L j i) := Qu_subset_QuC _
  have hdom : ext (QuC (key F γ ω L j i)) ω ∈
      QPGateL.DomGap T F γ L (Qu (key F γ ω L j i)) (toClass p.2) := by
    refine ⟨⟨fun x hx => ?_, fun x hx hxQ => ?_, QPRLT2.rl_gate X hϑ R hP L ω j i t hf p hp⟩,
      QPGateL.rl_gapOK X R hP L ω j i t hf p hp⟩
    · have hu := hf.1
      obtain ⟨e1, e2, e3⟩ := blockEq_ext _ ω x (hQS hx)
      exact ⟨e1 ▸ hu.2.1 x, e2 ▸ hu.1 x, e3 ▸ hu.2.2 x⟩
    · obtain ⟨-, e2, -⟩ := blockEq_ext _ ω x (hQS hxQ)
      rw [← e2]
      exact mask_hard X L ω j i t hf p hp x hx hxQ
  exact ⟨hdom, fun r hr => QPRLT2.rl_row h hϑ hτ X R hR L ω j i t hf p hp r hr⟩

/-- **Transfer of the obligation along pointwise agreement**: if at every class sample of a record the
semantics `σ'` has the domain membership and the rows of `σ`, the obligation passes from `σ` to `σ'`. -/
theorem coverOblS_of_agree {σ σ' : ClsSem} {X : ActualBX F γ} (hO : CoverOblS σ X)
    (hag : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs X L ω j i t,
        (sample (crd (QuC (key F γ ω L j i))) ω ∈ σ.dom L (key F γ ω L j i) (toClass p.2) →
          sample (crd (QuC (key F γ ω L j i))) ω ∈ σ'.dom L (key F γ ω L j i) (toClass p.2)) ∧
        ∀ r ∈ (toClass p.2).rows,
          σ'.row L (key F γ ω L j i) (toClass p.2) r (sample (crd (QuC (key F γ ω L j i))) ω) =
            σ.row L (key F γ ω L j i) (toClass p.2) r (sample (crd (QuC (key F γ ω L j i))) ω)) :
    CoverOblS σ' X := by
  intro L ω j i t hf p hp
  obtain ⟨hd, hr⟩ := hO L ω j i t hf p hp
  obtain ⟨hd', hr'⟩ := hag L ω j i t hf p hp
  exact ⟨hd' hd, fun r hrm => (hr' r hrm).trans (hr r hrm)⟩

end QPGhE
