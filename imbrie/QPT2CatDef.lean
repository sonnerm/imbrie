import imbrie.QPT2CatCode
import imbrie.QPT2Moment
import imbrie.QPCyl
import imbrie.QPRun
import imbrie.FCRun
import imbrie.PXWeak
import imbrie.QPPrice

/-! # QPT2CatDef · the canonical Type II event `typeII L e n` (package T2A)

Round QA (2026-12-07), package **T2A** of `QP_workorder.md`; log `QP_T2A_log.md` (the frozen
definition is copied verbatim at its top).

Sources: `CP2_Event_Prices.md` (CP2-P) (6.9), (6.10), §6.1, §2 (2.1); `CP2_TypeII_Structure.md`
(CP2-T) §4 (class semantics, (4.1)), §§6–8 (code, Theorem CP2-TypedCatalogue, (8.1)–(8.2)).

**The event (CP2-P (6.9)).** On the uncollared residual box `Q = Qu e = [lo e + 1, hi e]` and at the
principal grade `n`, read at the sample box `QuC e` (`= Qu e`, plus the exterior block `−1` at a key
clipped at the left end; package QUC, 2026-12-08: the volume Hamiltonian keeps `J_{−1} Z_0`),

  `typeII L e n = ⋃_{c ∈ Ĉ_n(Q)} π_Q⁻¹ (D_c ∩ {Ẑ_c > e^{−Cn} ε^{−n}})`,
  `Ẑ_c = ε^{−(ρ+κC_E)n} τ_0^{−⌊Vn⌋} ∏_{h kept in c} max{1, |F_h|⁻¹}`  (`|0|⁻¹ = ∞`),

each class being a `QPT2Moment.CertClass` (package T2B) on the coordinates `Q × {h, Γ, J}`:

* a local input `x` on `Q` is read as the sample `ofSample Q x` (= `ext Q ω` for `x = sample ω`): the
  blocks of `Q` from `x`, every other block `(h, Γ, J) = (0, 1, 0)` (unit and hard: CP2-P (2.1)'s
  extension);
* `F_h` (CP2-T (4.1)) is the difference of the formal reference energies `Weak.eref` of the state
  after `t_h` steps of the canonical completed formal run `FC.wRunPC` (history: the class's local
  birth record; mask: the class's mask on `Q`, hard outside), at the labels `z_h`, `z'_h` on the
  reset window `I_h` (stored relative to `+`) and `+` outside;
* `D_c` = unit on `Q`, hard (`|Γ_x| ≥ τ_0`) on the class's mask, and the gate (`χ_B`, the birth
  test) of every recorded pivot birth equal to `1` in the same formal run (the angular part);
* `Ĉ_n(Q)` (`canonCat`) = the descriptions decoded (`QPT2CatCode.dec`, anchor `lo e + 1`) from a
  bitstring of length `< ℓ(n) = ⌊E_cat n / log 2⌋`, `E_cat = E_H + E_enc`, that pass the Y
  certificate: **some** certificate data (groups, pivots, slopes, tags) makes the class satisfy
  T2B's `CertClass.Cert` (CP2-P §6.1).

The constants `ρ, C_E, V, C, …` are T2B's `Consts` (field `T.K`) with `κ := (F.P γ).κ` and
`τ_0 := (F.n γ).τ0` (the level of the formal run's mask `SB.mask`); `ε := (F.P γ).ε`.

**Proved here:** `typeII_local` (the `SeedPrices` field, at the collared `box e`), the count
`card_canonCat_le : |Ĉ_n(Q)| ≤ e^{E_cat n}`, the price `law_typeII_le` (count × T2B's class price,
CP2-P (6.11)), and the membership lemma for the cover (T2C) `mem_typeII_of_prog`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPCyl QPRun ImbrieModel.QPT2Moment

namespace QPT2Cat

/-! ## The uncollared box, its coordinates, the fixed extension -/

/-- The uncollared residual box `Q = [lo e + 1, hi e]` of a collared key (design D4). -/
def Qu (e : CD.Key) : Finset ℤ := Finset.Icc (CD.lo e + 1) (CD.hi e)

theorem Qu_subset_box (e : CD.Key) : Qu e ⊆ CD.box e := by
  intro x hx
  simp only [Qu, Finset.mem_Icc] at hx
  simp only [CD.box, Finset.mem_Icc]
  omega

/-- **The sample box of the class (package QUC, maintainer's decision 2026-12-08).** The class reads
its run at `ext (QuC e) ω`: `Qu e` with the left exterior block `−1` added at a key clipped at the
left end of the volume (`lo e = −1`), i.e. the collared `box e = [−1, hi e]` there, and `Qu e`
elsewhere. The volume Hamiltonian contains the boundary bond `J_{−1} Z_0` (`ImbrieModel.boxHam`,
the start atom `inl (inr 0)`); `ext (Qu e)` would set `J_{−1} = 0` (`QU_T2RL_log.md` §1). The mask
stays `maskFn (Qu e) c`. (At `lo e = −1 ≤ hi e` this is `insert (−1) (Qu e)`.) -/
def QuC (e : CD.Key) : Finset ℤ := if CD.lo e = -1 then CD.box e else Qu e

theorem Qu_subset_QuC (e : CD.Key) : Qu e ⊆ QuC e := by
  unfold QuC
  split_ifs
  · exact Qu_subset_box e
  · exact le_rfl

theorem QuC_subset_box (e : CD.Key) : QuC e ⊆ CD.box e := by
  unfold QuC
  split_ifs
  · exact le_rfl
  · exact Qu_subset_box e

theorem mem_QuC_iff {e : CD.Key} {x : ℤ} :
    x ∈ QuC e ↔ x ∈ Qu e ∨ (CD.lo e = -1 ∧ x = -1 ∧ -1 ≤ CD.hi e) := by
  unfold QuC
  split_ifs with h
  · simp only [CD.box, Qu, Finset.mem_Icc]
    omega
  · simp [h]

/-- `|QuC e| ≤ |Qu e| + 1`. -/
theorem card_QuC_le (e : CD.Key) : (QuC e).card ≤ (Qu e).card + 1 := by
  unfold QuC
  split_ifs with h
  · calc (CD.box e).card ≤ (insert (-1) (Qu e)).card := by
          refine Finset.card_le_card fun x hx => ?_
          simp only [CD.box, Qu, Finset.mem_Icc, Finset.mem_insert, h] at hx ⊢
          omega
      _ ≤ (Qu e).card + 1 := Finset.card_insert_le _ _
  · exact Nat.le_succ _

/-- The coordinates of the blocks of `Q`: `(site, channel)`, channel `0, 1, 2` = `h, Γ, J`. -/
def crd (Q : Finset ℤ) : Finset (ℤ × Fin 3) := Q ×ˢ Finset.univ

theorem mem_crd {Q : Finset ℤ} {z : ℤ} (hz : z ∈ Q) (a : Fin 3) : (z, a) ∈ crd Q := by
  simp [crd, hz]

/-- **A local input on `Q` as a sample**: the blocks of `Q` from `x`, every other block `(0, 1, 0)`. -/
def ofSample (Q : Finset ℤ) (x : crd Q → ℝ) : Disorder :=
  (fun z => if h : z ∈ Q then x ⟨(z, 0), mem_crd h 0⟩ else 0,
    fun z => if h : z ∈ Q then x ⟨(z, 1), mem_crd h 1⟩ else 1,
    fun z => if h : z ∈ Q then x ⟨(z, 2), mem_crd h 2⟩ else 0)

/-- **The fixed extension** of the blocks of `T`: outside `T` every block is `(0, 1, 0)`. -/
def ext (T : Finset ℤ) (ω : Disorder) : Disorder := ofSample T (sample (crd T) ω)

theorem ext_apply (T : Finset ℤ) (ω : Disorder) :
    ext T ω = (fun x => if x ∈ T then ω.1 x else 0,
      fun x => if x ∈ T then ω.2.1 x else 1,
      fun x => if x ∈ T then ω.2.2 x else 0) := by
  unfold ext ofSample
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext z <;> by_cases hz : z ∈ T <;>
    simp [hz, sample, rd, field, transverse, bond]

theorem blockEq_ext (T : Finset ℤ) (ω : Disorder) : BlockEq T ω (ext T ω) := by
  intro x hx
  simp [ext_apply, field, transverse, bond, hx]

/-! ## The parameters of the event -/

/-- **The parameters of the canonical Type II event** besides the rule family: the formal run's
filter parameters `fp` and gate cutoff `ϑ` (as in `FC.wRunC_rule`: any `fp`, `ϑ s = 1` for
`s ≤ 1/4`), T2B's constants `K` (`ρ, C_E, V, C, G_H, C_Σ, C_R, g_0, η_J, κ_B, C_κ`; its `κ`, `τ0`
are overridden by the rule's, `kOf`), and the entropy constants `E_H` (CP2-P (3.3)) and `E_enc`
(CP2-T (8.1)). For the cover, CP2-T (8.2a) asks `C ≥ max(C_old, C_cover)`. -/
structure T2Par where
  fp : I1FRun.Params
  ϑ : ℝ → ℝ
  K : QPT2Moment.Consts
  EH : ℝ
  Eenc : ℝ

/-- T2B's constants at the rule: `κ = (F.P γ).κ`, `τ_0 = (F.n γ).τ0`. -/
def kOf (T : T2Par) (F : RuleFam) (γ : ℝ) : QPT2Moment.Consts :=
  { T.K with κ := (F.P γ).κ, τ0 := (F.n γ).τ0 }

/-- `E_cat = E_H + E_enc` (CP2-T (8.2)). -/
def Ecat (T : T2Par) : ℝ := T.EH + T.Eenc

/-- The code budget `ℓ(n) = ⌊E_cat n / log 2⌋` (bits). -/
def budget (T : T2Par) (n : ℕ) : ℕ := ⌊Ecat T * n / Real.log 2⌋₊

/-! ## The semantics of a class -/

/-- The mask of a class on `Q`, hard outside `Q`. -/
def maskFn (Q : Finset ℤ) (c : T2Class) : ℤ → Bool := fun x => decide (x ∈ c.mask ∨ x ∉ Q)

/-- The formal run's fixed data at a sample (`I1MRule.rW`: the rule's parameters with the radius
field of the sample, origin `0`). -/
def wpar (T : T2Par) (F : RuleFam) (γ : ℝ) (ω : Disorder) : I1WRun.WPar :=
  ⟨RT.withRq F.bp (F.P γ) ω 0, F.par, F.bp, T.ϑ⟩

/-- **The formal run of a class** at a sample: the canonical completed run `𝔚_{H,μ}` (`FC.wRunPC`)
along the class's local birth record, with its mask. -/
def frun (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (Q : Finset ℤ) (c : T2Class) (ω : Disorder) :
    ℕ → I1WRun.WSt L :=
  FC.wRunPC T.fp (wpar T F γ ω) (F.D L) (F.n γ) (maskFn Q c) ω 0 (F.plus L) c.hist

/-- The label `z` on the window `I` (as the set of sites where it differs from `+`), `+` elsewhere. -/
def lab {L : ℕ} (Z : Finset ℤ) (I : PP.Iv) (plus : Config L) : Config L :=
  fun i => if I.lo ≤ (i : ℤ) ∧ (i : ℤ) ≤ I.hi ∧ (i : ℤ) ∈ Z then 1 - plus i else plus i

/-- **The kept-row function** `F_h` (CP2-T (4.1)) at a sample: `𝓔_{t_h}(z_h|I_h, +) − 𝓔_{t_h}(z'_h|I_h, +)`,
the reference energies `Weak.eref` of the formal state after `t_h` steps. -/
def rowVal (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (Q : Finset ℤ) (c : T2Class) (h : KRow)
    (ω : Disorder) : ℝ :=
  Weak.eref (frun T F γ L Q c ω h.t).Y.st (lab h.z h.I (frun T F γ L Q c ω h.t).Y.st.plus) -
    Weak.eref (frun T F γ L Q c ω h.t).Y.st (lab h.z' h.I (frun T F γ L Q c ω h.t).Y.st.plus)

/-- **The domain `D_c`** at a sample: unit on `Q`, hard on the class's mask in `Q` at
`τ_0 = (F.n γ).τ0`, and every recorded pivot birth passes its gate in the formal run. (The mask
clause reads `x ∈ Q` since QUC: the sample box `QuC e` may contain the exterior block `−1`, where
the sample is no longer the fixed hard extension.) -/
def Dom (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (Q : Finset ℤ) (c : T2Class) : Set Disorder :=
  {ω | (∀ x ∈ Q, BlockUnit ω x) ∧ (∀ x ∈ c.mask, x ∈ Q → (F.n γ).τ0 ≤ |transverse ω x|) ∧
    ∀ p ∈ c.piv, ((frun T F γ L Q c ω (p.k + 1)).gt p.B).1 = 1}

/-- Certificate data of a class with `r` kept rows (T2B's fields beyond the semantics). -/
structure CertData (Q : Finset ℤ) (r : ℕ) where
  groups : ℕ
  group : Fin r → Fin groups
  pivot : Fin groups → crd Q → Option (Fin r)
  slope : Fin r → ℝ
  tag : Fin r → ℕ

/-- **The class as a T2B `CertClass`** with certificate data `d`: coordinates `S × {h, Γ, J}` (`S`
the sample box, `QuC e` for the event; `Q` the mask box, `Qu e`), `dom = D_c`, rows `F_h` in the
order of the description, `q = ⌊Vn⌋`. -/
def toCert (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (S Q : Finset ℤ) (c : T2Class) (n : ℕ)
    (d : CertData S c.rows.length) : CertClass where
  coords := crd S
  dom := {x | ofSample S x ∈ Dom T F γ L Q c}
  rows := c.rows.length
  row := fun i x => rowVal T F γ L Q c (c.rows.get i) (ofSample S x)
  q := ⌊T.K.V * n⌋₊
  groups := d.groups
  group := d.group
  pivot := d.pivot
  slope := d.slope
  tag := d.tag

/-- The trivial (uncertified) data: one group, no pivots. -/
def bareData (S : Finset ℤ) (r : ℕ) : CertData S r := ⟨1, fun _ => 0, fun _ _ => none, 0, 0⟩

/-- **The event of one class** `π_Q⁻¹(D_c ∩ {Ẑ_c > e^{−Cn}ε^{−n}})` (T2B's `CertClass.event`). -/
def classEv (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (S Q : Finset ℤ) (c : T2Class) (n : ℕ) :
    Set Disorder :=
  (toCert T F γ L S Q c n (bareData S _)).event (kOf T F γ) (F.P γ).ε n

/-- The event does not read the certificate data. -/
theorem event_toCert (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (S Q : Finset ℤ) (c : T2Class)
    (n : ℕ) (d : CertData S c.rows.length) :
    (toCert T F γ L S Q c n d).event (kOf T F γ) (F.P γ).ε n = classEv T F γ L S Q c n := rfl

/-! ## The canonical catalogue and the event -/

/-- **The Y filter** (CP2-P §6.1): some certificate data makes the class a certified T2B class. -/
def filt (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) : Prop :=
  ∃ d : CertData (QuC e) c.rows.length,
    (toCert T F γ L (QuC e) (Qu e) c n d).Cert (kOf T F γ) (F.P γ).ε n

/-- **The canonical catalogue `Ĉ_n(Q)`**: the descriptions decoded at the anchor `lo e + 1` from a
bitstring of length `< ℓ(n)` that pass the Y filter. -/
def canonCat (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) : Finset T2Class :=
  cat (CD.lo e + 1) (budget T n) (filt T F γ L e n)

/-- **The canonical Type II event** (CP2-P (6.9)), read at `ext (QuC e) ω` with the mask on `Qu e`. -/
def typeII (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) : Set Disorder :=
  ⋃ c ∈ canonCat T F γ L e n, classEv T F γ L (QuC e) (Qu e) c n

/-! ## Locality -/

theorem classEv_depOn (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (S Q : Finset ℤ) (c : T2Class)
    (n : ℕ) : DepOn (classEv T F γ L S Q c n) S :=
  CertClass.event_depOn _ _ _ _ S fun p hp => by
    simp only [toCert, crd, Finset.mem_product] at hp
    exact hp.1

/-- **`typeII_local` in the form of `QPLadder.SeedPrices`**: the event depends only on the blocks of
`QuC e ⊆ box e`. Free: every function is evaluated at the local input. -/
theorem typeII_local (T : T2Par) (F : RuleFam) (γ : ℝ) :
    ∀ L e n, DepOn (typeII T F γ L e n) (CD.box e) := by
  intro L e n
  refine DepOn.mono ?_ (QuC_subset_box e)
  exact DepOn.iUnion fun c => DepOn.iUnion fun _ => classEv_depOn T F γ L (QuC e) (Qu e) c n

/-! ## The count -/

/-- `2^{ℓ(n)} ≤ e^{E_cat n}`. -/
theorem two_pow_budget_le (T : T2Par) (hE : 0 ≤ Ecat T) (n : ℕ) :
    (2 : ℝ) ^ budget T n ≤ Real.exp (Ecat T * n) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h0 : 0 ≤ Ecat T * n / Real.log 2 := by positivity
  have hfl : (budget T n : ℝ) * Real.log 2 ≤ Ecat T * n := by
    have := Nat.floor_le h0
    rw [budget]
    calc (⌊Ecat T * n / Real.log 2⌋₊ : ℝ) * Real.log 2 ≤ Ecat T * n / Real.log 2 * Real.log 2 :=
          mul_le_mul_of_nonneg_right this hl.le
      _ = Ecat T * n := by field_simp
  calc (2 : ℝ) ^ budget T n = Real.exp (budget T n * Real.log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
        ring_nf
    _ ≤ Real.exp (Ecat T * n) := Real.exp_le_exp.mpr hfl

/-- **The count (CP2-P (6.10))**: `|Ĉ_n(Q)| ≤ e^{E_cat n}`, `E_cat = E_H + E_enc`. -/
theorem card_canonCat_le (T : T2Par) (hE : 0 ≤ Ecat T) (F : RuleFam) (γ : ℝ) (L : ℕ)
    (e : CD.Key) (n : ℕ) : ((canonCat T F γ L e n).card : ℝ) ≤ Real.exp (Ecat T * n) := by
  have h := card_cat_le (CD.lo e + 1) (budget T n) (filt T F γ L e n)
  calc ((canonCat T F γ L e n).card : ℝ) ≤ ((2 ^ budget T n : ℕ) : ℝ) := by
        exact_mod_cast h
    _ = (2 : ℝ) ^ budget T n := by push_cast; ring
    _ ≤ _ := two_pow_budget_le T hE n

/-! ## The price: count × class price -/

/-- **Count × class price** (CP2-P (6.11)): from T2B's per-class price
`CertClass.law_event_le`, `law P (typeII L e n) ≤ e^{E_cat n} e^{E_* n} ε^{ηn}`. -/
theorem law_typeII_le (P : DisorderLaw) (T : T2Par) (hE : 0 ≤ Ecat T) (F : RuleFam) (γ : ℝ)
    (hK : (kOf T F γ).Legal) (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (L : ℕ) (e : CD.Key)
    (n : ℕ) :
    law P (typeII T F γ L e n) ≤ ENNReal.ofReal (Real.exp (Ecat T * n) *
      (Real.exp ((kOf T F γ).Estar P * n) * (F.P γ).ε ^ ((kOf T F γ).η * n))) := by
  have hq : 0 ≤ Real.exp ((kOf T F γ).Estar P * n) * (F.P γ).ε ^ ((kOf T F γ).η * n) := by
    have := Real.rpow_nonneg hε0.le ((kOf T F γ).η * n)
    positivity
  refine (QPPrice.law_finUnion_le (P := P) _ _ fun c hc => ?_).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (card_canonCat_le T hE F γ L e n) hq))
  obtain ⟨d, hd⟩ := (mem_cat.mp hc).2
  rw [← event_toCert T F γ L (QuC e) (Qu e) c n d]
  exact CertClass.law_event_le P _ hK hε0 hε1 n _ hd

/-- `r_II = e^{E_cat + E_*} ε^η` (CP2-P (6.11)). -/
def rII (P : DisorderLaw) (T : T2Par) (F : RuleFam) (γ : ℝ) : ℝ :=
  Real.exp (Ecat T + (kOf T F γ).Estar P) * (F.P γ).ε ^ (kOf T F γ).η

/-- **`typeII_price` in the form of `QPLadder.SeedPrices`**: `law P (typeII L e n) ≤ r_II^n`. -/
theorem typeII_price (P : DisorderLaw) (T : T2Par) (hE : 0 ≤ Ecat T) (F : RuleFam) (γ : ℝ)
    (hK : (kOf T F γ).Legal) (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) :
    ∀ L e n, law P (typeII T F γ L e n) ≤ ENNReal.ofReal (rII P T F γ ^ n) := by
  intro L e n
  refine (law_typeII_le P T hE F γ hK hε0 hε1 L e n).trans (le_of_eq ?_)
  congr 1
  rw [rII, mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast ((F.P γ).ε ^ _),
    ← Real.rpow_mul hε0.le, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-! ## Membership (for the cover) -/

theorem mem_typeII_iff {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {ω : Disorder} :
    ω ∈ typeII T F γ L e n ↔
      ∃ c ∈ canonCat T F γ L e n, ω ∈ classEv T F γ L (QuC e) (Qu e) c n := by
  simp only [typeII, Set.mem_iUnion, exists_prop]

/-- Membership in a class event, read at the fixed extension: `ext S ω ∈ D_c` and the envelope
(rows evaluated at `ext S ω`) above the threshold. -/
theorem mem_classEv_iff {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {S Q : Finset ℤ} {c : T2Class}
    {n : ℕ} {ω : Disorder} :
    ω ∈ classEv T F γ L S Q c n ↔ ext S ω ∈ Dom T F γ L Q c ∧
      CertClass.threshold (kOf T F γ) (F.P γ).ε n <
        ENNReal.ofReal ((F.P γ).ε ^ (-((kOf T F γ).ρ + (kOf T F γ).κ * (kOf T F γ).CE) * n) *
          (kOf T F γ).τ0 ^ (-(⌊T.K.V * n⌋₊ : ℝ))) *
        ∏ i : Fin c.rows.length,
          max 1 (ENNReal.ofReal |rowVal T F γ L Q c (c.rows.get i) (ext S ω)|)⁻¹ := Iff.rfl

/-- **Membership from a program** (what the cover T2C proves at an actual cap failure): a program of
the label-flow machine, run from the anchor `lo e + 1`, whose code is shorter than `ℓ(n)`, whose
description passes the Y filter, with the sample in the class event. -/
theorem mem_typeII_of_prog {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {ω : Disorder} {os : List Op} {s : MSt}
    (hrun : execOps os (init (CD.lo e + 1)) = some s) (hlen : (assemble os).length < budget T n)
    (hY : filt T F γ L e n (toClass s)) (hω : ω ∈ classEv T F γ L (QuC e) (Qu e) (toClass s) n) :
    ω ∈ typeII T F γ L e n :=
  mem_typeII_iff.mpr ⟨toClass s, mem_cat_of_prog hrun hlen hY, hω⟩

/-! ## Non-degeneracy -/

/-- The event lies in the unit sector of `Q`: a sample with a non-unit block of `Q` is not in it. -/
theorem not_mem_typeII_of_nonunit {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {ω : Disorder} {x : ℤ} (hx : x ∈ Qu e) (hu : ¬ BlockUnit ω x) : ω ∉ typeII T F γ L e n := by
  intro h
  obtain ⟨c, -, hω⟩ := mem_typeII_iff.mp h
  have hD := (mem_classEv_iff.mp hω).1
  apply hu
  have h1 := hD.1 x hx
  obtain ⟨e1, e2, e3⟩ := blockEq_ext (QuC e) ω x (Qu_subset_QuC e hx)
  exact ⟨e1 ▸ h1.1, e2 ▸ h1.2.1, e3 ▸ h1.2.2⟩

/-- The empty description (no mask, history, rows or pivots). -/
def emptyClass : T2Class := ⟨∅, [], [], []⟩

/-- **Witness: the catalogue is not empty.** The empty description is in `Ĉ_n(Q)` as soon as the
code budget is positive, `G_H ≥ 1`, `V ≥ 0` and `3|QuC e| ≤ C_κ n` (its certificate: one group, no
rows; `D_c` = the unit box of `Q`, read on the coordinates of `QuC e`). -/
theorem emptyClass_mem_canonCat {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    (hb : 0 < budget T n) (hG : 1 ≤ T.K.GH) (hV : 0 ≤ T.K.V) (hS : 0 ≤ T.K.Csig)
    (hQ : ((crd (QuC e)).card : ℝ) ≤ T.K.Cκ * n) :
    emptyClass ∈ canonCat T F γ L e n := by
  refine mem_cat.mpr ⟨⟨[], hb, dec_nil _⟩, bareData (QuC e) 0, ?_⟩
  have hVn : 0 ≤ T.K.V * n := by positivity
  have hSn : 0 ≤ T.K.Csig * n := by positivity
  refine
    { meas_dom := ?_
      meas_row := fun i => i.elim0
      rows_le := by
        show ((0 : ℕ) : ℝ) ≤ T.K.V * n
        simpa using hVn
      q_le := Nat.floor_le hVn
      groups_pos := Nat.one_pos
      groups_le := hG
      coords_le := hQ
      pivot_ne := fun i => i.elim0
      tags_le := by
        show ((∑ i : Fin 0, (bareData (QuC e) 0).tag i : ℕ) : ℝ) ≤ T.K.Csig * n
        simpa using hSn
      dim_le := fun i => i.elim0
      slope_ge := fun i => i.elim0
      dominance := ⟨fun i => i.elim0, fun _ => 0, fun i => i.elim0, fun _ _ => le_rfl,
        fun v => v.elim0, fun _ _ _ _ _ _ _ _ v _ => v.elim0⟩ }
  · -- `D_c` of the empty class is the unit box of `Q`
    have hset : (toCert T F γ L (QuC e) (Qu e) emptyClass n (bareData (QuC e) 0)).dom =
        ⋂ z ∈ Qu e, {x : crd (QuC e) → ℝ | BlockUnit (ofSample (QuC e) x) z} := by
      refine Set.ext fun x => ⟨fun h => Set.mem_iInter₂.mpr fun z hz => h.1 z hz, fun h =>
        ⟨fun z hz => Set.mem_iInter₂.mp h z hz, fun z hz => by simp [emptyClass] at hz,
          fun p hp => by simp [emptyClass] at hp⟩⟩
    rw [hset]
    refine MeasurableSet.biInter (Set.to_countable _) fun z hz' => ?_
    have hz : z ∈ QuC e := Qu_subset_QuC e hz'
    have h0 : Measurable fun x : crd (QuC e) → ℝ => x ⟨(z, 0), mem_crd hz 0⟩ :=
      measurable_pi_apply _
    have h1 : Measurable fun x : crd (QuC e) → ℝ => x ⟨(z, 1), mem_crd hz 1⟩ :=
      measurable_pi_apply _
    have h2 : Measurable fun x : crd (QuC e) → ℝ => x ⟨(z, 2), mem_crd hz 2⟩ :=
      measurable_pi_apply _
    have hs : {x : crd (QuC e) → ℝ | BlockUnit (ofSample (QuC e) x) z} =
        {x | |x ⟨(z, 0), mem_crd hz 0⟩| ≤ 1} ∩ {x | |x ⟨(z, 1), mem_crd hz 1⟩| ≤ 1} ∩
          {x | |x ⟨(z, 2), mem_crd hz 2⟩| ≤ 1} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, BlockUnit, ofSample, field, transverse, bond,
        hz, dite_true, and_assoc]
    rw [hs]
    exact ((measurableSet_le h0.abs measurable_const).inter
      (measurableSet_le h1.abs measurable_const)).inter (measurableSet_le h2.abs measurable_const)

end QPT2Cat
