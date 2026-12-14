import imbrie.QPGateL
import imbrie.QPCyl
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.SMRows

/-! # QPGateCEv · route (C): the Type II class, filter, catalogue and event on `D_c^{gap}`

Round of 2026-12-08. Log: `QP_GATEC_log.md`. New file; no existing file edited.

The event has to change with the certificate (log §1): `CertClass.law_event_le` prices the event of the
class that carries the certificate. Here every object of `QPT2CatDef` that reads `D_c` is re-instantiated
with `QPGateL.DomGap = D_c ∩ GapClause`:

* `toCertG` (= `toCert` with `dom := D_c^{gap}`; same coordinates, rows, data), `classEvG`, `filtG`,
  `canonCatG`, `typeIIG`;
* locality `typeIIG_local`, count `card_canonCatG_le`, price `law_typeIIG_le`, `typeIIG_price` (same rate
  `QPT2Cat.rII`), membership `mem_classEvG_iff`, `mem_typeIIG_of_prog`;
* **the restriction lemma** `cert_restrict` (a `Cert` passes to every measurable subset of its domain;
  `dominance` by `rowsExpandOn_mono`) and `filtG_of_filt` (`filt ⇒ filtG` given `MeasGap`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical ENNReal
open MBL ImbrieModel PX QPCyl QPRun ImbrieModel.QPT2Moment QPT2Cat

namespace QPGateC

/-! ## 1. The restriction lemma -/

section Restrict
open SMRows

/-- **`RowsExpandOn` is antitone in the domain** (it reads pairs `x, dilB b u x` of the domain only). -/
theorem rowsExpandOn_mono {κ ι : Type*} [DecidableEq ι] {b : κ → Option ι} {U : Finset ι}
    {D D' : Set (κ → ℝ)} {F : (κ → ℝ) → ι → ℝ} {g : ι → ℝ} {α : ι → ι → ℝ} (hD : D' ⊆ D)
    (h : RowsExpandOn b U D F g α) : RowsExpandOn b U D' F g α :=
  fun x hx u hu hux N hN v hv => h x (hD hx) u hu (hD hux) N hN v hv

/-- A certificate class with its domain replaced by `D`. -/
def CertClass.withDom (c : CertClass) (D : Set (c.coords → ℝ)) : CertClass := { c with dom := D }

/-- **The restriction lemma**: every field of `CertClass.Cert` passes from `c.dom` to a MEASURABLE subset.
`meas_dom` is the only field that does not restrict by itself; `dominance` (`RowsExpandOn`) is antitone in
the domain; the other ten fields do not read the domain. -/
theorem cert_restrict {c : CertClass} {K : Consts} {ε : ℝ} {n : ℕ} (h : c.Cert K ε n)
    (D : Set (c.coords → ℝ)) (hD : D ⊆ c.dom) (hm : MeasurableSet D) :
    (CertClass.withDom c D).Cert K ε n := by
  obtain ⟨w, α, hw, hα, hs, hR⟩ := h.dominance
  exact ⟨hm, h.meas_row, h.rows_le, h.q_le, h.groups_pos, h.groups_le, h.coords_le, h.pivot_ne,
    h.tags_le, h.dim_le, h.slope_ge, ⟨w, α, hw, hα, hs, fun j => rowsExpandOn_mono hD (hR j)⟩⟩

end Restrict

/-! ## 2. The class on `D_c^{gap}` -/

/-- **The class as a T2B `CertClass` on `D_c^{gap}`**: `QPT2Cat.toCert` with `dom = D_c^{gap}`. -/
def toCertG (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (S Q : Finset ℤ) (c : T2Class) (n : ℕ)
    (d : CertData S c.rows.length) : CertClass :=
  CertClass.withDom (toCert T F γ L S Q c n d) {x | ofSample S x ∈ QPGateL.DomGap T F γ L Q c}

theorem toCertG_dom_sub (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (S Q : Finset ℤ) (c : T2Class) (n : ℕ)
    (d : CertData S c.rows.length) :
    (toCertG T F γ L S Q c n d).dom ⊆ (toCert T F γ L S Q c n d).dom := fun _ hx => hx.1

/-- **The event of one class on `D_c^{gap}`**. -/
def classEvG (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (S Q : Finset ℤ) (c : T2Class) (n : ℕ) :
    Set Disorder :=
  (toCertG T F γ L S Q c n (bareData S _)).event (kOf T F γ) (F.P γ).ε n

theorem event_toCertG (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (S Q : Finset ℤ) (c : T2Class)
    (n : ℕ) (d : CertData S c.rows.length) :
    (toCertG T F γ L S Q c n d).event (kOf T F γ) (F.P γ).ε n = classEvG T F γ L S Q c n := rfl

/-- The new class event is contained in the old one. -/
theorem classEvG_sub (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (S Q : Finset ℤ) (c : T2Class) (n : ℕ) :
    classEvG T F γ L S Q c n ⊆ classEv T F γ L S Q c n := fun _ h => ⟨h.1.1, h.2⟩

/-- **The Y filter on `D_c^{gap}`**: some certificate data make the class on `D_c^{gap}` a certified T2B
class. -/
def filtG (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) : Prop :=
  ∃ d : CertData (QuC e) c.rows.length,
    (toCertG T F γ L (QuC e) (Qu e) c n d).Cert (kOf T F γ) (F.P γ).ε n

/-- **`filt ⇒ filtG` given the measurability of `D_c^{gap}`** (`cert_restrict`). -/
theorem filtG_of_filt {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    (hm : QPGateL.MeasGap T F γ L e c) (h : filt T F γ L e n c) : filtG T F γ L e n c := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, cert_restrict hd _ (toCertG_dom_sub T F γ L (QuC e) (Qu e) c n d) hm⟩

/-- **The catalogue on `D_c^{gap}`**. -/
def canonCatG (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) : Finset T2Class :=
  cat (CD.lo e + 1) (budget T n) (filtG T F γ L e n)

/-- **The Type II event of route (C)**. -/
def typeIIG (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) : Set Disorder :=
  ⋃ c ∈ canonCatG T F γ L e n, classEvG T F γ L (QuC e) (Qu e) c n

/-! ## 3. Locality, count, price -/

theorem classEvG_depOn (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (S Q : Finset ℤ) (c : T2Class)
    (n : ℕ) : DepOn (classEvG T F γ L S Q c n) S :=
  CertClass.event_depOn _ _ _ _ S fun p hp => by
    simp only [toCertG, CertClass.withDom, toCert, crd, Finset.mem_product] at hp
    exact hp.1

/-- **`typeII_local` for `typeIIG`**. -/
theorem typeIIG_local (T : T2Par) (F : RuleFam) (γ : ℝ) :
    ∀ L e n, DepOn (typeIIG T F γ L e n) (CD.box e) := by
  intro L e n
  refine DepOn.mono ?_ (QuC_subset_box e)
  exact DepOn.iUnion fun c => DepOn.iUnion fun _ => classEvG_depOn T F γ L (QuC e) (Qu e) c n

theorem card_canonCatG_le (T : T2Par) (hE : 0 ≤ Ecat T) (F : RuleFam) (γ : ℝ) (L : ℕ)
    (e : CD.Key) (n : ℕ) : ((canonCatG T F γ L e n).card : ℝ) ≤ Real.exp (Ecat T * n) := by
  have h := card_cat_le (CD.lo e + 1) (budget T n) (filtG T F γ L e n)
  calc ((canonCatG T F γ L e n).card : ℝ) ≤ ((2 ^ budget T n : ℕ) : ℝ) := by
        exact_mod_cast h
    _ = (2 : ℝ) ^ budget T n := by push_cast; ring
    _ ≤ _ := two_pow_budget_le T hE n

/-- **Count × class price for `typeIIG`** (`QPT2Cat.law_typeII_le`, same proof). -/
theorem law_typeIIG_le (P : DisorderLaw) (T : T2Par) (hE : 0 ≤ Ecat T) (F : RuleFam) (γ : ℝ)
    (hK : (kOf T F γ).Legal) (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (L : ℕ) (e : CD.Key)
    (n : ℕ) :
    law P (typeIIG T F γ L e n) ≤ ENNReal.ofReal (Real.exp (Ecat T * n) *
      (Real.exp ((kOf T F γ).Estar P * n) * (F.P γ).ε ^ ((kOf T F γ).η * n))) := by
  have hq : 0 ≤ Real.exp ((kOf T F γ).Estar P * n) * (F.P γ).ε ^ ((kOf T F γ).η * n) := by
    have := Real.rpow_nonneg hε0.le ((kOf T F γ).η * n)
    positivity
  refine (QPPrice.law_finUnion_le (P := P) _ _ fun c hc => ?_).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (card_canonCatG_le T hE F γ L e n) hq))
  obtain ⟨d, hd⟩ := (mem_cat.mp hc).2
  rw [← event_toCertG T F γ L (QuC e) (Qu e) c n d]
  exact CertClass.law_event_le P _ hK hε0 hε1 n _ hd

/-- **`typeII_price` for `typeIIG`**: the same rate `r_II = e^{E_cat + E_*} ε^η`. -/
theorem typeIIG_price (P : DisorderLaw) (T : T2Par) (hE : 0 ≤ Ecat T) (F : RuleFam) (γ : ℝ)
    (hK : (kOf T F γ).Legal) (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) :
    ∀ L e n, law P (typeIIG T F γ L e n) ≤ ENNReal.ofReal (rII P T F γ ^ n) := by
  intro L e n
  refine (law_typeIIG_le P T hE F γ hK hε0 hε1 L e n).trans (le_of_eq ?_)
  congr 1
  rw [rII, mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast ((F.P γ).ε ^ _),
    ← Real.rpow_mul hε0.le, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-! ## 4. Membership -/

theorem mem_typeIIG_iff {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {ω : Disorder} :
    ω ∈ typeIIG T F γ L e n ↔
      ∃ c ∈ canonCatG T F γ L e n, ω ∈ classEvG T F γ L (QuC e) (Qu e) c n := by
  simp only [typeIIG, Set.mem_iUnion, exists_prop]

/-- Membership in a class event on `D_c^{gap}`, read at the fixed extension. -/
theorem mem_classEvG_iff {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {S Q : Finset ℤ} {c : T2Class}
    {n : ℕ} {ω : Disorder} :
    ω ∈ classEvG T F γ L S Q c n ↔ ext S ω ∈ QPGateL.DomGap T F γ L Q c ∧
      CertClass.threshold (kOf T F γ) (F.P γ).ε n <
        ENNReal.ofReal ((F.P γ).ε ^ (-((kOf T F γ).ρ + (kOf T F γ).κ * (kOf T F γ).CE) * n) *
          (kOf T F γ).τ0 ^ (-(⌊T.K.V * n⌋₊ : ℝ))) *
        ∏ i : Fin c.rows.length,
          max 1 (ENNReal.ofReal |rowVal T F γ L Q c (c.rows.get i) (ext S ω)|)⁻¹ := Iff.rfl

theorem mem_typeIIG_of_prog {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {ω : Disorder} {os : List Op} {s : MSt}
    (hrun : execOps os (init (CD.lo e + 1)) = some s) (hlen : (assemble os).length < budget T n)
    (hY : filtG T F γ L e n (toClass s)) (hω : ω ∈ classEvG T F γ L (QuC e) (Qu e) (toClass s) n) :
    ω ∈ typeIIG T F γ L e n :=
  mem_typeIIG_iff.mpr ⟨toClass s, mem_cat_of_prog hrun hlen hY, hω⟩

end QPGateC
