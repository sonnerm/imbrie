import imbrie.QPRLVPrin
import imbrie.QPCyl
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPT1PriceCount
import imbrie.QPRLT1
import imbrie.QPConstExFam

/-! # QPRLKey · package RL3: the row key with the principal's booking, and the Type I price on it

Round QA, package **RL3**; log `QP_RL3_log.md` (§1 there freezes the definitions below verbatim).

**Why.** RL2 (`QP_RL2_log.md` §2a) found that `Dr'`'s clause "all principals agree" and the field
`RLT1Hyp'.val'` can fail: selection reads only the grade, and the box `boxG` reads the booking only
through the snapped, padded and clipped context, so two principals of one row can have different
bookings and different near-energy differences.

**The fix (superseding definitions, new names).** The row key records, in addition, the principal's
physical booking `B ⊆ Q` (as a set of integer sites, `bookZ`), and a principal of the local run
must have that booking (`IsPrin''`). Then all such principals agree (`QPRLVPrin.dL_eq_of_phys`), so
`Fr''` does not depend on the choice wherever a principal exists (`Fr''_eq_dL`, no domain clause),
and the domain `Dr''` is `Dr` plus "a principal with booking `B` exists".

**Proved here.**
* `bookZ_sub_resBox`: a principal's booking lies in `Q = resBox e` (so the key catalogue is finite:
  `keys'' = keys × 2^Q`);
* `typeI_subset_rows''`: the Type I cover with the new keys;
* `card_keys_le''`: `|keys'' e| ≤ e^{E_K'' n}`, `E_K'' = E_K + C_seed log 2`;
* `T1Hyp''` (the structure `T1Hyp` with its `row` field on the new rows) and `typeI_price''`:
  `law (typeI L e n) ≤ (r_I'')^n`, `r_I'' = e^{E_I''} ε^{η_I}`, `E_I'' = E_K'' + E_q`; and
  `rI''_nonneg`, `rI''_band`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MeasureTheory MBL ImbrieModel PX PX.RS PX.RP QPCyl QPRun QPT1Def

namespace QPRLK
open QPT1Price QPT1PriceCount QPRLT1

/-! ## The superseding row key and local objects (FROZEN, log §1) -/

/-- **The physical booking of a record as a set of integer sites.** -/
def bookZ {L : ℕ} (X : State L) (i : X.ord.idx) : Finset ℤ :=
  (X.part.phys (X.ord.entry i).book).image fun x : Fin L => ((x : ℕ) : ℤ)

/-- **The row key with the principal's booking**: `((h, μ_Q, u_Q, v_Q), B)`. -/
abbrev RowKey'' := RowKey × Finset ℤ

/-- **A principal with booking `B`**: `IsPrin` and the physical booking is `B`. -/
def IsPrin'' (F : RuleFam) (γ : ℝ) (ω : Disorder) (e : CD.Key) (n : ℕ) {L : ℕ} (X : State L)
    (Fr : PP.Reg) (B : Finset ℤ) (i : X.ord.idx) : Prop :=
  IsPrin F γ ω e n X Fr i ∧ bookZ X i = B

/-- `PrincipalK` with the principal's physical booking prescribed. -/
def PrincipalK'' (F : RuleFam) (γ : ℝ) (ω : Disorder) (e : CD.Key) (n : ℕ) {L : ℕ}
    (X : PX.State L) (Fr : PP.Reg) (uQ vQ B : Finset ℤ) : Prop :=
  ∃ i ∈ Weak.sel (F.Pr γ ω) X, (X.ord.entry i).grade = n ∧
    (boxG F.bp (F.Pr γ ω) 0 Fr X i).lo = CD.lo e + 1 ∧
    (boxG F.bp (F.Pr γ ω) 0 Fr X i).hi = CD.hi e ∧ bookZ X i = B ∧
    ∃ u v : Config L, u ≠ v ∧ (∀ c ∉ (X.ord.entry i).book, ∀ x ∈ X.part.cell c, u x = v x) ∧
      |PN.enear X i u - PN.enear X i v| < tI F γ n ∧ labSet e u = uQ ∧ labSet e v = vQ

/-- **The witnesses of a row** of the new catalogue. -/
def rowBase'' (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ)
    (r : RowKey'') : Set Disorder :=
  {ω | AJGood.UnitBox ω ∧ ∃ (H : I1Hist.Hist) (μ : ℤ → Bool),
    GF.AdmC par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
      I1Geom.reg0 H ∧
    ω ∈ maskDom (F.n γ) μ ∧
    BirthTestsIn F par' γ L ω μ H e ∧
    ∃ j, (F.P γ).a (j + 1) = CD.scale e ∧ locKey (Qiv e) (j + 1) H = r.1.1 ∧ maskQ e μ = r.1.2.1 ∧
      PrincipalK'' F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F
        r.1.2.2.1 r.1.2.2.2 r.2}

/-- **The row event** of the new catalogue. -/
def rowEv'' (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ)
    (r : RowKey'') : Set Disorder :=
  cylHull (CD.box e) (rowBase'' F par' γ L e n r)

/-- **The catalogue of new row keys**: T1B's keys times the subsets of `Q`. -/
def keys'' (F : RuleFam) (e : CD.Key) : Finset RowKey'' :=
  keys F e ×ˢ (resBox e).powerset

/-- **FROZEN. The local transition function** of a new row: `dL` of a principal of the local run
with booking `B` (all such agree, `Fr''_eq_dL`), `0` if there is none. -/
def Fr'' (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'')
    (x : coords e → ℝ) : ℝ :=
  if h : ∃ i, IsPrin'' F γ (ofBox e x) e n (runL F par' γ L e r.1 x (jOf F.par e)).Y.st
      (runL F par' γ L e r.1 x (jOf F.par e)).F r.2 i then
    dL F par' γ L e r.1 x h.choose
  else 0

/-- **FROZEN. The domain** of a new row: RL's `Dr` and a principal with booking `B` exists. -/
def Dr'' (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ)
    (r : RowKey'') : Set (coords e → ℝ) :=
  {x | x ∈ Dr F par' γ L e r.1 ∧
    ∃ i, IsPrin'' F γ (ofBox e x) e n (runL F par' γ L e r.1 x (jOf F.par e)).Y.st
      (runL F par' γ L e r.1 x (jOf F.par e)).F r.2 i}

/-! ## Agreement (proved) -/

theorem cast_inj (L : ℕ) : Function.Injective fun x : Fin L => ((x : ℕ) : ℤ) :=
  fun a b h => Fin.ext (by simpa using h)

theorem phys_eq_of_bookZ {L : ℕ} {X : State L} {i i' : X.ord.idx} (h : bookZ X i = bookZ X i') :
    X.part.phys (X.ord.entry i).book = X.part.phys (X.ord.entry i').book :=
  Finset.image_injective (cast_inj L) h

/-- **`Fr''` is the `dL` of every principal with the key's booking** (at every input). -/
theorem Fr''_eq_dL {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {r : RowKey''} {x : coords e → ℝ} {i}
    (hi : IsPrin'' F γ (ofBox e x) e n (runL F par' γ L e r.1 x (jOf F.par e)).Y.st
      (runL F par' γ L e r.1 x (jOf F.par e)).F r.2 i) :
    Fr'' F par' γ L e n r x = dL F par' γ L e r.1 x i := by
  have hex : ∃ i, IsPrin'' F γ (ofBox e x) e n (runL F par' γ L e r.1 x (jOf F.par e)).Y.st
      (runL F par' γ L e r.1 x (jOf F.par e)).F r.2 i := ⟨i, hi⟩
  unfold Fr''
  simp only [hex, ↓reduceDIte]
  exact QPRLVPrin.dL_eq_of_phys (phys_eq_of_bookZ (hex.choose_spec.2.trans hi.2.symm))

/-! ## The booking of a principal lies in `Q` -/

/-- **A principal's physical booking lies in its box**, hence in `Q = resBox e` when the box is
`[lo e + 1, hi e]`. -/
theorem bookZ_sub_resBox {F : RuleFam} {γ : ℝ} {ω : Disorder} {e : CD.Key} {L : ℕ} {X : State L}
    {Fr : PP.Reg} {i : X.ord.idx} (hlo : (boxG F.bp (F.Pr γ ω) 0 Fr X i).lo = CD.lo e + 1)
    (hhi : (boxG F.bp (F.Pr γ ω) 0 Fr X i).hi = CD.hi e) : bookZ X i ⊆ resBox e := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  have h1 := QPKeys.ivOf_mem hx
  have h2 := PX.RT.preimage_lo_le Fr.cells (ivOf (X.part.phys (X.ord.entry i).book))
    (12 * (F.Pr γ ω).a X.k)
  have h3 := PX.RT.le_preimage_hi Fr.cells (ivOf (X.part.phys (X.ord.entry i).book))
    (12 * (F.Pr γ ω).a X.k)
  have hxL : ((x : ℕ) : ℤ) ≤ (L : ℤ) - 1 := by have := x.2; omega
  have h4 := QPKeys.mem_boxOf (L := L) (r := reach F.bp (F.Pr γ ω) X.k + 1)
    (J := ctxG (F.Pr γ ω) Fr X i) (x := ((x : ℕ) : ℤ)) (by unfold ctxG; omega)
    (by unfold ctxG; omega) (by positivity) hxL
  have e1 : boxG F.bp (F.Pr γ ω) 0 Fr X i =
      boxOf 0 L (ctxG (F.Pr γ ω) Fr X i) (reach F.bp (F.Pr γ ω) X.k + 1) := rfl
  rw [e1] at hlo hhi
  simp only [resBox, Finset.mem_Icc]
  omega

/-! ## (a) the cover with the new keys -/

theorem baseI_subset_rows'' {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
    (hs : ∀ m, (F.P γ).a m = F.par.a m) (L : ℕ) (e : CD.Key) (n : ℕ) :
    baseI F par' γ L e n ⊆ ⋃ r ∈ keys'' F e, rowBase'' F par' γ L e n r := by
  rintro ω ⟨hu, H, μ, hA, hμ, hB, j, hj, i, hi, hg, hlo, hhi, u, v, huv, hoff, hlt⟩
  have hj' : F.par.a (j + 1) = CD.scale e := (hs _).symm.trans hj
  have hJ := jOf_eq hj'
  refine Set.mem_iUnion₂.mpr ⟨((locKey (Qiv e) (j + 1) H, maskQ e μ, labSet e u, labSet e v),
    bookZ (runT F par' γ L ω μ H j).Y.st i), ?_,
    ⟨hu, H, μ, hA, hμ, hB, j, hj, rfl, rfl, i, hi, hg, hlo, hhi, rfl, u, v, huv, hoff, hlt, rfl,
      rfl⟩⟩
  simp only [keys'', keys, Finset.mem_product, Finset.mem_powerset]
  refine ⟨⟨?_, Finset.filter_subset _ _, Finset.filter_subset _ _, Finset.filter_subset _ _⟩,
    bookZ_sub_resBox hlo hhi⟩
  rw [hJ]
  exact locKey_mem hA

/-- **The Type I cover with the new keys**. -/
theorem typeI_subset_rows'' {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
    (hs : ∀ m, (F.P γ).a m = F.par.a m) (L : ℕ) (e : CD.Key) (n : ℕ) :
    typeI F par' γ L e n ⊆ ⋃ r ∈ keys'' F e, rowEv'' F par' γ L e n r := by
  apply cylHull_subset
  · exact DepOn.iUnion fun r => DepOn.iUnion fun _ => cylHull_depOn _ _
  · refine (baseI_subset_rows'' hs L e n).trans ?_
    exact Set.biUnion_mono subset_rfl fun r _ => subset_cylHull _ _

/-! ## (b) the count -/

/-- `E_K'' = E_K + C_seed log 2` (the booking costs `2^{|Q|} ≤ 2^{C_seed n}`). -/
def EK'' (F : RuleFam) (K : T1Consts) : ℝ := EK F K + Real.log 2 * K.Cseed

def EI'' (P : DisorderLaw) (F : RuleFam) (K : T1Consts) : ℝ := EK'' F K + Eq P F K

/-- **`r_I'' = e^{E_I''} ε^{η_I}`**. -/
def rI'' (P : DisorderLaw) (F : RuleFam) (K : T1Consts) (γ : ℝ) : ℝ :=
  Real.exp (EI'' P F K) * (F.P γ).ε ^ etaI F γ

/-- **The count of the new catalogue**: `|keys'' e| ≤ e^{E_K'' n}`. -/
theorem card_keys_le'' (F : RuleFam) (K : T1Consts) (e : CD.Key) {n : ℕ} (hn : 1 ≤ n)
    (hlo : CD.lo e + 1 ≤ CD.hi e)
    (hbox : ((CD.hi e - CD.lo e : ℤ) : ℝ) ≤ K.Cseed * n)
    (hsc : (F.par.a (jOf F.par e + 1) : ℝ) ≤ n) :
    ((keys'' F e).card : ℝ) ≤ Real.exp (EK'' F K * n) := by
  have h0 := card_keys_le F K e hn hlo hbox hsc
  set m := (resBox e).card
  have hm : (m : ℝ) ≤ K.Cseed * n := by
    have : (m : ℤ) = CD.hi e - CD.lo e := by
      simp only [m, resBox, Int.card_Icc]; omega
    have : (m : ℝ) = ((CD.hi e - CD.lo e : ℤ) : ℝ) := by exact_mod_cast this
    linarith
  have h2 : (2 : ℝ) ^ m ≤ Real.exp (Real.log 2 * K.Cseed * n) := by
    have e0 : (2 : ℝ) ^ m = Real.exp (m * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [e0]
    apply Real.exp_le_exp.mpr
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  have hcard : ((keys'' F e).card : ℝ) = ((keys F e).card : ℝ) * (2 : ℝ) ^ m := by
    simp only [keys'', Finset.card_product, Finset.card_powerset]
    push_cast; rfl
  rw [hcard]
  calc ((keys F e).card : ℝ) * (2 : ℝ) ^ m
      ≤ Real.exp (EK F K * n) * Real.exp (Real.log 2 * K.Cseed * n) := by gcongr
    _ = Real.exp (EK'' F K * n) := by rw [← Real.exp_add]; congr 1; unfold EK''; ring

/-! ## The hypothesis structure and the price -/

/-- **The inputs of the Type I price on the new catalogue** (supersedes `QPT1Price.T1Hyp`; the
only change is the field `row`, now on the rows `rowEv''` of the new keys). Field sources as in
`T1Hyp`. -/
structure T1Hyp'' (P : DisorderLaw) (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (K : T1Consts) :
    Prop where
  sched : ∀ m, (F.P γ).a m = F.par.a m
  eps_pos : 0 < (F.P γ).ε
  Cdim_nonneg : 0 ≤ F.Cdim
  η0_lt : K.η0 < 1
  grade_ge : ∀ L e n, (baseI F par' γ L e n).Nonempty → CD.scale e ≤ n
  box_le : ∀ L e n, (baseI F par' γ L e n).Nonempty →
    ((CD.hi e - CD.lo e : ℤ) : ℝ) ≤ K.Cseed * n
  /-- **Transversality of each new row** (as `T1Hyp.row`, on `rowEv''`). -/
  row : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty →
    Nonempty (QPT1PriceRow.RowCert (coords e) (rowEv'' F par' γ L e n r) (tI F γ n) (slopeI F K γ n))

theorem rI''_nonneg (P : DisorderLaw) (F : RuleFam) (K : T1Consts) (γ : ℝ) (hε : 0 < (F.P γ).ε) :
    0 ≤ rI'' P F K γ :=
  mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hε _).le

theorem rI''_band (P : DisorderLaw) (F : RuleFam) (K : T1Consts) (γ lam : ℝ) (hη : 0 < etaI F γ)
    (hε : 0 < (F.P γ).ε)
    (h : (F.P γ).ε ≤ Real.exp (-(EI'' P F K + lam + Real.log 12) / etaI F γ)) :
    rI'' P F K γ ≤ Real.exp (-lam) / 12 :=
  QPConstEx.rpow_small hη hε h

/-- **The Type I price on the new catalogue**: `law P (typeI L e n) ≤ (r_I'')^n` (the form of
`QPLadder.SeedPrices.typeI_price` with `rI := rI'' P F K`). -/
theorem typeI_price'' {P : DisorderLaw} {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
    {K : T1Consts} (hT : T1Hyp'' P F par' γ K) :
    ∀ L e n, law P (typeI F par' γ L e n) ≤ ENNReal.ofReal (rI'' P F K γ ^ n) := by
  intro L e n
  by_cases hne : (baseI F par' γ L e n).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp only [typeI, hne, QPPrice.cylHull_empty, measure_empty, zero_le]
  obtain ⟨ω0, hω0⟩ := hne
  have hsc := hT.grade_ge L e n ⟨ω0, hω0⟩
  have hbox := hT.box_le L e n ⟨ω0, hω0⟩
  have hlo := lo_lt_hi_of_mem_baseI hω0
  obtain ⟨-, H, μ, -, -, -, j, hj, -⟩ := hω0
  have hj' : F.par.a (j + 1) = CD.scale e := (hT.sched _).symm.trans hj
  have hJ := jOf_eq hj'
  have hn : 1 ≤ n := le_trans (F.par.a_pos _) (hj' ▸ hsc)
  have hsc' : (F.par.a (jOf F.par e + 1) : ℝ) ≤ n := by rw [hJ, hj']; exact_mod_cast hsc
  have hslope : 0 < slopeI F K γ n :=
    mul_pos (by linarith [hT.η0_lt]) (Real.rpow_pos_of_pos hT.eps_pos _)
  set q := ((coords e).card * (2 * (P.densityBound : ℝ)) ^ (coords e).card *
    (2 * tI F γ n / slopeI F K γ n))
  have hrow : ∀ r ∈ keys'' F e, law P (rowEv'' F par' γ L e n r) ≤ ENNReal.ofReal q := by
    intro r _
    by_cases hb : (rowBase'' F par' γ L e n r).Nonempty
    · obtain ⟨c⟩ := hT.row L e n r hb
      exact QPT1PriceRow.law_le_of_cert P hslope c
    · rw [Set.not_nonempty_iff_eq_empty] at hb
      simp only [rowEv'', hb, QPPrice.cylHull_empty, measure_empty, zero_le]
  have hcount := card_keys_le'' F K e hn hlo hbox hsc'
  have hq := rowPrice_le P F K γ e hn hT.Cdim_nonneg hT.η0_lt hT.eps_pos hbox
    (by linarith)
  calc law P (typeI F par' γ L e n) ≤ law P (⋃ r ∈ keys'' F e, rowEv'' F par' γ L e n r) :=
        measure_mono (typeI_subset_rows'' hT.sched L e n)
    _ ≤ ENNReal.ofReal ((keys'' F e).card * q) := QPPrice.law_finUnion_le _ _ hrow
    _ ≤ ENNReal.ofReal (rI'' P F K γ ^ n) := by
        apply ENNReal.ofReal_le_ofReal
        have hεp : 0 ≤ (F.P γ).ε ^ (etaI F γ * n) := (Real.rpow_pos_of_pos hT.eps_pos _).le
        have hq0 : 0 ≤ q := by
          have ht : 0 ≤ tI F γ n := by
            unfold tI PX.Params.δ
            exact mul_nonneg (by positivity) (Real.rpow_pos_of_pos hT.eps_pos _).le
          positivity
        calc ((keys'' F e).card : ℝ) * q
            ≤ Real.exp (EK'' F K * n) * (Real.exp (Eq P F K * n) * (F.P γ).ε ^ (etaI F γ * n)) := by
              gcongr
          _ = rI'' P F K γ ^ n := by
              unfold rI'' EI''
              rw [mul_pow, ← Real.rpow_mul_natCast hT.eps_pos.le, ← Real.exp_nat_mul,
                ← mul_assoc, ← Real.exp_add]
              congr 2; ring

end QPRLK
